# distutils: libraries = flint
"""Private exact FLINT rational DAG backend; producer code, not trusted proof."""
from sage.libs.flint.types cimport fmpz_mpoly_ctx_t, fmpz_mpoly_t, fmpz_mpoly_struct, fmpz_mpoly_q_t, fmpz_t, ulong, ORD_LEX
from sage.libs.flint.fmpz cimport fmpz_init, fmpz_clear, fmpz_set_str, fmpz_get_str
from sage.libs.flint.fmpz_mpoly cimport fmpz_mpoly_ctx_init, fmpz_mpoly_ctx_clear, fmpz_mpoly_zero, fmpz_mpoly_is_zero, fmpz_mpoly_set_coeff_fmpz_ui, fmpz_mpoly_length, fmpz_mpoly_get_term_coeff_fmpz, fmpz_mpoly_get_term_exp_ui
from sage.libs.flint.fmpz_mpoly_q cimport fmpz_mpoly_q_init, fmpz_mpoly_q_clear, fmpz_mpoly_q_canonicalise, fmpz_mpoly_q_add, fmpz_mpoly_q_mul
from libc.stdlib cimport malloc, free
cdef extern from "flint/fmpz_mpoly_q.h":
    fmpz_mpoly_struct* fmpz_mpoly_q_numref(fmpz_mpoly_q_t x) noexcept
    fmpz_mpoly_struct* fmpz_mpoly_q_denref(fmpz_mpoly_q_t x) noexcept
cdef extern from "flint/flint.h":
    void flint_free(void* p) noexcept


cdef class RationalContext:
    cdef fmpz_mpoly_ctx_t ctx
    cdef int nvars
    cdef bint initialized
    def __cinit__(self,int nvars):
        if nvars<1:raise ValueError('positive variable count required')
        self.nvars=nvars;fmpz_mpoly_ctx_init(self.ctx,nvars,ORD_LEX);self.initialized=True
    def __dealloc__(self):
        if self.initialized:fmpz_mpoly_ctx_clear(self.ctx)
    def fraction(self,numerator,denominator):return RationalFunction(self,numerator,denominator)


cdef class RationalFunction:
    cdef RationalContext parent
    cdef fmpz_mpoly_q_t value
    cdef bint initialized
    def __cinit__(self,RationalContext parent,numerator=None,denominator=None):
        self.parent=parent;fmpz_mpoly_q_init(self.value,parent.ctx);self.initialized=True
        if numerator is not None:
            if not denominator:raise ZeroDivisionError('empty denominator')
            self.assign_poly(fmpz_mpoly_q_numref(self.value),numerator)
            self.assign_poly(fmpz_mpoly_q_denref(self.value),denominator)
            if fmpz_mpoly_is_zero(fmpz_mpoly_q_denref(self.value),parent.ctx):raise ZeroDivisionError('zero denominator')
            fmpz_mpoly_q_canonicalise(self.value,parent.ctx)
    def __dealloc__(self):
        if self.initialized:fmpz_mpoly_q_clear(self.value,self.parent.ctx)
    cdef void assign_poly(self,fmpz_mpoly_struct* p,object terms) except *:
        cdef fmpz_t coefficient
        cdef ulong* exponents=<ulong*>malloc(self.parent.nvars*sizeof(ulong))
        cdef bytes text
        cdef int j
        if exponents==NULL:raise MemoryError()
        fmpz_init(coefficient);fmpz_mpoly_zero(p,self.parent.ctx)
        try:
            for powers,c in terms.items():
                if len(powers)!=self.parent.nvars:raise ValueError('wrong exponent arity')
                for j in range(self.parent.nvars):
                    if powers[j]<0:raise ValueError('negative polynomial exponent')
                    exponents[j]=powers[j]
                text=str(c).encode('ascii')
                if fmpz_set_str(coefficient,text,10):raise ValueError('noninteger coefficient')
                fmpz_mpoly_set_coeff_fmpz_ui(p,coefficient,exponents,self.parent.ctx)
        finally:fmpz_clear(coefficient);free(exponents)
    def __add__(self,RationalFunction other):
        if self.parent is not other.parent:raise ValueError('different rational contexts')
        cdef RationalFunction out=RationalFunction(self.parent)
        fmpz_mpoly_q_add(out.value,self.value,other.value,self.parent.ctx)
        return out
    def __mul__(self,RationalFunction other):
        if self.parent is not other.parent:raise ValueError('different rational contexts')
        cdef RationalFunction out=RationalFunction(self.parent)
        fmpz_mpoly_q_mul(out.value,self.value,other.value,self.parent.ctx)
        return out
    cdef object export_poly(self,fmpz_mpoly_struct* p):
        cdef fmpz_t coefficient
        cdef ulong* exponents=<ulong*>malloc(self.parent.nvars*sizeof(ulong))
        cdef char* text=NULL
        cdef long i
        cdef int j
        if exponents==NULL:raise MemoryError()
        fmpz_init(coefficient);out={}
        try:
            for i in range(fmpz_mpoly_length(p,self.parent.ctx)):
                fmpz_mpoly_get_term_exp_ui(exponents,p,i,self.parent.ctx)
                fmpz_mpoly_get_term_coeff_fmpz(coefficient,p,i,self.parent.ctx)
                text=fmpz_get_str(NULL,10,coefficient)
                out[tuple(exponents[j] for j in range(self.parent.nvars))]=int(text)
                flint_free(text);text=NULL
        finally:
            if text!=NULL:flint_free(text)
            fmpz_clear(coefficient);free(exponents)
        return out
    def dictionaries(self):
        return self.export_poly(fmpz_mpoly_q_numref(self.value)),self.export_poly(fmpz_mpoly_q_denref(self.value))
