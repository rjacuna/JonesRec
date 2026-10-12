# H-guided compression: exact restriction and current boundary

This experiment imports v2 read-only, writes only in this directory, and
does not restart any 6_3 or 8_11 computation. Cached full matrices are used
only to measure whether a proposed restriction could save geometric work.
They are not counted as an algorithm that avoids constructing those matrices.

Let U(z) have columns representing the independently reduced U y^i. The
dual Newton equations for c_i depend on c_j exactly where U[j,i] is nonzero.
Starting from i=0, query that geometric column and add every nonzero target j.
Continue until the index set I is closed. This needs at most r column queries,
and every query can be cached immutably without loading other columns.

For i in I all entries U[j,i], j outside I, vanish as exact polynomials.
Consequently each coefficient matrix U_h^T restricts to the coordinates I.
The scalar operators Z, lambda and beta preserve that restriction, so the
restricted Newton equations have precisely the projected actual initial
vector and zero negative extension. Forward uniqueness proves equality of
the entire restricted sequence, not merely its tested prefix. Thus any
certified residual recurrence for H applied to c_0 in this restricted system
also holds in the full system. No claim of meridian linearity of the actual
peripheral operator is used: we restrict the already specified dual equations.

This is an implementable lazy geometric-column oracle, but its benefit is
input-dependent. If U0 already has every basis coordinate, it cannot omit
any column. H-specific cancellations can further reduce a residual orbit,
but finding that orbit from an already constructed full transition T does
not establish a faster geometric computation. The diagnostic compares that
dimension with existing exact residual certificates, and labels modular
probe ranks as lower bounds only.

A direct weighted-moment oracle is another sound primitive. At each fixed
dual node, compute the column combination with coefficients OUTSIDE U by
replacing the diagonal core weight S_j(lambda_d) with the prescribed sum
over j. Zero channel weights may be removed before contraction. To turn
that primitive into pre-U H compression one must exhibit an independently
specified sufficient family of weighted observations, close its semilinear
updates, and prove the actual initial state is respected. Deriving those
weights from the unavailable full U would be circular. No such general
family is claimed here.
