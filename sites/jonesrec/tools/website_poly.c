/* Exact polynomial arithmetic on Flintell's decimal coefficient wire format. */
#include <emscripten.h>
#include <flint/fmpz_poly.h>
#include <flint/fmpz_poly_q.h>

EMSCRIPTEN_KEEPALIVE
char *jr_polynomial(int divide, const char *left, const char *right)
{
    fmpz_poly_t a, b, result;
    fmpz_poly_init(a);
    fmpz_poly_init(b);
    fmpz_poly_init(result);
    char *output = NULL;
    if (fmpz_poly_set_str(a, left) == 0 && fmpz_poly_set_str(b, right) == 0) {
        if (!divide) {
            fmpz_poly_mul(result, a, b);
            output = fmpz_poly_get_str(result);
        } else if (!fmpz_poly_is_zero(b) && fmpz_poly_divides(result, a, b)) {
            output = fmpz_poly_get_str(result);
        }
    }
    fmpz_poly_clear(result);
    fmpz_poly_clear(b);
    fmpz_poly_clear(a);
    return output;
}

EMSCRIPTEN_KEEPALIVE
void jr_polynomial_free(char *text)
{
    flint_free(text);
}

EMSCRIPTEN_KEEPALIVE
char *jr_rational(int op, const char *left, const char *right)
{
    fmpz_poly_q_t a, b, result;
    fmpz_poly_q_init(a);
    fmpz_poly_q_init(b);
    fmpz_poly_q_init(result);
    char *output = NULL;
    if (fmpz_poly_q_set_str(a, left) == 0 && fmpz_poly_q_set_str(b, right) == 0) {
        if (op == 0)
            fmpz_poly_q_add(result, a, b);
        else if (op == 1)
            fmpz_poly_q_mul(result, a, b);
        else if (!fmpz_poly_q_is_zero(b))
            fmpz_poly_q_div(result, a, b);
        if (op != 2 || !fmpz_poly_q_is_zero(b))
            output = fmpz_poly_q_get_str(result);
    }
    fmpz_poly_q_clear(result);
    fmpz_poly_q_clear(b);
    fmpz_poly_q_clear(a);
    return output;
}
