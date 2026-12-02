/* Read a polynomial in X,Y on stdin. Output the content and FLINT's factors. */
#include <stdio.h>
#include <stdlib.h>
#include <flint/fmpz.h>
#include <flint/fmpz_mpoly.h>
#include <flint/fmpz_mpoly_factor.h>

int main(void)
{
    char *input = NULL;
    size_t capacity = 0;
    if (getline(&input, &capacity, stdin) < 0) {
        free(input);
        return EXIT_FAILURE;
    }
    const char *variables[] = {"X", "Y"};
    fmpz_mpoly_ctx_t context;
    fmpz_mpoly_t polynomial, expanded, factor;
    fmpz_mpoly_factor_t factors;
    fmpz_t content;
    fmpz_mpoly_ctx_init(context, 2, ORD_LEX);
    fmpz_mpoly_init(polynomial, context);
    fmpz_mpoly_init(expanded, context);
    fmpz_mpoly_init(factor, context);
    fmpz_mpoly_factor_init(factors, context);
    fmpz_init(content);

    int success = fmpz_mpoly_set_str_pretty(polynomial, input, variables, context) == 0
        && fmpz_mpoly_factor(factors, polynomial, context)
        && fmpz_mpoly_factor_expand(expanded, factors, context)
        && fmpz_mpoly_equal(expanded, polynomial, context);
    if (success) {
        fmpz_mpoly_factor_get_constant_fmpz(content, factors, context);
        fmpz_print(content);
        putchar('\n');
        for (slong i = 0; i < fmpz_mpoly_factor_length(factors, context); i++) {
            fmpz_mpoly_factor_get_base(factor, factors, i, context);
            char *text = fmpz_mpoly_get_str_pretty(factor, variables, context);
            printf("%ld\t%s\n", (long)fmpz_mpoly_factor_get_exp_si(factors, i, context), text);
            flint_free(text);
        }
    }

    fmpz_clear(content);
    fmpz_mpoly_factor_clear(factors, context);
    fmpz_mpoly_clear(factor, context);
    fmpz_mpoly_clear(expanded, context);
    fmpz_mpoly_clear(polynomial, context);
    fmpz_mpoly_ctx_clear(context);
    free(input);
    return success ? EXIT_SUCCESS : EXIT_FAILURE;
}
