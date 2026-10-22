# Operator notation

Reserve E for the forward shift and Q for multiplication by the q-power of the sequence index:

- E f(n) = f(n+1).
- Q f(n) = q^n f(n).
- E Q = q Q E.

The index may vary: Q J(n) = q^n J(n), Q C(k) = q^k C(k), and Q D(j) = q^j D(j).
Use this convention consistently in explanations and new mathematical documentation. Do not rename E or Q or use Q for the shift. Existing internal variable names and quoted source notation may be retained when necessary, with their conversion stated explicitly.

# Basis insertion notation

Denote the basis-loop insertion by γ (\(\gamma\)), with copies γ₁, γ₂, … .
Reserve x, y, z for spatial coordinates in geometric explanations and plots.
Keep existing internal algebra identifiers and stored field names when needed for compatibility; explain their correspondence to γ.
