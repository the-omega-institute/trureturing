# Exact optimal coin mixture for the physical capped sector

## Abstract

Exact optimal coin mixture for the physical capped sector

**Theorem 1.1 (A tangent in binomial odds becomes a probability witness).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.odds_tangent_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.odds_tangent_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive tangent slope and nonnegative odds coefficients the formula transforms the polynomial tangent into a count inequality.

**Theorem 1.2 (Matching active and one-count masses attains the dual bound).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.projection_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.projection_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a supporting count inequality with coefficients in [0,1] and a feasible vector on the supporting line matching the target active and one-count masses with its two-count mass at most the target, the target deficit distance has the displayed exact minimum. Existence of those coefficients and the optimizer for the specified target remains written.

**Theorem 1.3 (The binomial odds polynomial supplies a common supporting inequality).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.finite_odds_support`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.finite_odds_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m ≥ 3, nonnegative base odds with positive polynomial slope, and any finite mixture of nonnegative odds, the finite binomial-coefficient sum and its tangent yield the shared count constraint. The finite proof leaves endpoint probability and Borel-mixture attachment to the written argument.

**Theorem 1.4 (A feasible odds root supplies an attained finite-mixture optimum).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.finite_odds_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.finite_odds_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m ≥ 3, positive odds z₀ and nonnegative one-count mass a, assume H(z₀)a = a+b, where H is the active-odds polynomial. Assume a fits under the coin's single-count probability, the polynomial slope is positive, the two rescaled supporting coefficients u and v lie in [0,1], and the candidate two-count mass is at most b. The minimum count deficit is b−(m−1)z₀a/2. The attaining mixture puts weight a divided by the coin's one-count probability on z₀ and the remaining weight on the zero coin. Establishing these input inequalities for the original target remains written.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.finite_odds_optimum`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.finite_odds_support`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.odds_tangent_support`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.projection_exact`
