# Tight-Frame Pairing at an Inert Prime

## Abstract

Integral rows and their Frobenius pairing in a tight frame.

**Theorem 1.1 (Frobenius pairs a row with its cyclotomic partner).**

Lean statement: `D5/S3/Zeros/GRH/New/Curve/InertTightFrame.exists_rows_frobenius`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/GRH/New/Curve/InertTightFrame.exists_rows_frobenius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Levent Alpöge with Claude (2026). *The Generalized Riemann Hypothesis for Dirichlet L-functions, in Lean 4 (compact edition)*. URL: <https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/README.md>.

*Commentary.*

Let d be a prime congruent to 7 modulo 8, let K = ℚ(√−d), and let E = K(ζ_N) for a positive N coprime to d. Let p be an odd inert prime coprime to N and fix a p-adic place of ℂ. The standard lattice consists of the w in E for which α⁻¹w is an integral finite adele. The idele α⁻¹ has component Φ_N′(ζ_N) at each finite place containing (1 + √−d)/2 and 1 elsewhere.

Let the finite family w_i lie in that lattice. Suppose its Hermitian Gram sum at embeddings u and v over K, with natural multiplicities m_i, equals a natural number M for u = v and zero otherwise. For any integral p-adic scalar β, every entry z_(v,i) = β ι_p(conj(v(w_i))) lies in the valuation ring.

For each odd natural e, one K-automorphism σ sending ζ_N to ζ_N^(−p^e) serves all commutative rings R of characteristic p and all unital maps g from the valuation ring to R. The sum Σ_i m_i g(z_(u,i))^(p^e) g(z_(v,i)) is g(β)^(p^e+1) M when v = u ∘ σ and zero elsewhere.

The cyclotomic derivative divides N in the ring of integers. Multiplying by the integral adele with components N/Φ_N′(ζ_N) at the chosen places and N elsewhere shows that Nw_i is integral. Since N is a p-adic unit, all rows can be reduced. Apply the whole-ring Frobenius congruence to the conjugate of Nw_i. The Gram identity at u ∘ σ and v gives the partner pairing. Every iterate of Frobenius fixes the image of N, so the denominators cancel in the target.

This gives the row pairing used in the multivariate theta product. Factorization and the subsequent depth-pair and marked-prime estimates are separate proof obligations.

## References

- Truth anchor: `D5/S3/Zeros/GRH/New/Curve/InertTightFrame.exists_rows_frobenius`
- Dependency: [D5/S3/Zeros/GRH/Lib/General/Algebra/JetChainRule](../../Lib/General/Algebra/JetChainRule.md)
- Dependency: [D5/S3/Zeros/GRH/New/Data/InertCyclotomicFrobenius](../Data/InertCyclotomicFrobenius.md)
