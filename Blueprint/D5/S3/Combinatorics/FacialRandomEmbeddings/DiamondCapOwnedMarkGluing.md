# Cyclic gluing of diamond owned marks

## Abstract

The literal owned-mark and cap sum of a cyclic diamond word equals the corrected three-sector polynomial.

Wenlin Zhang (AlyciaBHZ) supplied the local polynomials, the single-cap correction, the factored tilt gaps, the scalar collapse, and the affine root certificates. The original Lean source is DiamondGlobalCapZeros at commit c239bf9289a7ac8e53682eab7fa88d80ceca9105. https://github.com/the-omega-institute/trureturing/blob/c239bf9289a7ac8e53682eab7fa88d80ceca9105/D5/S3/Combinatorics/FacialRandomEmbedding/DiamondGlobalCapZeros.lean

**Theorem 1.1 (The literal cyclic sum equals the corrected cap polynomial).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapOwnedMarkGluing.diamondCapOwnedMarkGluing`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapOwnedMarkGluing.diamondCapOwnedMarkGluing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put N = n + 2, with n any natural number, y real, and s complex. Sum over all words from the N labelled positions to the original 64 flags. At each center, read its owned marks using the other N − 1 flags in cyclic successor order as its exterior. The exponent of y sums these readouts and the exponent of s counts return-type-2 flags.

Removing the center from the cyclic order subtracts its contribution from each return-type count. The frozen exterior inventory gives the exact mark readout in that state. Grouping the flags by their labelled return-type word factors each fiber into the product of its local flag weights.

When there are at least two caps, every exterior contains a cap and the weights are additive. For exactly one cap, only that center has a cap-free exterior. With zero caps, deleting a center gives the parity-dependent exterior state. Toggling the first return type between 0 and 1 pairs the cap-free words of opposite switch parity.

The local polynomials below use Zhang’s notation. T is the total through weight in a cap-containing exterior, P and O are the two cap-free parity weights, B is the ordinary cap weight, and C is the single-cap weight. The five local polynomials are used in the Lean tile and sector products.

$T=14y+8y^{2}+16y^{3}+8y^{6}\quad B=18y\quad C=3y+5y^{2}+10y^{3}$

$P=18+20y+4y^{2}+4y^{3}\quad O=4+10y+16y^{2}+16y^{3}$

The ordinary product gives (T + Bs) to the Nth power. Remove its zero-cap term and replace its single-cap term by the one weighted with C. Adding the cap-free parity average gives Zhang’s scalar weight. Powers in N use natural exponents, with N − 1 truncated at zero.

$Z_{N}(y,s)=(T+Bs)^{N}-T^{N}+Ns(C-B)T^{N-1}+\frac{P^{N}+O^{N}}{2}$

Expanding the local polynomials gives the four factored tilt gaps.

$P-O=(1-y)(12y^{2}+24y+14)\quad C-B=y(y-1)(10y+15)$

$T-P=(y-1)(8y^{5}+8y^{4}+8y^{3}+20y^{2}+24y+18)$

$T-O=(y-1)(8y^{5}+8y^{4}+8y^{3}+8y^{2}+4)$

At unit tilt T = P = O = 46 and B = C = 18, so the correction cancels and the parity term restores the removed power. The scalar identity Zₙ(1,s) = (46 + 18s)ⁿ holds for every natural length n and every complex s. In particular the scalar Z₀(y,s) = 1 and Z₁(y,s) = Cs + (P + O)/2 give Z₀(1,s) = 1 and Z₁(1,s) = 46 + 18s. At physical length N ≥ 2 the gluing theorem at y = 1 gives the literal cap sum (46 + 18s)ᴺ, whose sole root is −23/9 with multiplicity N. The physical singleton convention remains open in Lean. https://github.com/the-omega-institute/trureturing/issues/40198#issuecomment-7822858487

For real a ≥ 0 and b > 0, set h(z) = b + a(1 − z). For complex z with ‖z‖ ≤ 1, Complex.re_le_norm gives Re h(z) ≥ b > 0, hence h(z) ≠ 0. For complex x and u, any natural n, ‖x‖ ≤ 1, and xⁿ = u h(x), the same estimate and norm multiplicativity give ‖u‖ b ≤ ‖x‖ⁿ.

If x, z, and ℓ are complex, n is any natural number, and x = z exp(ℓ/n), then x exp(−ℓ/n) = z by Complex.exp_add. The division uses Lean’s totalized complex division, including n = 0. With n ≠ 0, complex u and h, zⁿ = u, and exp(ℓ) = h, Complex.exp_nat_mul gives xⁿ = u h. When ℓ is the prescribed affine logarithm at x, the first identity recovers its seed and the second certifies the root equation.

The written all-root argument uses real y near 1 with u = N(y − 1) nonzero and bounded as N grows, and x = 1 + Bs/T. Its normalized equation is xᴺ = u hₙ(x), with hₙ(x) = bₙ + aₙ(1 − x), aₙ = (10y + 15)/18 and bₙ = [1 − ((P/T)ᴺ + (O/T)ᴺ)/2]/u > 0. The continuous value of bₙ at y = 1 for fixed N is 61/46. Existence and simplicity of all N roots and their labeling by ρ ω exp(log hₙ(ρ ω)/N + O(N⁻²)), where ρ = |u|^(1/N) and ωᴺ = sgn u, remain written and open in Lean. The written scaling places the unfolded cloud on limiting radius exp(−τ) in x when −log |u|/N → τ. https://github.com/the-omega-institute/trureturing/issues/40198#issuecomment-7500132046

At the exact-mark coexistence point along the prescribed count-displacement subsequence, the written Rouché argument gives one zero near each scaled point n log s = [−log R + (2k + 1)πi]/q + o(1), where R is the limiting cap/even odds and q is the limiting cap density. It excludes bounded scaled zeros away from these points. The written quantitative estimate is log sₙ,ₖ = [−log Rₙ + (2k + 1)πi]/(n qₙ) + O(n⁻²) for fixed k and uniformly bounded count displacement, using the exact finite cap/even odds Rₙ and the moving cap saddle density qₙ. The localization and its quantitative application remain open in Lean. https://github.com/the-omega-institute/trureturing/issues/40198#issuecomment-7494381420

Background on partition-function zeros at first-order transitions is given by Marek Biskup, Christian Borgs, Jennifer T. Chayes, Logan J. Kleinwaks, and Roman Kotecký in Partition function zeros at first-order phase transitions: A general analysis. https://arxiv.org/abs/math-ph/0304007

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapOwnedMarkGluing.diamondCapOwnedMarkGluing`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondMarkInventory](LiteralDiamondMarkInventory.md)
