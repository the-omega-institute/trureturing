# Long Forms

## Abstract

Long Forms

Fix the same admissible Data P throughout. Put d = D.rowDim, u = D.budget, L = D.logB · u and H = D.mainHeight. The input to Theorem C is one family y : Fin n → rows, one index cost δ and one squared-covolume exponent V. Its hypotheses are linear independence over ℂ, n ≥ (1 − 4/b²)d, Data.IndexLe y δ, and covolumeSq(Θ₁ ∘ y, σ) ≤ exp(V) for every σ in Aut ℂ. The conclusion is d(H − 3L) ≤ V + 2δ.

The adapter Data.exists_family_covolumeSq_le supplies all these inputs together. Starting with the q, B and spanning set S from Data.short_forms and the t from Data.enough_forms, it selects a basis among {Bₛφ : s ∈ t, φ ∈ S}. The same y is independent, has n ≥ (1 − 4/b²)d, has an index certificate with δ ≤ 5d log(1 + b²)u, and has squared covolume at most exp(nh) at every conjugate, where h = H − m · D.remainder + L. The last assertion uses Hadamard on the actual selected lifts. No second family is selected when passing these bounds to Data.integral_forms_long.

For Theorem C choose one θ : PrimePadicIso → MFoldTwist with Data.IsFitFamily θ, as provided by exists_isFitFamily. This condition includes coprimality of each twist-level norm with its underlying prime. For each lift index one prime-wise denominator function serves both the good-lift images and the relevant rank-one lines, with every finite prime-set sum at most B₀ = u/(D.m · D.k). The inverse ratios of ramified pairs have HeightLe cost D.x⁹⁹⁹. The forward and inverse volume estimates below use this very same θ. Pairing integrality alone is only one input to these estimates.

The full-chain quantity Zϑ = D.𝔷 ϑ is the square of the norm determinant of Θϑ: it is det(Θϑ*Θϑ), the Gram determinant of the lifts of an orthonormal basis of the row carrier. For an arbitrary common basis x, det Gram(Θϑx) = Zϑ · det Gram(x). Data.volume_iota_eq_prod_liftVolume proves nonvanishing and the factorization Zϑ = |c(ϑ)|ᵈ · ∏_{j=1}^m liftVolume(ϑ,j). Data.heightLe_volume_ratio_sq then gives HeightLe(2d(2L − H), ι ↦ Z₁²/Zθᵢ²). This is a signed height bound; its cost can be negative. The square here is an additional square of the full Gram determinant.

The forward estimate keeps a common completion of y to a basis x = y ⊕ z, with k = d − n added vectors. Data.crude_rows supplies a spanning set on the ambient principal-form carrier and a nowhere-zero scalar c(ϑ)/c(1). Its good projections span the row space and supply the added rows; normSqAt_goodProjTranslate_le gives squared-norm exponent β = x_scale⁹⁹ + x₁²b² for the added rows. Here x_scale denotes D.x, to distinguish this scale from the completed basis x. CostsSquares gives height cost g = 4m² D.t x_scale⁹⁹⁹ for the inverse squared scalar at θ. This c is the crude-row scalar, distinct from the comparison scalar in the full-chain factorization.

The full untwisted Gram determinant of Θ₁x is a single auxiliary multiplier. covolumeSq_elim_le bounds the completed covolume by exp(V + kβ), and norm_map_det_gram_le converts the bounds at all conjugates into |σ(det Gram(Θ₁x))| ≤ exp(V + kβ). The latter result uses both σ and conj ∘ σ ∘ conj; it does not assume that a complex automorphism commutes with conjugation.

At each p-adic embedding j, the index matrix for y is extended by the scalar γᵢ = c(θᵢ)/c(1) on z. one_determinant uses integral recombinations at j and at j ∘ conj and the integral pairing between them. The chosen-level class stabilizers are trivial, so norm_inner_le_one supplies this pairing bound with multiplier 1. Both recombinations use the fixed twist θᵢ. The two determinant bounds account for 2δ, while the scalar costs only kg. The resulting joint certificate is HeightLe(V + 2δ + k(β + g), ι ↦ Zθᵢ/Z₁). It keeps the full Gram multiplier and the completion together, rather than estimating a separate quotient Gram height.

If K is the common nonzero multiplier in the HeightLe certificate for |γᵢ|⁻², the multiplier for the joint forward estimate is det Gram(Θ₁x) · Kᵏ. Its conjugate exponent is V + kβ plus k times the scalar exponent, and its finite-place errors are twice the index errors plus k times the scalar errors. Thus V is paid once in the forward certificate, and both sides of the integral pairing refer to the same completed basis.

The scale bounds give β + g ≤ b³/4. Since k ≤ 4d/b², the completion cost is at most db. This is Data.heightLe_volume_rows: HeightLe(V + 2δ + db, ι ↦ Zθᵢ/Z₁). Squaring this certificate and multiplying it by Data.heightLe_volume_ratio_sq produces the constant family 1, using the nonvanishing of all Zϑ. HeightLe.nonneg gives 0 ≤ 2(V + 2δ + db) + 2d(2L − H). Finally b ≤ L yields d(H − 3L) ≤ V + 2δ, exactly Data.integral_forms_long.

The readable Data.integral_forms_long in New.Determinant.Twist.LongForms takes independence, n ≥ (1 − 4/b²) targetDim, targetLattice.IndexLe and targetLattice.CovolumeLe for the same y. The latter bounds by exp(V) the Gram determinant formed after each σ is applied to the untwisted lift coordinates, using the rational Gram matrix. Its proof uses chainDeterminant, a common auxiliary completion and a product-formula comparison in TwistedLattice.covolume_add_index_nonneg. Both editions define their full-chain volume as the square of normDet on their respective target carriers. The readable inverse certificate concerns Z₁/Zθᵢ itself, with height at most d(b + L − mainAmount), where L = f a (log b)⁴; the compact certificate above instead concerns Z₁²/Zθᵢ². The readable completion costs k(2x₁²b² + b) ≤ db. With Gϑ = det Gram(Θϑx) and Cᵢ = |γ(θᵢ)|², it uses the exact identity G₁ = (Cᵢᵏ Gθᵢ) · Cᵢ^(−k) · (Z₁/Zθᵢ). The three factors have HeightLe costs 2δ, kb and d(b + L − mainAmount), respectively. Its product-formula estimate combines the height of that constant with its all-conjugate size bound to give 0 ≤ V + 2δ + k(2x₁²b² + b) + d(b + L − mainAmount). The two db terms are absorbed using b ≤ L, yielding d(mainAmount − 3L) ≤ V + 2δ. These formulas keep the readable scalar and height costs explicit without identifying them with the compact ones.

Theorem C (Data.integral_forms_long: a lower bound for the covolume of the lifts of an almost spanning family of small index), and the family given by Theorems A and B.

**Theorem 1.1 (exists_family_covolumeSq_le).**

Lean statement: `D5/S3/Zeros/GRH/New/Endgame/LongForms.exists_family_covolumeSq_le`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/GRH/New/Endgame/LongForms.exists_family_covolumeSq_le` (`✓ std3`). ∎

*Citation.* Levent Alpöge with Claude (2026). *The Generalized Riemann Hypothesis for Dirichlet L-functions, in Lean 4 (compact edition)*. URL: <https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/README.md>.

*Commentary.*

There are n ≥ (1 − 4/b²)D independent rows, D = dim(rows), of index at most 5D log(1 + b²) fa log³ b, whose untwisted lifts have squared covolume at most exp(n(h_main − m·rem + fa log⁴ b)) at all σ ∈ Aut ℂ.

## References

- Truth anchor: `D5/S3/Zeros/GRH/New/Endgame/LongForms.exists_family_covolumeSq_le`
- Dependency: [D5/S3/Zeros/GRH/New/Endgame/ShortAndEnough](ShortAndEnough.md)
- Dependency: [D5/S3/Zeros/GRH/New/Exchange/CrudeRows](../Exchange/CrudeRows.md)
- Dependency: [D5/S3/Zeros/GRH/New/Rows/LiftVolumeHeight](../Rows/LiftVolumeHeight.md)
- Dependency: [D5/S3/Zeros/GRH/New/Selmer/FitTwistsExist](../Selmer/FitTwistsExist.md)
