# Short And Enough

## Abstract

Short And Enough

Fix admissible Data P. Write d = D.rowDim, u = D.budget = f a (log b)³, L = D.logB · u, H = D.mainHeight and R = D.remainder. All maps, integral structures and bounds below belong to this same D. The ramified columns form the source, the rows form the target, and Θ₁ is the untwisted chain of theta lifts.

Theorem A is the single existential statement Data.short_forms. It chooses one positive rational q and the maps Bₛ = q · Data.projectedPoincare s. It also chooses a set S of ramified columns integral at every prime and every p-adic embedding, with complex span equal to the entire ramified source. For every φ in S, every translate s and every complex automorphism σ, the squared norm of Θ₁(Bₛφ) at σ is at most exp(h), where h = H − mR + L. Thus the spanning assertion and the length assertion concern the same source set and the same normalization.

The normalization is arithmetic: at a prime l the exponent of q is floor(allowedLoss(l) − 1_{nonsplitPrimes}(l) gain(l)). The finite support is contained in nonsplitPrimes together with the level prime N. The seesaw identity, span_short_ramifiedColumns, weylNormSq_Bmu_le and heightPerRow_le give the stated all-conjugate length bound for these normalized images.

The second part of Data.short_forms applies to every finite set t of translates and every finite family y contained in {Bₛφ : s ∈ t, φ integral ramified}. It gives Data.IndexLe y (|t| · dim(Column) · u). In the compact definition IndexLe, one function e(l) bounds all finite sums by this cost; for each prime l, each PadicPlace ι and each twist ϑ of level prime to l, an integral matrix A turns y into rows whose Θϑ-lifts are integral and satisfies |ι(det A)| ≥ exp(−e(l)). This interface permits the matrix to depend on ϑ.

The actual source of the index estimate is stronger than a collection of unrelated divisibility assertions. For a fixed prime p and place, the call to Data.exists_indexDvd_Bmu_divisible fixes β = ceil(effective gain − allowedLoss), then obtains a natural index exponent ν and a submodule M with IndexDvd(integralColumns, M, p^ν) and ν ≤ allowedLoss(p) · dim(Column). Only then does it quantify over all allowed twists and good chain data, for members φ of M that are ramified: p^(−β) · Bμ(ϑ, Ψ, φ) belongs to integralFormsAt ⊤ 1. The proof pulls that common submodule back to ramified columns and applies IndexDvd.sup to the chosen translates. Its determinant valuation calculation charges |t| · dim(Column), with the sum of allowed losses absorbed in u. The common submodule is therefore retained throughout the source argument.

Theorem B, Data.enough_forms, gives positivity of dim(Column) and d and one finite t with |t| · dim(Column) ≤ 5d log(1 + b²), whose projected Poincare ranges span at least (1 − 4/b²)d dimensions. Since q is nonzero, replacing these maps by Bₛ preserves their ranges. Since S spans the ramified source, the images Bₛ(S), s ∈ t, span those same ranges. Selecting a basis among these actual images yields one independent family y with n ≥ (1 − 4/b²)d; its length and index estimates are inherited from Theorem A.

The readable edition separates the two parts of Theorem A into Data.span_short_integralRamified_eq_top and Data.indexLe_normalizedPoincare in New.Reduction.ShortAndEnough. There the normalized map is Data.normalizedPoincare, the source is ramifiedSourceForms, and targetLattice.integralVectors ι is the intersection of the integral preimages over all twists allowed at ι. Its IndexLe certificate chooses one matrix before quantifying over those twists. The readable local loss w(l) is nonnegative, the determinant norm is at least l^(−w(l)), and finite sums of w(l) log l over prime sets are bounded by δ. Compact e(l) already includes the logarithm and is summed over arbitrary finite sets of natural numbers. The source adapter normalizedPoincare_mem_integralVectors and the common submodule from exists_colengthDvd_gaugeLe_divisibilityError supply precisely that simultaneous integrality.

The readable index cost is |t| · dim(ramifiedSourceForms) · 2 errorUnit, and its enough_forms uses 5 targetDim log(1 + 2b²). Its gain normalization uses −floor(gain − divisibilityError), whereas the compact exponent is floor(allowedLoss − gain) on the corresponding gain support. Even when the real gain and error are identified, floor(error − gain) = −ceil(gain − error); the two scalars can differ at nonintegral exponents. These are separate source contracts with their own carriers and constants.

Theorem A (Data.short_forms: projected Poincaré series of integral forms have small lifts and small index), Theorem B (Data.enough_forms: few translates nearly span), the remainder as prime sums. N itself is Data.N (New.Seesaw.IndexTypes).

**Theorem 1.1 (enough_forms).**

Lean statement: `D5/S3/Zeros/GRH/New/Endgame/ShortAndEnough.enough_forms`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/GRH/New/Endgame/ShortAndEnough.enough_forms` (`✓ std3`). ∎

*Citation.* Levent Alpöge with Claude (2026). *The Generalized Riemann Hypothesis for Dirichlet L-functions, in Lean 4 (compact edition)*. URL: <https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/README.md>.

*Commentary.*

Enough forms: columns and rows are non-zero, and for some finite subset t ⊆ 𝖦 with #t·dim(columns) ≤ 5D log(1 + b²), D = dim(rows), the images of the maps Data.projectedPoincare s, s ∈ t, span dimension at least (1 − 4/b²)D.

## References

- Truth anchor: `D5/S3/Zeros/GRH/New/Endgame/ShortAndEnough.enough_forms`
- Dependency: [D5/S3/Zeros/GRH/New/Columns/LocalStatement](../Columns/LocalStatement.md)
- Dependency: [D5/S3/Zeros/GRH/New/Rows/RowVolume](../Rows/RowVolume.md)
- Dependency: [D5/S3/Zeros/GRH/New/Seesaw/SeesawTheorem](../Seesaw/SeesawTheorem.md)
