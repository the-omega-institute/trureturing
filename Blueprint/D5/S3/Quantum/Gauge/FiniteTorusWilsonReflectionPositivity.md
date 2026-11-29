# Wilson reflection positivity on a finite spatial torus

## Abstract

Diagonal reality, reflection positivity, and Cauchy–Schwarz for the finite Wilson pairing.

For a real kernel K on two copies of a finite set X, the reflection pairing of f and g is Σₓ Σᵧ K(x,y) overline(f(y)) g(x). Reflection exchanges the copies and conjugates the value of the first observable.

For every real weight w on X, the pairing of f with itself for K(x,y) = w(x)w(y) equals the squared norm of Σₓ w(x) f(x), regarded as a complex number.

For finitely many complex features Aᵢ and real coefficients cᵢ, put V(x,y) = Σᵢ cᵢ Re(Aᵢ(x) overline(Aᵢ(y))). When the coefficients are nonnegative, the coordinates B are the real and imaginary parts of Aᵢ scaled by √cᵢ, so V(x,y) is their dot product. For each natural n, expanding V(x,y)ⁿ gives one product ∏ₖ Bₚ₍ₖ₎(x) Bₚ₍ₖ₎(y) for each length-n word p in the coordinate indices. Summing each term over x and y in the diagonal pairing gives the squared modulus |Σₓ w(x) f(x) ∏ₖ Bₚ₍ₖ₎(x)|². Thus the pairing for w(x)w(y)V(x,y)ⁿ is the sum of these squared moduli. Its real part is nonnegative and its imaginary part is zero for every real w and complex f. At n = 0 the empty word gives the unperturbed product pairing, including when the feature set is empty.

**Theorem 1.1 (Exponential reflection positivity).**

Lean statement: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.exponential_boltzmann_reflection_positivity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.exponential_boltzmann_reflection_positivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arthur Jaffe and Bas Janssens (2017). *Reflection positive doubles*. DOI: [10.1016/j.jfa.2016.11.014](https://doi.org/10.1016/j.jfa.2016.11.014). URL: <https://arxiv.org/abs/1607.07126>.

*Commentary.*

For every real half action S and real β, assume βcᵢ ≥ 0 for each feature. The diagonal pairing with weight w(x)w(y) exp(β(S(x) + S(y) + V(x,y))) is real and nonnegative. The real and imaginary features scaled by √(βcᵢ) have dot product βV(x,y). FiniteGaussianSchoenberg.entrywise_exp_posSemidef gives positive semidefiniteness of the real matrix with entries exp(βV(x,y)), and FiniteGaussianSchoenberg.ofReal_posSemidef extends it to complex coefficients. Evaluate its quadratic form at x ↦ w(x) exp(β S(x)) f(x). Interchanging the two summation indices and using symmetry of V gives the reflection pairing with its exact counting normalization.

**Theorem 1.2 (The exact coupling range).**

Lean statement: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.exponential_boltzmann_rp_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.exponential_boltzmann_rp_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At fixed β, the diagonal pairing is real and nonnegative for all finite half spaces, finite feature families with nonnegative coefficients, real weights and half actions, and complex observables, exactly when β ≥ 0. On two points take f(false) = −1 and f(true) = 1. Use f as the single feature with coefficient one, unit weights and zero half action. The pairing is the real number 4 sinh β, which is strictly negative for every β < 0.

The Wilson lattice has two open time halves of length T. Each time slice is the three-dimensional torus of side L, with T and L positive. Local transformations send an oriented link U from v to w to g(v) U g(w)⁻¹. Each plaquette contributes the real trace of the represented holonomy. The full pairing divides the weighted counting sum by the strictly positive full Wilson partition function Z. After fixing the crossing links, the half-configuration sum is multiplied by |G|^(L³)/Z.

Local transformations conjugate each plaquette holonomy at its starting site. Cyclicity preserves the trace, and summing the individual real traces preserves the Wilson action on spatial, internal time-space and crossing plaquettes. Orient each crossing link from the negative to the positive half. The gauge that is one on the negative half and U₀(x) above x on the positive half sends U₀(x) to one and applies a bijection to the half configurations.

**Theorem 1.3 (Counting in temporal gauge).**

Lean statement: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.temporal_gauge_fixing`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.temporal_gauge_fixing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a crossing field c. For any summand into an additive commutative monoid, assume it is invariant on that fiber under the temporal gauge determined by c. The sum over the two half fields at c equals their sum with unit crossing links by the half-field bijection. When this premise holds on each fiber, the full sum is |G|^(L³) copies of the unit-cut sum. Invariance under all site gauges implies the premise on every fiber. An indicator in ℕ that a single crossing link is one gives a strict counterexample to the unrestricted counting formula for any nontrivial finite G. Every fixed-cut term is one, while a crossing field with a nonidentity value at the selected link contributes zero for every half configuration.

The Wilson weight is gauge-invariant. The fiber identity gives Z = C Z₁, where C = |G|^(L³) and Z₁ is the counting sum of that weight with all crossing links set to one. The normalized fixed-cut kernel is the unit-cut weight divided by Z₁, so its scale is C/Z.

Let Aₐ be the permutation of half configurations induced by extending a cut field a constantly in time. Average a half observable f by summing f(Aₐ⁻¹ x) over all cut fields and dividing by C = |G|^(L³). Gauging the positive and negative halves by a and b sends the crossing field b⁻¹a to one. In the fixed-cut pairing of the two averaged observables, reindex the half fields by Aₐ and Aᵦ. For each b, the map a ↦ b⁻¹a is a bijection on cut fields. Thus the two sums with total prefactor 1/C² give the full counting numerator divided by C. Dividing by Z₁ gives the original normalized pairing for arbitrary observables and every real β. A gauge-invariant half observable equals its cut average.

When crossing links are one, the crossing plaquette holonomy is U₊ U₋⁻¹ for the paired spatial links at the cut. Its real trace is the sum over row and column indices of Re(rep(U₊)ₐᵦ overline(rep(U₋)ₐᵦ)).

**Theorem 1.4 (Reality of the Wilson diagonal).**

Lean statement: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.lattice_ym_4d_diagonal_im_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.lattice_ym_4d_diagonal_im_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real β and every positive-half observable F, the imaginary part of the normalized reflection pairing of F with itself is zero. The real fixed-cut kernel is symmetric in its two half configurations at every β. Exchanging them in the conjugated pairing fixes the diagonal of the cut average.

**Theorem 1.5 (Reflection positivity of the four-dimensional Wilson action).**

Lean statement: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.lattice_ym_4d_reflection_positivity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.lattice_ym_4d_reflection_positivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arthur Jaffe and Bas Janssens (2017). *Reflection positive doubles*. DOI: [10.1016/j.jfa.2016.11.014](https://doi.org/10.1016/j.jfa.2016.11.014). URL: <https://arxiv.org/abs/1607.07126>.

*Commentary.*

For a finite gauge group, a unitary representation on a finite complex coordinate space, β ≥ 0 makes the real part of the Wilson diagonal nonnegative. Use the fixed-cut kernel on the cut average of F, with crossing plaquette contributions as its features and constant real product weights √(C/Z). Combining this inequality with diagonal reality gives the original conjunction. In particular it holds for gauge-invariant observables.

**Theorem 1.6 (Cauchy–Schwarz for the normalized pairing).**

Lean statement: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.lattice_ym_4d_cauchy_schwarz`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.lattice_ym_4d_cauchy_schwarz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For β ≥ 0 and any positive-half observables F and H, the squared norm of their reflection pairing is bounded by the product of the real diagonal pairings of F and H. The fixed-cut kernel is real and symmetric. Its nonnegative diagonal yields Cauchy–Schwarz for the cut averages and hence for the original observables, including gauge-invariant ones.

For a physical sharpness example, take T = L = 1 and G = {−1, 1} in its one-dimensional unitary sign representation. Each half has three spatial loops and zero internal time links. All six spatial plaquettes have identity holonomy since the three loops commute. There is one crossing link, whose sign cancels in each of the three crossing plaquettes. For spatial link signs xⱼ and yⱼ on the two halves, their contributions are xⱼyⱼ. The unnormalized weight is exp(6β) ∏ⱼ exp(βxⱼyⱼ), with β multiplying the sum of the real traces in the exponent. For each direction the four pairs contribute 2(exp β + exp(−β)). The full partition function is 2 exp(6β)[2(exp β + exp(−β))]³, where the leading two counts the crossing link values.

Let F read the sign of one positive-half loop. This observable is gauge-invariant, since the gauge acts by conjugation on the loop. With reflection exchanging the halves and complex conjugation fixing the signs, its diagonal inserts xⱼyⱼ into the corresponding directional sum, giving 2(exp β − exp(−β)). Normalization cancels the other factors and gives tanh β. The unit diagonal equals one and the mixed pairing vanishes by simultaneously reversing the two selected signs. For β < 0, the sign diagonal is negative and the pair F, 1 also violates the Cauchy–Schwarz inequality. This physical specialization and its sharpness calculation are checked by direct counting. The Lean coupling biconditional above concerns the abstract finite feature kernels.

## References

- Truth anchor: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.exponential_boltzmann_reflection_positivity`
- Truth anchor: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.exponential_boltzmann_rp_iff`
- Truth anchor: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.lattice_ym_4d_cauchy_schwarz`
- Truth anchor: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.lattice_ym_4d_diagonal_im_eq_zero`
- Truth anchor: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.lattice_ym_4d_reflection_positivity`
- Truth anchor: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.temporal_gauge_fixing`
- Dependency: [D5/S3/Weil/Probability/FiniteGaussianSchoenberg](../../Weil/Probability/FiniteGaussianSchoenberg.md)
