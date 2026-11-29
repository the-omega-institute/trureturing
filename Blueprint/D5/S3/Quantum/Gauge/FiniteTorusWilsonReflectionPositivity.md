# Wilson reflection positivity on a finite spatial torus

## Abstract

Reflection positivity and Cauchy–Schwarz for the finite Wilson pairing.

For a real kernel K on two copies of a finite set X, the reflection pairing of f and g is Σₓ Σᵧ K(x,y) overline(f(y)) g(x). Reflection exchanges the copies and conjugates the value of the first observable.

For every real weight w on X, the pairing of f with itself for K(x,y) = w(x)w(y) equals the squared norm of Σₓ w(x) f(x), regarded as a complex number.

**Theorem 1.1 (Powers of the interaction).**

Lean statement: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.factorized_interaction_pow_eq_sum_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.factorized_interaction_pow_eq_sum_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finitely many complex features Aᵢ and real coefficients cᵢ ≥ 0, put V(x,y) = Σᵢ cᵢ Re(Aᵢ(x) overline(Aᵢ(y))). The real coordinates B of the feature vector are the real and imaginary parts of Aᵢ scaled by √cᵢ. For each natural n, the diagonal pairing for w(x)w(y)V(x,y)ⁿ equals the sum over all length-n words p in these coordinates of |Σₓ w(x) f(x) ∏ₖ Bₚ₍ₖ₎(x)|². This implies the real and nonnegative power pairing for every w and f. At n = 0 the empty word gives the unperturbed product pairing, including when the feature set is empty.

**Theorem 1.2 (Exponential reflection positivity).**

Lean statement: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.exponential_boltzmann_reflection_positivity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.exponential_boltzmann_reflection_positivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arthur Jaffe and Bas Janssens (2017). *Reflection positive doubles*. DOI: [10.1016/j.jfa.2016.11.014](https://doi.org/10.1016/j.jfa.2016.11.014). URL: <https://arxiv.org/abs/1607.07126>.

*Commentary.*

For every real half action S and β ≥ 0, the diagonal pairing with weight w(x)w(y) exp(β(S(x) + S(y) + V(x,y))) is real and nonnegative. Apply Omega.LatticeGauge.expGram_diagonal with counting measure on the finite discrete space X, real features B, and observable x ↦ w(x) exp(β S(x)) f(x). The product counting integral is exactly the double sum, with no volume factors.

**Theorem 1.3 (The exact coupling range).**

Lean statement: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.exponential_boltzmann_rp_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.exponential_boltzmann_rp_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At fixed β, the diagonal pairing is real and nonnegative for all finite half spaces, finite feature families with nonnegative coefficients, real weights and half actions, and complex observables, exactly when β ≥ 0. On two points take f(false) = −1 and f(true) = 1. Use f as the single feature with coefficient one, unit weights and zero half action. The pairing is the real number 4 sinh β, which is strictly negative for every β < 0.

The Wilson lattice has two open time halves of length T. Each time slice is the three-dimensional torus of side L, with T and L positive. Local transformations send an oriented link U from v to w to g(v) U g(w)⁻¹. Each plaquette contributes the real trace of the represented holonomy. The full pairing divides the weighted counting sum by the strictly positive full Wilson partition function Z. After fixing the crossing links, the half-configuration sum is multiplied by |G|^(L³)/Z.

Local transformations conjugate each plaquette holonomy at its starting site. Cyclicity preserves the trace, and summing the individual real traces preserves the Wilson action on spatial, internal time-space and crossing plaquettes. Orient each crossing link from the negative to the positive half. The gauge that is one on the negative half and U₀(x) above x on the positive half sends U₀(x) to one and applies a bijection to the half configurations.

**Theorem 1.4 (Counting in temporal gauge).**

Lean statement: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.temporal_gauge_fixing`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.temporal_gauge_fixing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any summand into an additive commutative monoid, assume it is invariant at each configuration under the explicit temporal gauge determined by that configuration's crossing field. Then the full sum is |G|^(L³) copies of the sum with unit crossing links. Invariance under all site gauges implies this premise. An indicator in ℕ that a single crossing link is one gives a strict counterexample to the unrestricted counting formula for any nontrivial finite G. Every fixed-cut term is one, while a crossing field with a nonidentity value at the selected link contributes zero for every half configuration.

Let Aₐ be the permutation of half configurations induced by extending a cut field a constantly in time. Average a half observable f by summing f(Aₐ⁻¹ x) over all cut fields and dividing by C = |G|^(L³). Gauging the positive and negative halves by a and b sends the crossing field b⁻¹a to one. In the fixed-cut pairing of the two averaged observables, reindex the half fields by Aₐ and Aᵦ. For each b, the map a ↦ b⁻¹a is a bijection on cut fields. Thus the two sums with total prefactor 1/C² give the full counting numerator divided by C. Multiplying by C/Z gives the original normalized pairing for arbitrary observables and every real β. A gauge-invariant half observable equals its cut average.

When crossing links are one, the crossing plaquette holonomy is U₊ U₋⁻¹ for the paired spatial links at the cut. Its real trace is the sum over row and column indices of Re(rep(U₊)ₐᵦ overline(rep(U₋)ₐᵦ)).

**Theorem 1.5 (Reflection positivity of the four-dimensional Wilson action).**

Lean statement: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.lattice_ym_4d_reflection_positivity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.lattice_ym_4d_reflection_positivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arthur Jaffe and Bas Janssens (2017). *Reflection positive doubles*. DOI: [10.1016/j.jfa.2016.11.014](https://doi.org/10.1016/j.jfa.2016.11.014). URL: <https://arxiv.org/abs/1607.07126>.

*Commentary.*

For a finite gauge group, a unitary representation on a finite complex coordinate space, β ≥ 0, and every positive-half observable F, the normalized reflection pairing of F with itself is real and nonnegative. Use the fixed-cut kernel on the cut average of F, with crossing plaquette contributions as its features and constant real product weights √(C/Z). The same statement applies to gauge-invariant observables.

**Theorem 1.6 (Cauchy–Schwarz for the normalized pairing).**

Lean statement: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.lattice_ym_4d_cauchy_schwarz`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.lattice_ym_4d_cauchy_schwarz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For β ≥ 0 and any positive-half observables F and H, the squared norm of their reflection pairing is bounded by the product of the real diagonal pairings of F and H. The fixed-cut kernel is real and symmetric. Its nonnegative diagonal yields Cauchy–Schwarz for the cut averages and hence for the original observables, including gauge-invariant ones.

## References

- Truth anchor: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.exponential_boltzmann_reflection_positivity`
- Truth anchor: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.exponential_boltzmann_rp_iff`
- Truth anchor: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.factorized_interaction_pow_eq_sum_sq`
- Truth anchor: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.lattice_ym_4d_cauchy_schwarz`
- Truth anchor: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.lattice_ym_4d_reflection_positivity`
- Truth anchor: `D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity.temporal_gauge_fixing`
