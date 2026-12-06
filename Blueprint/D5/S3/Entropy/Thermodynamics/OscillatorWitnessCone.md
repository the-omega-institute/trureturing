# Sharp witnesses for a single oscillator

## Abstract

Which jump-dependent inequalities hold for every thermal oscillator drive?

**Definition 1.1 (Number transitions).**

Lean statement: `D5/S3/Entropy/Thermodynamics/OscillatorWitnessCone.Kernel`

*Formalization.* `D5/S3/Entropy/Thermodynamics/OscillatorWitnessCone.Kernel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Peter Talkner; Eric Lutz; Peter Hänggi (2007). *Fluctuation theorems: Work is not an observable*. DOI: [10.1103/PhysRevE.75.050102](https://doi.org/10.1103/PhysRevE.75.050102). URL: <https://doi.org/10.1103/PhysRevE.75.050102>.

*Commentary.*

On the number levels 0,1,…, each row and column of the nonnegative transition kernel sums to one. A unitary on the oscillator supplies such a kernel through its squared matrix entries. For a starting Gibbs distribution (1−q)qⁿ with 0<q<1, the two energy measurements yield the signed jump k=m−n in units of the fixed level spacing. This convention follows Talkner, Lutz and Hänggi.

**Definition 1.2 (A deterministic drive with two jumps).**

Lean statement: `D5/S3/Entropy/Thermodynamics/OscillatorWitnessCone.rotation`

*Formalization.* `D5/S3/Entropy/Thermodynamics/OscillatorWitnessCone.rotation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In every consecutive block of d+e levels rotate by d modulo d+e. This permutation of the entire number basis defines a unitary. For positive integers d,e its only jumps are +d and −e. Their probabilities are (1−qᵉ)/(1−qᵈ⁺ᵉ) and qᵉ(1−qᵈ)/(1−qᵈ⁺ᵉ) respectively. The identity tests the zero jump.

**Definition 1.3 (Universally nonnegative score).**

Lean statement: `D5/S3/Entropy/Thermodynamics/OscillatorWitnessCone.Valid`

*Formalization.* `D5/S3/Entropy/Thermodynamics/OscillatorWitnessCone.Valid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A real-valued detector f on integer jumps is valid for a control class when its expectation is nonnegative on every drive in that class for which the score is absolutely integrable. Full oscillator unitaries, number permutations, and all doubly stochastic kernels each contain the required tests. Restricting to only Gaussian controls can remove the test permutations.

**Theorem 1.4 (Complete two-jump test).**

Lean statement: `D5/S3/Entropy/Thermodynamics/OscillatorWitnessCone.witness_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/Thermodynamics/OscillatorWitnessCone.witness_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Validity is equivalent to f(0)≥0 and f(d)/(1−qᵈ)+f(−e)/(q⁻ᵉ−1)≥0 for every positive d,e. This applies to every class of doubly stochastic kernels containing the identity and each test rotation. In the proof the thermal weight of a transition, multiplied by qᵐ⁻ⁿ, becomes the weight computed from the final level. Row and column normalization then give the exponential-moment identity on the infinite ladder. The two-jump inequalities give a common real slope b with f(k)≥b(1−qᵏ) for each integer k. Conversely on either of the two allowed jumps the observable is exactly affine in 1−qᵏ. The constant term is its measured mean and has the sign of the pair test.

Written clock application. For a thermal start, a number rotation R of angle φ and another unitary U give a real echo Re Tr(ρ U† R† U R) equal to the average of cos(φk) over number transitions. The score k−a[1−cos(φk)] tests a proposed lower bound on mean energy gain in quanta. At each level cut the crossing mass of the doubly stochastic kernel is equal in both directions before Gibbs weighting, and the downward Gibbs weights are at most q times the upward weights. Summing the weighted differences gives mean jump at least (1−q)/(1+q) times mean absolute jump, provided it is finite. At φ=π the deficit is twice the odd-jump probability, giving the best a=(1−q)/(2(1+q)) by adjacent pair swaps. Multiply energy in quanta by ℏω. A saturating number detector depends on both endpoints and needs a separate analysis.

Written randomized realization. Let P be a probability distribution on the integer jumps with average qᵏ equal to one. Write A_d=P(d)(1−qᵈ) and B_e=P(−e)(q⁻ᵉ−1) for positive d,e. Their sums agree, with common value M. If M>0, allocate flux A_d B_e/M to the rotation with jumps +d and −e. Divide this flux by the upward probability of that rotation times 1−qᵈ to get its mixing probability. Its downward probability times q⁻ᵉ−1 gives the same divisor. The mixture reproduces each P(d) and P(−e) by summing over the other index. Give the identity the remaining mass P(0). At M=0 only the identity is needed. This realizes every such distribution by a countable classical choice of drives. The formal criterion uses individual deterministic permutations for necessity.

## References

- Truth anchor: `D5/S3/Entropy/Thermodynamics/OscillatorWitnessCone.Kernel`
- Truth anchor: `D5/S3/Entropy/Thermodynamics/OscillatorWitnessCone.Valid`
- Truth anchor: `D5/S3/Entropy/Thermodynamics/OscillatorWitnessCone.rotation`
- Truth anchor: `D5/S3/Entropy/Thermodynamics/OscillatorWitnessCone.witness_iff`
