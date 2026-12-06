# Three resolved energy changes on a thermal oscillator

## Abstract

Can a single oscillator unitary explain three work frequencies?

**Definition 1.1 (Repeatable number-state evolution).**

Lean statement: `D5/S3/Entropy/Thermodynamics/ThreeBinUnitaryWork.Drive`

*Formalization.* `D5/S3/Entropy/Thermodynamics/ThreeBinUnitaryWork.Drive` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A drive is a Hilbert basis on the complex square-summable number ladder. Its inverse coordinate map is the unitary taking each input number vector to its outgoing state. Both the forward rows and the reverse columns therefore have unit total Born weight.

**Definition 1.2 (Calibrated thermal preparation).**

Lean statement: `D5/S3/Entropy/Thermodynamics/ThreeBinUnitaryWork.Gibbs`

*Formalization.* `D5/S3/Entropy/Thermodynamics/ThreeBinUnitaryWork.Gibbs` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Peter Talkner; Eric Lutz; Peter Hänggi (2007). *Fluctuation theorems: Work is not an observable*. DOI: [10.1103/PhysRevE.75.050102](https://doi.org/10.1103/PhysRevE.75.050102). URL: <https://doi.org/10.1103/PhysRevE.75.050102>.

*Commentary.*

The initial probability of level n is (1−q)qⁿ for 0<q<1. The initial and final Hamiltonians have the same equally spaced number spectrum. Frequencies below count all preparations, including runs with other energy changes. The work convention and the probability formula are those of Talkner, Lutz and Hänggi, equations (8)–(11).

**Definition 1.3 (The three measured bins).**

Lean statement: `D5/S3/Entropy/Thermodynamics/ThreeBinUnitaryWork.bins`

*Formalization.* `D5/S3/Entropy/Thermodynamics/ThreeBinUnitaryWork.bins` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

X, Y and Z are the unconditional probabilities for integer work 0, +1 and −2 respectively. The missed probability is L=1−X−Y−Z. Reversing the Gibbs weight on each transition gives the reverse missed probability R=1−X−qY−Z/q². Both quantities are reconstructed from the same three frequencies.

**Theorem 1.4 (The interferometric restriction on these bins).**

Lean statement: `D5/S3/Entropy/Thermodynamics/ThreeBinUnitaryWork.three_bin_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/Thermodynamics/ThreeBinUnitaryWork.three_bin_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write [a]₊=max(0,a). Every record from one unitary satisfies q²[X−q³−qL−q²R]₊[1−q−R−X]₊ ≤ (1−q³)(1+q²)L. The good parts of the outgoing states of levels 0 and 2 overlap only at number 0. Orthogonality bounds the product of their probabilities there using their two jointly budgeted forward losses. Reverse loss bounds the missing probability in column 0. The diagonal probability above level 2 is at most q³. Eliminating the two unobserved entries gives the measured inequality. The proof supplies a necessary condition. Optimality with positive leakage is open in this analysis.

Written exact-support implication. If L=0, Gibbs positivity makes every forbidden entry vanish, so R=0 as well. The nonlinear bound then requires 1−X≤q or 1−X≥1−q³. Here is a direct support argument on these three jumps. The positive differences among −2, 0 and +1 are 1, 2 and 3, each arising once. Distinct input rows therefore have at most one allowed output in common. A unique shared nonzero amplitude would leave a single nonzero term in their inner product, contradicting row orthogonality. Column normalization forces their nonzero amplitudes to have unit modulus. At the least unassigned input i, a fixed point consumes one level. Otherwise i goes to i+1, only i+2 can fill i, and row i+1 must go to i+2. Iteration tiles the ladder with fixed points and these triples. Conversely any such tiling defines a unitary. The attainable activity set E obeys E=qE ∪ (1−q³+q³E). For q+q³≥1 these two images of [0,1] cover it. Choosing an inverse branch at each step gives a tiling, and the unprocessed Gibbs mass tends to zero. Thus every activity is realized in this regime. For q+q³<1 the first-level gap is open and both endpoints are attained by a single initial tile followed by the opposite tile repeated indefinitely.

Written finite-resolution example. At q=1/2, select the identity with probability 1/4 and the periodic triple rotation with probability 3/4. Its three bins are (1/4,9/14,3/28). If each actual bin differs from this target by at most 1/1000, then X≥0.249, X≤0.251, L≤0.003 and R≤0.0055. Dividing the theorem by its positive calibration factor gives [X−1/8−L/2−R/4]₊[1−2R−2X]₊≤35L/4. In that box the left side is at least 0.121125×0.487 and the right side is at most 0.02625. A simultaneous confidence region inside the box excludes a single unitary at the coverage of that region, conditional on the specified preparation and measurement.

Written control for incomplete measurement. For N≥4 send input 0 to (|0⟩+|1⟩)/√2, inputs 1 through N−1 to their successors, and input N to (|0⟩−|1⟩)/√2. Fix the remaining levels. This unitary has forward leakage 2⁻ᴺ⁻¹ at q=1/2, while its activity tends to 3/4. Measuring only the total activity and the small forward leakage cannot decide between the two drives in this limit. The separate downwards bin recovers the reverse leakage.

## References

- Truth anchor: `D5/S3/Entropy/Thermodynamics/ThreeBinUnitaryWork.Drive`
- Truth anchor: `D5/S3/Entropy/Thermodynamics/ThreeBinUnitaryWork.Gibbs`
- Truth anchor: `D5/S3/Entropy/Thermodynamics/ThreeBinUnitaryWork.bins`
- Truth anchor: `D5/S3/Entropy/Thermodynamics/ThreeBinUnitaryWork.three_bin_bound`
