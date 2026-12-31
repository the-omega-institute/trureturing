# All-order quaternionic Hadamard matrices

## Abstract

Exact conjugate-frequency quaternionic Hadamard matrices and continuum inequivalent genuinely noncommuting families at every order at least four.

The conjecture of Aidan Bennett, Curtis Bright, Paul Colinot and Ashwin Nayak, arXiv:2601.22337 (2026), p. 8, asks for multiple inequivalent quaternionic Hadamard matrices in every order at least four. Equivalence is exactly their Lemma 1: independent left and right unit quaternion phases and row and column permutations. This construction proves the stronger continuum conclusion, for arbitrary real unit quaternion entries, not a restricted finite alphabet or circulant subclass.

**Theorem 1.1 (Exact real scalar Fourier Gram identities).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.scalar_grams`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.scalar_grams` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the literal complex primitive root exp(2 pi i/n), and take the real and imaginary coordinates of its integer powers. The finite geometric sum vanishes precisely outside the zero residue. Applying real and imaginary readouts at the summed and difference frequencies proves the cosine-cosine, sine-sine and both mixed Gram identities; no scalar orthogonality assumptions are added.

**Theorem 1.2 (Conjugate-frequency axes give an exact quaternionic column Gram).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.column_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.column_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Embed each complex character value c+i s as c+s u, with a pure norm-one quaternion u on its unordered conjugate frequency pair. If the difference frequency is nonzero and the sum frequency is zero, the two surviving real terms cancel because the axes are the same and their square is minus one. Every other off-diagonal term vanishes separately.

**Theorem 1.3 (A genuine noncommuting dephased quaternionic Hadamard family in every order at least five).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.realFamily_qhm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.realFamily_qhm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose i on the first frequency pair and t i+sqrt(1-t^2) j on the second pair, where -1<t<1. The two frequency pairs are distinct and neither is self-conjugate. Their entries in row one do not commute, because neither sine factor vanishes. Every entry has unit norm, both border rows are dephased, and the actual finite quaternion matrix has column Gram nI.

**Theorem 1.4 (The exact finite set of real quaternionic cross-ratios is a monomial invariant).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.monomial_crossRatios_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.monomial_crossRatios_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cross-ratio is Re(H_rk conjugate(H_sk) H_sl conjugate(H_rl)). Unit phases cancel except for a conjugation by the left row phase. The real part is unchanged by unit quaternion conjugation and permutations merely relabel the finite set.

**Theorem 1.5 (An explicit cross-ratio readout is injective in the axis angle parameter).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.family_crossRatio_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.family_crossRatio_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The entries at rows zero and one and columns one and two give cos(theta) cos(2 theta)+t sin(theta) sin(2 theta). For n at least five the coefficient of t is nonzero. Thus each invariant set can occur at only finitely many parameters.

**Theorem 1.6 (Each monomial equivalence class has a finite parameter fibre).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.equivalent_parameters_finite`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.equivalent_parameters_finite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The injective real cross-ratio readout maps all parameters giving a matrix equivalent to any fixed H into H's finite set of cross-ratios. This proves finiteness directly on the actual declared monomial equivalence.

**Theorem 1.7 (Continuum many distinct invariants for every order at least five).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.frequencyFamily_continuum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.frequencyFamily_continuum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The parameter domain is the real open interval (-1,1), of cardinal continuum. Its invariant map has finite fibres. The cardinal inequality for a map with at most countable preimages and continuum greater than aleph zero proves that the image cardinal is continuum. Distinct invariant sets certify inequivalent quaternionic Hadamard matrices.

**Theorem 1.8 (The credited Chterental–Dokovic four-dimensional special family).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.realFourFamily_qhm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.realFourFamily_qhm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Chterental and Dokovic, arXiv:0708.4051, Theorem 4.1, exhibit a special quaternionic Hadamard family. We instantiate their known family at a=i and b=t+sqrt(1-t^2)j. The explicit finite quaternion matrix is independently checked for both the unit norm and column Gram conditions, and its two imaginary directions do not commute. No claim of original four-dimensional construction is made.

**Theorem 1.9 (Continuum many distinct invariants in the four-dimensional family).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.fourFamily_continuum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.fourFamily_continuum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the credited order-four family, the cross-ratio on rows one and zero and columns two and zero equals t. Its injectivity gives finite fibres, and the same cardinal proof establishes a continuum of inequivalent classes.

**Theorem 1.10 (The quaternionic column Gram implies the row Gram).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.row_gram_of_column_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.row_gram_of_column_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scale the conjugate-transpose by 1/n. A square matrix over the quaternion division ring is stably finite; a left inverse is also a right inverse. Rescaling proves the literal row Gram nI, matching the defining orientation of the public conjecture.

**Theorem 1.11 (Every order at least four admits continuum many inequivalent genuinely noncommuting quaternionic Hadamard matrices).**

Lean statement: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.allOrder_continuum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.allOrder_continuum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n=4 use the credited special family and for n>=5 use the conjugate-frequency construction. Every matrix in the selected family has unit entries, both exact Gram identities, dephased first row and column, and a noncommuting pair of entries. The set of finite real cross-ratio invariants of the family has cardinal continuum. The invariant theorem therefore distinguishes continuum many inequivalent matrices under the exact published equivalence. This answers the unrestricted conjecture, not the complex MUB6 classification, and does not assert a finite-alphabet or circulant result.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.allOrder_continuum`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.column_gram`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.equivalent_parameters_finite`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.family_crossRatio_injective`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.fourFamily_continuum`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.frequencyFamily_continuum`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.monomial_crossRatios_eq`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.realFamily_qhm`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.realFourFamily_qhm`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.row_gram_of_column_gram`
- Truth anchor: `D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes.scalar_grams`
