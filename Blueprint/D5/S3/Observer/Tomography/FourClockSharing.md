# Recovering four-slot sharing from three calibrated colours

## Abstract

A three-colour palette with unequal positive weights resolves a hidden mixture of the fifteen sharing partitions of four labelled slots.

**Definition 1.1 (One independent draw per block).**

Lean statement: `D5/S3/Observer/Tomography/FourClockSharing.likelihood`

*Formalization.* `D5/S3/Observer/Tomography/FourClockSharing.likelihood` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A partition specifies which of the four ordered slots share a draw. For a given word, check that all slots of each block have the same colour and multiply one colour weight per block. A word that disagrees within any block has conditional weight zero.

**Definition 1.2 (The table of ordered words).**

Lean statement: `D5/S3/Observer/Tomography/FourClockSharing.wordLaw`

*Formalization.* `D5/S3/Observer/Tomography/FourClockSharing.wordLaw` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiply the conditional word weight of each of the fifteen partitions by its mixture coefficient, and sum. Each of the 81 ordered four-letter words has one entry. Real coefficients allow one to compare two probability mixtures by subtraction.

**Definition 1.3 (A signed change at uniform calibration).**

Lean statement: `D5/S3/Observer/Tomography/FourClockSharing.uniformKernel`

*Formalization.* `D5/S3/Observer/Tomography/FourClockSharing.uniformKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Assign 81 to the partition with four singleton blocks. Assign −27 to each partition with one pair, 9 to each partition with two pairs, 18 to each partition with a triple, and −18 to the one-block partition. Its positive and negative masses each sum to 180.

**Theorem 1.4 (Identification and the uniform obstruction).**

$$\forall p \in \mathit{Palettes},\; \left(\left(\forall i \in \mathit{Colours},\; 0 < \operatorname{weight}\left(p, i\right)\right) \land \operatorname{weight}\left(p, 0\right) \ne \operatorname{weight}\left(p, 1\right)\right) \Rightarrow \left(\left(\forall m \in \mathit{Mixtures},\; \forall n \in \mathit{Mixtures},\; \operatorname{wordLaw}\left(p, m\right) = \operatorname{wordLaw}\left(p, n\right) \Rightarrow m = n\right) \land \left(\mathit{uniformKernel} \ne \mathit{zero} \land \operatorname{wordLaw}\left(\mathit{uniform}, \mathit{uniformKernel}\right) = \operatorname{wordLaw}\left(\mathit{uniform}, \mathit{zero}\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Tomography/FourClockSharing.calibrated_sharing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take three positive real colour weights a,b,c with a≠b. The ordered-word table uniquely determines the fifteen real coefficients of the hidden sharing mixture. When all three colour weights equal one third, the displayed nonzero signed change has exactly the same table as the zero change. Normalized colour weights and nonnegative normalized mixture coefficients give the probability experiment. Any positive nonuniform three-colour probability vector can be labelled so its first two weights differ.

Write d for the coefficient of four separate slots and s for the partition tying only the first two. Words 0012 and 1102 have weights abc(ad+s) and abc(bd+s). Their difference determines d since abc(a−b) is nonzero. For a remaining partition, colour each block differently and examine that word. The surviving columns refine its equality pattern. After the finer weights have been recovered, the diagonal coefficient is the positive product of its block colours. Proceed from single pairs to double pairs and triples, then to the one-block partition.

At the uniform palette the two normalized parts of the signed change give distinct probability mixtures with identical ordered-word tables. The clock experiment uses a separately calibrated single-slot emission matrix to recover this ordered latent table from observed population moments. Its numerical spectral calibration is documented at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7295680472.

## References

- Truth anchor: `D5/S3/Observer/Tomography/FourClockSharing.calibrated_sharing`
- Truth anchor: `D5/S3/Observer/Tomography/FourClockSharing.likelihood`
- Truth anchor: `D5/S3/Observer/Tomography/FourClockSharing.uniformKernel`
- Truth anchor: `D5/S3/Observer/Tomography/FourClockSharing.wordLaw`
