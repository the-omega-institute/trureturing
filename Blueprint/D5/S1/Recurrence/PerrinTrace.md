# The signed Perrin sequence

## Abstract

The signed Perrin sequence extends the three seeded terms and vanishes only at index one.

**Definition 1.1 (Perrin numbers at natural indices).**

$$\begin{aligned}R: \mathbb{N} \to \mathbb{Z}\\R_{0} = 3\\R_{1} = 0\\R_{2} = 2\\\forall n \in \mathbb{N},\; R_{n + 3} = R_{n + 1} + R_{n}\end{aligned}$$

*Formalization.* `D5/S1/Recurrence/PerrinTrace.perrin` (`✓ std3`).

*Citation.* Youba Bagayoko; Cherif B. Deme; Bernadette Faye (2026). *Perfect powers with bases up to 10^4 in the Perrin and Padovan sequences*. URL: <https://arxiv.org/abs/2612.06222v1>.

*Commentary.*

The integer-valued sequence begins with R₀ = 3, R₁ = 0 and R₂ = 2. The equation Rₙ₊₃ = Rₙ₊₁ + Rₙ defines each later term. These are the indices and values used in Section 1 of Bagayoko, Deme and Faye.

**Definition 1.2 (Perrin numbers at integer indices).**

$$\begin{aligned}S: \mathbb{Z} \to \mathbb{Z}\\\forall j \in \mathbb{Z},\; S_{j} = \operatorname{tr}\left(Q^{j}\right)\end{aligned}$$

*Formalization.* `D5/S1/Recurrence/PerrinTrace.signedPerrin` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Youba Bagayoko; Cherif B. Deme; Bernadette Faye (2026). *Perfect powers with bases up to 10^4 in the Perrin and Padovan sequences*. URL: <https://arxiv.org/abs/2612.06222v1>.

*Acknowledgement.* Eric F. Bravo; Jhon J. Bravo; Florian Luca (2022). *On the Multiplicities of Padovan-Type Sequences*. DOI: [10.1007/s00574-022-00315-7](https://doi.org/10.1007/s00574-022-00315-7). URL: <https://doi.org/10.1007/s00574-022-00315-7>.

*Commentary.*

Use the trace of Qʲ, where Q sends the column (x,y,z) to (y,z,x+y). Its inverse sends (x,y,z) to (z−x,x,y), so the trace is integral at every signed index j.

**Lemma 1.3 (Initial traces).**

$$\begin{aligned}S_{0} = 3\\S_{1} = 0\\S_{2} = 2\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/PerrinTrace.signedPerrin_seeds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Youba Bagayoko; Cherif B. Deme; Bernadette Faye (2026). *Perfect powers with bases up to 10^4 in the Perrin and Padovan sequences*. URL: <https://arxiv.org/abs/2612.06222v1>.

*Commentary.*

The traces of the identity, Q and Q² are 3, 0 and 2 respectively.

**Lemma 1.4 (The recurrence at signed indices).**

$$\forall j \in \mathbb{Z},\; S_{j + 3} = S_{j + 1} + S_{j}$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/PerrinTrace.signedPerrin_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Eric F. Bravo; Jhon J. Bravo; Florian Luca (2022). *On the Multiplicities of Padovan-Type Sequences*. DOI: [10.1007/s00574-022-00315-7](https://doi.org/10.1007/s00574-022-00315-7). URL: <https://doi.org/10.1007/s00574-022-00315-7>.

*Commentary.*

Writing S for the signed trace, the companion identity Q³ = Q + I gives the recurrence after multiplication by Qʲ and application of the trace. Its invertibility allows the same argument for negative j.

**Lemma 1.5 (Agreement at natural indices).**

$$\forall n \in \mathbb{N},\; S_{n} = R_{n}$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/PerrinTrace.signedPerrin_nat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Youba Bagayoko; Cherif B. Deme; Bernadette Faye (2026). *Perfect powers with bases up to 10^4 in the Perrin and Padovan sequences*. URL: <https://arxiv.org/abs/2612.06222v1>.

*Commentary.*

The natural-index recurrence and the restriction of the trace satisfy the same order-three equation with coefficient vector (1,1,0) in ascending index order. Uniqueness from the three seeds gives agreement.

**Theorem 1.6 (The unique signed zero).**

$$\forall j \in \mathbb{Z},\; S_{j} = 0 \Leftrightarrow j = 1$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/PerrinTrace.signedPerrin_eq_zero_iff` (`✓ std3`). ∎

*Citation.* Eric F. Bravo; Jhon J. Bravo; Florian Luca (2022). *On the Multiplicities of Padovan-Type Sequences*. DOI: [10.1007/s00574-022-00315-7](https://doi.org/10.1007/s00574-022-00315-7). URL: <https://doi.org/10.1007/s00574-022-00315-7>.

*Commentary.*

Bravo, Bravo and Luca give the signed zero classification in Corollary 3 of On the Multiplicities of Padovan-Type Sequences. The matrix proof uses Q²⁸ = I + 8C, which makes the trace periodic modulo 8. Among the 28 residue representatives only index 1 gives a zero trace modulo 8. An exact zero therefore has the form j = 1 + 28t.

For nonzero t, write t = 2ˢu with signed odd u. Inductive squaring gives Q raised to 28·2ˢ congruent to I + 2ˢ⁺³ C modulo 2ˢ⁺⁴. That matrix has square I modulo the same modulus, so raising it to any signed odd power preserves it. Multiplying by Q gives trace 435·2ˢ⁺³ modulo 2ˢ⁺⁴ because tr(QC) = 435. This is nonzero and agrees with the index-one specialization of the valuation congruence of Bravo and Irmak, Lemma 3.6. The seed R₁ = 0 gives the converse.

The valuation specialization is recorded in `D5/L/RecurrenceAlgebraic/bravoirmak2024valuations`.

## References

- Truth anchor: `D5/S1/Recurrence/PerrinTrace.perrin`
- Truth anchor: `D5/S1/Recurrence/PerrinTrace.signedPerrin`
- Truth anchor: `D5/S1/Recurrence/PerrinTrace.signedPerrin_eq_zero_iff`
- Truth anchor: `D5/S1/Recurrence/PerrinTrace.signedPerrin_nat`
- Truth anchor: `D5/S1/Recurrence/PerrinTrace.signedPerrin_recurrence`
- Truth anchor: `D5/S1/Recurrence/PerrinTrace.signedPerrin_seeds`
