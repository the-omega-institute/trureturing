# Chapter 11.4 · One virtual Z for several pulse pairs

## Abstract

A finite minimax rule for one axial phase shared by several pulse pairs.

**Theorem 1.1 (Finite candidates and attained family minimax).**

$$\begin{aligned}\forall (J : \operatorname{Type}) [\operatorname{Fintype}\left(J\right)] [\operatorname{Nonempty}\left(J\right)],\\\forall (u : J \to \mathbb{H}[\mathbb{R}]) (v : J \to \mathbb{H}[\mathbb{R}]) (\alpha : J \to \mathbb{R}) (\beta : J \to \mathbb{R}),\\(\forall i \in J,\; \operatorname{normSq}\left(\operatorname{im}\left(u\left(i\right)\right)\right) = 1) \land (\forall i \in J,\; \operatorname{normSq}\left(\operatorname{im}\left(v\left(i\right)\right)\right) = 1) \land\\(\forall i \in J,\; \operatorname{imK}\left(u\left(i\right)\right) = 0) \land (\forall i \in J,\; \operatorname{imK}\left(v\left(i\right)\right) = 0) \Rightarrow\\\operatorname{let} A := (\lambda i \mapsto \operatorname{pulse}\left(u\left(i\right), \alpha\left(i\right)\right)), \operatorname{let} B := (\lambda i \mapsto \operatorname{pulse}\left(v\left(i\right), \beta\left(i\right)\right)),\\\operatorname{rows}\left(\operatorname{input}, A, B\right) = \operatorname{rows}\left(\operatorname{output}, A, B\right) \land\\\exists (s : \operatorname{Slot}) (c : \mathbb{R} \times \mathbb{R}), ((s = \operatorname{output} \lor s = \operatorname{middle}) \land c \in \operatorname{candidates}\left(\operatorname{rows}\left(s, A, B\right)\right) \land\\(\forall r \in \operatorname{Slot}, d \in \mathbb{R} \times \mathbb{R},\; d \in \operatorname{candidates}\left(\operatorname{rows}\left(r, A, B\right)\right) \Rightarrow \operatorname{normalizedScore}\left(\operatorname{rows}\left(r, A, B\right), d\right) \le \operatorname{normalizedScore}\left(\operatorname{rows}\left(s, A, B\right), c\right)) \land \operatorname{IsAxial}\left(\operatorname{axialPhase}\left(c\right)\right) \land\\(\forall (r : \operatorname{Slot}) (Z : \mathbb{H}[\mathbb{R}]), \operatorname{IsAxial}\left(Z\right) \Rightarrow (\\(\forall i \in J,\; \operatorname{IsWorst}\left(B\left(i\right) \cdot A\left(i\right), \operatorname{word}\left(r, A\left(i\right), B\left(i\right), Z\right), 4 \cdot (1 - \operatorname{overlap}\left(\operatorname{slotRelative}\left(r, A\left(i\right), B\left(i\right)\right), Z\right)^{2})\right)) \land\\\operatorname{IsFamilyWorst}\left(A, B, r, Z, \operatorname{familyLoss}\left(A, B, r, Z\right)\right) \land 4 \cdot (1 - \operatorname{normalizedScore}\left(\operatorname{rows}\left(s, A, B\right), c\right)) \le \operatorname{familyLoss}\left(A, B, r, Z\right))) \land\\\operatorname{IsFamilyWorst}\left(A, B, s, \operatorname{axialPhase}\left(c\right), 4 \cdot (1 - \operatorname{normalizedScore}\left(\operatorname{rows}\left(s, A, B\right), c\right))\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/CommonAxialPhaseMinimax.common_axial_phase_minimax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scenario index set is finite and nonempty. In each scenario the imaginary parts of u(i) and v(i) have unit norm and zero axial coordinate. The Hamilton pulse with axis u(i) and angle α(i) is cos(α(i)/2) + sin(α(i)/2) Im(u(i)), and B(i) uses v(i) and β(i). The target is B(i)A(i). The corrected words are Z(A(i)B(i)) at the output, A(i)ZB(i) in the middle, and (A(i)B(i))Z at the input, with the rightmost lift acting first. An axial lift Z has unit norm and zero i and j coordinates.

For each slot r, rows(r,A,B) takes the scalar and axial coordinates of the slot-relative lift C for each scenario. With P = BA and Q = AB, the three relative lifts are P Q̄, Ā P B̄, and Q̄ P in slot order. Write z for the axial coefficient of P and a₋ and a₊ for Re(A)Re(B) minus and plus Im(A) · Im(B). The end rows are (1 − 2z², 2za₋), so the input and output row functions coincide. The middle row is (1 − 2z², 2za₊), by `D5/S3/Quantum/Dynamics/PulseControl/VirtualZCorrection.virtualZ_correction`.

In each slot the candidate set contains (1,0), every nonzero row, and the nonzero quarter-turns J(wᵢ − wⱼ) and J(wᵢ + wⱼ) for distinct scenario indices, where J(x,y) = (−y,x). The normalized score of a candidate is the minimum over scenarios of (wᵢ · c)² divided by c₁² + c₂². Replacing the quaternion lift Z by −Z or negating any row leaves the score fixed. A zero row forces every score in that slot to zero. The selected candidate c comes from either the output or the middle slot and scores at least as high as every candidate in all three slots. Its normalized lift is Zc = (c₁,0,0,c₂)/√(c₁² + c₂²).

For any slot r and any axial Z, each scenario's worst squared Bloch chord over unit pure inputs is 4(1 − overlap(C,Z)²), where overlap(C,Z) = Re(C)Re(Z) + ImK(C)ImK(Z). The statement IsWorst includes both the bound at every unit pure input and equality at some such input. The family loss is 4 times one minus the smallest squared overlap. IsFamilyWorst bounds every scenario and input and includes equality for some scenario and unit pure input. For any axial Z this equality follows by taking a scenario with the smallest squared overlap and one of its maximizing inputs.

On the unit circle the minimum squared projection has a maximum. If the maximum is zero, (1,0) attains it. At positive score, sign the active rows so their projections are positive. Two distinct signed active rows give a difference perpendicular to the maximizing line. If all signed active rows coincide, moving toward their common direction improves the minimum unless the line already points along that row. Finiteness preserves the strict gaps of inactive rows under a small move. This yields the candidate rule, and comparison of the two slot maxima gives the universal lower bound 4(1 − S) on family loss, where S is the selected normalized score. The selected slot and Zc attain that lower bound with an attaining scenario and input.

**Theorem 1.2 (Two half-turn pairs with a strict shared-phase gap).**

$$\begin{aligned}\operatorname{let} (u : \mathbb{H}[\mathbb{R}]) := (0, 1, 0, 0), \operatorname{let} (v : \operatorname{Bool} \to \mathbb{H}[\mathbb{R}]) := (\lambda i \mapsto (0, 2 \cdot \frac{1}{\sqrt{5}}, \operatorname{if} i \operatorname{then} \frac{1}{\sqrt{5}} \operatorname{else} -\frac{1}{\sqrt{5}}, 0)),\\\operatorname{let} (A : \operatorname{Bool} \to \mathbb{H}[\mathbb{R}]) := (\lambda i \mapsto \operatorname{pulse}\left(u, \pi\right)), \operatorname{let} (B : \operatorname{Bool} \to \mathbb{H}[\mathbb{R}]) := (\lambda i \mapsto \operatorname{pulse}\left(v\left(i\right), \pi\right)), \operatorname{let} (K : \mathbb{H}[\mathbb{R}]) := (0, 0, 0, 1),\\(\forall i \in \operatorname{Bool}, s \in \operatorname{Slot},\; \exists Z \in \mathbb{H}[\mathbb{R}],\; \operatorname{IsAxial}\left(Z\right) \land \operatorname{IsWorst}\left(B\left(i\right) \cdot A\left(i\right), \operatorname{word}\left(s, A\left(i\right), B\left(i\right), Z\right), 0\right)) \land\\(\forall s \in \operatorname{Slot}, Z \in \mathbb{H}[\mathbb{R}],\; \operatorname{IsAxial}\left(Z\right) \Rightarrow \frac{36}{25} \le \operatorname{familyLoss}\left(A, B, s, Z\right)) \land\\\operatorname{IsAxial}\left(K\right) \land \operatorname{IsFamilyWorst}\left(A, B, \operatorname{output}, K, \frac{36}{25}\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PulseControl/CommonAxialPhaseMinimax.half_turn_pair_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both scenarios use the half-turn about i for A. Their B lifts are the half-turns about (2i + j)/√5 and (2i − j)/√5, indexed by true and false respectively. In either end slot the rows are (3/5, ±4/5). The middle slot exchanges those rows. For every scenario and every slot the corresponding row has unit length and lifts to an axial correction whose attained worst squared chord is zero.

For one shared axial lift with scalar and axial coordinates (x,y), the shorter absolute projection is ||3x/5| − |4y/5||. Its maximum over x² + y² = 1 is 4/5, attained at (0,±1). Thus every shared axial lift in every slot has family loss at least 36/25. The lift K = (0,0,0,1) is axial and in the output slot its attained family worst squared chord is exactly 36/25.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/CommonAxialPhaseMinimax.common_axial_phase_minimax`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/CommonAxialPhaseMinimax.half_turn_pair_gap`
- Truth anchor: `D5/S3/Quantum/Dynamics/PulseControl/VirtualZCorrection.virtualZ_correction`
- Dependency: [D5/S3/Quantum/Dynamics/PulseControl/VirtualZCorrection](VirtualZCorrection.md)
