# Rules on the Line with Close Scales

## Abstract

A binary rule of finite radius on the line whose scales contain close pairs is constant, a maximum or a minimum over an interval of shifts, or a shift followed by the complement.

A rule on the line with two colours that looks the same at two scales b and b + t, with t much smaller than b, has very little freedom. This page shows that it is one of a few explicit rules: constant, a maximum over an interval, a minimum over an interval, or a shift with exchanged colours.

**Definition 1.1 (Constants, maxima and minima over intervals).**

$$\begin{aligned}&\forall F: \{0, 1\}^{\mathbb{Z}} \to \{0, 1\}^{\mathbb{Z}}, \quad \operatorname{IsWindowRule}\left(F\right) \Leftrightarrow\\&\quad (\exists a \in \{0, 1\}, \; \forall x: \mathbb{Z} \to \{0, 1\}, \;F(x)=\overline{a})\\&\quad \lor \exists m, n \in \mathbb{Z}, \;m \leq n \land ((\forall x: \mathbb{Z} \to \{0, 1\}, \;i \in \mathbb{Z}, \;F(x)(i)= \max _{m \leq j \leq n}x(i+j))\\&\quad \quad \lor (\forall x: \mathbb{Z} \to \{0, 1\}, \;i \in \mathbb{Z}, \;F(x)(i)= \min _{m \leq j \leq n}x(i+j)))\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/CloseScaleRules.IsWindowRule` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For m = n the maximum and the minimum are the same rule, a shift.

**Definition 1.2 (Shifts followed by the complement).**

$$\begin{aligned}&\forall F: \{0, 1\}^{\mathbb{Z}} \to \{0, 1\}^{\mathbb{Z}}, \quad \operatorname{IsComplementShift}\left(F\right) \Leftrightarrow\\&\quad \exists p \in \mathbb{Z}, \; \forall x: \mathbb{Z} \to \{0, 1\}, \;i \in \mathbb{Z}, \;F(x)(i)=1-x(i+p)\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/CloseScaleRules.IsComplementShift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The picture is moved and its two colours are exchanged.

**Theorem 1.3 (The classification under close scales).**

$$\begin{aligned}&\forall r \in \mathbb{N}, \;F: \{0, 1\}^{\mathbb{Z}} \to \{0, 1\}^{\mathbb{Z}}, \;\operatorname{HasRadius}\left(r, F\right) \land \operatorname{HasClosePairs}\left(S(F)\right) \Rightarrow\\&\quad \operatorname{IsWindowRule}\left(F\right) \lor \operatorname{IsComplementShift}\left(F\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/CloseScaleRules.window_or_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The images of the constant pictures and of the pictures with one wall are known, and they are the images under exactly one rule G of the list. If all runs of a picture are at least as long as the window of the rule, every window sees at most one wall, so F and G agree on this picture. An enlargement by a large scale b has such long runs.

If G is constant, one step is enough, and if G is a shift or a complemented shift, it keeps the length of all runs and the argument can be repeated for b steps. Then F and G have the same enlarged image, and F = G.

The remaining case is a maximum over at least two shifts, or a minimum, which is the same after an exchange of the colours. Now the runs of zeros become shorter, by a fixed number h of cells in every step. A run of length b l with l > h survives b steps with a length of at least b. A run with l at most h becomes too short for the comparison. Here the two close scales are used once more: the number of zeros in the image, counted at the scale b + t, is at most the number counted at the scale b, so there are none, and the run closes. After its closing time the picture is constant near it. Different runs of zeros stay farther apart than the window, so they do not influence each other, and F agrees with G on every enlargement.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/CloseScaleRules.IsComplementShift`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/CloseScaleRules.IsWindowRule`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/CloseScaleRules.window_or_complement`
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/CloseScales](CloseScales.md)
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets](ScaleSets.md)
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/WallImages](WallImages.md)
