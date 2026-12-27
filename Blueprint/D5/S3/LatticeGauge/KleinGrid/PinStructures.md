# Pin structures on the flat Klein bottle

## Abstract

Representations on two-component spinors that cover the holonomy of the flat Klein bottle: for each square of the lifted reflection there are exactly four.

A field with two components, a spinor, has to be compared with itself when it is carried around a closed path on a curved or glued surface. A pin structure fixes how this is done. The Klein bottle is not orientable, so paths that reverse the orientation need a lift of a reflection to spinors, and there are two conventions: the lift has the square 1 (type pin⁺) or −1 (type pin⁻).

On the flat Klein bottle the plane is glued by the translation t in the first direction and by the glide reflection g, which reflects the first direction and moves along the second one. These two maps satisfy t g t = g and generate the fundamental group. Fix two anticommuting Hermitian 2 × 2 matrices with square 1, one for each direction. A pin structure is then given by the matrices T and G by which spinors are multiplied under t and g.

**Definition 1.1 (Clifford pairs).**

$$\begin{aligned}&\forall \gamma_{1},\gamma_{2} \in \mathbb{C}^{2 \times 2},\;\operatorname{IsCliffordPair}\left(\gamma_{1}, \gamma_{2}\right) \Leftrightarrow \gamma_{1}^{*} = \gamma_{1}\;\land\;\gamma_{2}^{*} = \gamma_{2}\\&\quad \land\;\gamma_{1}^{2} = 1\;\land\;\gamma_{2}^{2} = 1\;\land\;\gamma_{1} \gamma_{2} = - \gamma_{2} \gamma_{1}\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/PinStructures.IsCliffordPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An example is given by the Pauli matrices diag(1,−1) and the matrix with rows (0,1) and (1,0).

**Definition 1.2 (Pin structures as pairs of matrices).**

$$\begin{aligned}&\forall \gamma_{1},\gamma_{2},T,G \in \mathbb{C}^{2 \times 2},\;\forall \sigma \in \mathbb{C},\;\operatorname{IsPinStructure}\left(\gamma_{1}, \gamma_{2}, \sigma, T, G\right) \Leftrightarrow\\&\quad T \gamma_{1} = \gamma_{1} T\;\land\;T \gamma_{2} = \gamma_{2} T\;\land\;G \gamma_{1} = - \gamma_{1} G\;\land\;G \gamma_{2} = \gamma_{2} G\\&\quad \land\;G^{2} = \sigma\;\land\;T G T = G\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/PinStructures.IsPinStructure` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first line says that T covers the identity, the holonomy of a translation, and that G covers the reflection of the first direction. The number σ is 1 for type pin⁺ and −1 for type pin⁻. The last equation is the relation of the fundamental group.

**Theorem 1.3 (There are four structures of each type).**

$$\begin{aligned}&\forall \gamma_{1},\gamma_{2} \in \mathbb{C}^{2 \times 2},\;\operatorname{IsCliffordPair}\left(\gamma_{1}, \gamma_{2}\right) \Rightarrow \forall \sigma \in \mathbb{C},\;\sigma \neq 0 \Rightarrow\\&\quad ( \forall T, G \in \mathbb{C}^{2 \times 2},\;\operatorname{IsPinStructure}\left(\gamma_{1}, \gamma_{2}, \sigma, T, G\right) \Leftrightarrow\\&\quad\quad \exists \varepsilon, c \in \mathbb{C},\;( \varepsilon = 1 \lor \varepsilon = -1 )\;\land\;c^{2} = \sigma\;\land\;T = \varepsilon\;\land\;G = c\,\gamma_{2} )\\&\quad \land\;\lvert \{ (T,G) \mid \operatorname{IsPinStructure}\left(\gamma_{1}, \gamma_{2}, \sigma, T, G\right) \} \rvert = 4\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/PinStructures.pin_structures` (`✓ std3`). ∎

*Citation.* R. C. Kirby, L. R. Taylor (1991). *Pin structures on low-dimensional manifolds*. DOI: [10.1017/CBO9780511629341.015](https://doi.org/10.1017/CBO9780511629341.015).

*Commentary.*

So the structures of type pin⁺ are given by the signs ε and c, and those of type pin⁻ by a sign ε and an imaginary unit c = ±i. A scalar stands for the corresponding multiple of the identity matrix.

A matrix that commutes with both matrices of the Clifford pair is a scalar. This applies to T and to the product of G with the second matrix of the pair. The remaining two equations reduce to ε² = 1 and c² = σ.

The hypothesis σ ≠ 0 is needed. For σ = 0 the equations G = c γ₂ and c² = 0 give G = 0, and then T can be any multiple of the identity matrix, so there are infinitely many pairs.

The numbers agree with the topological classification. R. C. Kirby and L. R. Taylor describe pin⁻ structures on a surface by quadratic enhancements of the intersection form, of which the Klein bottle has four, and they mention its four pin⁺ structures. That the pairs (T,G) represent the topological pin structures is not part of the statement.

## References

- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/PinStructures.IsCliffordPair`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/PinStructures.IsPinStructure`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/PinStructures.pin_structures`
