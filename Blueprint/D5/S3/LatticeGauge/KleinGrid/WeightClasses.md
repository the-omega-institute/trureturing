# Gauge classes of flux-pi weights

## Abstract

Up to gauge transformations a weight with flux pi on a Klein-bottle or torus grid is determined by its two holonomies, and when the number of vertices is even there are exactly four real classes on each grid.

The Klein-bottle grid has the integer points (u,v) as vertices, where (u,v) is identified with (u+n,v) and with (−u,v+m). It has n·m vertices and 2·n·m edges. A weight s gives a complex number a(u,v) to the edge from (u,v) to (u+1,v) and a complex number b(u,v) to the edge from (u,v) to (u,v+1), compatible with the identifications, and the complex conjugate to the reversed edge. The hopping operator D(s) replaces the value of a function at a vertex by the weighted sum of its values at the four neighbours.

The weight has flux π if all weights have modulus one and their product around every unit square is −1. Its holonomies are the product h(s) of the weights along the row v = 0 from u = 0 to u = n, and the product κ(s) along the column u = 0 from v = 0 to v = m.

The torus grid is defined in the same way, with (u,v) identified with (u+n,v) and with (u,v+m).

A gauge transformation multiplies functions by a phase μ(p) at every vertex p and changes the weights accordingly: the weight of an edge from p to q is multiplied by μ(p) and by the conjugate of μ(q). It does not change the products of weights along closed walks. The theorems below say that for flux π these products are complete invariants, and they determine which values occur.

The weights and the phases are taken from a set S of complex numbers of modulus one that contains −1 and is closed under products and inverses. This condition is written IsPhaseGroup(S). The largest example is the circle of all complex numbers of modulus one, and the smallest is the set of the two signs 1 and −1.

**Definition 1.1 (Gauge classes on the Klein-bottle grid).**

$$\begin{aligned}&\forall S \subseteq \mathbb{C},\;\operatorname{IsPhaseGroup}\left(S\right) \Rightarrow \forall n, m \in \mathbb{N},\;\forall s, t \in \operatorname{KleinFluxWeight}\left(n, m\right) \text{ with values in } S,\;\\&\quad s \sim_{S} t \Leftrightarrow \exists \mu \in \mathcal{K}_{n,m}(1,1),\;( \forall u, v \in \mathbb{Z},\;\mu\left(u, v\right) \in S )\\&\quad\quad \land\;\operatorname{IsGauge}\left(\mu, a_{s}, b_{s}, a_{t}, b_{t}\right)\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/WeightClasses.kleinSetoid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The last condition says that the weights change as described above, so a(t) at (u,v) is the product of μ(u,v), of a(s) at (u,v) and of the conjugate of μ(u+1,v), and similarly for b. The condition on μ says that it is a function on the vertices of the Klein-bottle grid. The set of equivalence classes is written C(S) in the theorems below.

**Definition 1.2 (Gauge classes on the torus grid).**

$$\begin{aligned}&\forall S \subseteq \mathbb{C},\;\operatorname{IsPhaseGroup}\left(S\right) \Rightarrow \forall n, m \in \mathbb{N},\;\forall s, t \in \operatorname{TorusFluxWeight}\left(n, m\right) \text{ with values in } S,\;\\&\quad s \sim_{S} t \Leftrightarrow \exists \mu \in \mathcal{T}_{n,m}(1,1),\;( \forall u, v \in \mathbb{Z},\;\mu\left(u, v\right) \in S )\\&\quad\quad \land\;\operatorname{IsGauge}\left(\mu, a_{s}, b_{s}, a_{t}, b_{t}\right)\end{aligned}$$

*Formalization.* `D5/S3/LatticeGauge/KleinGrid/WeightClasses.torusSetoid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set of equivalence classes is written B(S) in the theorems below.

**Theorem 1.3 (Classification on the Klein-bottle grid).**

$$\begin{aligned}&\forall S \subseteq \mathbb{C},\;\operatorname{IsPhaseGroup}\left(S\right) \Rightarrow \forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow\\&\quad ( \forall s \in \operatorname{KleinFluxWeight}\left(n, m\right),\;\forall v \in \mathbb{Z},\;\operatorname{rowHol}\left(n, a_{s}, v\right) = (-1)^{nv} h\left(s\right) )\\&\quad \land\;( \exists e \in \operatorname{Bij}\left(\mathcal{C}_{S}(n,m), \{ h \in S \mid h^{2} = (-1)^{nm} \} \times S\right),\\&\quad\quad \forall s \in \operatorname{KleinFluxWeight}\left(n, m\right) \text{ with values in } S,\;e\left([s]\right) = (h\left(s\right), \kappa\left(s\right)) )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/WeightClasses.klein_classes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here Bij(X,Y) is the set of bijections from X to Y. The row holonomy changes by the factor (−1) to the power n from one row to the next, because the n squares between the two rows contribute n factors −1. The gluing map reverses the row v = 0 and carries it to the row v = m. So the conjugate of h(s) equals (−1) to the power nm times h(s), which gives the condition on h.

Conversely, two weights with equal holonomies differ by a gauge function on the plane grid that respects both identifications, so they lie in one class. Every admissible pair occurs. To get it for even nm, change the reference weight, which has the holonomies 1 and 1, by a function μ of modulus one on the plane grid that picks up the factors h and κ under the two identifications. For odd nm the number h is one of the two imaginary units, and the same construction starts from another weight.

**Theorem 1.4 (Classification on the torus grid).**

$$\begin{aligned}&\forall S \subseteq \mathbb{C},\;\operatorname{IsPhaseGroup}\left(S\right) \Rightarrow \forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow\\&\quad ( nm \text{ odd} \Rightarrow \operatorname{TorusFluxWeight}\left(n, m\right) = \emptyset )\\&\quad \land\;( \forall s \in \operatorname{TorusFluxWeight}\left(n, m\right),\;\forall v \in \mathbb{Z},\;\operatorname{rowHol}\left(n, a_{s}, v\right) = (-1)^{nv} h\left(s\right) )\\&\quad \land\;( nm \text{ even} \Rightarrow \exists e \in \operatorname{Bij}\left(\mathcal{B}_{S}(n,m), S \times S\right),\;\\&\quad\quad \forall s \in \operatorname{TorusFluxWeight}\left(n, m\right) \text{ with values in } S,\;e\left([s]\right) = (h\left(s\right), \kappa\left(s\right)) )\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/WeightClasses.torus_classes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the torus the product over all squares is one, because every edge belongs to two squares with opposite directions. With flux π this product is (−1) to the power nm, so nm must be even. Then both holonomies are free.

**Theorem 1.5 (Four real classes).**

$$\begin{aligned}&\forall n, m \in \mathbb{N},\;1 \leq n \Rightarrow 1 \leq m \Rightarrow\\&\quad \lvert \mathcal{C}_{\{1,-1\}}(n,m) \rvert = \begin{cases} 4, & nm \text{ even} \\ 0, & nm \text{ odd} \end{cases}\;\land\;\lvert \mathcal{B}_{\{1,-1\}}(n,m) \rvert = \begin{cases} 4, & nm \text{ even} \\ 0, & nm \text{ odd} \end{cases}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/LatticeGauge/KleinGrid/WeightClasses.card_real_classes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weights are now signs and the gauge functions take the values 1 and −1. For even nm the four classes are given by the signs of h and κ. For odd nm the condition that the square of h is −1 has no real solution on the Klein-bottle grid.

## References

- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/WeightClasses.card_real_classes`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/WeightClasses.kleinSetoid`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/WeightClasses.klein_classes`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/WeightClasses.torusSetoid`
- Truth anchor: `D5/S3/LatticeGauge/KleinGrid/WeightClasses.torus_classes`
- Dependency: [D5/S3/LatticeGauge/KleinGrid/GaugeForm](GaugeForm.md)
- Dependency: [D5/S3/LatticeGauge/KleinGrid/HoppingOperator](HoppingOperator.md)
