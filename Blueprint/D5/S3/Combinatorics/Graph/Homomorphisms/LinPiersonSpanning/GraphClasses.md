# Graph classes and false-twin bounds

## Abstract

Cloning a marked vertex bounds the number of unlabeled simple graphs with false twins. These finite bounds give conditional limits for properties that hold on every point-determining graph.

**Definition 1.1 (False twins).**

$$\forall V : \operatorname{Type}, \forall G : \operatorname{SimpleGraph}\left(V\right), \operatorname{HasFalseTwins}\left(G\right) \iff (\exists v, w : V, v \neq w \land (\forall s : V, \operatorname{Adj}\left(G, v, s\right) \iff \operatorname{Adj}\left(G, w, s\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.HasFalseTwins` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

False twins are distinct vertices with equal open neighborhoods. In a simple graph they are nonadjacent.

**Theorem 1.2 (False twins are invariant under isomorphism).**

$$\forall V, W : \operatorname{Type}, \forall G : \operatorname{SimpleGraph}\left(V\right), \forall H : \operatorname{SimpleGraph}\left(W\right), \forall e : \operatorname{GraphIso}\left(G, H\right), \operatorname{HasFalseTwins}\left(G\right) \iff \operatorname{HasFalseTwins}\left(H\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.hasFalseTwins_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An isomorphism transports the pair and its neighborhood tests in both directions.

**Definition 1.3 (Cloning a marked vertex).**

$$\forall V : \operatorname{Type}, \forall G : \operatorname{SimpleGraph}\left(V\right), \forall r : V, \operatorname{cloneRoot}\left(G, r\right) : \operatorname{SimpleGraph}\left(\operatorname{Option}\left(V\right)\right) = \operatorname{comap}\left(G, \operatorname{getD}\left(r\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.cloneRoot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The new vertex is the added point of the option type. The projection sends it to the root and leaves the old vertices as they were.

**Theorem 1.4 (The root and its clone are false twins).**

$$\forall V : \operatorname{Type}, \forall G : \operatorname{SimpleGraph}\left(V\right), \forall r : V, \operatorname{HasFalseTwins}\left(\operatorname{cloneRoot}\left(G, r\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.cloneRoot_hasFalseTwins` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Their pullback neighborhoods coincide because both vertices project to the root.

**Definition 1.5 (Cloning carries rooted isomorphisms to isomorphisms).**

$$\forall V, W : \operatorname{Type}, \forall G : \operatorname{SimpleGraph}\left(V\right), \forall H : \operatorname{SimpleGraph}\left(W\right), \forall r : V, \forall s : W, \forall e : \operatorname{GraphIso}\left(G, H\right), e\left(r\right) = s \longrightarrow \operatorname{cloneRootIso}\left(e\right) : \operatorname{GraphIso}\left(\operatorname{cloneRoot}\left(G, r\right), \operatorname{cloneRoot}\left(H, s\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.cloneRootIso` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The lift sends the added vertex to the added vertex and applies the given isomorphism to old vertices. The root condition makes the projections commute.

**Definition 1.6 (Cloning on a standard vertex set).**

$$\forall n : \mathbb{N}, \forall p : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right) \times \operatorname{Fin}\left(n\right), \operatorname{cloneFin}\left(p\right) : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n + 1\right)\right) = \operatorname{comap}\left(\operatorname{cloneRoot}\left(\operatorname{fst}\left(p\right), \operatorname{snd}\left(p\right)\right), \operatorname{finSuccEquiv}\left(n\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.cloneFin` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The equivalence renumbers the option vertex set by the next finite ordinal.

**Theorem 1.7 (Every false-twin graph is a clone up to isomorphism).**

$$\forall n : \mathbb{N}, \forall H : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n + 1\right)\right), \operatorname{HasFalseTwins}\left(H\right) \longrightarrow \exists p : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right) \times \operatorname{Fin}\left(n\right), \operatorname{Nonempty}\left(\operatorname{GraphIso}\left(\operatorname{cloneFin}\left(p\right), H\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.exists_cloneFin_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Delete one of the twins and mark the other. Reintroducing the deleted point as a clone restores all adjacencies up to relabeling.

**Definition 1.8 (Graph isomorphism relation).**

$$\forall n : \mathbb{N}, \forall g, h : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right), \operatorname{graphIsoSetoid}\left(n, g, h\right) \iff \operatorname{Nonempty}\left(\operatorname{GraphIso}\left(g, h\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.graphIsoSetoid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The graphs share the labeled vertex set of the indicated order.

**Definition 1.9 (Root-preserving isomorphism relation).**

$$\forall n : \mathbb{N}, \forall g, h : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right) \times \operatorname{Fin}\left(n\right), \operatorname{rootedGraphIsoSetoid}\left(n, g, h\right) \iff (\exists e : \operatorname{GraphIso}\left(\operatorname{fst}\left(g\right), \operatorname{fst}\left(h\right)\right), e\left(\operatorname{snd}\left(g\right)\right) = \operatorname{snd}\left(h\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.rootedGraphIsoSetoid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The isomorphism must send the first marked vertex to the second.

**Definition 1.10 (Unlabeled graph classes).**

$$\forall n : \mathbb{N}, \operatorname{GraphClass}\left(n\right) = \operatorname{Quotient}\left(\operatorname{graphIsoSetoid}\left(n\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.GraphClass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The quotient contains one element per simple graph isomorphism class.

**Definition 1.11 (Rooted graph classes).**

$$\forall n : \mathbb{N}, \operatorname{RootedGraphClass}\left(n\right) = \operatorname{Quotient}\left(\operatorname{rootedGraphIsoSetoid}\left(n\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.RootedGraphClass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The quotient contains one element per rooted isomorphism class.

**Definition 1.12 (False twins on an isomorphism class).**

$$\forall n : \mathbb{N}, \forall G : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right), \operatorname{ClassHasFalseTwins}\left([G]\right) \iff \operatorname{HasFalseTwins}\left(G\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.ClassHasFalseTwins` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The property descends to the quotient by invariance under graph isomorphism.

**Definition 1.13 (Classes containing false twins).**

$$\forall n : \mathbb{N}, \operatorname{FalseTwinClass}\left(n\right) = \{ g : \operatorname{GraphClass}\left(n\right) \mid \operatorname{ClassHasFalseTwins}\left(g\right) \}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.FalseTwinClass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This subtype selects the unlabeled classes that have a false-twin pair.

**Definition 1.14 (Cloning on rooted classes).**

$$\forall n : \mathbb{N}, \forall p : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right) \times \operatorname{Fin}\left(n\right), \operatorname{val}\left(\operatorname{cloneClass}\left(n, [p]\right)\right) = [\operatorname{cloneFin}\left(p\right)]$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.cloneClass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Root-preserving isomorphisms lift to the cloned graphs, so the construction descends to the rooted quotient.

**Theorem 1.15 (Cloning exhausts the false-twin classes).**

$$\forall n : \mathbb{N}, \operatorname{Surjective}\left(\operatorname{cloneClass}\left(n\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.cloneClass_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Delete a member of a false-twin pair in a representative to obtain a rooted preimage.

**Definition 1.16 (Choose a root in a representative).**

$$\forall n : \mathbb{N}, \forall g : \operatorname{GraphClass}\left(n\right), \forall r : \operatorname{Fin}\left(n\right), \operatorname{rootRepresentative}\left(n, (g, r)\right) = [(\operatorname{out}\left(g\right), r)]$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.rootRepresentative` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the chosen labeled representative of the graph class and mark the supplied vertex.

**Theorem 1.17 (Representative and root exhaust the rooted classes).**

$$\forall n : \mathbb{N}, \operatorname{Surjective}\left(\operatorname{rootRepresentative}\left(n\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.rootRepresentative_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pull the root back along an isomorphism from the chosen representative.

**Definition 1.18 (Unlabeled graph count).**

$$\forall n : \mathbb{N}, \operatorname{graphCount}\left(n\right) = \lvert \operatorname{GraphClass}\left(n\right) \rvert$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.graphCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the cardinality of the finite graph-isomorphism quotient. The edgeless graph gives a class at each order.

**Theorem 1.19 (Successor-order false-twin bound).**

$$\forall n : \mathbb{N}, \lvert \operatorname{FalseTwinClass}\left(n + 1\right) \rvert \leq n \cdot \operatorname{graphCount}\left(n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.falseTwinClass_card_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two surjections bound the number of false-twin classes by the number of choices of a smaller class and one of its labeled vertices.

**Theorem 1.20 (False-twin bound at every order).**

$$\forall n : \mathbb{N}, \lvert \operatorname{FalseTwinClass}\left(n\right) \rvert \leq (n - 1) \cdot \operatorname{graphCount}\left(n - 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.falseTwinClass_card_le_all` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtraction in an order is natural subtraction. At order zero there are no false twins.

**Theorem 1.21 (Bound for classes failing a property).**

$$\forall P : (\forall n : \mathbb{N}, \operatorname{GraphClass}\left(n\right) \to \operatorname{Prop}), (\forall n : \mathbb{N}, \forall g : \operatorname{GraphClass}\left(n\right), \neg \operatorname{ClassHasFalseTwins}\left(g\right) \longrightarrow P\left(n, g\right)) \longrightarrow \forall n : \mathbb{N}, \lvert \{ g : \operatorname{GraphClass}\left(n\right) \mid \neg P\left(n, g\right) \} \rvert \leq (n - 1) \cdot \operatorname{graphCount}\left(n - 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.exceptionalClass_card_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the property holds on every class without false twins, each failure defines a class in the false-twin subtype.

**Definition 1.22 (Normalized graph count).**

$$\forall n : \mathbb{N}, \operatorname{normalizedGraphCount}\left(n\right) = \frac{\operatorname{graphCount}\left(n\right) \cdot n!}{2^{\operatorname{choose}\left(n, 2\right)}}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.normalizedGraphCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The denominator is the number of labeled simple graphs of that order.

**Theorem 1.23 (Adjacent graph-count ratio).**

$$\forall n : \mathbb{N}, \frac{n \cdot \operatorname{graphCount}\left(n\right)}{\operatorname{graphCount}\left(n + 1\right)} = n(n + 1)(\frac{1}{2})^{n} \cdot \frac{\operatorname{normalizedGraphCount}\left(n\right)}{\operatorname{normalizedGraphCount}\left(n + 1\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.adjacentGraphCount_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Successive factorials contribute n + 1 and successive edge exponents differ by n.

**Theorem 1.24 (Limit of the adjacent-order ratio).**

$$\lim_{n \to \infty} \operatorname{normalizedGraphCount}\left(n\right) = 1 \longrightarrow \lim_{n \to \infty} \frac{n \cdot \operatorname{graphCount}\left(n\right)}{\operatorname{graphCount}\left(n + 1\right)} = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.adjacentGraphCount_ratio_tendsto_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under convergence of the normalized counts to one, the normalized ratio tends to one. The polynomial times the geometric factor tends to zero.

**Definition 1.25 (Proportion of classes satisfying a property).**

$$\forall n : \mathbb{N}, \forall P : \operatorname{GraphClass}\left(n\right) \to \operatorname{Prop}, \operatorname{classProportion}\left(P\right) = \frac{\lvert \{ g : \operatorname{GraphClass}\left(n\right) \mid P\left(g\right) \} \rvert}{\operatorname{graphCount}\left(n\right)}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.classProportion` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Divide the number of satisfying classes by the number of graph classes of that order, using real division.

**Theorem 1.26 (Failure proportion under the enumeration limit).**

$$\forall P : (\forall n : \mathbb{N}, \operatorname{GraphClass}\left(n\right) \to \operatorname{Prop}), (\forall n : \mathbb{N}, \forall g : \operatorname{GraphClass}\left(n\right), \neg \operatorname{ClassHasFalseTwins}\left(g\right) \longrightarrow P\left(n, g\right)) \longrightarrow \lim_{n \to \infty} \operatorname{normalizedGraphCount}\left(n\right) = 1 \longrightarrow \lim_{n \to \infty} \operatorname{classProportion}\left(\lambda g : \operatorname{GraphClass}\left(n\right), \neg P\left(n, g\right)\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.failureProportion_tendsto_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The failure proportion is squeezed between zero and the adjacent-order ratio.

**Theorem 1.27 (Complementary class proportions sum to one).**

$$\forall n : \mathbb{N}, \forall P : \operatorname{GraphClass}\left(n\right) \to \operatorname{Prop}, \operatorname{classProportion}\left(P\right) + \operatorname{classProportion}\left(\lambda g : \operatorname{GraphClass}\left(n\right), \neg P\left(g\right)\right) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.classProportion_add_compl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The classes satisfying the property and the classes satisfying its complement partition the finite graph-class space. Its cardinality is positive at every order.

**Theorem 1.28 (Success proportion under the enumeration limit).**

$$\forall P : (\forall n : \mathbb{N}, \operatorname{GraphClass}\left(n\right) \to \operatorname{Prop}), (\forall n : \mathbb{N}, \forall g : \operatorname{GraphClass}\left(n\right), \neg \operatorname{ClassHasFalseTwins}\left(g\right) \longrightarrow P\left(n, g\right)) \longrightarrow \lim_{n \to \infty} \operatorname{normalizedGraphCount}\left(n\right) = 1 \longrightarrow \lim_{n \to \infty} \operatorname{classProportion}\left(P\left(n\right)\right) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.successProportion_tendsto_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two complementary proportions sum to one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.ClassHasFalseTwins`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.FalseTwinClass`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.GraphClass`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.HasFalseTwins`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.RootedGraphClass`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.adjacentGraphCount_ratio`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.adjacentGraphCount_ratio_tendsto_zero`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.classProportion`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.classProportion_add_compl`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.cloneClass`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.cloneClass_surjective`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.cloneFin`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.cloneRoot`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.cloneRootIso`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.cloneRoot_hasFalseTwins`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.exceptionalClass_card_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.exists_cloneFin_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.failureProportion_tendsto_zero`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.falseTwinClass_card_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.falseTwinClass_card_le_all`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.graphCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.graphIsoSetoid`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.hasFalseTwins_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.normalizedGraphCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.rootRepresentative`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.rootRepresentative_surjective`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.rootedGraphIsoSetoid`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses.successProportion_tendsto_one`
