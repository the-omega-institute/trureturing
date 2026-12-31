# Counting collisions by group differences

## Abstract

How many distinct ordered pairs give the same readings?

A reading assigns a left coset to each state. Two states collide when all selected readings agree. The escape rate divides the number of ordered collisions between distinct states by the number of ordered distinct pairs. For a single state both counts vanish and the rational rate is zero.

**Definition 1.1 (Differences invisible to every selected reading).**

$$\forall (G: Type*), [Group\left(G\right)], \forall (I: Type*), \forall (K: I \to Subgroup\left(G\right)), \forall (S: Finset\left(I\right)), \forall (x: G), (x \in jointSubgroup\left(K, S\right)) \iff (\forall (i: I), (i \in S) \Rightarrow (x \in K\left(i\right)))$$

*Formalization.* `D5/S3/ConceptDynamics/InformationEscape/GroupKernelEscape.jointSubgroup` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An empty selection leaves the entire group. Adding a reading intersects the current subgroup with one more subgroup.

**Definition 1.2 (One coset reading per index).**

$$\forall (G: Type*), [Group\left(G\right)], \forall (I: Type*), [Fintype\left(G\right)], [Fintype\left(I\right)], \forall (K: I \to Subgroup\left(G\right)), \forall (i: I), \forall (x: G), \forall (y: G), (agrees\left(primitives\left(theoremAt\left(cosetCatalog\left(K\right), i\right)\right), x, y\right)) \iff (inv\left(x\right)\cdot y \in K\left(i\right))$$

*Formalization.* `D5/S3/ConceptDynamics/InformationEscape/GroupKernelEscape.cosetCatalog` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coset of x contains y exactly when the inverse of x times y belongs to the subgroup. No normality is needed. For a homomorphism use its kernel, since the image of this difference is the identity exactly when the two images agree.

**Theorem 1.3 (The common subgroup determines escape).**

$$\forall (G: Type*), [Group\left(G\right)], \forall (I: Type*), [Fintype\left(G\right)], [Fintype\left(I\right)], \forall (K: I \to Subgroup\left(G\right)), \forall (S: Finset\left(I\right)), ((escapeNumerator\left(cosetCatalog\left(K\right), S\right)=card\left(G\right)\cdot (card\left(jointSubgroup\left(K, S\right)\right)-1)) \land (escapeRate\left(cosetCatalog\left(K\right), S\right)=\frac{(card\left(jointSubgroup\left(K, S\right)\right)-1)}{(card\left(G\right)-1)})) \land (((escapeNumerator\left(cosetCatalog\left(K\right), S\right)=0) \iff (jointSubgroup\left(K, S\right)=bottom)) \land ((\forall (i: I), uniqueCaptureCount\left(cosetCatalog\left(K\right), i\right)=card\left(G\right)\cdot (card\left(jointSubgroup\left(K, without\left(cosetCatalog\left(K\right), i\right)\right)\right)-card\left(jointSubgroup\left(K, fullIndexSet\left(cosetCatalog\left(K\right)\right)\right)\right))) \land (((CatalogIrredundant\left(cosetCatalog\left(K\right)\right)) \iff (\forall (i: I), \neg (jointSubgroup\left(K, without\left(cosetCatalog\left(K\right), i\right)\right) \le K\left(i\right)))) \land ((\forall (B: PrimitiveBundle\left(G\right)), (card\left(\{z \in escapePairs\left(cosetCatalog\left(K\right), S\right) \mid agrees\left(B, fst\left(z\right), snd\left(z\right)\right)\}\right)=0) \iff (\forall (g: G), \forall (k: G), (k \in jointSubgroup\left(K, S\right)) \Rightarrow ((agrees\left(B, g, g\cdot k\right)) \Rightarrow (k=1)))) \land (\forall (L: Subgroup\left(G\right)), (\forall (i: I), (i \in S) \Rightarrow (L \le K\left(i\right))) \Rightarrow ((card\left(G\right)\cdot (card\left(L\right)-1) \le escapeNumerator\left(cosetCatalog\left(K\right), S\right)) \land ((escapeNumerator\left(cosetCatalog\left(K\right), S\right)=card\left(G\right)\cdot (card\left(L\right)-1)) \iff (jointSubgroup\left(K, S\right)=L))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/InformationEscape/GroupKernelEscape.group_hom_kernel_escape` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the first state freely and multiply on the right by a nonidentity element of the intersection. Each escaping pair occurs once. A blind subgroup gives equality in the lower bound precisely when it exhausts the intersection. An extra bundle of any index universe must separate every such pair to complete the selection. Removing one reading adds exactly the differences it alone detected. For the six symmetries of a triangle, a reflection generates a subgroup of order two, leaving six ordered pairs.

**Definition 1.4 (Local and logical readings).**

$$\forall (G: Type*), [Group\left(G\right)], \forall (I: Type*), \forall (K: I \to Subgroup\left(G\right)), \forall (J: Type*), \forall (A: Type*), [MulOneClass\left(A\right)], \forall (f: J \to MonoidHom\left(G, A\right)), (\forall (i: I), apply\left(combined\left(K, f\right), inl\left(i\right)\right)=K\left(i\right)) \land (\forall (j: J), apply\left(combined\left(K, f\right), inr\left(j\right)\right)=ker\left(f\left(j\right)\right))$$

*Formalization.* `D5/S3/ConceptDynamics/InformationEscape/GroupKernelEscape.combined` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two index sets remain disjoint. Local readings keep their subgroups. Each logical reading uses the kernel of its coordinate map.

**Theorem 1.5 (Each omitted coordinate contributes a factor).**

$$\forall (G: Type*), [Group\left(G\right)], \forall (I: Type*), [Fintype\left(G\right)], [Fintype\left(I\right)], \forall (K: I \to Subgroup\left(G\right)), \forall (J: Type*), \forall (A: Type*), [MulOneClass\left(A\right)], [Fintype\left(J\right)], \forall (f: J \to MonoidHom\left(G, A\right)), (Bijective\left(\lambda (x: jointSubgroup\left(K, univ\left(I\right)\right)) \mapsto \lambda (j: J) \mapsto apply\left(f\left(j\right), x\right)\right)) \Rightarrow (\forall (T: Finset\left(J\right)), ((escapeNumerator\left(cosetCatalog\left(combined\left(K, f\right)\right), disjSum\left(univ\left(I\right), T\right)\right)=card\left(G\right)\cdot (natCard\left(A\right)^{(card\left(J\right)-card\left(T\right))}-1)) \land (escapeRate\left(cosetCatalog\left(combined\left(K, f\right)\right), disjSum\left(univ\left(I\right), T\right)\right)=\frac{(natCard\left(A\right)^{(card\left(J\right)-card\left(T\right))}-1)}{(card\left(G\right)-1)})) \land (((escapeNumerator\left(cosetCatalog\left(combined\left(K, f\right)\right), disjSum\left(univ\left(I\right), T\right)\right)=0) \iff ((T=univ\left(J\right)) \lor (natCard\left(A\right)=1))) \land (((0<escapeNumerator\left(cosetCatalog\left(combined\left(K, f\right)\right), disjSum\left(univ\left(I\right), T\right)\right)) \iff ((T \neq univ\left(J\right)) \land (1<natCard\left(A\right)))) \land ((escapeNumerator\left(cosetCatalog\left(combined\left(K, f\right)\right), fullIndexSet\left(cosetCatalog\left(combined\left(K, f\right)\right)\right)\right)=0) \land ((\forall (j: J), uniqueCaptureCount\left(cosetCatalog\left(combined\left(K, f\right)\right), inr\left(j\right)\right)=card\left(G\right)\cdot (natCard\left(A\right)-1)) \land ((CatalogIrredundant\left(cosetCatalog\left(combined\left(K, f\right)\right)\right)) \iff ((CatalogIrredundant\left(cosetCatalog\left(K\right)\right)) \land ((card\left(J\right)=0) \lor (1<natCard\left(A\right))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/InformationEscape/GroupKernelEscape.logical_subspace_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the logical coordinates identify the common local subgroup bijectively with all words. A surviving difference has identity in every retained position. The omitted positions vary freely. With at least one coordinate, surjectivity forces the alphabet to be finite. With none, the empty word is unique. To preserve a local distinction, multiply its difference by the inverse of a locally invisible element with the same logical word. This cancels the logical word without changing any local coset. For two binary logical coordinates on four states, retaining zero, one and two coordinates leaves twelve, four and zero ordered pairs respectively. This counts logical labels in the code model and makes no assumption about a physical decoder.

## References

- Truth anchor: `D5/S3/ConceptDynamics/InformationEscape/GroupKernelEscape.combined`
- Truth anchor: `D5/S3/ConceptDynamics/InformationEscape/GroupKernelEscape.cosetCatalog`
- Truth anchor: `D5/S3/ConceptDynamics/InformationEscape/GroupKernelEscape.group_hom_kernel_escape`
- Truth anchor: `D5/S3/ConceptDynamics/InformationEscape/GroupKernelEscape.jointSubgroup`
- Truth anchor: `D5/S3/ConceptDynamics/InformationEscape/GroupKernelEscape.logical_subspace_completion`
- Dependency: [D5/S3/ConceptDynamics/InformationEscape/Laws](Laws.md)
