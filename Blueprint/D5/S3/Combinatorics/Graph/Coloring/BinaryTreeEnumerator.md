# Partition enumerators distinguish marked full binary rooted trees

## Abstract

Equal partition enumerators recover the order and cover markings of full binary rooted trees.

**Theorem 1.1 (Reconstruction from every partition coefficient).**

$$\forall P \in Type,\; \forall Q \in Type,\; [\operatorname{Fintype}\left(P\right)] [\operatorname{Fintype}\left(Q\right)] [\operatorname{PartialOrder}\left(P\right)] [\operatorname{PartialOrder}\left(Q\right)] \forall omega \in \operatorname{Equiv}\left(P, \operatorname{Fin}\left(\operatorname{card}\left(P\right)\right)\right),\; \forall eta \in \operatorname{Equiv}\left(Q, \operatorname{Fin}\left(\operatorname{card}\left(Q\right)\right)\right),\; \operatorname{BinaryRooted}\left(P\right) \Rightarrow \left(\operatorname{BinaryRooted}\left(Q\right) \Rightarrow \left(\left(\forall m \in \operatorname{Finsupp}\left(Nat, Nat\right),\; \operatorname{partitionCount}\left(omega, m\right) = \operatorname{partitionCount}\left(eta, m\right)\right) \Rightarrow \left(\exists e \in \operatorname{OrderIso}\left(P, Q\right),\; \forall a \in P,\; \forall b \in P,\; \operatorname{CovBy}\left(a, b\right) \Rightarrow \left(\operatorname{omega}\left(b\right) < \operatorname{omega}\left(a\right) \Leftrightarrow \operatorname{eta}\left(\operatorname{e}\left(b\right)\right) < \operatorname{eta}\left(\operatorname{e}\left(a\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator.result` (`✓ std3`). ∎

*Resolves.* `Problems/aval-djenabou-mcnamara-2023-full-binary-trees` (proved) by `D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aval-djenabou-mcnamara-2023-full-binary-trees","declaration_gid":"D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jean-Christophe Aval, Karimatou Djenabou, Peter R. W. McNamara (2023). *Quasisymmetric functions distinguishing trees*. DOI: [10.5802/alco.273](https://doi.org/10.5802/alco.273). URL: <https://alco.centre-mersenne.org/articles/10.5802/alco.273/>.

*Commentary.*

The predicate BinaryRooted requires a tree Hasse graph, a unique minimal vertex and zero or two upper covers at every vertex. The labels are bijections with the respective finite ordinals. The coefficient partitionCount counts assignments with the given value multiplicities that respect all covers and increase strictly across label descents.

Adjoining a first variable extracts a product with one factor per child. For a mixed root, complementing the marks lets the larger child be strict. Its enumerator then divides the actual leading coefficient once, whereas a proposed factorization into two positive-degree polynomials would make it divide that coefficient twice. Factorization on finite alphabets recovers the two marked children and induction glues their isomorphisms.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator.result`
