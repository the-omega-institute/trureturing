---
bibkey: voight2021quaternion
authors: John Voight
year: 2021
title: Quaternion Algebras
doi: 10.1007/978-3-030-56694-4
url: https://link.springer.com/book/10.1007/978-3-030-56694-4
claim: "Describes the Hurwitz order by a lattice basis, identifies the reduced trace and norm with the trace and determinant of a splitting, and shows that the homothety classes of lattices in a plane over a local field form a tree on which the general linear group acts."
strata_touched:
  - D5/S0/Computability/SinglePrimeQuaternion/Machine
  - D5/S3/Arith/Lattices/PadicTree/LatticeTree
  - D5/S3/Arith/Lattices/PadicTree/HurwitzSplitting
license: citation-only
triage: anchor
---

# Quaternion algebras, their orders and the tree of lattice classes

John Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021. The book is open access.

The following places are used.

- Lemma 11.1.2 introduces the Hurwitz order as the lattice spanned by $1$, $i$, $j$ and $(-1+i+j+k)/2$, and its proof
  describes the elements by their coordinates.
- Corollary 10.3.6 says that the reduced trace and the reduced norm of an element of an order lie in the base ring.
- Paragraph 7.8.1 defines the reduced trace and the reduced norm of a central simple algebra as the trace and the
  determinant of the matrix of an element after a splitting.
- Section 23.5 treats the tree of a nonarchimedean local field: Definition 23.5.5 gives the graph of homothety classes
  of lattices, Proposition 23.5.8 shows that it is a tree, paragraph 23.5.11 gives the action of the general linear
  group, and Lemma 23.5.15 computes distances from bases adapted to two lattices.

The book uses column vectors and a left action where the formal statements use row vectors and a right action. It does
not treat programs that multiply by a list of quaternions.

## Verified locator

- DOI: https://doi.org/10.1007/978-3-030-56694-4
- URL: https://link.springer.com/book/10.1007/978-3-030-56694-4
- Lemma 11.1.2, pp. 159–160; Corollary 10.3.6; paragraph 7.8.1, pp. 110–111; Section 23.5, pp. 376–379.
