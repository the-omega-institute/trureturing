---
bibkey: athanasiadischapoton2026preorders
authors: Christos A. Athanasiadis and Frédéric Chapoton
year: 2026
title: Polytopes and posets associated to preorders
doi: 10.48550/arXiv.2605.26916
url: https://arxiv.org/abs/2605.26916v1
claim: Conjecture 4.2 asks for transpose duality of the Ehrhart-zeta matrices of opposite preorders. Question 4.6 asks about shellability and Cohen–Macaulayness of the lattice-point posets.
strata_touched:
  - D5/S3/Combinatorics/Poset/EhrhartZeta/MatrixDuality.matrix_duality
  - D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShelling.result
license: citation-only
triage: anchor
---

# Preorder polytopes and their lattice-point posets

## Verified locator

DOI 10.48550/arXiv.2605.26916. The version record is https://arxiv.org/abs/2605.26916v1.
Equation (2) on printed page 2 defines the preorder polytope by
nonnegativity and the upper bounds indexed by its order ideals.
Section 2.2 takes the finite ground set to be nonempty and defines
the dual preorder. Section 4.2 on printed page 11 defines the entry
at row k and column l as the number of weak k-multichains of lattice
points in the lth dilation, ordered coordinatewise. Conjecture 4.2
asserts that dualizing the preorder transposes the matrix.
Proposition 4.3 proves the case of chain preorders. The proof of Theorem 1.5
on printed page 11 identifies maximal chains of $P_{\tau^*}$ with words of
length $|E|$ in which the letters from each ideal of $\tau^*$ occur at most
as many times as the size of that ideal. Taking the opposite preorder as
input gives the correspondence for $P_\tau$.
[Versioned source](https://arxiv.org/pdf/2605.26916v1#page=11)

Question 4.6 on printed page 13 asks whether the coordinatewise lattice-point
poset is shellable for every preorder and separately whether it is
Cohen–Macaulay. Proposition 4.5 and the paragraph following its proof give
shellability and Cohen–Macaulayness over the integers and every field when the
preorder has a greatest equivalence class. Equation (2) uses one coordinate
per ground-set element, including elements equivalent in the preorder.
[Polytope inequalities](https://arxiv.org/pdf/2605.26916v1#page=2)
[Question and maximum-vertex case](https://arxiv.org/pdf/2605.26916v1#page=13)

## Related literature

The ideal bounds are equivalent to the discrete polymatroid bounds
$a(S) \le |\mathord{\downarrow}S|$ for all subsets $S$. Monotonicity and
submodularity of the rank function follow from the union and intersection
relations for downward closures. Herzog and Hibi's symmetric exchange theorem
applies to bases of this polymatroid. Björner and Wachs's recursive atom
ordering criterion, applied to the dual of the poset with an added top,
provides another shellability route using exchange and the products of
chains below maximal points.
[Herzog and Hibi, *Discrete Polymatroids*, Section 4](https://arxiv.org/pdf/math/0307236)
[Björner and Wachs, *On Lexicographically Shellable Posets*](https://www.ams.org/journals/tran/1983-277-01/)
