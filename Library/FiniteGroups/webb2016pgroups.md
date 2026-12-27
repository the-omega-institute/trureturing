---
bibkey: webb2016pgroups
authors: Peter Webb
year: 2016
title: A Course in Finite Group Representation Theory
doi: 10.1017/CBO9781316677216
url: https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf
claim: Chapter 6 gives p-group augmentation nilpotence, the quotient-kernel method and the modules of cyclic p-groups in characteristic p.
strata_touched:
  - D5/S3/FiniteGroups/GroupAlgebra/PGroupAugmentation
  - D5/S3/FiniteGroups/GroupAlgebra/PGroupNormalTrace
  - D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions
  - D5/S3/LinearAlgebra/GaloisSubspaces/StableChains
license: citation-only
triage: anchor
---

# Modular p-group augmentation ideals

Peter Webb, *A Course in Finite Group Representation Theory*, Cambridge University
Press, 2016, DOI [10.1017/CBO9781316677216](https://doi.org/10.1017/CBO9781316677216).
Locators refer to the linked prepublication PDF.

## Verified locator

DOI: https://doi.org/10.1017/CBO9781316677216

Source: https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf

Proposition 6.3.3(3), printed page 92 (PDF page 99), identifies the augmentation
ideal of a finite p-group over a characteristic-p field with the Jacobson
radical, hence proves its nilpotence. The proof uses the unique simple module.

Chapter 6, Exercise 15, printed page 99 (PDF page 106), identifies the kernel of
the quotient group-algebra map for a normal subgroup N with the ideal generated
by the augmentation ideal of N, for a general commutative coefficient ring R.
It also gives the corresponding identity for powers. Exercises 16–17, printed
page 100 (PDF page 107), develop direct field-coefficient nilpotence arguments.

`PGroupAugmentation` implements the central order-p quotient method and proves
the explicit whole-ideal bound I raised to the cardinality of G equals zero for
every commutative characteristic-p coefficient ring. This precise statement is
not asserted to appear verbatim in Proposition 6.3.3. It is a classical method
and no historical novelty is claimed. `PGroupNormalTrace` derives the Galois
trace criterion using the normal basis theorem and this structural bound.

Chapter 2, Exercise 11(a), printed page 20 (PDF page 27), states that the group
algebra of a cyclic group of order n over a field k is k[X]/(X^n - 1).
Proposition 6.1.1 and Theorem 6.1.2, printed pages 85-87 (PDF pages 92-94), give
for a cyclic group of order p^n and a field of characteristic p the form
k[X]/(X^(p^n)) of the group algebra. The proof of the theorem lists all
submodules of the cyclic modules k[X]/(X^r). They form one chain with a single
member of each dimension. Exercise 6 of Chapter 6, printed page 98 (PDF page
105), states that a module with a composition series has a unique one exactly
when its submodules are totally ordered by inclusion.

`CyclicExtensions` and `StableChains` state the corresponding facts for the
invariant subspaces of a Galois extension. The normal basis theorem connects the
two settings.
