# García-Sánchez and O’Neill’s Even-Multiplicity Descent

## Abstract

Even-multiplicity one-step descent for Conjecture 3.9.

**Definition 1.1 (Numerical semigroup).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.Numerical`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.Numerical` (`✓ std3`).

*Citation.* Pedro A. García-Sánchez and Christopher O’Neill (2026). *Lengths of irreducible decompositions of numerical semigroups*. DOI: [10.48550/arXiv.2602.00404](https://doi.org/10.48550/arXiv.2602.00404). URL: <https://arxiv.org/abs/2602.00404v1>.

*Commentary.*

An additive submonoid of the natural numbers is numerical when its complement is finite.

**Definition 1.2 (Global irreducibility).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.Irreducible`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.Irreducible` (`✓ std3`).

*Citation.* Pedro A. García-Sánchez and Christopher O’Neill (2026). *Lengths of irreducible decompositions of numerical semigroups*. DOI: [10.48550/arXiv.2602.00404](https://doi.org/10.48550/arXiv.2602.00404). URL: <https://arxiv.org/abs/2602.00404v1>.

*Commentary.*

Whenever the intersection of two numerical semigroups equals the given submonoid, at least one of the two equals that submonoid.

**Definition 1.3 (Irredundant decomposition).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.Decomposition`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.Decomposition` (`✓ std3`).

*Citation.* Pedro A. García-Sánchez and Christopher O’Neill (2026). *Lengths of irreducible decompositions of numerical semigroups*. DOI: [10.48550/arXiv.2602.00404](https://doi.org/10.48550/arXiv.2602.00404). URL: <https://arxiv.org/abs/2602.00404v1>.

*Commentary.*

The factors form a finite set of globally irreducible numerical semigroups with pointwise intersection equal to the target. Each factor omits a natural number belonging to every other factor. This is equivalent to requiring every proper subfamily to have a strictly larger intersection, since deleting additional factors can only enlarge the intersection.

**Definition 1.4 (Attained length).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.Length`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.Length` (`✓ std3`).

*Citation.* Pedro A. García-Sánchez and Christopher O’Neill (2026). *Lengths of irreducible decompositions of numerical semigroups*. DOI: [10.48550/arXiv.2602.00404](https://doi.org/10.48550/arXiv.2602.00404). URL: <https://arxiv.org/abs/2602.00404v1>.

*Commentary.*

A length is a positive natural number equal to the cardinality of some irredundant decomposition of the target.

**Definition 1.5 (Multiplicity).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.Multiplicity`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.Multiplicity` (`✓ std3`).

*Citation.* Pedro A. García-Sánchez and Christopher O’Neill (2026). *Lengths of irreducible decompositions of numerical semigroups*. DOI: [10.48550/arXiv.2602.00404](https://doi.org/10.48550/arXiv.2602.00404). URL: <https://arxiv.org/abs/2602.00404v1>.

*Commentary.*

The multiplicity is the least positive element of the additive submonoid.

**Theorem 1.6 (Conjecture 3.9 of García-Sánchez and O’Neill).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.conjecture_3_9`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.conjecture_3_9` (`✓ std3`). ∎

*Resolves.* `Problems/garcia-sanchez-oneill-2026-even-multiplicity-descent` (proved) by `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.conjecture_3_9`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"garcia-sanchez-oneill-2026-even-multiplicity-descent","declaration_gid":"D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.conjecture_3_9","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Pedro A. García-Sánchez and Christopher O’Neill (2026). *Lengths of irreducible decompositions of numerical semigroups*. DOI: [10.48550/arXiv.2602.00404](https://doi.org/10.48550/arXiv.2602.00404). URL: <https://arxiv.org/abs/2602.00404v1>.

*Commentary.*

Let S be an additive submonoid of the natural numbers with finite complement and multiplicity m = 2k. For every natural length j with k < j < m, if S admits an irredundant decomposition of length j, it admits one of length j − 1. Since multiplicity is positive, the integer k in the source is a positive natural number. The multiplicities of the factors are unrestricted in both decompositions.

Coverage of the target’s special gaps detects the intersection, and private special gaps detect irredundancy. At most two special gaps lie in any residue class modulo k. A singleton class uses its gap in both Boolean positions. In a two-gap class, twice the positive difference is a multiple of m, hence lies in S. This allows an irreducible replacement containing the intersection of the two old factors and omitting both gaps.

There are at most k occupied residue classes and j old factors. First minimize a set of factors with fewer incident residue classes than factors over all choices of owners. The set is closed under incidence and has exactly one fewer internal class than factors. Next minimize over this set and the rooted sides that preserve coverage. If a second replacement omitted an edge’s crossing gap, the strictly smaller rooted side on that edge would preserve coverage. The crossing gap is therefore private. Containment of the endpoint intersections preserves each retained factor’s private gap. These witnesses also ensure distinct factors, giving exact length j − 1.

The statement is the one-step descent of Conjecture 3.9 in arXiv v1. The complete length interval for all numerical semigroups is Conjecture 1.1. [Original conjecture, p. 10](https://arxiv.org/pdf/2602.00404v1#page=10) · [Public proof](https://github.com/the-omega-institute/trureturing/issues/36840#issuecomment-7300820972) · [Problem dossier](../../../../../Problems/garcia-sanchez-oneill-2026-even-multiplicity-descent.md)

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.Decomposition`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.Irreducible`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.Length`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.Multiplicity`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.Numerical`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent.conjecture_3_9`
