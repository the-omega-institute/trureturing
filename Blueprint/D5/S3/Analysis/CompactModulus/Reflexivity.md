# The universal compact-modulus property forces reflexivity

## Abstract

Every nonreflexive real Banach space admits the triangular obstruction.

**Theorem 1.1 (Necessity of reflexivity).**

Lean statement: `D5/S3/Analysis/CompactModulus/Reflexivity.surjective_inclusion_of_universal`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/CompactModulus/Reflexivity.surjective_inclusion_of_universal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Acknowledgement.* Pedro J. Paúl (1989). *New applications of Pták’s extension theorem to weak compactness*. DOI: [10.21136/CMJ.1989.102316](https://doi.org/10.21136/CMJ.1989.102316). URL: <https://dml.cz/dmlcz/102316>.

*Commentary.*

For a real Banach space the universal compact-modulus property forces the canonical map into the continuous bidual to be surjective.

Choose a norm-one bidual element outside the closed canonical image. Its norm distance from that image is positive. Restrict it to the functionals annihilating the preceding vectors and extend by Hahn–Banach. The difference factors through a finite coordinate space, so it is evaluation at a linear combination of the preceding vectors. The norm of the restriction is consequently bounded below by the distance to the canonical image.

Finite-coordinate separation puts the bidual evaluation vector in the closure of the image of the primal unit ball. This gives the next unit-ball vector with all the desired initial evaluations. Iteration gives the triangular array. A weak-star cluster point of the dual unit-ball sequence vanishes on its test vectors. If all the sequence’s evaluations at a point exceeded the positive threshold, the cluster-point evaluation would be at least that threshold.

The triangular obstruction rules out the defining estimate on the closed unit ball for every norm-continuous seminorm. Kasyanov’s Theorem 3.4 supplies the published sufficient direction. Hence precisely the real reflexive Banach spaces have the universal property, with necessity formalized here.

Paúl’s Proposition and Theorem 3 on page 457 imply that if every weakly continuous real function on a real Banach space is bounded on its closed unit ball, the ball is relatively weakly compact. The Banach space is complete and the family consisting of its weak-star compact dual unit ball generates its norm by Hahn–Banach. The primal ball is weakly closed, so weak compactness implies reflexivity. Contraposition gives a weakly continuous scalar function h on the whole space unbounded on the unit ball of every nonreflexive real Banach space.

Fix a nonzero continuous linear functional η and normalize a vector w so that η(w)=1. The map A(x)=h(x)η is weakly continuous into the dual norm. On the unit ball, any finite monotone modulus with p≤C‖·‖ would give |h(x)−h(0)|≤ω₁(C)p(w) by Kasyanov’s Lemma 2.4(a). This contradicts unboundedness. The published antecedent thus gives a direct route to necessity, and the contribution here is the compiled triangular construction and its explicit model operators and estimates.

## References

- Truth anchor: `D5/S3/Analysis/CompactModulus/Reflexivity.surjective_inclusion_of_universal`
- Dependency: [D5/S3/Analysis/CompactModulus/Obstruction](Obstruction.md)
