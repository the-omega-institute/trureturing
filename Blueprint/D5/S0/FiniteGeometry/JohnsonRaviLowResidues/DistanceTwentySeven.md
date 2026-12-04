# Johnson–Ravi Problem 7.1 at residue distance 27 modulo 81

## Abstract

The sharp ordered additive triple count for 29 or 30 shifts at residue distance 27.

**Theorem 1.1 (The attained maximum for 29 or 30 shifts).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/DistanceTwentySeven.greatest_ordered_triple_count`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/DistanceTwentySeven.greatest_ordered_triple_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let s be 29 or 30, let t<3^n, and let r=t mod 81 be 27 or 54. Among sets A and B in the ternary space of dimension n with |A|=s and |B|=t, the greatest number of ordered triples (a,b,b′) in A × B × B satisfying a+b=b′ is st−27(s−27). The residue condition gives t≥27, so feasibility forces n≥4.

For r=27, take full 81-point cosets and a 27-point subspace coset in one further fiber. Choose the shifts in the rank-four subspace so that they contain the rank-three subspace. For r=54, complement the point set in the construction at size 3^n−t. Complementation preserves directional losses.

For the upper bound, sum the losses |B|−|B∩(B−a)| over the selected shifts a. The stabilizer order divides both 3^n and |B|, so it is 1, 3, 9 or 27. Every outside direction loses a positive multiple of that order. For order one every nonzero shift loses at least two, because a single mixed ternary cycle would make |B| indivisible by three. These bounds give total loss at least 54 for 29 shifts and at least 81 for 30 shifts when the stabilizer is nontrivial. For a trivial stabilizer and no loss-two direction, the 30-shift loss is at least 87.

If a direction loses two with a trivial stabilizer, round each of its three-point orbits to its majority. The exact edit count equals the loss. Both sizes are divisible by three, so rounding deletes one point and inserts one point. For a rounded stabilizer of order three, pass to the quotient. The quotient size is divisible by three, so positive quotient loss is at least two. Scaling back and allowing the two edits gives original loss at least four outside the rounded stabilizer. For rounded orders nine and 27, the coset loss threshold gives outside loss at least seven and 25 respectively. For order 27, also count the original baseline loss of two on every other nonzero selected shift. The three cases give total losses at least 108, 147 and 127.

**Theorem 1.2 (The signed expression in Problem 7.1).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/DistanceTwentySeven.problem_7_1`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/DistanceTwentySeven.problem_7_1` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Under the same hypotheses, the greatest integer count of those ordered triples is s(t−r)+r²−(81−s)max(0,r−27,2r−81), with r=t mod 81. The least power of three at least s is 81.

The correction max(0,r−27,2r−81) equals zero at r=27 and 27 at r=54. In each case the expression is the integer cast of st−27(s−27). Cast the attaining count and the universal upper bound from the natural-number theorem.

For the adjacent size s=28, Johnson–Ravi Theorem 5.3 already gives the maximum 28t−27 at these residues in the published range. Theorem 4.2 covers dimension four.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/DistanceTwentySeven.greatest_ordered_triple_count`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/DistanceTwentySeven.problem_7_1`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum](Maximum.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Rounding](../JohnsonRaviTwentyFourToTwentySeven/Rounding.md)
