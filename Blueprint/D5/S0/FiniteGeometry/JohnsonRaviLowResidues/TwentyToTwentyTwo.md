# Johnson–Ravi Problem 7.1 at residue distances twenty through twenty-two

## Abstract

Attained ordered triple maxima at residue distances twenty through twenty-two modulo 81.

**Theorem 1.1 (The attained natural maximum).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo.greatest_ordered_triple_count_twenty_to_twenty_two`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo.greatest_ordered_triple_count_twenty_to_twenty_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let r=t mod 81 and q=min(r,81−r). For n≥4, 28≤s≤81, t≤3^n and q in {20,21,22}, the greatest count of ordered triples (a,b,b′) in A × B × B satisfying a+b=b′ is st−q(s−q), with |A|=s and |B|=t. The six residues imply t>0 and t<3^n. Full rank-four cosets and q points inside a rank-three slice of a partial coset attain the value at r=q. Apply this construction at size 3^n−t and complement B at r=81−q.

The 27-shift bound gives deficit at least q(27−q) if 27 selected shifts contain all shifts with loss below q. With at least 28 low-loss shifts, choose four independent ones and round to majority on their span. The capped edit-fiber profile charges both signs within the budget 4(q−1). A low-loss shift moving the rounding would have a mixed quotient orbit with occupancies 81−m,u,v after complementing if necessary. Its loss is at least 81−m−min(u,v). Loss below q forces m+min(u,v)≥60 and m+u+v≤84, so the three minority charges total at least 99. Thus every low-loss shift fixes the rounding and its loss splits between the edit signs.

For larger and smaller edit sizes x,y, divisibility of the rounded size gives x−y=q or 81−q. In the ordinary case the partition costs give y≤21. Use the corrected 27-shift overlap bound on both signs to obtain loss at least q(l−q) on the l selected low-loss shifts. In the wrapped case, a transverse low-loss shift through a largest edit fiber of size M forces its two orbit neighbors to have size at least M−q+1. Filter the size pairs using P₄₀ on both signs. The least marked costs are 89, 87 and 87 for q=20,21,22, exceeding all three budgets. Thus all low-loss shifts lie in the span. The omitted-overlap bound on the dominant edit sign then gives loss at least d(x)+(l−27)∑ min(z,27), where z runs over its fiber sizes and d(x)=(x mod 27)(27−x mod 27). Summing min(z,27) gives at least ceil(x/2). The bound is at least q(l−q) for all three q. Each remaining shift contributes at least q.

**Theorem 1.2 (The signed published expression).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo.problem_7_1_twenty_to_twenty_two`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo.problem_7_1_twenty_to_twenty_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Under the same hypotheses the greatest integer count is s(t−r)+r²−(81−s)max(0,r−27,2r−81), with r=t mod 81. The correction factor is zero at r=q and 81−2q at r=81−q, giving the cast of the attained natural maximum.

The published restriction s<3^(n−1) gives n≥4 from s≥28, and the published decomposition recovers r by reduction modulo 81. Johnson–Ravi Theorem 4.2 already gives the exact maxima in dimension four and at n=5, s=81, since s≥3^(n−1) there.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo.greatest_ordered_triple_count_twenty_to_twenty_two`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo.problem_7_1_twenty_to_twenty_two`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/CappedFiberProfile](CappedFiberProfile.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum](Maximum.md)
