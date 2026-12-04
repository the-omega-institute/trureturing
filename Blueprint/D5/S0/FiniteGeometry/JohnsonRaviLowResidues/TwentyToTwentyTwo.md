# Johnson–Ravi Problem 7.1 at residue distances twenty through twenty-two

## Abstract

Attained ordered triple maxima at residue distances twenty through twenty-two modulo 81.

**Theorem 1.1 (The attained natural maximum).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo.greatest_ordered_triple_count_twenty_to_twenty_two`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo.greatest_ordered_triple_count_twenty_to_twenty_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let r=t mod 81 and q=min(r,81−r). For 27≤s≤81, s,t≤3^n and q in {20,21,22}, the greatest count of ordered triples (a,b,b′) in A × B × B satisfying a+b=b′ is st−q(s−q), with |A|=s and |B|=t. For s≥28, feasibility forces n≥4. For s=27 and n≥4, the 27-shift maximum gives the same value by the residue identity modulo 27. For n=3, s=27 and t=q. The whole shift group counts all t² pairs. For s≥28, full rank-four cosets and q points inside a rank-three slice of a partial coset attain the value at r=q. Apply this construction at size 3^n−t and complement B at r=81−q.

The upper bound for actual sets uses |A|≥27. Any 27 selected shifts have deficit at least q(27−q). If at most 27 shifts have loss below q, extend them to such a subset and charge the rest at least q each. With at least 28 low-loss shifts, choose four independent ones and round to majority on their span. The whole edit size and the capped profile charges are each at most the sum of the four basis losses, which is at most 4(q−1). A low-loss shift moving the rounding would have a mixed quotient orbit with occupancies 81−m,u,v after complementing if necessary. Its loss is at least 81−m−min(u,v). Loss below q forces m+min(u,v)≥60 and m+u+v≤84, so the three minority charges total at least 99. Thus every low-loss shift fixes the rounding and its loss splits between the edit signs.

Let x≥y be the two edit sizes. The rounded size is divisible by 81, so the signed size difference is congruent to t modulo 81. With x+y≤4(q−1)≤84 and q in {20,21,22}, the only possible absolute differences are q and 81−q. In the ordinary case the partition costs give y≤21. Use the corrected 27-shift overlap bound on both signs to obtain loss at least q(l−q) on the l selected low-loss shifts, with strict inequality if y>0. In the wrapped case, a transverse low-loss shift through a largest edit fiber of size M forces its two orbit neighbors to have size at least M−q+1. Filter the size pairs using P₄₀ on both signs. The least marked costs are 89, 87 and 87 for q=20,21,22, exceeding all three budgets. Thus all low-loss shifts lie in the span. The omitted-overlap bound on the dominant edit sign then gives loss at least d(x)+(l−27)∑ min(z,27), where z runs over its fiber sizes and d(x)=(x mod 27)(27−x mod 27). Summing min(z,27) gives at least ceil(x/2). At l=28, the surpluses over q(l−q) are at least 11, 9 and 8. The surplus is nondecreasing with l. At equality with at least 28 low-loss shifts, the rounding therefore has q removals at r=q or q additions at r=81−q, with no edits of the other sign. Every difference of two edits belongs to the low-loss set and each selected shift outside it loses exactly q.

**Theorem 1.2 (The signed published expression).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo.problem_7_1_twenty_to_twenty_two`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo.problem_7_1_twenty_to_twenty_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Under the same hypotheses the greatest integer count is s(t−r)+r²−(81−s)max(0,r−27,2r−81), with r=t mod 81. The correction factor is zero at r=q and 81−2q at r=81−q, giving the cast of the attained natural maximum.

The published 81-point slice has 28≤s≤81 and s<3^(n−1), so n≥5 and at s=81, n≥6. The published decomposition recovers r by reduction modulo 81. Johnson–Ravi Proposition 5.1 supplies attainment throughout that slice. Lemma 4.4 and complementation give exact maxima at t=q and t=3^n−q, and also at t=81−q and t=3^n−81+q when s=81. Outside the published 81-point slice, Theorem 4.2 already covers n=4 with 28≤s≤81 and (n,s)=(5,81). The uniform attainment range stops at s=81. At (n,s,t)=(5,82,61) the proposed formula gives 3762 and all counts are at most t²=3721.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo.greatest_ordered_triple_count_twenty_to_twenty_two`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo.problem_7_1_twenty_to_twenty_two`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/CappedFiberProfile](CappedFiberProfile.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum](Maximum.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Maximum](../JohnsonRaviTwentyFourToTwentySeven/Maximum.md)
