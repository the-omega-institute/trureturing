# Johnson–Ravi Problem 7.1 at residue distances two through nineteen modulo 81

## Abstract

The ordered triple maximum for 28 through 81 shifts at residue distances two through nineteen.

**Theorem 1.1 (The attained maximum).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Write r=t mod 81 and q=min(r,81−r). For 28≤s≤81, s<3^(n−1), 0<t<3^n, and 2≤q≤6, the greatest count is st−q(s−q). The count uses ordered triples (a,b,b′) in A × B × B with a+b=b′ and cardinalities s and t. Fill whole rank-four cosets and put q points in a rank-three subspace of one additional fiber. The chosen shifts contain that subspace, so all q² ordered pairs in the partial fiber contribute. At residues 81−q, take the complement, which preserves directional losses. For the upper bound, if at most 27 shifts have loss below q, extend them to a set of 27 shifts and apply the 27-shift bound. Every remaining shift costs at least q. For q≤5, the 27-shift bound excludes more than 27 low-loss shifts. If q=6 and more than 27 selected shifts have loss below six, choose four linearly independent shifts from among them. Their total basis loss is at most 20, so majority rounding in their rank-four span makes six one-sided edits. The surviving low-loss shifts stabilize the rounded set, and the ordered pairs of edited points bound the total saving by 36.

**Theorem 1.2 (The signed published expression).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Since 3³=27<s≤81=3⁴, the least power of three at least s is h=81. With N=3^n, the bound s<N/3 implies s<3^(n−1). The Euclidean remainder r satisfies 0<r<81 because q is at least two. For r=q the correction max(0,r−27,2r−81) vanishes. For r=81−q it equals 81−2q. In both cases the signed expression s(t−r)+r²−(81−s)max(0,r−27,2r−81) equals the cast of the attained natural-number maximum.

**Theorem 1.3 (The attained maximum at residue distances seven through twelve).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count_seven_to_twelve`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count_seven_to_twelve` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Write r=t mod 81 and q=min(r,81−r). For 28≤s≤81, s<3^(n−1), 0<t<3^n, and 7≤q≤12, the greatest count of ordered triples (a,b,b′) in A × B × B satisfying a+b=b′ is st−q(s−q), where A and B have sizes s and t. A rank-three subspace accommodates all q points of the partial fiber in the full-coset construction. Complementation gives attainment at the residues 81−q. If at most 27 selected shifts have loss below q, include them in a 27-element set of selected shifts and use the 27-shift bound. Otherwise let l be the number of shifts with loss below q and choose four independent ones. Their basis losses total at most 4(q−1). Rounding to the full or empty cosets of their span changes at most 4(q−1) points. The rounded size is divisible by 81, so the larger and smaller edit counts x and y satisfy x−y=q and x≤28≤l. For each low-loss shift the rounded loss is a multiple of 81 and is smaller than 81, so the shift stabilizes the rounded set. Its original loss is x+y minus the two overlaps of the edit sets with their translates. The sum of these overlaps over the low-loss shifts is at most x²+y² by counting ordered pairs separately in each edit set. Thus the total loss is at least q(s−l)+(x+y)l−x²−y². Since x²+y²=q²+2xy and l≥x, this gives the required loss q(s−q).

**Theorem 1.4 (The signed published expression at residue distances seven through twelve).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_seven_to_twelve`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_seven_to_twelve` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For 28≤s≤81, s<3^n/3, 0<t<3^n, t=81m+r, r<81, and 7≤min(r,81−r)≤12, the greatest integer count of the same ordered triples is s(t−r)+r²−(81−s)max(0,r−27,2r−81). The correction is zero at r=q and equals 81−2q at r=81−q. In both cases the expression equals the integer cast of the attained natural maximum.

**Theorem 1.5 (The attained maximum at residue distances thirteen through fifteen).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count_thirteen_to_fifteen`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count_thirteen_to_fifteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For 28≤s≤81, s<3^(n−1), t<3^n, and r=t mod 81 in {13,14,15,66,67,68}, the greatest count of ordered triples (a,b,b′) in A × B × B with a+b=b′ and |A|=s, |B|=t is st−q(s−q), where q=min(r,81−r). The residue bound implies t≥13. Attainment uses the rank-four full and partial coset construction and complementation. If at most 27 selected shifts have loss below q, extend them to a set of 27 shifts. The deficit on those shifts is at least q(27−q) because the residue modulo 27 is q or 27−q. Otherwise, choose four independent low-loss shifts and round to majority on their span's cosets. There are at most 56 total edits. The separate rank-four profile estimates cap the larger edit count x at 21, 24 or 28 for q=13, q=14 or q=15, respectively. The smaller count y satisfies x−y=q. Each low-loss shift stabilizes the rounded set because its original loss plus the edit count is at most 70. With l≥28 such shifts, the sum of their two edit overlaps is bounded by x²+y² through ordered-pair counting. The weighted correction gives total loss at least q(s−l)+(x+y)l−x²−y²≥q(s−q), since l≥x.

**Theorem 1.6 (The signed published expression at residue distances thirteen through fifteen).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_thirteen_to_fifteen`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_thirteen_to_fifteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For 28≤s≤81, s<3^n/3, t<3^n, t=81m+r, and 13≤q=min(r,81−r)≤15, the greatest integer count is s(t−r)+r²−(81−s)max(0,r−27,2r−81). The lower bound on q gives 13≤r≤68, so r is the Euclidean remainder and t≥r≥13. The correction is zero at r=q and equals 81−2q at r=81−q. In both cases the signed expression equals the integer cast of the attained natural maximum.

**Theorem 1.7 (The attained maximum at residue distances sixteen and seventeen).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count_sixteen_to_seventeen`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count_sixteen_to_seventeen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let r=t mod 81 and q=min(r,81−r). For 28≤s≤81, s<3^(n−1), t<3^n and q in {16,17}, the greatest count of ordered triples (a,b,b′) in A × B × B satisfying a+b=b′ is st−q(s−q), with |A|=s and |B|=t. Full cosets and one partial coset give attainment at r=q. Complementing the point set gives attainment at r=81−q. If at most 27 shifts have loss below q, choose 27 shifts containing them. Their total deficit is at least q(27−q). Otherwise, use four independent shifts of loss below q and let C be the majority rounding on cosets of their span. The total number of edits is at most 4(q−1), and each low-loss shift stabilizes C because its loss on C is a multiple of 81 and at most 5(q−1)≤80. The rounding theorem gives x=y+q for the larger and smaller edit counts. Deletions are larger when r=q, and insertions are larger when r=81−q. The arithmetic bounds give y≤14 for q=16 and y≤16 or y=18 for q=17. On l low-loss shifts the overlap of an edit set of size z is bounded by the smaller of z² and lz−(z mod 27)(27−z mod 27). The first bound counts ordered pairs. The second applies the 27-shift theorem to a subset of the low-loss shifts and bounds each other overlap by z. If l≥x, the sum of the two overlaps is at most x²+y²=q²+2xy≤q²+2ly. If l<x, a finite check over the arithmetic sizes with 28≤l≤34 gives the same bound using the two overlap caps. Thus the low-loss shifts contribute at least q(l−q) to the deficit, and the remaining shifts contribute at least q(s−l).

**Theorem 1.8 (The signed published expression at residue distances sixteen and seventeen).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_sixteen_to_seventeen`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_sixteen_to_seventeen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For 28≤s≤81, s<3^n/3, t<3^n, t=81m+r, and q=min(r,81−r) in {16,17}, the greatest integer count is s(t−r)+r²−(81−s)max(0,r−27,2r−81). The residue distance implies 16≤r≤65 and t≥16. The correction is zero at r=q and equals 81−2q at r=81−q, so both cases give the integer cast of st−q(s−q).

**Theorem 1.9 (The attained maximum at residue distances eighteen and nineteen).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count_eighteen_to_nineteen`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count_eighteen_to_nineteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let r=t mod 81 and q=min(r,81−r). For n≥4, 28≤s≤81, t≤3^n and q in {18,19}, the greatest count of ordered triples (a,b,b′) in A × B × B satisfying a+b=b′ is st−q(s−q), with |A|=s and |B|=t. The allowed residues are 18, 19, 62 and 63. They imply t≥18 and t<3^n, since 81 divides 3^n. Proposition 5.1 supplies attainment within the published range. The same construction applies throughout this theorem’s range. Put all s shifts in a rank-four subspace and include a rank-three subspace among them. At r=q, fill whole rank-four cosets and put q points in a rank-three slice of one partial coset, so all their ordered differences are selected shifts. At r=81−q, apply this construction at size 3^n−t and complement the point set. Lemma 4.4 and complementation give prior exact cases at t=q and t=3^n−q, and at t=81−q and t=3^n−81+q when s=81. At n=5 and s=28, the general upper bound st−s+1 in Proposition 5.2 and Theorem 5.3 gives 2745 and 2773 for t=99 and t=100. The exact counts are 2592 and 2629, respectively. If at most 27 shifts have loss below q, choose 27 shifts containing them. Their aggregate loss is at least q(27−q), and each remaining shift costs at least q. With l≥28 low-loss shifts, choose four independent ones. Majority rounding in their span costs at most 4(q−1) edits. The quotient-orbit comparison makes every low-loss shift stabilize the rounding. If the sorted edit sizes satisfy x=y+q, the two overlaps total at most q²+2ly. Use ordered-pair counting for l≥x and the corrected cap min(z²,lz−(z mod 27)(27−z mod 27)) for l<x. If x=y+81−q, the profile recurrence forces all low-loss shifts into the rank-four span. The dominant edit sign then costs at least 183+31(l−28), strictly more than q(l−q). Both cases give at least q(l−q) on the selected low-loss shifts. Each other shift adds at least q, so a maximizer with l≥28 has x=y+q for this rounding.

**Theorem 1.10 (The signed published expression at residue distances eighteen and nineteen).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_eighteen_to_nineteen`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_eighteen_to_nineteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For n≥4, 28≤s≤81, t≤3^n, r=t mod 81 and q=min(r,81−r) in {18,19}, the greatest integer count of the same ordered triples is s(t−r)+r²−(81−s)max(0,r−27,2r−81). The correction is zero at r=q and 81−2q at r=81−q, giving the integer cast of st−q(s−q). Problem 7.1 assumes s<3^n/3 and writes t=81m+r with 0<r<81 on this slice. The size bounds and that inequality imply n≥4, and Euclidean division recovers the displayed remainder. The theorem includes all these published instances and also applies in dimension four, where the published inequality would require s<27. It includes s=81 in dimension five as well. Johnson–Ravi Theorem 4.2 already gives the exact maxima in these two cases by its formula for 3^n/3≤s≤3^n (https://arxiv.org/html/2611.37848v1#S4.Thmtheorem2).

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count_eighteen_to_nineteen`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count_seven_to_twelve`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count_sixteen_to_seventeen`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.greatest_ordered_triple_count_thirteen_to_fifteen`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_eighteen_to_nineteen`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_seven_to_twelve`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_sixteen_to_seventeen`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_thirteen_to_fifteen`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/EighteenNineteen](EighteenNineteen.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTransverseCubeFibers](../JohnsonRaviTransverseCubeFibers.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds](../JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds.md)
