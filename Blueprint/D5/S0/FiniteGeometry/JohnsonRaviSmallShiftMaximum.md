# Johnson–Ravi's four- and five-shift maxima

## Abstract

The sharp ordered additive triple count for four or five shifts in a ternary vector space.

**Theorem 1.1 (The greatest attainable triple count).**

$$\forall n: \mathbb{N}, \forall s: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 3 \leq n \land 4 \leq s \land s \leq 5 \land t < 3^n \land r = \operatorname{mod}\left(t, 9\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = s \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, s (t - r) + r^2 - (9 - s) \times \max (0, r - 3, 2 \times r - 9)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.result` (`✓ std3`). ∎

*Resolves.* `Problems/johnson-ravi-problem-7-1-small-shift-maximum` (proved) by `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.result` and `D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum.result_eight` and `D5/S0/FiniteGeometry/JohnsonRaviEighteenShiftMaximum.result_eighteen` and `D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum.result_eleven` and `D5/S0/FiniteGeometry/JohnsonRaviFifteenShiftMaximum.result_fifteen` and `D5/S0/FiniteGeometry/JohnsonRaviFourteenShiftMaximum.result_fourteen` and `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/DistanceTwentySeven.problem_7_1` and `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1` and `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_eighteen_to_nineteen` and `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_seven_to_twelve` and `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_sixteen_to_seventeen` and `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_thirteen_to_fifteen` and `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFive.problem_7_1_twenty_five_unconditional` and `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFour.problem_7_1_twenty_four` and `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySix.problem_7_1_distance26` and `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThree.problem_7_1_twenty_three` and `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo.problem_7_1_twenty_to_twenty_two` and `D5/S0/FiniteGeometry/JohnsonRaviNineShiftMaximum.result_nine` and `D5/S0/FiniteGeometry/JohnsonRaviNineteenShiftMaximum.result_nineteen` and `D5/S0/FiniteGeometry/JohnsonRaviSevenShiftMaximum.result_seven` and `D5/S0/FiniteGeometry/JohnsonRaviSeventeenShiftMaximum.result_seventeen` and `D5/S0/FiniteGeometry/JohnsonRaviSixShiftMaximum.result_six` and `D5/S0/FiniteGeometry/JohnsonRaviSixteenShiftMaximum.result_sixteen` and `D5/S0/FiniteGeometry/JohnsonRaviTenShiftMaximum.result_ten_all` and `D5/S0/FiniteGeometry/JohnsonRaviThirteenShiftMaximum.result_thirteen` and `D5/S0/FiniteGeometry/JohnsonRaviTwelveShiftMaximum.result_twelve` and `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Maximum.problem_7_1_24_to_27` and `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneShiftMaximum.result_twentyone` and `D5/S0/FiniteGeometry/JohnsonRaviTwentyShiftMaximum.result_twenty` and `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentythree` and `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentytwo`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.result","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum.result_eight","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviEighteenShiftMaximum.result_eighteen","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviElevenShiftMaximum.result_eleven","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviFifteenShiftMaximum.result_fifteen","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviFourteenShiftMaximum.result_fourteen","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviLowResidues/DistanceTwentySeven.problem_7_1","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_eighteen_to_nineteen","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_seven_to_twelve","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_sixteen_to_seventeen","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum.problem_7_1_thirteen_to_fifteen","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFive.problem_7_1_twenty_five_unconditional","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFour.problem_7_1_twenty_four","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySix.problem_7_1_distance26","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThree.problem_7_1_twenty_three","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyToTwentyTwo.problem_7_1_twenty_to_twenty_two","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviNineShiftMaximum.result_nine","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviNineteenShiftMaximum.result_nineteen","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviSevenShiftMaximum.result_seven","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviSeventeenShiftMaximum.result_seventeen","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviSixShiftMaximum.result_six","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviSixteenShiftMaximum.result_sixteen","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviTenShiftMaximum.result_ten_all","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviThirteenShiftMaximum.result_thirteen","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviTwelveShiftMaximum.result_twelve","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Maximum.problem_7_1_24_to_27","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviTwentyOneShiftMaximum.result_twentyone","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviTwentyShiftMaximum.result_twenty","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentythree","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"johnson-ravi-problem-7-1-small-shift-maximum","declaration_gid":"D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentytwo","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For every n at least three, s equal to four or five, and natural t < 3^n, the theorem gives the greatest element of the set of literal ordered triple counts obtained from subsets A and B of F_3^n with cardinalities s and t. CountTriples counts ordered triples (a,b,b') in A times B times B with a+b=b'.

Write r for t modulo nine. The greatest attainable count is s(t-r)+r^2 less the product of 9-s and the maximum of 0, r-3 and 2r-9. The IsGreatest assertion includes both an attaining pair of sets and the upper bound for every admissible pair.

For fixed B, the shift score c(a) is the cardinality of B intersected with B-a. The zero shift is largest and opposite shifts have equal score. Thus a maximizing four-shift set uses 0,u,-u,v, while a maximizing five-shift set also uses -v. The two directions preserve the affine cosets of their nine-point span.

The finite nine-point calculation assigns each occupancy m its exact deficit D_s(m). The two-direction line counts give the rows D_4 and D_5, complementation gives symmetry, and residue subadditivity combines cosets. The resulting upper bound is attained by filling complete cosets and one extremal partial coset. Proposition 5.1 and Remarks 5.4–5.5 supply the earlier lower construction and established residue cases. The plane bound gives exact values at residues two, four, five and seven for both sizes beyond the small and complementary endpoints.

The signed endpoints at residue distances sixteen through twenty-six modulo 81 give the published maximum for 28≤s≤81, s<3^n/3 and t<3^n. This range requires n≥5 and, at s=81, n≥6. The residue conditions imply t≥16. At distances twenty through twenty-five, the attained formula also holds for 27≤s≤81 and s,t≤3^n. At distance twenty-seven the signed result covers s=29 and s=30 whenever t<3^n.

**Definition 1.2 (Assembling prescribed fibers).**

$$\operatorname{assembleProductFibers}\left(e, S\right) = \{x \in M \mid {e(x)}_{1} \in S({e(x)}_{2})\}$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.assembleProductFibers` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let M, P and C be additive commutative groups, with M finite and equality on P decidable. For an additive equivalence e from M to P × C and any family S of finite subsets of P indexed by C, the displayed subset of M is the assembly.

**Theorem 1.3 (Recovering a prescribed fiber).**

$$\operatorname{productFiber}\left(e, \operatorname{assembleProductFibers}\left(e, S\right), c\right) = S(c)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.productFiber_assembleProductFibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let M, P and C be additive commutative groups with M and P finite and equality on P decidable. For every additive equivalence e from M to P × C, every family S of finite subsets of P indexed by C and every c in C, the pulled-back fiber of the assembly at c equals S(c).

**Theorem 1.4 (Summing scores over full and residual fibers).**

$$\sum_{{c \in Y}} w(S(c)) = \operatorname{card}\left(T\right) \cdot w(X) + w(R)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.sum_full_and_partial_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let X and Y be finite types with equality on Y decidable, T a finite subset of Y, z an element of Y outside T, and R a finite subset of X. For every natural-valued score w on finite subsets of X with w(empty) = 0, let S(c) be all of X for c in T, R for c = z, and empty otherwise. The sum ranges over Y.

**Definition 1.5 (Lifting a shift with zero complementary coordinate).**

$$\operatorname{liftProductShift}\left(e\right)(d) = e^{-1}(d,0)$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.liftProductShift` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let M, P and C be additive commutative groups and e an additive equivalence from M to P × C. The rule sends each d in P to an element of M and defines an embedding of P into M.

**Theorem 1.6 (Summing lifted shift-triple counts).**

$$\operatorname{shiftTripleCount}\left(\operatorname{map}\left(\operatorname{liftProductShift}\left(e\right), D\right), B\right) = \sum_{{c \in C}} \operatorname{shiftTripleCount}\left(D, \operatorname{productFiber}\left(e, B, c\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.shiftTripleCount_liftProductShift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let M, P and C be additive commutative groups with P and C finite and equality on M and P decidable. For every additive equivalence e from M to P × C and finite subsets D of P and B of M, map D into M by liftProductShift. The ordered triple count then sums over all c in C, using the pullback of B along p ↦ e⁻¹(p,c) in each summand.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.assembleProductFibers`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.liftProductShift`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.productFiber_assembleProductFibers`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.result`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.shiftTripleCount_liftProductShift`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.sum_full_and_partial_fibers`
