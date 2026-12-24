# The fixed-set clause of Marchwicki's Question 4.8

## Abstract

An exact ordered-prefix criterion characterizes every positive power whose indexed achievement sum contains a centre interval.

The third clause of Question 4.8 in arXiv:2612.25562v1 asks which positive Minkowski powers of a fixed central Cantor set contain an interval around their centre. Section 1.3 represents such a set as the achievement set of a positive strictly fast-convergent series of total one. The criterion below applies to every nonnegative series with HasSum a 1.

The indexedSum(a,p) consists of sums of p independently chosen convergent subseries of a, with each subseries indexed by an arbitrary subset of the natural numbers. Equivalently its values come from count streams taking values 0 through p. The finite set prefixValues(a,p,n) contains their weighted sums at indices strictly below n. Its use of a Finset identifies duplicate prefix values. The empty prefix has value zero. The function remaining(a,n) is one minus the sum of the first n terms, which equals the remaining series mass.

**Theorem 1.1 (Intersection of closed prefix covers).**

$$\begin{aligned}\forall (a: \mathbb{N} \to \mathbb{R}), \operatorname{HasSum}\left(a, 1\right) \Rightarrow (\forall (i: \mathbb{N}), 0 \le \operatorname{a}\left(i\right)) \Rightarrow \forall (p: \mathbb{N}), \operatorname{indexedSum}\left(a, p\right)=\\\operatorname{iInter}\left((n: \mathbb{N}) \mapsto \operatorname{intervalCover}\left(\operatorname{prefixValues}\left(a, p, n\right), p \cdot \operatorname{remaining}\left(a, n\right)\right)\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/MarchwickiCentrePrefix.minkowski_eq_iInter_prefixCover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jacek Marchwicki (2026). *Sum of two central Cantor sets which is a Cantorval with no interval in the middle*. URL: <https://arxiv.org/abs/2612.25562v1>.

*Commentary.*

The intervalCover(s,r) is the union over all u in s of the closed intervals from u to u+r. Splitting a convergent count stream at n gives one prefix and a remainder between zero and p times remaining(a,n). Conversely each prefix value is itself realized in the actual sum by setting all subsequent counts to zero.

The count-stream space is compact as a product of finite discrete spaces. Summable domination by the sequence p times a gives continuity of its sum map. The actual indexed sum is its compact image. A point in every finite cover lies within the remaining interval length of an actual prefix value. That length tends to zero, so closedness gives membership in the actual sum.

**Theorem 1.2 (Exact criterion for a finite union of closed equal-length intervals).**

$$\begin{aligned}\forall (s: \operatorname{Finset}\left(\mathbb{R}\right)), \forall (r: \mathbb{R}), \forall (b: \mathbb{R}), \forall (l: \mathbb{R}), \forall (h: \mathbb{R}), \\0 \le r \Rightarrow 0 \in s \Rightarrow b \in s \Rightarrow \\0 \le l \Rightarrow l < h \Rightarrow h \le b + r \Rightarrow \\\operatorname{Icc}\left(l, h\right) \subseteq \operatorname{intervalCover}\left(s, r\right) \Leftrightarrow \\\forall (u: \mathbb{R}), \forall (v: \mathbb{R}), \operatorname{Consecutive}\left(s, u, v\right) \Rightarrow r < v - u \Rightarrow l < v \Rightarrow h \le u + r\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/MarchwickiCentrePrefix.finite_gap_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Consecutive(s,u,v) means u and v both occur in s, u is strictly below v, and no value of s lies strictly between them. If r is strictly smaller than v-u, the open gap between u+r and v is uncovered. That gap meets the nondegenerate closed interval from l to h exactly when v exceeds l and u+r is strictly below h.

Conversely for an uncovered x in the proposed interval, take the largest prefix value at most x and the least prefix value strictly above x. The given endpoints guarantee these exist. They are consecutive, and x is strictly between the left interval's right endpoint and the right prefix value. This contradicts the gap condition. Equality of the two interval endpoints at a touching pair produces no gap, and equality of u+r with h permits coverage at the endpoint.

**Theorem 1.3 (Exact fixed positive radius).**

$$\begin{aligned}\forall (a: \mathbb{N} \to \mathbb{R}), \operatorname{HasSum}\left(a, 1\right) \Rightarrow (\forall (i: \mathbb{N}), 0 \le \operatorname{a}\left(i\right)) \Rightarrow \forall (p: \mathbb{N}), \forall (delta: \mathbb{R}), \\0 < delta \Rightarrow delta \le \frac{p}{2} \Rightarrow \\\operatorname{Icc}\left(\frac{p}{2} - delta, \frac{p}{2} + delta\right) \subseteq \operatorname{indexedSum}\left(a, p\right) \Leftrightarrow \\\forall (n: \mathbb{N}), \forall (u: \mathbb{R}), \forall (v: \mathbb{R}), \operatorname{Consecutive}\left(\operatorname{prefixValues}\left(a, p, n\right), u, v\right) \Rightarrow p \cdot \operatorname{remaining}\left(a, n\right) < v - u \Rightarrow \frac{p}{2} < v \Rightarrow \frac{p}{2} + delta \le u + p \cdot \operatorname{remaining}\left(a, n\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/MarchwickiCentrePrefix.centre_interval_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jacek Marchwicki (2026). *Sum of two central Cantor sets which is a Cantorval with no interval in the middle*. URL: <https://arxiv.org/abs/2612.25562v1>.

*Commentary.*

The prefix endpoints zero and p times the sum of the first n terms are available at every n. Complementing each digit count j to p-j maps a prefix value to the opposite prefix. Consequently the finite cover is invariant under reflection x to p-x.

The finite-gap equivalence applies to the right half of the proposed centre interval. Reflection gives the left half, and intersecting the covers gives the actual indexed sum. The condition applies at n=0 as well, where the sole prefix zero gives the whole interval from zero to p.

**Theorem 1.4 (Uniform positive margin characterizes the centre interior).**

$$\begin{aligned}\forall (a: \mathbb{N} \to \mathbb{R}), \operatorname{HasSum}\left(a, 1\right) \Rightarrow (\forall (i: \mathbb{N}), 0 \le \operatorname{a}\left(i\right)) \Rightarrow \forall (p: \mathbb{N}), 0 < p \Rightarrow \\\frac{p}{2} \in \operatorname{interior}\left(\operatorname{indexedSum}\left(a, p\right)\right) \Leftrightarrow \exists (delta: \mathbb{R}), 0 < delta \land delta \le \frac{p}{2} \land (\\\forall (n: \mathbb{N}), \forall (u: \mathbb{R}), \forall (v: \mathbb{R}), \operatorname{Consecutive}\left(\operatorname{prefixValues}\left(a, p, n\right), u, v\right) \Rightarrow p \cdot \operatorname{remaining}\left(a, n\right) < v - u \Rightarrow \frac{p}{2} < v \Rightarrow \frac{p}{2} + delta \le u + p \cdot \operatorname{remaining}\left(a, n\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/MarchwickiCentrePrefix.centre_interior_iff` (`✓ std3`). ∎

*Resolves.* `Problems/marchwicki-2026-question-4-8-fixed-set` (proved) by `D5/S3/Topology/Measures/MarchwickiCentrePrefix.centre_interior_iff`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"marchwicki-2026-question-4-8-fixed-set","declaration_gid":"D5/S3/Topology/Measures/MarchwickiCentrePrefix.centre_interior_iff","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jacek Marchwicki (2026). *Sum of two central Cantor sets which is a Cantorval with no interval in the middle*. URL: <https://arxiv.org/abs/2612.25562v1>.

*Commentary.*

An interior neighbourhood contains a symmetric closed interval of some positive radius at most p/2. Conversely such an interval makes its centre interior. The radius in the criterion precedes the universal quantifier over n, so the identical positive margin must hold at every finite depth.

Only finite prefix values and the remaining mass enter each depth's test. The criterion quantifies over every depth for a general real sequence. Finite termination would require additional hypotheses or information about the sequence.

**Theorem 1.5 (The fixed set of successful powers).**

$$\begin{aligned}\forall (a: \mathbb{N} \to \mathbb{R}), \operatorname{HasSum}\left(a, 1\right) \Rightarrow (\forall (i: \mathbb{N}), 0 \le \operatorname{a}\left(i\right)) \Rightarrow \\(\forall (p: \mathbb{N}), 0 < p \Rightarrow \neg (\frac{p}{2} \in \operatorname{interior}\left(\operatorname{indexedSum}\left(a, p\right)\right))) \lor (\\\exists (e: \mathbb{N}) (o: \mathbb{N}), 0 < e \land \operatorname{mod}\left(e, 2\right) = 0 \land 0 < o \land \operatorname{mod}\left(o, 2\right) = 1 \land (\\\forall (p: \mathbb{N}), 0 < p \Rightarrow (\frac{p}{2} \in \operatorname{interior}\left(\operatorname{indexedSum}\left(a, p\right)\right) \Leftrightarrow (\operatorname{mod}\left(p, 2\right) = 0 \land e \le p) \lor (\operatorname{mod}\left(p, 2\right) = 1 \land o \le p))))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/MarchwickiCentrePrefix.centre_powers_empty_or_parity_tails` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jacek Marchwicki (2026). *Sum of two central Cantor sets which is a Cantorval with no interval in the middle*. URL: <https://arxiv.org/abs/2612.25562v1>.

*Commentary.*

Remark 4.4(1) gives persistence when the power increases by two. Adding the value one from the twofold sum translates an existing centre interval by one. Repetition then gives every subsequent power of the same parity.

If any power p has a centre interval of radius delta, multiplying every count by a positive integer m places the interval scaled by m inside the mp-fold sum. Choose m even and large enough that m times delta exceeds one half. The mp-fold sum then has a centre interval and adding zero from the original achievement set gives a centre interval in the odd power mp+1. Both parity classes therefore have least successful powers whenever any power succeeds. The uniform prefix criterion selects those powers for the given sequence.

## References

- Truth anchor: `D5/S3/Topology/Measures/MarchwickiCentrePrefix.centre_interior_iff`
- Truth anchor: `D5/S3/Topology/Measures/MarchwickiCentrePrefix.centre_interval_iff`
- Truth anchor: `D5/S3/Topology/Measures/MarchwickiCentrePrefix.centre_powers_empty_or_parity_tails`
- Truth anchor: `D5/S3/Topology/Measures/MarchwickiCentrePrefix.finite_gap_iff`
- Truth anchor: `D5/S3/Topology/Measures/MarchwickiCentrePrefix.minkowski_eq_iInter_prefixCover`
