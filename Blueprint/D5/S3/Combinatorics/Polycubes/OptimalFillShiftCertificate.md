# The Least Width Shift and the First Stabilization Width

## Abstract

One positive period and a finite prefix determine the eventual shifts of optimal fill time.

**Theorem 1.1 (A finite criterion for an affine tail recurrence).**

$$\begin{aligned}0 < q \land (\forall w, K \le w \Rightarrow N\left(w+q\right)=N\left(w\right)+c) \Rightarrow\\(0 < p \land \operatorname{Divides}\left(p, q\right)\\\land (\forall r, \operatorname{Divides}\left(p, r\right) \Rightarrow \operatorname{Divides}\left(q, cr\right))\\\land (\forall r, b, a, 0 < r \land 0 < b \Rightarrow\\((\forall w, b \le w \Rightarrow N\left(w+r\right)=N\left(w\right)+a) \Leftrightarrow \operatorname{Divides}\left(p, r\right) \land B \le b \land qa=cr)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/OptimalFillShiftCertificate.affine_shift_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let N be a natural-valued sequence with a positive shift q and constant gain c from width K. Subtract c times the width from q times the value and extend one period from K to a cyclic word. The least positive preserving shift p can be found among 1 through q. Let B be one more than the last positive prefix width where the corrected value disagrees with the periodic extension, or one when they agree. For any positive step r and starting width b, an affine recurrence with natural gain a holds exactly when r is a multiple of p, b is at least B, and q a equals c r.

**Theorem 1.2 (Finite classification of shifts, gains and starting widths).**

$$\begin{aligned}k \le D \land \operatorname{FeasibleNonempty}\left(L, R, D\right) \Rightarrow\\\exists N, (\operatorname{LeastFeasibleTicks}\left(L, R, D, N\right) \land 0 < p \land \operatorname{Divides}\left(p, q\right)\\\land (\forall r, \operatorname{Divides}\left(p, r\right) \Rightarrow \operatorname{Divides}\left(q, cr\right))\\\land (\forall r, b, a, 0 < r \land 0 < b \Rightarrow\\((\forall w, b \le w \Rightarrow N\left(w+r\right)=N\left(w\right)+a) \Leftrightarrow \operatorname{Divides}\left(p, r\right) \land B \le b \land qa=cr)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/OptimalFillShiftCertificate.optimal_fill_shift_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the rectangular wall-free whole-block model with coarse margins L and R, reachable nearest distance D at least the number k of bilateral axes, and least attainable full tick N. Let M be the least common multiple of 1 through (k+1) factorial, set q=2M and K=3kM+1, and put c=N(K+q)-N(K). The corrected integer sequence is H(w)=q N(w)-c w.

Use H on the q widths starting at K as a cyclic word, aligned with those same widths, and let T be its extension to every positive width. Let p be the least positive shift preserving the word and B the first positive width past every disagreement of H and T. When there are no disagreements, B is one. This uses integer ticks through K+q.

Any eventual width shift r with gain a has q a=c r by comparing its iterations with those of q. An eventual r-shift is a rotation of the tail word. If the recurrence starts at width b, each width from b onward can be shifted into the tail without changing H, so H already agrees with T from b onward. Conversely this agreement and the rotation give the recurrence. The period of the cyclic word divides every preserving shift. Evaluating at K gives divisibility of c r by q for such a shift.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/OptimalFillShiftCertificate.affine_shift_certificate`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/OptimalFillShiftCertificate.optimal_fill_shift_certificate`
- Dependency: [D5/S3/Combinatorics/Polycubes/EffectiveFillPeriod](EffectiveFillPeriod.md)
