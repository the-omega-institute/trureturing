# Halving an interval until every window holds at most one occurrence

## Abstract

A window whose reported sum of peaks stays below 8/5 with its error holds at most one occurrence, and halving with given levels ends with a cover or a refused window.

The interval from 0 to w is cut into 2^d closed windows of equal length, numbered from zero, and in(y, d, k) says that the position y lies in the window k of level d. The peak of height h at the horizontal distance x has the value h^2/(h^2 + x^2). sum(d, k) adds the peaks of the n occurrences y(0), ..., y(n - 1) at the centre of the window k, with its length as the height.

rep(d, k) is a rational report and err(d, k) its error bound. run(m, d, k) accepts the window k of level d by the given test ok, or else halves it as long as one of the m levels remains and requires both halves to succeed. yes and no are its two answers. All positions are integers and w is not zero.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (A small report excludes two occurrences).**

$${(\forall d, k, \left(\operatorname{sum}\left(d, k\right) \le \operatorname{rep}\left(d, k\right) + \operatorname{err}\left(d, k\right) \land \operatorname{rep}\left(d, k\right) + \operatorname{err}\left(d, k\right) < \frac{8}{5}\right) \Rightarrow {(\forall i, j, \left(\left(\left(i < n \land j < n\right) \land \operatorname{in}\left(\operatorname{y}\left(i\right), d, k\right)\right) \land \operatorname{in}\left(\operatorname{y}\left(j\right), d, k\right)\right) \Rightarrow i = j)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/PeakWindowBisection.at_most_one_occurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Occurrences are counted by their number, so equal positions count separately. The report must be valid up to its error bound.

This is Omega.WindowBisection.atMostOne_of_report.

**Theorem 1.2 (The halving always ends with an answer).**

$${(\forall m, d, k, \left(\operatorname{run}\left(m, d, k\right) = yes \Rightarrow {(\forall y, \operatorname{in}\left(y, d, k\right) \Rightarrow {(\exists i, j, \left(\left(d \le i \land i \le d + m\right) \land \operatorname{ok}\left(i, j\right)\right) \land \operatorname{in}\left(y, i, j\right))})}\right) \land \left(\operatorname{run}\left(m, d, k\right) = no \Rightarrow {(\exists j, \left(\left(\neg {(\operatorname{ok}\left(d + m, j\right))}\right) \land 2^{m} \cdot k \le j\right) \land j < 2^{m} \cdot \left(k + 1\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/PeakWindowBisection.halving_ends_with_cover_or_refusal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The windows j with 2^m k <= j < 2^m (k + 1) of level d + m are those into which the window k of level d is cut. The answer no does not claim that a window holds a repeated position.

This is Omega.WindowBisection.certify_cases.

**Theorem 1.3 (A successful run excludes repetition).**

$$\left({(\forall d, k, \operatorname{sum}\left(d, k\right) \le \operatorname{rep}\left(d, k\right) + \operatorname{err}\left(d, k\right))} \land {(\forall d, k, \operatorname{ok}\left(d, k\right) \Rightarrow \operatorname{rep}\left(d, k\right) + \operatorname{err}\left(d, k\right) < \frac{8}{5})}\right) \Rightarrow {(\forall m, \operatorname{run}\left(m, 0, 0\right) = yes \Rightarrow {(\forall i, j, \left(\left(\left(i < n \land j < n\right) \land \operatorname{in}\left(\operatorname{y}\left(i\right), 0, 0\right)\right) \land \operatorname{y}\left(i\right) = \operatorname{y}\left(j\right)\right) \Rightarrow i = j)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/PeakWindowBisection.successful_run_excludes_repetition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The run starts with the whole interval, which is the window 0 of level 0.

This is Omega.WindowBisection.no_repetition_of_certify.

## References

- Truth anchor: `D5/S3/Analysis/PeakWindowBisection.at_most_one_occurrence`
- Truth anchor: `D5/S3/Analysis/PeakWindowBisection.halving_ends_with_cover_or_refusal`
- Truth anchor: `D5/S3/Analysis/PeakWindowBisection.successful_run_excludes_repetition`
