# Local Argmax Rigidity for Linear Scores

## Abstract

Linear scores are determined up to a common offset and scale by local tests at unique coordinate maxima.

The coordinate type I is finite, and e injects the labels into I. The coordinates outside the image of e are allowed to vary too. Every test uses the same nonempty open scalar interval. The related global square-matrix classification is discussed by Kirscher et al., arXiv:2607.01902v2, Appendix A.2. A designated input must strictly beat every other coordinate, including coordinates without a label.

The nonempty interval makes every label testable. An empty interval makes the tests vacuous even for a negative diagonal increment. At least two labels are needed to interpret a positive increment as a nonconstant family of columns. With no labels the tests are vacuous. With a single label any increment can be absorbed into the baseline. The injection gives different designated coordinates to different labels. If two labels share one designated coordinate, both can have the same strict input-winner test, requiring contradictory strict output inequalities.

**Definition 1.1 (Linear score).**

Lean statement: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.score`

*Formalization.* `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.score` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the coordinate weights times the entries of the selected column.

**Definition 1.2 (Local input test).**

Lean statement: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.Winner`

*Formalization.* `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.Winner` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All weights lie in the interval, and the designated coordinate of the label is the unique maximum.

**Definition 1.3 (Weak preservation).**

Lean statement: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.Weak`

*Formalization.* `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.Weak` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each tested input winner is a score maximizer.

**Definition 1.4 (Strict preservation).**

Lean statement: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.Strict`

*Formalization.* `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.Strict` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each tested input winner is the unique score maximizer.

**Definition 1.5 (Common-offset form).**

Lean statement: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.Form`

*Formalization.* `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.Form` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each column consists of the same baseline vector plus the shared increment at its own designated coordinate.

**Theorem 1.6 (Score differences).**

Lean statement: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.score_difference`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.score_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the common-offset form, on every real weight vector the difference of two scores is the increment times the corresponding coordinate difference. A positive increment preserves the entire comparison and all ties.

Expand each finite sum. The baseline term is common to both labels, and the remaining term is the increment times the designated coordinate.

**Theorem 1.7 (Rigidity under weak preservation).**

Lean statement: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.weak_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.weak_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Weak preservation on the given interval holds exactly for the common-offset form with a nonnegative increment.

Increase either tied maximal coordinate by a positive perturbation and use the weak comparison for that winner. Taking the perturbation to zero gives equality of the two scores at the tie. Starting at a common interior value, decrease any third coordinate, or increase the two tied coordinates together. The first test gives zero on that third row of the column difference. The second gives opposite coefficients on the two designated rows. A strict input winner makes the increment nonnegative. The pairwise identities give one baseline and a single increment across all columns. Conversely the score-difference identity gives the weak comparisons.

**Theorem 1.8 (Exact strict preservation).**

Lean statement: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.strict_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.strict_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Strict preservation on the interval holds exactly for the common-offset form with a positive increment.

For at least two labels, a strict comparison excludes zero scale in the weak classification. The score-difference identity then proves all strict comparisons from positive scale.

**Theorem 1.9 (Weak preservation with distinct columns).**

Lean statement: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.weak_nonconstant_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.weak_nonconstant_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For at least two labels, weak preservation with at least one differing entry across columns holds exactly for the common-offset form with a positive increment.

In the weak classification the zero increment gives all columns equal. A positive increment changes the designated row between any two distinct labels.

**Theorem 1.10 (Fixed least-label selection).**

Lean statement: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.priority_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.priority_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any fixed linear order of the labels, choosing the least score maximizer gives the tested input winner exactly for the common-offset form with a positive increment.

The selection criterion gives a weak maximum and excludes any smaller label with an equal score. When all columns agree, applying the criterion to tests won by two distinct labels would require each to precede the other. A positive increment makes every tested winner strict, so the same selection criterion follows.

## References

- Truth anchor: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.Form`
- Truth anchor: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.Strict`
- Truth anchor: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.Weak`
- Truth anchor: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.Winner`
- Truth anchor: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.priority_iff`
- Truth anchor: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.score`
- Truth anchor: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.score_difference`
- Truth anchor: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.strict_iff`
- Truth anchor: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.weak_iff`
- Truth anchor: `D5/S3/ConceptDynamics/DecisionValueScale/LocalArgmaxRigidity.weak_nonconstant_iff`
