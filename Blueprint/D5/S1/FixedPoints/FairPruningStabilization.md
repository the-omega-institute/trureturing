# Fair pruning on finite sets

## Abstract

Fair pruning reaches the greatest common fixed subset with sharp call bounds.

Quantum Geometry §24.1 treats one repeated deletion rule without assuming monotonicity. In the scheduled model, call n applies its indexed rule to the state after n calls. Different labels may carry the same rule.

**Theorem 1.1 (Fair pruning reaches the greatest common fixed subset).**

Lean statement: `D5/S1/FixedPoints/FairPruningStabilization.fair_stabilizes_at_core`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/FairPruningStabilization.fair_stabilizes_at_core` (`✓ std3`). ∎

*Citation.* Krzysztof R. Apt (1999). *The Essence of Constraint Propagation*. DOI: [10.1016/S0304-3975(99)00032-8](https://doi.org/10.1016/S0304-3975(99)00032-8). URL: <https://ir.cwi.nl/pub/17342/17342A.pdf>.

*Commentary.*

For a finite ambient set, assume each rule preserves inclusion and only deletes elements, and every label is called arbitrarily late. The union C of all common fixed subsets of the initial set is itself their greatest member. Every state from some finite time onward equals C.

Monotonicity preserves each common fixed subset under every call and makes their union fixed by every rule. The descending states have a constant tail, and fairness makes that tail common fixed. C is nonempty exactly when the initial set contains a nonempty common fixed subset. Because the empty initial set gives the empty core, all initial sets have the same core exactly when there is no nonempty common fixed set. Apt's Section 2.1, Theorem 7 and Corollary 8, give the qualitative stabilization under reverse inclusion.

**Theorem 1.2 (A sharp upper bound on calls).**

Lean statement: `D5/S1/FixedPoints/FairPruningStabilization.bounded_stabilizes_by`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/FairPruningStabilization.bounded_stabilizes_by` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let d count the initial elements outside C. Assume that each half-open window of B calls uses all m indexed labels. A window beginning before arrival at C strictly decreases the state. Indeed equal endpoints would make every intermediate state constant while all rules act. There are at most d strict decreases, so C holds at all times from B times d onward. With one rule, each single call is such a window and the bound is d. If d is zero, the initial state already equals C.

**Theorem 1.3 (Feasible windows).**

Lean statement: `D5/S1/FixedPoints/FairPruningStabilization.bounded_schedule_exists_iff`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/FairPruningStabilization.bounded_schedule_exists_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m positive, a B-bounded schedule exists exactly when m is at most B. The first window must have a distinct call for every label. Conversely, a periodic word of length B containing every label meets each label in every sliding window. In particular B equal to one allows just one label.

**Theorem 1.4 (Schedules attaining the bound).**

Lean statement: `D5/S1/FixedPoints/FairPruningStabilization.sharp_stabilization_witness`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/FairPruningStabilization.sharp_stabilization_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive m at most B and every d, start with the full set of d ordered elements. One rule keeps an element exactly when it belongs to the state and has a larger companion there. The other labels act by identity. The active rule deletes the largest element from each nonempty state. In the multiple-label schedule it is called last in each period of length B, yielding effective calls at state times B, 2B and so on through B times d. With one label it acts on every call. The core is empty and the state equals it exactly from the stated time.

**Theorem 1.5 (Fairness alone allows arbitrary delay).**

Lean statement: `D5/S1/FixedPoints/FairPruningStabilization.fair_delay_unbounded`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/FairPruningStabilization.fair_delay_unbounded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every label count of at least two and every prescribed time, a fair schedule on a one-element ambient set can leave its single eventual deletion pending at that time.

## References

- Truth anchor: `D5/S1/FixedPoints/FairPruningStabilization.bounded_schedule_exists_iff`
- Truth anchor: `D5/S1/FixedPoints/FairPruningStabilization.bounded_stabilizes_by`
- Truth anchor: `D5/S1/FixedPoints/FairPruningStabilization.fair_delay_unbounded`
- Truth anchor: `D5/S1/FixedPoints/FairPruningStabilization.fair_stabilizes_at_core`
- Truth anchor: `D5/S1/FixedPoints/FairPruningStabilization.sharp_stabilization_witness`
