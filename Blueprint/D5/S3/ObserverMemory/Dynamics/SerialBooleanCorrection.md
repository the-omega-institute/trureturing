# Local correction of serial Boolean tables

## Abstract

In a pair of serial Boolean tables, access to the two old entries visited by a query allows an error-driven rule to learn with a sharp bound on row edits.

**Theorem 1.1 (A fixed subset leaves an error).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/SerialBooleanCorrection.fixed_subset_fails`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/SerialBooleanCorrection.fixed_subset_fails` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with constant hidden and output tables and a nonconstant target. Leave correct queries unchanged and flip a fixed subset of the two old visited rows at every error. After every finite query schedule, at least one input remains incorrect.

If a table is never changed, its initial constancy keeps the composed prediction constant. If both rows flip on a wrong query, either the old output table was constant and the queried input stays wrong, or the two output entries become equal and the prediction becomes constant.

**Theorem 1.2 (An exact potential balance bounds edits).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/SerialBooleanCorrection.edit_bound`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/SerialBooleanCorrection.edit_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use an arbitrary finite hidden carrier and a Boolean output table. On error the complement of the old observed output is the target bit. When the old hidden bit differs from that bit, change the hidden row. Otherwise change the output row addressed by the old hidden bit. Correct queries leave both tables unchanged.

Each edit decreases the sum of the hidden-table Hamming distance to the target and the output-table Hamming distance to identity by one. When all rows differ from those reference tables, both layers are complemented and their composition already agrees with the target. Thus every finite schedule on R hidden rows has at most R + 1 edits.

**Theorem 1.3 (Persistent error recurrence is sufficient and necessary).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/SerialBooleanCorrection.learns_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/SerialBooleanCorrection.learns_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The run is eventually constant at a state that predicts the target on every input exactly when each input that is wrong throughout any suffix is queried somewhere in that suffix.

The finite potential reaches a minimum along the actual schedule, after which no edit occurs. Any wrong input at that state would be persistently wrong. A further query at that input would lower the potential. A fully correct stable state itself rules out a persistently wrong input.

**Theorem 1.4 (The rule can require every edit in the bound).**

Lean statement: `D5/S3/ObserverMemory/Dynamics/SerialBooleanCorrection.edit_bound_attained`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Dynamics/SerialBooleanCorrection.edit_bound_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each finite nonempty hidden carrier, some target, initial state and schedule first attain a correct composition after R + 1 queries and R + 1 edits under this rule.

Use the constant true target and both tables initially false. Visit every hidden row once while the old output stays false. One repeat corrects the visited output row. When R = 1 the same two edits suffice and the first one still leaves an error.

## References

- Truth anchor: `D5/S3/ObserverMemory/Dynamics/SerialBooleanCorrection.edit_bound`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/SerialBooleanCorrection.edit_bound_attained`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/SerialBooleanCorrection.fixed_subset_fails`
- Truth anchor: `D5/S3/ObserverMemory/Dynamics/SerialBooleanCorrection.learns_iff`
