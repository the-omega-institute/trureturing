# Exact correction by complete teaching-sample rounds

## Abstract

A finite nonempty teaching sample characterizes correction in complete rounds toward any fixed nearest realization.

**Theorem 1.1 (Teaching is equivalent to universal finite-round correction).**

Lean statement: `D5/S3/Observer/Separation/TeachingSampleRounds.teaches_iff_round_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/TeachingSampleRounds.teaches_iff_round_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a realized target on a finite Boolean block product and a nonempty finite sample. Each round visits every sample point at least once and queries only points in the sample. From any starting table, fix any nearest realization of the target before the run. On each wrong answer, allow any legal old-address flip toward that realization, and leave correct answers idle.

The sample teaches the target among all realized functions exactly when every such run is correct on the whole domain by the end of d rounds and has made exactly d row edits there, where d is the initial nearest row distance. This includes d equal to zero. It is equivalent to requiring eventual correctness for every such run.

Each erroneous step spends one unit of the remaining distance. A round with no distance drop holds its state throughout, so its unchanged prediction agrees on every sampled point. If the sample teaches, this implies full correctness. Nearestness and the path cost lower bound then force the remaining distance to be zero. Otherwise each complete round decreases the remaining distance by at least one.

Conversely, if a realized function differs from the target while agreeing on the sample, start from any table realizing that function and fix a nearest target realization. Cycling through a finite enumeration of the nonempty sample admits a constant run, contradicting eventual full correctness.

## References

- Truth anchor: `D5/S3/Observer/Separation/TeachingSampleRounds.teaches_iff_round_correction`
- Dependency: [D5/S3/Observer/Separation/BooleanBlockTeacher](BooleanBlockTeacher.md)
- Dependency: [D5/S3/Observer/Separation/FixedBlockTeaching](FixedBlockTeaching.md)
