# Local digit compatibility in the auxiliary inert tree

## Abstract

Local digit compatibility in the auxiliary inert tree

**Theorem 1.1 (Even prefixes have a sharp upper digit bound).**

Lean statement: `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.even_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.even_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both the marked and unmarked fixed parent must be filled by whole conjugate pairs after placing the forced fixed children. The upper cutoff is exactly the number of free children.

**Theorem 1.2 (Odd prefixes have a sharp lower digit bound).**

Lean statement: `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.odd_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.odd_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The corresponding forced fixed child counts are q and q minus one. Both allocations exist exactly from digit q minus one upward.

**Theorem 1.3 (Two parity states decide all local allocations).**

Lean statement: `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.scan_correct`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.scan_correct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For q≥2, even M and radix M+q, the scan carries the prefix parity and decides the local feasibility conditions on the supplied digit list. The singleton case uses the separate marked-root condition. Constructing a finite tree from the local choices requires a further argument.

**Theorem 1.4 (Every unmarked fixed parent pays for an incompatible level).**

Lean statement: `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.trap_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.trap_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed parent either misses its level-one target or requires a child collision. The integer excess bound adds across all such parents. This is a conditional local model, not the existence of a Wall-Sun-Sun prime.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.even_prefix`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.odd_prefix`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.scan_correct`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.trap_sum`
