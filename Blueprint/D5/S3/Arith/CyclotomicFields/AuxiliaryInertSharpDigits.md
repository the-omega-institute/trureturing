# Local digit compatibility in the auxiliary inert tree

## Abstract

Local digit compatibility in the auxiliary inert tree

**Theorem 1.1 (Even prefixes have a sharp upper digit bound).**

Lean statement: `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.even_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.even_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With even M, both fixed-parent allocations exist exactly when the digit r is at most M.

**Theorem 1.2 (Odd prefixes have a sharp lower digit bound).**

Lean statement: `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.odd_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.odd_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For even M, q≥1 and a legal digit r<M+q, the two forced fixed-child counts are q and q−1. Both allocations exist exactly when r≥q−1.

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

For even M and each bin with even occupancy k and nonnegative child-collision cost c, assume c=0 implies k≤M. The summed integer excess is then at least twice the number of bins.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.even_prefix`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.odd_prefix`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.scan_correct`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.trap_sum`
