# A uniform positive chart cap along finite Pell histories

## Abstract

The exact coefficient update represents the normalized matrix along a finite Pell history.

**Theorem 1.1 (Finite composition preserves the cap and represents the normalized payload).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/PellPrefixCap.native_cap_foldl`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/PellPrefixCap.native_cap_foldl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix one rational retention 0 < c ≤ 1 with (1 − c)/(1 + c) ≤ 3743/36257. Start with positive w, nonnegative z, and a positive chart with minus cap 137/10000. For every finite list of chronological comoving rows, the coefficient fold represents the matrix obtained by repeated pinching and normalized squaring. Its output has the same cap.

**Theorem 1.2 (The fixed Pell seed satisfies the cap along every finite history).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/PellPrefixCap.native_seed_foldl`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/PellPrefixCap.native_seed_foldl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same retention bound, start with the trace-one matrix given by the outer product of (2, 1, 1, −2) divided by 10. Every finite list of chronological comoving rows gives a normalized matrix represented by coefficients in the same positive chart with minus cap 137/10000.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/PellPrefixCap.native_cap_foldl`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/PellPrefixCap.native_seed_foldl`
- Dependency: [D5/S3/Quantum/AURICOmega/SheetBeat/PellRelativeMinusCap](PellRelativeMinusCap.md)
