# Guarded Pell folds and phase

## Abstract

A guarded identity cut preserves the order of the native Pell row fold.

**Theorem 1.1 (Projective fold through a guard).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/GuardedPellPhase.guarded_projectiveFold_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/GuardedPellPhase.guarded_projectiveFold_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the prefix have identity rational gate product and identity frame permutation. The physical fold first reaches the actual prefix block, then executes the literal guard rows and the chronological suffix rows. All rows share one retention. The remaining conjugation is the suffix gate product and the scale uses the full word length.

**Theorem 1.2 (Logarithmic phase at every row cut).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/GuardedPellPhase.log_phaseRatio_foldl_snoc`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/GuardedPellPhase.log_phaseRatio_foldl_snoc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start at the fixed Pell block and use a common retention in the interval (0,1]. Appending one row adds the logarithm of the exact row multiplier to the log of the phase ratio. The invariant block inequalities supply the domain conditions at every finite cut.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/GuardedPellPhase.guarded_projectiveFold_eq`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/GuardedPellPhase.log_phaseRatio_foldl_snoc`
- Dependency: [D5/S3/Quantum/AURICOmega/SheetBeat/GuardedChronologicalRows](GuardedChronologicalRows.md)
- Dependency: [D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicBlockTransport](PellLaboratoryDyadicBlockTransport.md)
