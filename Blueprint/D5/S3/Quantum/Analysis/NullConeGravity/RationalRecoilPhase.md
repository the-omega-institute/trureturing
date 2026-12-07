# The rational recoil phase bound

## Abstract

The largest chord distance of a rational recoil phase is attained and depends on parity.

**Theorem 1.1 (The largest rational recoil phase distance).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/RationalRecoilPhase.phase_distance_max`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/RationalRecoilPhase.phase_distance_max` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p and q be coprime integers with q positive. For an integer spectator label n, the phase angle is pi times p times 2n+1 divided by q. Its chord distance from one has maximum two if p and q have the same parity, and twice the cosine of pi divided by 2q otherwise.

Reducing the numerator modulo 2q expresses the distance by the cosine of the offset from the antipodal residue q. A parity mismatch forces an offset of magnitude at least one. A Bézout coefficient for p modulo q constructs a spectator label hitting q in the matching case and q minus one in the mismatching case.

The experiment uses this arithmetic result for the norm of one momentum shift under quadratic recoil. The formal statement concerns the individual rational phase distances and their exact maximum.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/RationalRecoilPhase.phase_distance_max`
