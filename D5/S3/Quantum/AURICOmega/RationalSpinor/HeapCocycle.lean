/- GID: D5/S3/Quantum/AURICOmega/RationalSpinor/HeapCocycle
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalSpinor/HeapCocycle
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The left factors of rational unit quaternions compose with an exact signed cancellation of the middle point. -/

module
prelude
public import OmegaMath.Ternion.Heap.Spinor

/-! Composition of the left factors `q p̄` between rational unit quaternions.

The theorem applies a proof from `Omega.PythSpinor` of OmegaMath. A `PythSpinor` is an integer
quaternion with a positive integer radius whose square is the squared norm, so it represents a unit
quaternion. `PythSpinor.Equivalent` is equality of the represented quaternions, sign included.
-/

namespace D5.S3.Quantum.AURICOmega.RationalSpinor.HeapCocycle

open Omega

/-- For rational unit quaternions `p`, `q` and `t`, the factor `t q̄` from `q` to `t` times the
factor `q p̄` from `p` to `q` is the factor `t p̄` from `p` to `t`. -/
public theorem left_factor_cocycle (p q t : PythSpinor) :
    PythSpinor.Equivalent ((t.mul q.conj).mul (q.mul p.conj)) (t.mul p.conj) :=
  Omega.PythSpinor.left_factor_cocycle p q t

end D5.S3.Quantum.AURICOmega.RationalSpinor.HeapCocycle
