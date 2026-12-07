/- GID: D5/S3/Quantum/AURICOmega/ClosedNormalProbeDisplacement
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/ClosedNormalProbeDisplacement
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: A closed normal word moves a based quaternion probe by its guard-square commutator witness. -/

module
prelude
public import D5.S3.Quantum.AURICOmega.ClosedNormalWordCongruence
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ClosedNormalProbeDisplacement

open Omega
open Omega.Quaternion.Polynomial
open D5.S3.Quantum.AURICOmega.ClosedNormalWordCongruence

private def coordinatesAdd (p q : Coordinates) : Coordinates :=
  ⟨p.w.add q.w, p.x.add q.x, p.y.add q.y, p.z.add q.z⟩

private def coordinatesSub (p q : Coordinates) : Coordinates :=
  ⟨p.w.sub q.w, p.x.sub q.x, p.y.sub q.y, p.z.sub q.z⟩

private def inputs (q : Quaternion) (tail : Values) : Values :=
  .cons q.w (.cons q.x (.cons q.y (.cons q.z tail)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem commutator_expansion (coefficient guardSquare : Int) (remainder probe : Quaternion) :
    let word := (Quaternion.scalar coefficient).add (Quaternion.scale guardSquare remainder)
    Eq ((word.mul probe).mul word.conj)
      ((probe.mul (word.mul word.conj)).add
        (Quaternion.scale guardSquare (((remainder.mul probe).sub (probe.mul remainder)).mul word.conj))) :=
  let values := Values.cons coefficient (.cons guardSquare (inputs remainder (inputs probe .nil)))
  let c := Expr.var Nat.zero
  let g := Expr.var Nat.zero.succ
  let r := Coordinates.variables Nat.zero.succ.succ
  let y := Coordinates.variables Nat.zero.succ.succ.succ.succ.succ.succ
  let w := coordinatesAdd (Coordinates.scalar c) (Coordinates.scale g r)
  let lhs := (w.mul y).mul w.conj
  let commutator := coordinatesSub (r.mul y) (y.mul r)
  let rhs := coordinatesAdd (y.mul (w.mul w.conj)) (Coordinates.scale g (commutator.mul w.conj))
  Quaternion.ext (lhs.w.sound rhs.w values rfl) (lhs.x.sound rhs.x values rfl)
    (lhs.y.sound rhs.y values rfl) (lhs.z.sound rhs.z values rfl)

private theorem probe_action (word remainder probe : Quaternion) (coefficient guardSquare : Int)
    (form : Eq word ((Quaternion.scalar coefficient).add (Quaternion.scale guardSquare remainder))) :
    Eq ((word.mul probe).mul word.conj)
      ((Quaternion.scale (Int.ofNat word.normSq) probe).add
        (Quaternion.scale guardSquare (((remainder.mul probe).sub (probe.mul remainder)).mul word.conj))) :=
  let commutator := (remainder.mul probe).sub (probe.mul remainder)
  let rhs := fun q : Quaternion => (probe.mul (q.mul q.conj)).add (Quaternion.scale guardSquare (commutator.mul q.conj))
  have scalarTerm : Eq (probe.mul (word.mul word.conj)) (Quaternion.scale (Int.ofNat word.normSq) probe) :=
    (congrArg probe.mul (Quaternion.mul_conj_eq_normSq word)).trans
      (Quaternion.mul_scalar (Int.ofNat word.normSq) probe)
  (congrArg (fun q : Quaternion => (q.mul probe).mul q.conj) form).trans
    ((commutator_expansion coefficient guardSquare remainder probe).trans
      ((congrArg rhs form.symm).trans
        (congrArg (fun q => q.add (Quaternion.scale guardSquare (commutator.mul word.conj))) scalarTerm)))

/-- The same integer remainder of a closed normal word controls every based probe. -/
public theorem closed_normal_probe_displacement (base : Quaternion) (guard : Int)
    (squaredNorm length : Nat) (offset : Nat → Quaternion)
    (norm : ∀ i, Nat.le i length → Eq (offsetNormal base guard (offset i)).normSq squaredNorm)
    (closed : Eq (offset length) (offset Nat.zero)) :
    let word := wordProduct (normalFactors base guard squaredNorm offset) length
    let coefficient := scalarPower (doubledNorm squaredNorm) length
    let guardSquare := guard.mul guard
    Exists (fun remainder =>
      And (Eq word ((Quaternion.scalar coefficient).add (Quaternion.scale guardSquare remainder)))
        (∀ probe : Quaternion, Eq ((word.mul probe).mul word.conj)
          ((Quaternion.scale (Int.ofNat word.normSq) probe).add
            (Quaternion.scale guardSquare (((remainder.mul probe).sub (probe.mul remainder)).mul word.conj))))) :=
  let word := wordProduct (normalFactors base guard squaredNorm offset) length
  let coefficient := scalarPower (doubledNorm squaredNorm) length
  let guardSquare := guard.mul guard
  (closed_normal_word_congruence base guard squaredNorm length offset norm closed).elim
    (fun remainder form => Exists.intro remainder
      ⟨form, fun probe => probe_action word remainder probe coefficient guardSquare form⟩)

end D5.S3.Quantum.AURICOmega.ClosedNormalProbeDisplacement
