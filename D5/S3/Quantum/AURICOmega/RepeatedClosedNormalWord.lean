/- GID: D5/S3/Quantum/AURICOmega/RepeatedClosedNormalWord
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RepeatedClosedNormalWord
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: A repeated closed normal word has a signed rational lift with a guard-square remainder at its actual norm denominator. -/

module
prelude
public import D5.S3.Quantum.AURICOmega.ClosedNormalWordCongruence
public import OmegaMath.Ternion.Heap.Spinor
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.RepeatedClosedNormalWord

open Omega
open Omega.Quaternion.Polynomial
open D5.S3.Quantum.AURICOmega.ClosedNormalWordCongruence

private def coordinatesAdd (p q : Coordinates) : Coordinates :=
  ⟨p.w.add q.w, p.x.add q.x, p.y.add q.y, p.z.add q.z⟩

private def coordinatesSub (p q : Coordinates) : Coordinates :=
  ⟨p.w.sub q.w, p.x.sub q.x, p.y.sub q.y, p.z.sub q.z⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem lift_num_is_square (q : Quaternion) :
    Eq (PythSpinor.liftNum q.w q.x q.y q.z) (q.mul q) :=
  let v := Coordinates.variables Nat.zero
  let values := Values.cons q.w (.cons q.x (.cons q.y (.cons q.z .nil)))
  let scale := Expr.one.double.mul v.w
  let liftW := v.w.sq.sub (v.x.sq.add (v.y.sq.add v.z.sq))
  let target := v.mul v
  Quaternion.ext (liftW.sound target.w values rfl) ((scale.mul v.x).sound target.x values rfl)
    ((scale.mul v.y).sound target.y values rfl) ((scale.mul v.z).sound target.z values rfl)

private theorem lift_radius_is_norm (q : Quaternion) :
    Eq (PythSpinor.liftRadius q.w q.x q.y q.z) q.normSq :=
  let sq := fun x : Int => x.natAbs.mul x.natAbs
  (Nat.add_assoc (sq q.w) (sq q.x) ((sq q.y).add (sq q.z))).symm

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem square_expansion (coefficient dilation : Int) (remainder : Quaternion) :
    let word := (Quaternion.scalar coefficient).add (Quaternion.scale dilation remainder)
    Eq (word.mul word)
      ((word.mul word.conj).add (Quaternion.scale dilation (word.mul (remainder.sub remainder.conj)))) :=
  let values := Values.cons coefficient (.cons dilation
    (.cons remainder.w (.cons remainder.x (.cons remainder.y (.cons remainder.z .nil)))))
  let c := Expr.var Nat.zero
  let g := Expr.var Nat.zero.succ
  let r := Coordinates.variables Nat.zero.succ.succ
  let word := coordinatesAdd (Coordinates.scalar c) (Coordinates.scale g r)
  let lhs := word.mul word
  let rhs := coordinatesAdd (word.mul word.conj) (Coordinates.scale g (word.mul (coordinatesSub r r.conj)))
  Quaternion.ext (lhs.w.sound rhs.w values rfl) (lhs.x.sound rhs.x values rfl)
    (lhs.y.sound rhs.y values rfl) (lhs.z.sound rhs.z values rfl)

private theorem square_near_scalar (word remainder : Quaternion) (coefficient dilation : Int)
    (decomposition : Eq word ((Quaternion.scalar coefficient).add (Quaternion.scale dilation remainder))) :
    Eq (word.mul word) ((Quaternion.scalar (Int.ofNat word.normSq)).add
      (Quaternion.scale dilation (word.mul (remainder.sub remainder.conj)))) :=
  let rhs := fun q : Quaternion =>
    (q.mul q.conj).add (Quaternion.scale dilation (q.mul (remainder.sub remainder.conj)))
  (congrArg (fun q : Quaternion => q.mul q) decomposition).trans
    ((square_expansion coefficient dilation remainder).trans
      ((congrArg rhs decomposition.symm).trans
        (congrArg (fun q => q.add (Quaternion.scale dilation (word.mul (remainder.sub remainder.conj))))
          (Quaternion.mul_conj_eq_normSq word))))

/-- Repeating the word fixes the positive denominator without an integer square root of the
one-pass norm. The signed numerator is that denominator modulo the guard squared. -/
public theorem repeated_closed_normal_word (base : Quaternion) (guard : Int)
    (squaredNorm length : Nat) (offset : Nat → Quaternion)
    (norm : ∀ i, Nat.le i length → Eq (offsetNormal base guard (offset i)).normSq squaredNorm)
    (closed : Eq (offset length) (offset Nat.zero))
    (nonzero : (wordProduct (normalFactors base guard squaredNorm offset) length).Nonzero) :
    let word := wordProduct (normalFactors base guard squaredNorm offset) length
    let spin := PythSpinor.Phi word.w word.x word.y word.z nonzero
    And (Eq spin.num (word.mul word)) (And (Eq spin.radius word.normSq)
      (Exists (fun remainder => Eq spin.num ((Quaternion.scalar (Int.ofNat spin.radius)).add
        (Quaternion.scale (guard.mul guard) remainder))))) :=
  let word := wordProduct (normalFactors base guard squaredNorm offset) length
  let coordinates := PythSpinor.phi_coordinates word.w word.x word.y word.z nonzero
  let numerator := coordinates.left.trans (lift_num_is_square word)
  let radius := coordinates.right.trans (lift_radius_is_norm word)
  ⟨numerator, radius, (closed_normal_word_congruence base guard squaredNorm length offset norm closed).elim
    (fun remainder decomposition =>
      let correction := word.mul (remainder.sub remainder.conj)
      let form := square_near_scalar word remainder (scalarPower (doubledNorm squaredNorm) length)
        (guard.mul guard) decomposition
      let denominator := congrArg (fun n => (Quaternion.scalar (Int.ofNat n)).add
        (Quaternion.scale (guard.mul guard) correction)) radius.symm
      Exists.intro correction (numerator.trans (form.trans denominator)))⟩

end D5.S3.Quantum.AURICOmega.RepeatedClosedNormalWord
