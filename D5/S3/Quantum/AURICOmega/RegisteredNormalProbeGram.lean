/- GID: D5/S3/Quantum/AURICOmega/RegisteredNormalProbeGram
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RegisteredNormalProbeGram
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: One closed-word remainder determines the mixed Gram and signed registered probe readings. -/

module
prelude
public import D5.S3.Quantum.AURICOmega.RegisteredClosedNormalReturn
import all OmegaMath.Algebra.Quaternion
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.RegisteredNormalProbeGram

open Omega Omega.Quaternion.Polynomial
open D5.S3.Quantum.AURICOmega.ClosedNormalWordCongruence
open D5.S3.Quantum.AURICOmega.RegisteredClosedNormalReturn
open D5.S3.Quantum.AURICOmega.TaggedBilateralDivisibility

/-- The ordinary coordinate dot product with the real components removed. -/
@[expose] public def imaginaryDot (a b : Quaternion) : Int :=
  ((a.x.mul b.x).add (a.y.mul b.y)).add (a.z.mul b.z)

private def coordinatesSub (a b : Coordinates) : Coordinates :=
  ⟨a.w.sub b.w, a.x.sub b.x, a.y.sub b.y, a.z.sub b.z⟩

private def coordinatesAdd (a b : Coordinates) : Coordinates :=
  ⟨a.w.add b.w, a.x.add b.x, a.y.add b.y, a.z.add b.z⟩

private def imaginaryCoordinateDot (a b : Coordinates) : Expr :=
  ((a.x.mul b.x).add (a.y.mul b.y)).add (a.z.mul b.z)

private def valuesWithQuaternion (q : Quaternion) (rest : Values) : Values :=
  .cons q.w (.cons q.x (.cons q.y (.cons q.z rest)))

private def axisI : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
private def axisJ : Quaternion := ⟨Int.zero, Int.zero, Int.one, Int.zero⟩
private def axisK : Quaternion := ⟨Int.zero, Int.zero, Int.zero, Int.one⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem cyclic_commutator_readings (r : Quaternion) :
    let comm := fun probe => (r.mul probe).sub (probe.mul r)
    And (Eq ((comm axisJ).dot axisK) (Int.two.mul r.x))
      (And (Eq ((comm axisK).dot axisI) (Int.two.mul r.y))
        (Eq ((comm axisI).dot axisJ) (Int.two.mul r.z))) :=
  let values := valuesWithQuaternion r .nil
  let q := Coordinates.variables Nat.zero
  let i : Coordinates := ⟨.zero, .one, .zero, .zero⟩
  let j : Coordinates := ⟨.zero, .zero, .one, .zero⟩
  let k : Coordinates := ⟨.zero, .zero, .zero, .one⟩
  let comm := fun probe => coordinatesSub (q.mul probe) (probe.mul q)
  let two := Expr.one.double
  ⟨((comm j).dot k).sound (two.mul q.x) values rfl,
    ⟨((comm k).dot i).sound (two.mul q.y) values rfl,
      ((comm i).dot j).sound (two.mul q.z) values rfl⟩⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The commutator Gram depends only on the three imaginary coordinate vectors. -/
public theorem commutator_imaginary_gram (r u v : Quaternion) :
    let cu := (r.mul u).sub (u.mul r)
    let cv := (r.mul v).sub (v.mul r)
    Eq (cu.dot cv) ((Int.two.mul Int.two).mul
      (((imaginaryDot r r).mul (imaginaryDot u v)).sub
        ((imaginaryDot r u).mul (imaginaryDot r v)))) :=
  let values := valuesWithQuaternion r (valuesWithQuaternion u (valuesWithQuaternion v .nil))
  let four := Nat.zero.succ.succ.succ.succ
  let R := Coordinates.variables Nat.zero
  let U := Coordinates.variables four
  let V := Coordinates.variables (four.add four)
  let cu := coordinatesSub (R.mul U) (U.mul R)
  let cv := coordinatesSub (R.mul V) (V.mul R)
  let d := imaginaryCoordinateDot
  let two := Expr.one.double
  (cu.dot cv).sound ((two.mul two).mul
    (((d R R).mul (d U V)).sub ((d R U).mul (d R V)))) values rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem translated_difference (a b : Quaternion) : Eq ((a.add b).sub a) b :=
  let values := valuesWithQuaternion a (valuesWithQuaternion b .nil)
  let A := Coordinates.variables Nat.zero
  let B := Coordinates.variables Nat.zero.succ.succ.succ.succ
  let lhs := coordinatesSub (coordinatesAdd A B) A
  Quaternion.ext (lhs.w.sound B.w values rfl) (lhs.x.sound B.x values rfl)
    (lhs.y.sound B.y values rfl) (lhs.z.sound B.z values rfl)

private def registeredProduct (start right probe : Quaternion) : Quaternion :=
  (start.mul probe).mul right.conj

private theorem registered_product_dot (start right u v : Quaternion) :
    Eq ((registeredProduct start right u).dot (registeredProduct start right v))
      ((right.dot right).mul ((start.dot start).mul (u.dot v))) :=
  (Quaternion.dot_mul_right right.conj (start.mul u) (start.mul v)).trans
    (Eq.map₂ Int.mul (Quaternion.dot_conj right right) (Quaternion.dot_mul_left start u v))

private theorem correction_gram (g : Int) (start right cu cv : Quaternion) :
    let unscaled := registeredProduct start right
    let du := Quaternion.scale g (unscaled cu)
    let dv := Quaternion.scale g (unscaled cv)
    let multiplier := ((g.mul g).mul (right.dot right)).mul (start.dot start)
    Eq (du.dot dv) (multiplier.mul (cu.dot cv)) :=
  let U := registeredProduct start right cu
  let V := registeredProduct start right cv
  let du := Quaternion.scale g U
  let dv := Quaternion.scale g V
  let g2 := g.mul g
  let m := right.dot right
  let n := start.dot start
  let d := cu.dot cv
  have rightScale : Eq (U.dot dv) (g.mul (U.dot V)) :=
    (Quaternion.dot_comm U dv).trans ((Quaternion.dot_scale g V U).trans
      (congrArg g.mul (Quaternion.dot_comm V U)))
  have scaleForm : Eq (du.dot dv) (g2.mul (U.dot V)) :=
    (Quaternion.dot_scale g U dv).trans
      ((congrArg g.mul rightScale).trans (Int.mul_assoc g g (U.dot V)).symm)
  scaleForm.trans ((congrArg g2.mul (registered_product_dot start right cu cv)).trans
    ((Int.mul_assoc g2 m (n.mul d)).symm.trans (Int.mul_assoc (g2.mul m) n d).symm))

private theorem correction_analyzer_dot (g : Int) (start right comm axis : Quaternion) :
    let scaled := Quaternion.scale g (registeredProduct start right comm)
    let analyzer := registeredProduct start right axis
    let multiplier := (g.mul (right.dot right)).mul (start.dot start)
    Eq (scaled.dot analyzer) (multiplier.mul (comm.dot axis)) :=
  let m := right.dot right
  let n := start.dot start
  let d := comm.dot axis
  (Quaternion.dot_scale g (registeredProduct start right comm)
    (registeredProduct start right axis)).trans
    ((congrArg g.mul (registered_product_dot start right comm axis)).trans
      ((Int.mul_assoc g m (n.mul d)).symm.trans (Int.mul_assoc (g.mul m) n d).symm))

/-- One guard-square remainder controls the mixed displacement Gram and the
three signed cyclic readings in the registered frame. -/
public theorem registered_normal_probe_gram (base : Quaternion) (guard : Int)
    (squaredNorm length : Nat) (offset : Nat → Quaternion)
    (norm : ∀ i, Nat.le i length → Eq (offsetNormal base guard (offset i)).normSq squaredNorm)
    (closed : Eq (offset length) (offset Nat.zero)) :
    let left := wordProduct (leftNormalFactors base guard squaredNorm offset) length
    let right := wordProduct (normalFactors base guard squaredNorm offset) length
    let start := offsetNormal base guard (offset Nat.zero)
    let g := guard.mul guard
    let delta := fun probe =>
      let input := start.mul probe
      (bilateral left right input).sub (Quaternion.scale (Int.ofNat right.normSq) input)
    let multiplier := ((g.mul g).mul (right.dot right)).mul (start.dot start)
    let signedScale := (g.mul (right.dot right)).mul (start.dot start)
    let i : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
    let j : Quaternion := ⟨Int.zero, Int.zero, Int.one, Int.zero⟩
    let k : Quaternion := ⟨Int.zero, Int.zero, Int.zero, Int.one⟩
    let signedReading := fun probe axis =>
      (delta probe).dot ((start.mul axis).mul right.conj)
    Exists (fun remainder =>
      And (Eq right ((Quaternion.scalar (scalarPower (doubledNorm squaredNorm) length)).add
        (Quaternion.scale g remainder)))
        (And
          (∀ u v : Quaternion, Eq ((delta u).dot (delta v))
            (multiplier.mul ((Int.two.mul Int.two).mul
              (((imaginaryDot remainder remainder).mul (imaginaryDot u v)).sub
                ((imaginaryDot remainder u).mul (imaginaryDot remainder v))))))
          (And (Eq (signedReading j k) (signedScale.mul (Int.two.mul remainder.x)))
            (And (Eq (signedReading k i) (signedScale.mul (Int.two.mul remainder.y)))
              (Eq (signedReading i j) (signedScale.mul (Int.two.mul remainder.z))))))) :=
  let left := wordProduct (leftNormalFactors base guard squaredNorm offset) length
  let right := wordProduct (normalFactors base guard squaredNorm offset) length
  let start := offsetNormal base guard (offset Nat.zero)
  let g := guard.mul guard
  let baseline := fun probe => Quaternion.scale (Int.ofNat right.normSq) (start.mul probe)
  let delta := fun probe => (bilateral left right (start.mul probe)).sub (baseline probe)
  let multiplier := ((g.mul g).mul (right.dot right)).mul (start.dot start)
  let signedScale := (g.mul (right.dot right)).mul (start.dot start)
  (registered_closed_normal_return base guard squaredNorm length offset norm closed).elim
    (fun remainder witness =>
      let comm := fun probe => (remainder.mul probe).sub (probe.mul remainder)
      let correction := fun probe => Quaternion.scale g ((start.mul (comm probe)).mul right.conj)
      have displacementForm (probe : Quaternion) : Eq (delta probe) (correction probe) :=
        (congrArg (fun q : Quaternion => q.sub (baseline probe)) (witness.right probe)).trans
          (translated_difference (baseline probe) (correction probe))
      have gram (u v : Quaternion) :=
        (Eq.map₂ Quaternion.dot (displacementForm u) (displacementForm v)).trans
          ((correction_gram g start right (comm u) (comm v)).trans
            (congrArg multiplier.mul (commutator_imaginary_gram remainder u v)))
      have signed (probe axis : Quaternion) :=
        (congrArg (fun d : Quaternion => d.dot (registeredProduct start right axis))
          (displacementForm probe)).trans (correction_analyzer_dot g start right (comm probe) axis)
      let cyclic := cyclic_commutator_readings remainder
      Exists.intro remainder ⟨witness.left, ⟨gram,
        ⟨(signed axisJ axisK).trans (congrArg signedScale.mul cyclic.left),
          ⟨(signed axisK axisI).trans (congrArg signedScale.mul cyclic.right.left),
            (signed axisI axisJ).trans (congrArg signedScale.mul cyclic.right.right)⟩⟩⟩⟩)

end D5.S3.Quantum.AURICOmega.RegisteredNormalProbeGram
