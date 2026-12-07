/- GID: D5/S3/Quantum/AURICOmega/RegisteredOffsetProbeComparison
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RegisteredOffsetProbeComparison
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: A common scalar offset lets a projective comparison recover a signed tangent reading. -/

module
prelude
public import D5.S3.Quantum.AURICOmega.RegisteredClosedNormalReturn
import all OmegaMath.Algebra.Quaternion
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.RegisteredOffsetProbeComparison

open Omega Omega.Quaternion.Polynomial
open D5.S3.Quantum.AURICOmega.ClosedNormalWordCongruence
open D5.S3.Quantum.AURICOmega.RegisteredClosedNormalReturn
open D5.S3.Quantum.AURICOmega.TaggedBilateralDivisibility

private def purePart (q : Quaternion) : Quaternion := ⟨Int.zero, q.x, q.y, q.z⟩
private def scalarOffset (q : Quaternion) : Quaternion := ⟨Int.two, q.x, q.y, q.z⟩
private def conjugated (p u : Quaternion) : Quaternion := (p.mul u).mul p.conj

private def valuesWithQuaternion (q : Quaternion) (rest : Values) : Values :=
  .cons q.w (.cons q.x (.cons q.y (.cons q.z rest)))

private def pureCoordinates (q : Coordinates) : Coordinates := ⟨.zero, q.x, q.y, q.z⟩

private def offsetCoordinates (q : Coordinates) : Coordinates := ⟨Expr.one.double, q.x, q.y, q.z⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem offset_conjugation_dot (p u v : Quaternion) :
    Eq ((conjugated p (scalarOffset u)).dot (scalarOffset v))
      (((Int.two.mul Int.two).mul (p.dot p)).add ((conjugated p (purePart u)).dot (purePart v))) :=
  let values := valuesWithQuaternion p (valuesWithQuaternion u (valuesWithQuaternion v .nil))
  let four := Nat.zero.succ.succ.succ.succ
  let P := Coordinates.variables Nat.zero
  let U := Coordinates.variables four
  let V := Coordinates.variables (four.add four)
  let two := Expr.one.double
  let rotate := fun q : Coordinates => (P.mul q).mul P.conj
  ((rotate (offsetCoordinates U)).dot (offsetCoordinates V)).sound
    (((two.mul two).mul (P.dot P)).add ((rotate (pureCoordinates U)).dot (pureCoordinates V)))
    values rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem offset_self_dot (q : Quaternion) :
    Eq ((scalarOffset q).dot (scalarOffset q))
      ((Int.two.mul Int.two).add ((purePart q).dot (purePart q))) :=
  let values := valuesWithQuaternion q .nil
  let v := Coordinates.variables Nat.zero
  let two := Expr.one.double
  ((offsetCoordinates v).dot (offsetCoordinates v)).sound
    ((two.mul two).add ((pureCoordinates v).dot (pureCoordinates v))) values rfl

private theorem conjugation_dot (p u v : Quaternion) :
    Eq ((conjugated p u).dot (conjugated p v))
      (((p.dot p).mul (p.dot p)).mul (u.dot v)) :=
  let norm := p.dot p
  let reading := u.dot v
  (Quaternion.dot_mul_right p.conj (p.mul u) (p.mul v)).trans
    ((Eq.map₂ Int.mul (Quaternion.dot_conj p p) (Quaternion.dot_mul_left p u v)).trans
      (Int.mul_assoc norm norm reading).symm)

private theorem registered_conjugation (left right start q : Quaternion)
    (registration : Eq (left.mul start) (start.mul right)) :
    Eq (bilateral left right (start.mul q)) (start.mul (conjugated right q)) :=
  have first := (Quaternion.mul_assoc left start q).symm.trans
    (congrArg (fun p : Quaternion => p.mul q) registration)
  (congrArg (fun p : Quaternion => p.mul right.conj) first).trans
    ((congrArg (fun p : Quaternion => p.mul right.conj) (Quaternion.mul_assoc start right q)).trans
      (Quaternion.mul_assoc start (right.mul q) right.conj))

/-- The common scalar offset adds four squared right norms to the tangent dot,
with the same registered left factor on both probes. -/
public theorem registered_offset_probe_comparison (base : Quaternion) (guard : Int)
    (squaredNorm length : Nat) (offset : Nat → Quaternion)
    (norm : ∀ i, Nat.le i length → Eq (offsetNormal base guard (offset i)).normSq squaredNorm)
    (closed : Eq (offset length) (offset Nat.zero)) (u v : Quaternion) :
    let left := wordProduct (leftNormalFactors base guard squaredNorm offset) length
    let right := wordProduct (normalFactors base guard squaredNorm offset) length
    let start := offsetNormal base guard (offset Nat.zero)
    let s := start.dot start
    let m := right.dot right
    let a := start.mul ⟨Int.two, u.x, u.y, u.z⟩
    let b := start.mul ⟨Int.two, v.x, v.y, v.z⟩
    let image := bilateral left right a
    let up : Quaternion := ⟨Int.zero, u.x, u.y, u.z⟩
    let vp : Quaternion := ⟨Int.zero, v.x, v.y, v.z⟩
    let four := Int.two.mul Int.two
    And
      (Eq (image.dot b) (s.mul ((four.mul m).add (((right.mul up).mul right.conj).dot vp))))
      (And
        (Eq (image.dot image) (s.mul ((m.mul m).mul (four.add (up.dot up)))))
        (Eq (b.dot b) (s.mul (four.add (vp.dot vp))))) :=
  let left := wordProduct (leftNormalFactors base guard squaredNorm offset) length
  let right := wordProduct (normalFactors base guard squaredNorm offset) length
  let start := offsetNormal base guard (offset Nat.zero)
  let s := start.dot start
  let m := right.dot right
  let a := scalarOffset u
  let b := scalarOffset v
  let im := conjugated right a
  have registration : Eq (left.mul start) (start.mul right) :=
    (normal_word_registration base guard squaredNorm length offset norm).trans
      (congrArg (fun q : Quaternion => q.mul right) (congrArg (offsetNormal base guard) closed))
  have move := registered_conjugation left right start a registration
  have comparison :=
    (congrArg (fun q : Quaternion => q.dot (start.mul b)) move).trans
      ((Quaternion.dot_mul_left start im b).trans (congrArg s.mul (offset_conjugation_dot right u v)))
  have imageNorm :=
    (Eq.map₂ Quaternion.dot move move).trans
      ((Quaternion.dot_mul_left start im im).trans
        (congrArg s.mul ((conjugation_dot right a a).trans (congrArg (m.mul m).mul (offset_self_dot u)))))
  have analyzerNorm :=
    (Quaternion.dot_mul_left start b b).trans (congrArg s.mul (offset_self_dot v))
  ⟨comparison, ⟨imageNorm, analyzerNorm⟩⟩

end D5.S3.Quantum.AURICOmega.RegisteredOffsetProbeComparison
