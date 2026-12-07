/- GID: D5/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RegisteredNormal/FixedFrame
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The centered fixed-frame probe dot reads the oriented moment of a registered normal return. -/

module
prelude
public import D5.S3.Quantum.AURICOmega.RegisteredNormalProbeGram
import all OmegaMath.Algebra.Quaternion
import all OmegaInit.Prelude

noncomputable section

namespace D5.S3.Quantum.AURICOmega.RegisteredNormal.FixedFrame

open Omega Omega.Quaternion.Polynomial
open D5.S3.Quantum.AURICOmega.ClosedNormalWordCongruence
open D5.S3.Quantum.AURICOmega.RegisteredClosedNormalReturn
open D5.S3.Quantum.AURICOmega.RegisteredNormalProbeGram (imaginaryDot)
open D5.S3.Quantum.AURICOmega.TaggedBilateralDivisibility

private def valuesWithQuaternion (q : Quaternion) (rest : Values) : Values :=
  .cons q.w (.cons q.x (.cons q.y (.cons q.z rest)))

private def coordinatesSub (a b : Coordinates) : Coordinates :=
  ⟨a.w.sub b.w, a.x.sub b.x, a.y.sub b.y, a.z.sub b.z⟩

private def imaginaryCoordinateDot (a b : Coordinates) : Expr :=
  ((a.x.mul b.x).add (a.y.mul b.y)).add (a.z.mul b.z)

private def coordinateVolume (p u v : Coordinates) : Expr :=
  ((((p.y.mul u.z).sub (p.z.mul u.y)).mul v.x).add
    (((p.z.mul u.x).sub (p.x.mul u.z)).mul v.y)).add
    (((p.x.mul u.y).sub (p.y.mul u.x)).mul v.z)

/-- Signed volume of the three imaginary coordinate vectors. -/
@[expose] public def imaginaryVolume (p u v : Quaternion) : Int :=
  ((((p.y.mul u.z).sub (p.z.mul u.y)).mul v.x).add
    (((p.z.mul u.x).sub (p.x.mul u.z)).mul v.y)).add
    (((p.x.mul u.y).sub (p.y.mul u.x)).mul v.z)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The three positive cyclic probe and analyzer pairs read the three
corresponding coordinates of the signed volume. -/
private theorem imaginary_volume_cyclic (p : Quaternion) :
    let i : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
    let j : Quaternion := ⟨Int.zero, Int.zero, Int.one, Int.zero⟩
    let k : Quaternion := ⟨Int.zero, Int.zero, Int.zero, Int.one⟩
    And (Eq (imaginaryVolume p j k) p.x)
      (And (Eq (imaginaryVolume p k i) p.y) (Eq (imaginaryVolume p i j) p.z)) :=
  let values := valuesWithQuaternion p .nil
  let P := Coordinates.variables Nat.zero
  let I : Coordinates := ⟨.zero, .one, .zero, .zero⟩
  let J : Coordinates := ⟨.zero, .zero, .one, .zero⟩
  let K : Coordinates := ⟨.zero, .zero, .zero, .one⟩
  ⟨(coordinateVolume P J K).sound P.x values rfl,
    ⟨(coordinateVolume P K I).sound P.y values rfl,
      (coordinateVolume P I J).sound P.z values rfl⟩⟩

/-- Denominator-cleared displacement of a probe under quaternion conjugation. -/
@[expose] public def displacement (p u : Quaternion) : Quaternion :=
  ((p.mul u).sub (u.mul p)).mul p.conj

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem displacement_dot (p u v : Quaternion) :
    Eq ((displacement p u).dot v)
      (Int.two.mul (((p.w.mul (imaginaryVolume p u v)).add
        ((imaginaryDot p u).mul (imaginaryDot p v))).sub
          ((imaginaryDot p p).mul (imaginaryDot u v)))) :=
  let values := valuesWithQuaternion p (valuesWithQuaternion u (valuesWithQuaternion v .nil))
  let four := Nat.zero.succ.succ.succ.succ
  let P := Coordinates.variables Nat.zero
  let U := Coordinates.variables four
  let V := Coordinates.variables (four.add four)
  let d := imaginaryCoordinateDot
  let two := Expr.one.double
  let lhs := ((coordinatesSub (P.mul U) (U.mul P)).mul P.conj).dot V
  let rhs := two.mul (((P.w.mul (coordinateVolume P U V)).add
    ((d P U).mul (d P V))).sub ((d P P).mul (d U V)))
  lhs.sound rhs values rfl

/-- A fixed analyzer prepared at the initial normal reads both the oriented
volume and the symmetric mixed moment of the same cleared displacement. -/
public theorem fixed_frame_displacement_dot (start p u v : Quaternion) :
    Eq ((start.mul (displacement p u)).dot (start.mul v))
      ((start.dot start).mul (Int.two.mul (((p.w.mul (imaginaryVolume p u v)).add
        ((imaginaryDot p u).mul (imaginaryDot p v))).sub
          ((imaginaryDot p p).mul (imaginaryDot u v))))) :=
  (Quaternion.dot_mul_left start (displacement p u) v).trans
    (congrArg (start.dot start).mul (displacement_dot p u v))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The symmetric pair of fixed-frame readings equals minus the displacement
Gram after multiplication by the squared right norm. -/
public theorem displacement_gram_eq_neg_symmetric (p u v : Quaternion) :
    Eq ((displacement p u).dot (displacement p v))
      (Int.zero.sub ((p.dot p).mul
        (((displacement p u).dot v).add ((displacement p v).dot u)))) :=
  let values := valuesWithQuaternion p (valuesWithQuaternion u (valuesWithQuaternion v .nil))
  let four := Nat.zero.succ.succ.succ.succ
  let P := Coordinates.variables Nat.zero
  let U := Coordinates.variables four
  let V := Coordinates.variables (four.add four)
  let DU := (coordinatesSub (P.mul U) (U.mul P)).mul P.conj
  let DV := (coordinatesSub (P.mul V) (V.mul P)).mul P.conj
  (DU.dot DV).sound (Expr.zero.sub ((P.dot P).mul ((DU.dot V).add (DV.dot U)))) values rfl

set_option maxHeartbeats 1600000 in
set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Centering the directed reading by the displacement Gram retains the oriented
volume without division by the right norm. -/
public theorem centered_displacement_dot (p u v : Quaternion) :
    let m := p.dot p
    let du := displacement p u
    let dv := displacement p v
    Eq (((Int.two.mul m).mul (du.dot v)).add (du.dot dv))
      ((Int.two.mul Int.two).mul (m.mul (p.w.mul (imaginaryVolume p u v)))) :=
  let values := valuesWithQuaternion p (valuesWithQuaternion u (valuesWithQuaternion v .nil))
  let four := Nat.zero.succ.succ.succ.succ
  let P := Coordinates.variables Nat.zero
  let U := Coordinates.variables four
  let V := Coordinates.variables (four.add four)
  let DU := (coordinatesSub (P.mul U) (U.mul P)).mul P.conj
  let DV := (coordinatesSub (P.mul V) (V.mul P)).mul P.conj
  let m := P.dot P
  let two := Expr.one.double
  let lhs := ((two.mul m).mul (DU.dot V)).add (DU.dot DV)
  let rhs := (two.mul two).mul (m.mul (P.w.mul (coordinateVolume P U V)))
  lhs.sound rhs values rfl

set_option maxHeartbeats 1600000 in
set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem displacement_after_translation (start p u : Quaternion) :
    Eq (((start.mul (p.mul u)).mul p.conj).sub (start.mul (u.mul (p.mul p.conj))))
      (start.mul (displacement p u)) :=
  let values := valuesWithQuaternion start (valuesWithQuaternion p (valuesWithQuaternion u .nil))
  let four := Nat.zero.succ.succ.succ.succ
  let S := Coordinates.variables Nat.zero
  let P := Coordinates.variables four
  let U := Coordinates.variables (four.add four)
  let lhs := coordinatesSub ((S.mul (P.mul U)).mul P.conj) (S.mul (U.mul (P.mul P.conj)))
  let rhs := S.mul ((coordinatesSub (P.mul U) (U.mul P)).mul P.conj)
  Quaternion.ext (lhs.w.sound rhs.w values rfl) (lhs.x.sound rhs.x values rfl)
    (lhs.y.sound rhs.y values rfl) (lhs.z.sound rhs.z values rfl)

/-- A closed registered word has its displacement in the original frame, with
the same fixed analyzers for all words starting at the given normal. -/
public theorem registered_fixed_frame_displacement (base : Quaternion) (guard : Int)
    (squaredNorm length : Nat) (offset : Nat → Quaternion)
    (norm : ∀ i, Nat.le i length → Eq (offsetNormal base guard (offset i)).normSq squaredNorm)
    (closed : Eq (offset length) (offset Nat.zero)) (probe : Quaternion) :
    let left := wordProduct (leftNormalFactors base guard squaredNorm offset) length
    let right := wordProduct (normalFactors base guard squaredNorm offset) length
    let start := offsetNormal base guard (offset Nat.zero)
    Eq ((bilateral left right (start.mul probe)).sub
      (Quaternion.scale (Int.ofNat right.normSq) (start.mul probe)))
      (start.mul (displacement right probe)) :=
  let left := wordProduct (leftNormalFactors base guard squaredNorm offset) length
  let right := wordProduct (normalFactors base guard squaredNorm offset) length
  let start := offsetNormal base guard (offset Nat.zero)
  have registration : Eq (left.mul start) (start.mul right) :=
    (normal_word_registration base guard squaredNorm length offset norm).trans
      (congrArg (fun q : Quaternion => (offsetNormal base guard q).mul right) closed)
  have applied : Eq (bilateral left right (start.mul probe))
      ((start.mul (right.mul probe)).mul right.conj) :=
    congrArg (fun q : Quaternion => q.mul right.conj)
      ((Quaternion.mul_assoc left start probe).symm.trans
        ((congrArg (fun q : Quaternion => q.mul probe) registration).trans
          (Quaternion.mul_assoc start right probe)))
  have baseline : Eq (start.mul (probe.mul (right.mul right.conj)))
      (Quaternion.scale (Int.ofNat right.normSq) (start.mul probe)) :=
    (congrArg start.mul ((congrArg probe.mul (Quaternion.mul_conj_eq_normSq right)).trans
      (Quaternion.mul_scalar (Int.ofNat right.normSq) probe))).trans
      (Quaternion.scale_mul_right (Int.ofNat right.normSq) start probe)
  (Eq.map₂ Quaternion.sub applied baseline.symm).trans
    (displacement_after_translation start right probe)

/-- The actual cleared word displacement paired with a fixed starting-frame
analyzer gives a centered signed reading after adding its mixed Gram entry. -/
public theorem registered_fixed_frame_centered (base : Quaternion) (guard : Int)
    (squaredNorm length : Nat) (offset : Nat → Quaternion)
    (norm : ∀ i, Nat.le i length → Eq (offsetNormal base guard (offset i)).normSq squaredNorm)
    (closed : Eq (offset length) (offset Nat.zero)) (u v : Quaternion) :
    let left := wordProduct (leftNormalFactors base guard squaredNorm offset) length
    let right := wordProduct (normalFactors base guard squaredNorm offset) length
    let start := offsetNormal base guard (offset Nat.zero)
    let m := right.dot right
    let delta := fun probe => (bilateral left right (start.mul probe)).sub
      (Quaternion.scale (Int.ofNat right.normSq) (start.mul probe))
    Eq (((Int.two.mul m).mul ((delta u).dot (start.mul v))).add ((delta u).dot (delta v)))
      ((start.dot start).mul ((Int.two.mul Int.two).mul
        (m.mul (right.w.mul (imaginaryVolume right u v))))) :=
  let left := wordProduct (leftNormalFactors base guard squaredNorm offset) length
  let right := wordProduct (normalFactors base guard squaredNorm offset) length
  let start := offsetNormal base guard (offset Nat.zero)
  let delta := fun probe => (bilateral left right (start.mul probe)).sub
    (Quaternion.scale (Int.ofNat right.normSq) (start.mul probe))
  let s := start.dot start
  let twiceNorm := Int.two.mul (right.dot right)
  let du := displacement right u
  let dv := displacement right v
  let dot := du.dot v
  let gram := du.dot dv
  have move (probe : Quaternion) : Eq (delta probe) (start.mul (displacement right probe)) :=
    registered_fixed_frame_displacement base guard squaredNorm length offset norm closed probe
  have reading : Eq ((delta u).dot (start.mul v)) (s.mul dot) :=
    (congrArg (fun d : Quaternion => d.dot (start.mul v)) (move u)).trans
      (Quaternion.dot_mul_left start du v)
  have mixed : Eq ((delta u).dot (delta v)) (s.mul gram) :=
    (Eq.map₂ Quaternion.dot (move u) (move v)).trans (Quaternion.dot_mul_left start du dv)
  have reorder : Eq (twiceNorm.mul (s.mul dot)) (s.mul (twiceNorm.mul dot)) :=
    (Int.mul_assoc twiceNorm s dot).symm.trans
      ((congrArg (fun k : Int => k.mul dot) (Int.mul_comm twiceNorm s)).trans
        (Int.mul_assoc s twiceNorm dot))
  (Eq.map₂ Int.add ((congrArg twiceNorm.mul reading).trans reorder) mixed).trans
    ((Int.mul_add s (twiceNorm.mul dot) gram).symm.trans
      (congrArg s.mul (centered_displacement_dot right u v)))

/-- Positive cyclic probe and analyzer pairs recover the three signed
coordinates with a common denominator-cleared coefficient. -/
public theorem registered_fixed_frame_centered_cyclic (base : Quaternion) (guard : Int)
    (squaredNorm length : Nat) (offset : Nat → Quaternion)
    (norm : ∀ i, Nat.le i length → Eq (offsetNormal base guard (offset i)).normSq squaredNorm)
    (closed : Eq (offset length) (offset Nat.zero)) :
    let left := wordProduct (leftNormalFactors base guard squaredNorm offset) length
    let right := wordProduct (normalFactors base guard squaredNorm offset) length
    let start := offsetNormal base guard (offset Nat.zero)
    let m := right.dot right
    let delta := fun probe => (bilateral left right (start.mul probe)).sub
      (Quaternion.scale (Int.ofNat right.normSq) (start.mul probe))
    let reading := fun probe analyzer =>
      ((Int.two.mul m).mul ((delta probe).dot (start.mul analyzer))).add
        ((delta probe).dot (delta analyzer))
    let expected := fun coordinate =>
      (start.dot start).mul ((Int.two.mul Int.two).mul (m.mul (right.w.mul coordinate)))
    let i : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
    let j : Quaternion := ⟨Int.zero, Int.zero, Int.one, Int.zero⟩
    let k : Quaternion := ⟨Int.zero, Int.zero, Int.zero, Int.one⟩
    And (Eq (reading j k) (expected right.x))
      (And (Eq (reading k i) (expected right.y)) (Eq (reading i j) (expected right.z))) :=
  let right := wordProduct (normalFactors base guard squaredNorm offset) length
  let start := offsetNormal base guard (offset Nat.zero)
  let expected := fun coordinate =>
    (start.dot start).mul ((Int.two.mul Int.two).mul ((right.dot right).mul (right.w.mul coordinate)))
  let i : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
  let j : Quaternion := ⟨Int.zero, Int.zero, Int.one, Int.zero⟩
  let k : Quaternion := ⟨Int.zero, Int.zero, Int.zero, Int.one⟩
  let read := registered_fixed_frame_centered base guard squaredNorm length offset norm closed
  let volume := imaginary_volume_cyclic right
  ⟨(read j k).trans (congrArg expected volume.left),
    ⟨(read k i).trans (congrArg expected volume.right.left),
      (read i j).trans (congrArg expected volume.right.right)⟩⟩

end D5.S3.Quantum.AURICOmega.RegisteredNormal.FixedFrame
