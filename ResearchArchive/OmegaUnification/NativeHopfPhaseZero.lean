module
prelude
import all OmegaInit.Prelude
import OmegaMath.Geometry.Cayley3D.Adjoint
import OmegaMath.Projective.Circle

namespace NativeHopfPhaseZero

open Omega
open Omega.Geometry.Cayley3D
open Omega.Quaternion.Polynomial

private def four : Nat := Nat.one.succ.succ.succ
private def sixteen : Nat := four.mul four
private def plusGate : Quaternion := ⟨Int.one, Int.one, Int.one, Int.one⟩
private def minusGate : Quaternion := plusGate.conj
private def phase (p r : Int) : Quaternion := ⟨r, p, Int.zero, Int.zero⟩
private def i : RatVec3 := RatVec3.ofInt ⟨Int.one, Int.zero, Int.zero⟩

private def aligned (gate q : Quaternion) : RatVec3 :=
  Ad gate.conj (Ad ((gate.mul q).mul gate.conj) i)

private theorem aligned_factor (gate q : Quaternion)
    (hg : gate.Nonzero) (hq : q.Nonzero) (hgNorm : Eq gate.normSq four) :
    Eq (aligned gate q) (Ad (Quaternion.scale (Int.ofNat four) q) (Ad gate.conj i)) := by
  have hc : gate.conj.Nonzero :=
    Quaternion.nonzero_of_normSq_ne_zero (fun hz =>
      Quaternion.normSq_ne_zero hg ((Quaternion.normSq_conj gate).symm.trans hz))
  have hleft := Quaternion.nonzero_mul hg hq
  have hgate := Quaternion.nonzero_mul hleft hc
  have factor : Eq ((gate.conj.mul gate).mul q) (Quaternion.scale (Int.ofNat four) q) :=
    (congrArg (fun a : Quaternion => a.mul q) (gate.conj_mul_eq_normSq.trans
      (congrArg (fun n : Nat => Quaternion.scalar (Int.ofNat n)) hgNorm))).trans
      (Quaternion.scalar_mul (Int.ofNat four) q)
  have mulFactor : Eq (gate.conj.mul ((gate.mul q).mul gate.conj))
      ((Quaternion.scale (Int.ofNat four) q).mul gate.conj) :=
    ((Quaternion.mul_assoc gate.conj (gate.mul q) gate.conj).symm.trans
      (congrArg (fun a : Quaternion => a.mul gate.conj)
        (Quaternion.mul_assoc gate.conj gate q).symm)).trans
      (congrArg (fun a : Quaternion => a.mul gate.conj) factor)
  have hscaled : (Quaternion.scale (Int.ofNat four) q).Nonzero :=
    (Eq.subst (motive := Quaternion.Nonzero) factor
      (Quaternion.nonzero_mul (Quaternion.nonzero_mul hc hg) hq))
  exact (ad_hom_eq gate.conj ((gate.mul q).mul gate.conj) hc hgate i).symm.trans
    ((congrArg (fun a => Ad a i) mulFactor).trans
      (ad_hom_eq (Quaternion.scale (Int.ofNat four) q) gate.conj hscaled hc i))

private theorem phase_norm (p r : Int) :
    Eq (phase p r).normSq (Omega.Projective.Circle.normSq p r) := by
  change Eq (((r.natAbs.mul r.natAbs).add (p.natAbs.mul p.natAbs)).add Nat.zero)
    ((p.natAbs.mul p.natAbs).add (r.natAbs.mul r.natAbs))
  exact (Nat.add_zero _).trans (Nat.add_comm _ _)

private theorem plus_nonzero : plusGate.Nonzero :=
  fun hn => (fun impossible : Eq Int.one Int.zero => nomatch impossible) hn.left

private theorem minus_nonzero : minusGate.Nonzero :=
  fun hn => (fun impossible : Eq Int.one Int.zero => nomatch impossible) hn.left

private theorem four_nonzero : Not (Eq four Nat.zero) := fun h => nomatch h
private theorem sixteen_nonzero : Not (Eq sixteen Nat.zero) := fun h => nomatch h

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem phase_numerators (p r : Int) :
    And
      (Eq ((Ad plusGate.conj i).num.dot3 (adjointNum (phase p r) (Ad minusGate.conj i).num))
        (((p.mul r).add (r.mul p)).mul (Int.ofNat sixteen)))
      (Eq ((Ad minusGate.conj i).num.dot3 (adjointNum (phase p r) (Ad minusGate.conj i).num))
        (((Int.square r).sub (Int.square p)).mul (Int.ofNat sixteen))) := by
  let P : Expr := .var Nat.zero
  let R : Expr := .var Nat.one
  let two : Expr := Expr.add .one .one
  let f : Expr := two.mul two
  let J : Coordinates := ⟨.zero, .zero, f, .zero⟩
  let K : Coordinates := ⟨.zero, .zero, .zero, f⟩
  let U : Coordinates := ⟨R, P, .zero, .zero⟩
  let rotor := (U.mul J).mul U.conj
  let dot : Coordinates → Expr := fun x =>
    (x.x.mul rotor.x).add ((x.y.mul rotor.y).add (x.z.mul rotor.z))
  let sine := ((P.mul R).add (R.mul P)).mul (f.mul f)
  let cosine := ((R.mul R).sub (P.mul P)).mul (f.mul f)
  let values : Values := .cons p (.cons r .nil)
  exact And.intro ((dot K).sound sine values rfl) ((dot J).sound cosine values rfl)

theorem phase_coordinates (q : Quaternion) (p r : Int)
    (hq : q.Nonzero) (hu : (phase p r).Nonzero) :
    And
      (IntRatio.Equivalent ((aligned minusGate q).dot3 (aligned minusGate (q.mul (phase p r))))
        (Omega.Projective.Circle.cayleyX p r))
      (IntRatio.Equivalent ((aligned plusGate q).dot3 (aligned minusGate (q.mul (phase p r))))
        (Omega.Projective.Circle.cayleyY p r)) := by
  let scaled := Quaternion.scale (Int.ofNat four) q
  let u := phase p r
  have nplus : Eq plusGate.normSq four := rfl
  have nminus : Eq minusGate.normSq four := rfl
  have hs : scaled.Nonzero := Quaternion.nonzero_scale hq
    (fun e => four_nonzero (Int.ofNat_inj.mp e))
  have he : Eq (Quaternion.scale (Int.ofNat four) (q.mul u)) (scaled.mul u) :=
    (Quaternion.scale_mul_left (Int.ofNat four) q u).symm
  have rightFactor : Eq (aligned minusGate (q.mul u))
      (Ad scaled (Ad u (Ad minusGate.conj i))) :=
    (aligned_factor minusGate (q.mul u) minus_nonzero (Quaternion.nonzero_mul hq hu) nminus).trans
      ((congrArg (fun a => Ad a (Ad minusGate.conj i)) he).trans
        (ad_hom_eq scaled u hs hu (Ad minusGate.conj i)))
  have normDen (v : RatVec3) (hv : Eq v.den four) :
      Eq (v.den.mul (Ad u (Ad minusGate.conj i)).den)
      ((Omega.Projective.Circle.normSq p r).mul sixteen) := by
    exact (Eq.map₂ Nat.mul hv (ad_den u (Ad minusGate.conj i) hu)).trans
      ((congrArg (fun n : Nat => four.mul (n.mul four)) (phase_norm p r)).trans
        (Nat.mul_left_comm four (Omega.Projective.Circle.normSq p r) four))
  have sineNum : Eq ((Ad plusGate.conj i).num.dot3 (Ad u (Ad minusGate.conj i)).num)
      (((p.mul r).add (r.mul p)).mul (Int.ofNat sixteen)) :=
    (phase_numerators p r).left
  have cosNum : Eq ((Ad minusGate.conj i).num.dot3 (Ad u (Ad minusGate.conj i)).num)
      (((Int.square r).sub (Int.square p)).mul (Int.ofNat sixteen)) :=
    (phase_numerators p r).right
  let leftAxis := Ad minusGate.conj i
  let crossAxis := Ad plusGate.conj i
  let rightAxis := Ad u leftAxis
  have cosRewrite :
      Eq (leftAxis.dot3 rightAxis)
        (IntRatio.value (((Int.square r).sub (Int.square p)).mul (Int.ofNat sixteen))
          ((Omega.Projective.Circle.normSq p r).mul sixteen)) :=
    Eq.map₂ IntRatio.value cosNum (normDen leftAxis rfl)
  have sinRewrite :
      Eq (crossAxis.dot3 rightAxis)
        (IntRatio.value (((p.mul r).add (r.mul p)).mul (Int.ofNat sixteen))
          ((Omega.Projective.Circle.normSq p r).mul sixteen)) :=
    Eq.map₂ IntRatio.value sineNum (normDen crossAxis rfl)
  have cosBase : IntRatio.Equivalent (leftAxis.dot3 rightAxis) (Omega.Projective.Circle.cayleyX p r) :=
    Eq.subst (motive := fun x => IntRatio.Equivalent x (Omega.Projective.Circle.cayleyX p r))
      cosRewrite.symm (IntRatio.value_scale_of_ne_zero _ _ sixteen sixteen_nonzero)
  have sinBase : IntRatio.Equivalent (crossAxis.dot3 rightAxis) (Omega.Projective.Circle.cayleyY p r) :=
    Eq.subst (motive := fun x => IntRatio.Equivalent x (Omega.Projective.Circle.cayleyY p r))
      sinRewrite.symm (IntRatio.value_scale_of_ne_zero _ _ sixteen sixteen_nonzero)
  have cosFactor :=
    Eq.map₂ RatVec3.dot3 (aligned_factor minusGate q minus_nonzero hq nminus) rightFactor
  have sinFactor :=
    Eq.map₂ RatVec3.dot3 (aligned_factor plusGate q plus_nonzero hq nplus) rightFactor
  exact And.intro
    (Eq.subst (motive := fun x => IntRatio.Equivalent x (Omega.Projective.Circle.cayleyX p r))
      cosFactor.symm ((ad_dot scaled hs leftAxis rightAxis).trans cosBase))
    (Eq.subst (motive := fun x => IntRatio.Equivalent x (Omega.Projective.Circle.cayleyY p r))
      sinFactor.symm ((ad_dot scaled hs crossAxis rightAxis).trans sinBase))

/-- info: '_private.D5.S3.Quantum.AURICOmega.NativeHopfPhaseZero.0.NativeHopfPhaseZero.phase_coordinates' does not depend on any axioms -/
#guard_msgs in
#print axioms phase_coordinates

end NativeHopfPhaseZero
