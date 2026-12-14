/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/StrictReunion/OrthogonalTransport
   generality: G
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual round transport along orthogonal quarter arcs of the unit quaternion sphere. -/

import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For orthogonal unit endpoints, the short round arc carries the tangent
plane from its initial frame to its final frame. -/

open scoped Quaternion

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion

noncomputable section

abbrev Q := ℍ[ℝ]

def pairing (p q : Q) : ℝ := (star p*q).re

theorem pairing_coordinates (u v : Q) : pairing u v =
    u.re*v.re + u.imI*v.imI + u.imJ*v.imJ + u.imK*v.imK := by
  simp [pairing]

theorem pairing_comm (u v : Q) : pairing u v = pairing v u := by
  simp only [pairing_coordinates]
  ring

@[simp] theorem pairing_self (u : Q) : pairing u u = Quaternion.normSq u := by
  rw [pairing,Quaternion.star_mul_self,Quaternion.re_coe]

@[simp] theorem pairing_add_right (u v w : Q) :
    pairing u (v + w) = pairing u v + pairing u w := by
  rw [pairing,pairing,pairing,mul_add,Quaternion.re_add]

@[simp] theorem pairing_add_left (u v w : Q) :
    pairing (u + v) w = pairing u w + pairing v w := by
  rw [pairing_comm, pairing_add_right, pairing_comm w u, pairing_comm w v]

@[simp] theorem pairing_smul_right (a : ℝ) (u v : Q) :
    pairing u (a • v) = a * pairing u v := by
  simp only [pairing_coordinates,Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,
    Quaternion.imK_smul, smul_eq_mul]
  ring

@[simp] theorem pairing_smul_left (a : ℝ) (u v : Q) :
    pairing (a • u) v = a * pairing u v := by
  rw [pairing_comm,pairing_smul_right,pairing_comm v u]

@[simp] theorem pairing_neg_right (u v : Q) : pairing u (-v) = -pairing u v := by
  rw [← neg_one_smul ℝ v,pairing_smul_right,neg_one_mul]

@[simp] theorem pairing_sub_left (u v w : Q) :
    pairing (u-v) w = pairing u w - pairing v w := by
  rw [sub_eq_add_neg,pairing_add_left,pairing_comm (-v) w,pairing_neg_right,pairing_comm w v,sub_eq_add_neg]

def arcEnd (p q v : Q) : Q := v - pairing q v • (p+q)

def loopTransport (p q r v : Q) : Q := arcEnd r p (arcEnd q r (arcEnd p q v))

private theorem arcEnd_fixed {p q v : Q} (h : pairing q v = 0) :
    arcEnd p q v = v := by
  simp [arcEnd,h]

private theorem arcEnd_destination {p q : Q} (hq : Quaternion.normSq q = 1) :
    arcEnd p q q = -p := by
  rw [arcEnd,pairing_self,hq,one_smul]
  abel

private theorem arcEnd_neg_destination {p q : Q} (hq : Quaternion.normSq q = 1) :
    arcEnd p q (-q) = p := by
  rw [arcEnd,pairing_neg_right,pairing_self,hq,neg_smul,one_smul]
  abel

theorem loop_transport_actions {p q r h : Q}
    (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1) (hr : Quaternion.normSq r = 1)
    (hpq : pairing p q = 0) (hpr : pairing p r = 0) (hqr : pairing q r = 0)
    (hph : pairing p h = 0) (hqh : pairing q h = 0) (hrh : pairing r h = 0) :
    loopTransport p q r q = r ∧ loopTransport p q r r = -q ∧ loopTransport p q r h = h := by
  have hrp : pairing r p = 0 := by rwa [pairing_comm]
  refine ⟨?_,?_,?_⟩
  · rw [loopTransport,arcEnd_destination hq,
      arcEnd_fixed (by simp [hrp] : pairing r (-p) = 0),arcEnd_neg_destination hp]
  · rw [loopTransport,arcEnd_fixed hqr,arcEnd_destination hr,
      arcEnd_fixed (by simp [hpq] : pairing p (-q) = 0)]
  · rw [loopTransport,arcEnd_fixed hqh,arcEnd_fixed hrh,arcEnd_fixed hph]

@[simp] private theorem pairing_sub_right (u v w : Q) :
    pairing u (v-w) = pairing u v - pairing u w := by
  rw [sub_eq_add_neg,pairing_add_right,pairing_neg_right,sub_eq_add_neg]

def roundArc (p q : Q) (t : ℝ) : Q := Real.cos t • p + Real.sin t • q

def roundVelocity (p q : Q) (t : ℝ) : Q := (-Real.sin t) • p + Real.cos t • q

def parallelField (p q v : Q) (t : ℝ) : Q :=
  v - pairing q v • q + pairing q v • roundVelocity p q t

theorem round_arc_has_velocity (p q : Q) (t : ℝ) :
    HasDerivAt (roundArc p q) (roundVelocity p q t) t :=
  ((Real.hasDerivAt_cos t).smul_const p).add ((Real.hasDerivAt_sin t).smul_const q)

theorem round_orthogonal_arc_transport {p q v : Q}
    (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1)
    (hpq : pairing p q = 0) (hvp : pairing p v = 0) :
    roundArc p q 0 = p ∧ roundArc p q (Real.pi/2) = q ∧
      parallelField p q v 0 = v ∧ parallelField p q v (Real.pi/2) = arcEnd p q v ∧
      ∀ t : ℝ, Quaternion.normSq (roundArc p q t) = 1 ∧
        pairing (roundArc p q t) (parallelField p q v t) = 0 ∧
        HasDerivAt (parallelField p q v) (-(pairing q v) • roundArc p q t) t := by
  have hqp : pairing q p = 0 := by rwa [pairing_comm]
  refine ⟨by simp [roundArc], by simp [roundArc], by simp [parallelField,roundVelocity], ?_, ?_⟩
  · simp [parallelField,roundVelocity,arcEnd,smul_add,smul_neg]
    abel
  · intro t
    refine ⟨?_,?_,?_⟩
    · rw [← pairing_self]
      simp only [roundArc,pairing_add_left,pairing_add_right,pairing_smul_left,
        pairing_smul_right,hpq,hqp,mul_zero,add_zero,zero_add]
      rw [pairing_self p,pairing_self q,hp,hq,mul_one,mul_one]
      nlinarith only [Real.sin_sq_add_cos_sq t]
    · simp only [roundArc,parallelField,roundVelocity,pairing_add_left,pairing_add_right,
        pairing_smul_left,pairing_smul_right,pairing_sub_right,pairing_self,hp,hq,hpq,hqp,hvp]
      ring
    · have h := (((Real.hasDerivAt_sin t).neg.smul_const p).add
          ((Real.hasDerivAt_cos t).smul_const q)).const_smul (pairing q v)
      convert h.const_add (v - pairing q v • q) using 1
      · rfl
      · simp [roundArc,smul_add,smul_neg]



def arcEndLinear (p q : Q) : Q →ₗ[ℝ] Q where
  toFun := arcEnd p q
  map_add' x y := by
    simp only [arcEnd,pairing_add_right,add_smul]
    abel
  map_smul' a x := by
    simp only [arcEnd,pairing_smul_right,smul_sub,smul_smul,RingHom.id_apply]

def loopTransportLinear (p q r : Q) : Q →ₗ[ℝ] Q :=
  (arcEndLinear r p).comp ((arcEndLinear q r).comp (arcEndLinear p q))

theorem arcEnd_is_tangent_and_reversible {p q v : Q}
    (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1)
    (hpq : pairing p q = 0) (hpv : pairing p v = 0) :
    pairing q (arcEnd p q v) = 0 ∧ arcEnd q p (arcEnd p q v) = v := by
  have hqp : pairing q p = 0 := by rwa [pairing_comm]
  have hdest : pairing q (arcEnd p q v) = 0 := by
    simp [arcEnd,hqp,hq]
  have hback : pairing p (arcEnd p q v) = -pairing q v := by
    simp [arcEnd,hpq,hp,hpv]
  refine ⟨hdest,?_⟩
  change arcEnd p q v - pairing p (arcEnd p q v) • (q+p) = v
  rw [hback, arcEnd, add_comm q p, neg_smul, sub_neg_eq_add, sub_add_cancel]

end

end D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion
