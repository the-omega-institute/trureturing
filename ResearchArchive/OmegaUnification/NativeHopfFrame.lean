import NativeHopfStability
import Mathlib.Analysis.Real.Sqrt

namespace NativeHopfFrame
open Quaternion NativeHopfStability
local notation "Q" => Quaternion ℝ
noncomputable section
def dot (x y : Q) := x.imI*y.imI + x.imJ*y.imJ + x.imK*y.imK
variable {v w p q : Q}

theorem loss_eq (hp : normSq p = 1) (hq : normSq q = 1) (hv : dot v v = 1) :
    loss p q v = 4*(drift p q - dot (star p*q) v ^ 2) := by
  have h : normSq (star p*q) = 1 := by rw [map_mul,normSq_star,hp,hq,mul_one]
  rw [transfer hp hq,drift]
  generalize star p*q = z at *
  have e : dot z z = 1-z.re^2 := by
    rw [normSq_def'] at h
    unfold dot
    linarith
  have f : dot z z = dot z z * dot v v := by rw [hv,mul_one]
  rw [← e,f]
  simp [normSq_def',dot]
  ring

def res (z v w : Q) (t a b : ℝ) : Q :=
  ⟨0,t*z.imI-a*v.imI-b*w.imI,t*z.imJ-a*v.imJ-b*w.imJ,t*z.imK-a*v.imK-b*w.imK⟩

theorem expansion (z v w : Q) (t a b : ℝ) :
    dot (res z v w t a b) (res z v w t a b) =
      t^2*dot z z + a^2*dot v v + b^2*dot w w -
      2*t*(a*dot z v + b*dot z w) + 2*a*b*dot v w := by
  simp [res,dot]
  ring

theorem frame (hv : dot v v = 1) (hw : dot w w = 1) (hd : 0 ≤ dot v w) (z : Q) :
    dot z v ^ 2 + dot z w ^ 2 ≤ (1+dot v w)*dot z z := by
  let t := 1+dot v w
  have ht : 0 < t := by unfold t; linarith
  have pos (u : Q) : 0 ≤ dot u u := by
    unfold dot
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have h := pos (res z v w t (dot z v) (dot z w))
  rw [expansion,hv,hw] at h
  apply le_of_mul_le_mul_left _ ht
  unfold t at *
  linarith only [h,mul_nonneg hd (sq_nonneg (dot z v-dot z w))]

def bis (v w : Q) (a : ℝ) : Q :=
  ⟨0,a*(v.imI+w.imI),a*(v.imJ+w.imJ),a*(v.imK+w.imK)⟩

theorem witness (hv : dot v v = 1) (hw : dot w w = 1) (hd : 0 ≤ dot v w) :
    ∃ u : Q, normSq u = 1 ∧ u.re = 0 ∧
      dot u v ^ 2 + dot u w ^ 2 = 1+dot v w := by
  let a := (Real.sqrt (2*(1+dot v w)))⁻¹
  have ha : a^2*(2*(1+dot v w)) = 1 := by
    unfold a
    rw [inv_pow,Real.sq_sqrt (by linarith),inv_mul_cancel₀ (by linarith)]
  refine ⟨bis v w a,?_,rfl,?_⟩
  · calc
      _ = a^2*(dot v v+dot w w+2*dot v w) := by simp [normSq_def',bis,dot]; ring
      _ = 1 := by rw [hv,hw]; linarith
  · have e : dot (bis v w a) v = a*(dot v v+dot v w) := by simp [bis,dot]; ring
    have f : dot (bis v w a) w = a*(dot w w+dot v w) := by simp [bis,dot]; ring
    rw [e,f,hv,hw]
    linarith only [congrArg (fun x => x*(1+dot v w)) ha]

theorem acute (hv : dot v v = 1) (hw : dot w w = 1) (hd : 0 ≤ dot v w) (K : ℝ) :
    (∀ p q : Q, normSq p = 1 → normSq q = 1 →
      K*drift p q ≤ loss p q v + loss p q w) ↔ K ≤ 4*(1-dot v w) := by
  constructor
  · intro h
    obtain ⟨u,hu,hr,he⟩ := witness hv hw hd
    have ho : normSq (1 : Q) = 1 := map_one _
    have b := h 1 u ho hu
    rw [loss_eq ho hu hv,loss_eq ho hu hw,drift,star_one,one_mul,hr] at b
    linarith
  · intro h p q hp hq
    have hn : normSq (star p*q) = 1 := by rw [map_mul,normSq_star,hp,hq,mul_one]
    have e : dot (star p*q) (star p*q) = drift p q := by
      rw [normSq_def'] at hn
      unfold dot drift
      generalize star p*q = z at *
      linarith
    have nonneg : 0 ≤ drift p q := by
      rw [← e,dot]
      exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    have f := frame hv hw hd (star p*q)
    rw [e] at f
    rw [loss_eq hp hq hv,loss_eq hp hq hw]
    linarith only [f,mul_le_mul_of_nonneg_right h nonneg]

theorem sharp (hv : dot v v = 1) (hw : dot w w = 1) (K : ℝ) :
    (∀ p q : Q, normSq p = 1 → normSq q = 1 →
      K*drift p q ≤ loss p q v + loss p q w) ↔ K ≤ 4*(1-|dot v w|) := by
  rcases le_total 0 (dot v w) with h|h
  · rw [abs_of_nonneg h]
    exact acute hv hw h K
  · have hn : dot (-w) (-w) = 1 := by simpa [dot] using hw
    have e : dot v (-w) = -dot v w := by simp [dot]; ring
    have f (p q : Q) : loss p q (-w) = loss p q w := by
      unfold loss NativeHopfRigidity.H
      rw [mul_neg,neg_mul,mul_neg,neg_mul,← neg_sub',normSq_neg]
    rw [abs_of_nonpos h]
    simpa only [f,e] using acute hv hn (by rw [e]; exact neg_nonneg.mpr h) K

#print axioms loss_eq
#print axioms frame
#print axioms witness
#print axioms sharp
end
end NativeHopfFrame
