import NativeHopfRigidity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace NativeHopfStability
open Quaternion NativeHopfRigidity
local notation "Q" => Quaternion ℝ
noncomputable section

def axis (c s : ℝ) : Q := ⟨0,c,s,0⟩
def loss (p q v : Q) := normSq (H q v - H p v)
def energy (p q : Q) (c s : ℝ) := loss p q (axis c s) + loss p q (axis c (-s))
def drift (p q : Q) := 1 - (star p * q).re ^ 2

variable {p q : Q} {c s : ℝ}

theorem transfer (hp : normSq p = 1) (hq : normSq q = 1) (v : Q) :
    loss p q v = normSq ((star p * q)*v - v*(star p*q)) := by
  have l : star p * p = 1 := by rw [star_mul_self,hp,coe_one]
  have r : star q * q = 1 := by rw [star_mul_self,hq,coe_one]
  have e : star p * (H q v - H p v) * q = (star p*q)*v - v*(star p*q) := by
    simp only [H,mul_sub,sub_mul,← mul_assoc,l,one_mul]
    simp only [mul_assoc,r,mul_one]
  rw [← e,map_mul,map_mul,normSq_star,hp,hq,one_mul,mul_one]
  rfl

theorem diagonal (hp : normSq p = 1) (hq : normSq q = 1) (c s : ℝ) :
    energy p q c s = 8 * (s^2*(star p*q).imI^2 + c^2*(star p*q).imJ^2 +
      (c^2+s^2)*(star p*q).imK^2) := by
  rw [energy,transfer hp hq,transfer hp hq]
  generalize star p * q = z
  simp [normSq_def', axis]
  ring

theorem lower (hp : normSq p = 1) (hq : normSq q = 1) (hs : s^2 ≤ c^2) :
    8*s^2*drift p q ≤ energy p q c s := by
  have h : normSq (star p*q) = 1 := by rw [map_mul,normSq_star,hp,hq,mul_one]
  rw [diagonal hp hq,drift]
  rw [normSq_def'] at h
  generalize star p * q = z at *
  have e : 1-z.re^2 = z.imI^2+z.imJ^2+z.imK^2 := by linarith
  rw [e]
  linarith only [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg z.imJ),
    mul_nonneg (sq_nonneg c) (sq_nonneg z.imK)]

theorem optimal (hs : s^2 ≤ c^2) (K : ℝ) :
    (∀ p q : Q, normSq p = 1 → normSq q = 1 →
      K * drift p q ≤ energy p q c s) ↔ K ≤ 8*s^2 := by
  constructor
  · intro h
    have hi : normSq (axis 1 0) = 1 := by norm_num [normSq_def',axis]
    have b := h 1 (axis 1 0) (map_one _) hi
    rw [diagonal (map_one _) hi] at b
    simpa [drift,axis] using b
  · intro h p q hp hq
    apply le_trans _ (lower hp hq hs)
    apply mul_le_mul_of_nonneg_right h
    have e : normSq (star p*q) = 1 := by rw [map_mul,normSq_star,hp,hq,mul_one]
    rw [normSq_def'] at e
    unfold drift
    generalize star p * q = z at *
    linarith [sq_nonneg z.imI,sq_nonneg z.imJ,sq_nonneg z.imK]

theorem orthogonal (hs : s^2 ≤ c^2) (hn : c^2+s^2 = 1) :
    (∀ p q : Q, normSq p = 1 → normSq q = 1 →
      4 * drift p q ≤ energy p q c s) ↔ c*c + s*(-s) = 0 := by
  rw [optimal hs]
  constructor <;> intro h <;> linarith

theorem inverse (hs : s^2 ≤ c^2) (hpos : 0 < s^2) (B : ℝ) (hb : 0 < B) :
    (∀ p q : Q, normSq p = 1 → normSq q = 1 →
      drift p q ≤ B * energy p q c s) ↔ 1/(8*s^2) ≤ B := by
  have e := optimal hs (1/B)
  rw [div_le_iff₀ hb,mul_comm] at e
  rw [div_le_iff₀ (by linarith : 0 < 8*s^2), ← e]
  simp only [div_mul_eq_mul_div,one_mul,div_le_iff₀ hb,mul_comm B]

#print axioms orthogonal
#print axioms inverse
#print axioms transfer
#print axioms diagonal
#print axioms lower
#print axioms optimal
end
end NativeHopfStability
