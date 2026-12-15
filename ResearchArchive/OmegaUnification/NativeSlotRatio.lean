import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
namespace NativeSlotRatio
open Real
noncomputable section

def bit (p x : ℝ) (a : Bool) := if a then x/p else (1-x)/(1-p)
def debit (p g v β q r : ℝ) (a b : Bool) :=
  2*g*v^2 / (β * √(p*r^2*(1-p*r^2))) * bit p (p*r^2) a * bit p q b

theorem bounded (p g v β q r C : ℝ) (a b : Bool)
    (hp : 0 < p) (ht : p ≤ 1/2) (hr : 0 < r) (hu : p*r^2 ≤ 1/2)
    (hb : 0 < β) (hq : 0 ≤ q) (hq' : q ≤ 1) (hv : v^2 ≤ 1)
    (hg : 0 ≤ g) (hc : g ≤ C*p*√p) (hc' : 0 ≤ C) :
    debit p g v β q r a b ≤ 4*C*(r^2+2)/(β*r) := by
  have h : 0 < 1-p := by linarith
  have t : 0 < 1-p*r^2 := by linarith
  have e : bit p (p*r^2) a ≤ r^2+2 := by
    unfold bit
    split
    · rw [mul_div_cancel_left₀ _ hp.ne']
      linarith
    · apply le_trans _ (show (2:ℝ) ≤ r^2+2 by nlinarith)
      rw [div_le_iff₀ h]
      nlinarith [show 0 ≤ p*r^2 by positivity]
  have l : bit p q b ≤ 1/p := by
    unfold bit
    split
    · exact div_le_div_of_nonneg_right hq' hp.le
    · exact div_le_div₀ (by linarith) (by linarith) hp (by linarith)
  have d : r*√p/2 ≤ √(p*r^2*(1-p*r^2)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    rw [div_pow,mul_pow,Real.sq_sqrt hp.le]
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ p*r^2 by positivity)]
  unfold debit
  have k : 2*g*v^2 / (β * √(p*r^2*(1-p*r^2))) ≤
      2*(C*p*√p) / (β*(r*√p/2)) := by
    apply div_le_div₀ (by positivity) _ (by positivity) (mul_le_mul_of_nonneg_left d hb.le)
    nlinarith [mul_le_mul_of_nonneg_left hv hg]
  have en : 0 ≤ bit p (p*r^2) a := by unfold bit; split <;> positivity
  have ln : 0 ≤ bit p q b := by
    have := sub_nonneg.mpr hq'
    unfold bit
    split <;> positivity
  refine le_trans (mul_le_mul (mul_le_mul k e en (by positivity)) l ln (by positivity)) ?_
  exact le_of_eq (by field_simp; ring)

def budget (C β : ℝ) (r : Fin 22 → Fin 15 → ℝ) :=
  6*C + ∑ m, ∑ i, 4*C*((r m i)^2+2)/(β*r m i)

theorem uniform (p g v β q C w : ℝ) (r : Fin 22 → Fin 15 → ℝ)
    (hp : 0 < p) (ht : p ≤ 1/2) (hr : ∀ m i, 0 < r m i)
    (hu : ∀ m i, p*(r m i)^2 ≤ 1/2)
    (hb : 0 < β) (hq : 0 ≤ q) (hq' : q ≤ 1) (hv : v^2 ≤ 1)
    (hg : 0 ≤ g) (hc : g ≤ C*p*√p) (hc' : 0 ≤ C) (hw : 0 ≤ w) :
    0 ≤ budget C β r ∧ ∀ (m : Fin 22) (a b : Fin 15 → Bool) (k : ℕ), k ≤ 6 →
      -budget C β r ≤ w + g*(k*((1-p)/p)+(6-(k:ℝ))*(p/(1-p))-6) -
        ∑ i, debit p g v β q (r m i) (a i) (b i) := by
  let f := fun m => ∑ i, 4*C*((r m i)^2+2)/(β*r m i)
  have pos : ∀ m, 0 ≤ f m := by
    intro m
    exact Finset.sum_nonneg fun i _ => by have := hr m i; positivity
  change 0 ≤ 6*C + ∑ m, f m ∧ _
  refine ⟨add_nonneg (by positivity) (Finset.sum_nonneg fun m _ => pos m), ?_⟩
  intro m a b k hk
  have d : ∑ i, debit p g v β q (r m i) (a i) (b i) ≤ ∑ j, f j :=
    le_trans (show _ ≤ f m from Finset.sum_le_sum fun i _ =>
      bounded _ _ _ _ _ _ _ _ _ hp ht (hr m i) (hu m i) hb hq hq' hv hg hc hc')
      (Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ m))
  have s : √p ≤ 1 := by rw [Real.sqrt_le_iff]; constructor <;> linarith
  have gc := hc.trans ((mul_le_of_le_one_right (by positivity) s).trans
    (mul_le_of_le_one_right hc' (by linarith)))
  have h : 0 ≤ 1-p := by linarith
  have t : 0 ≤ 6-(k:ℝ) := sub_nonneg.mpr (by exact_mod_cast hk)
  have n : 0 ≤ g*(k*((1-p)/p)+(6-(k:ℝ))*(p/(1-p))) := by positivity
  change -(6*C + ∑ j, f j) ≤ _
  linarith

#print axioms uniform
#print axioms bounded
end
end NativeSlotRatio
