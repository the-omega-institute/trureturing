/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Field.Basic, mathlib/module/Mathlib.Algebra.Order.BigOperators.Group.Finset]
   utility: none
   digest: All-length scalar comparison recurrence, contradiction at final formal zero, backward equality and exact scalar path telescoping. -/

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
noncomputable section
namespace D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion

def target (a : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => (m+1 : ℕ) * a * p m / p (m+1)

def denom (a x : ℝ) (F : ℕ → ℝ) (m : ℕ) : ℝ :=
  x + (m : ℝ) * a - (x+1) * F m

def Formal (a x : ℝ) (p : ℕ → ℝ) : Prop :=
  p 0 = 1 ∧ p 1 = x ∧
    ∀ m : ℕ, p (m+2) = (x + (m+1 : ℕ) * a) * p (m+1) -
      (x+1) * (m+1 : ℕ) * a * p m

theorem target_denom (a x : ℝ) (p : ℕ → ℝ) (hf : Formal a x p)
    (m : ℕ) (hp : p m ≠ 0) :
    denom a x (target a p) m = p (m+1) / p m := by
  cases m with
  | zero => simp [denom, target, hf.1, hf.2.1]
  | succ m =>
    have hrec := hf.2.2 m
    simp only [denom, target]
    rw [show m + 1 + 1 = m + 2 by omega, hrec]
    field_simp

theorem target_step (a x : ℝ) (p : ℕ → ℝ) (hf : Formal a x p)
    (m : ℕ) (hp : p m ≠ 0) (hq : p (m+1) ≠ 0) :
    target a p (m+1) = (m+1 : ℕ) * a / denom a x (target a p) m := by
  rw [target_denom a x p hf m hp]
  simp only [target]
  field_simp

/-- Scalar averaged diagonal inverse trace lower step; no equal-rank input. -/
theorem lower_step (a x : ℝ) (p F : ℕ → ℝ) (ha : 0 < a) (hx : 0 < x+1)
    (hf : Formal a x p) (m : ℕ) (hp : 0 < p m) (hq : 0 < p (m+1))
    (hlo : target a p m ≤ F m)
    (hd : 0 < denom a x F m)
    (hs : (m+1 : ℕ) * a / denom a x F m ≤ F (m+1)) :
    target a p (m+1) ≤ F (m+1) := by
  rw [target_step a x p hf m hp.ne' hq.ne']
  have hdt : denom a x (target a p) m = p (m+1) / p m :=
    target_denom a x p hf m hp.ne'
  have hden : denom a x F m ≤ denom a x (target a p) m := by
    unfold denom
    linarith [mul_le_mul_of_nonneg_left hlo hx.le]
  apply le_trans _ hs
  exact div_le_div_of_nonneg_left (by positivity) hd hden

theorem recurrence_lower (a x : ℝ) (p F : ℕ → ℝ) (k : ℕ)
    (ha : 0 < a) (hx : 0 < x+1) (hf : Formal a x p)
    (hp : ∀ m < k, 0 < p m)
    (h0 : F 0 = 0)
    (hd : ∀ m, m+1 < k → 0 < denom a x F m)
    (hs : ∀ m, m+1 < k → (m+1 : ℕ) * a / denom a x F m ≤ F (m+1)) :
    ∀ m < k, target a p m ≤ F m := by
  intro m
  induction m with
  | zero => intro _; simp [target, h0]
  | succ m ih =>
    intro hm
    exact lower_step a x p F ha hx hf m (hp m (by omega)) (hp (m+1) hm)
      (ih (by omega)) (hd m hm) (hs m hm)

/-- Formal largest-root comparison forbids a strictly positive final Schur
trace denominator, all recurrence lengths simultaneously. -/
theorem final_denominator_nonpositive (a x : ℝ) (p F : ℕ → ℝ) (K : ℕ)
    (ha : 0 < a) (hx : 0 < x+1) (hf : Formal a x p)
    (hp : ∀ m < K+1, 0 < p m) (hz : p (K+1) = 0)
    (h0 : F 0 = 0)
    (hd : ∀ m, m+1 < K+1 → 0 < denom a x F m)
    (hs : ∀ m, m+1 < K+1 → (m+1 : ℕ) * a / denom a x F m ≤ F (m+1)) :
    denom a x F K ≤ 0 := by
  have hlo := recurrence_lower a x p F (K+1) ha hx hf hp h0 hd hs K (by omega)
  have ht := target_denom a x p hf K (hp K (by omega)).ne'
  rw [hz, zero_div] at ht
  unfold denom at ht ⊢
  linarith [mul_le_mul_of_nonneg_left hlo hx.le]

/-- Equality in a later resolvent trace forces equality in its previous
scalar comparison, because the reciprocal is strictly monotone. -/
theorem equality_step (a x : ℝ) (p F : ℕ → ℝ) (ha : 0 < a) (hx : 0 < x+1)
    (hf : Formal a x p) (m : ℕ) (hp : 0 < p m) (hq : 0 < p (m+1))
    (hlo : target a p m ≤ F m)
    (hd : 0 < denom a x F m)
    (hs : (m+1 : ℕ) * a / denom a x F m ≤ F (m+1))
    (he : F (m+1) = target a p (m+1)) : F m = target a p m := by
  apply le_antisymm _ hlo
  by_contra! h
  have hden : denom a x F m < denom a x (target a p) m := by
    unfold denom
    linarith [mul_lt_mul_of_pos_left h hx]
  have hlt := div_lt_div_of_pos_left
    (by positivity : 0 < (↑(m+1) : ℝ) * a) hd hden
  rw [← target_step a x p hf m hp.ne' hq.ne'] at hlt
  linarith

theorem final_trace_equality (a x : ℝ) (p F : ℕ → ℝ) (K : ℕ)
    (ha : 0 < a) (hx : 0 < x+1) (hf : Formal a x p)
    (hp : ∀ m < K+1, 0 < p m) (hz : p (K+1) = 0)
    (h0 : F 0 = 0)
    (hd : ∀ m, m+1 < K+1 → 0 < denom a x F m)
    (hs : ∀ m, m+1 < K+1 → (m+1 : ℕ) * a / denom a x F m ≤ F (m+1))
    (he : 0 ≤ denom a x F K) :
    ∀ m ≤ K, F m = target a p m := by
  have hlo := recurrence_lower a x p F (K+1) ha hx hf hp h0 hd hs
  have ht := target_denom a x p hf K (hp K (by omega)).ne'
  rw [hz, zero_div] at ht
  have hK : F K = target a p K := by
    apply le_antisymm _ (hlo K (by omega))
    by_contra! h
    unfold denom at ht he
    linarith [mul_lt_mul_of_pos_left h hx]
  have back : ∀ j : ℕ, j ≤ K → F (K-j) = target a p (K-j) := by
    intro j
    induction j with
    | zero => intro _; simpa using hK
    | succ j ih =>
      intro hj
      have hm : K-(j+1)+1 = K-j := by omega
      apply equality_step a x p F ha hx hf (K-(j+1))
      · apply hp; omega
      · apply hp; omega
      · apply hlo; omega
      · apply hd; omega
      · apply hs; omega
      · rw [hm]
        exact ih (by omega)
  intro m hm
  have hh := back (K-m) (by omega)
  simpa only [show K-(K-m)=m by omega] using hh

/-- Convert the actual inverse-trace Cauchy product (mean occupied block
dimension alpha) to the scalar reciprocal comparison. -/
theorem step_from_trace_product (a x : ℝ) (F : ℕ → ℝ) (m : ℕ)
    (ha : 0 < a) (hd : 0 < denom a x F m)
    (hc : a^2 ≤ (a * denom a x F m) * (F (m+1) / (m+1:ℕ))) :
    (m+1 : ℕ) * a / denom a x F m ≤ F (m+1) := by
  have hm : 0 < (↑(m+1) : ℝ) := by positivity
  have hratio : a ≤ denom a x F m * (F (m+1) / (m+1:ℕ)) := by
    apply (mul_le_mul_iff_of_pos_left ha).mp
    simpa [pow_two, mul_assoc] using hc
  have hratio' : a ≤ (denom a x F m * F (m+1)) / (↑(m+1) : ℝ) := by
    simpa [mul_div_assoc] using hratio
  have hmul := (le_div_iff₀ hm).mp hratio'
  apply (div_le_iff₀ hd).mpr
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmul

/-- Scalar factors in the simple directed-cycle Schur expansion telescope
over the residual sizes; all lengths, not a finite-order computation. -/
theorem scalar_path_telescope (p : ℕ → ℝ) (b l : ℕ)
    (hp : ∀ j ≤ l, p (b+j) ≠ 0) :
    (∏ j ∈ Finset.range l, p (b+j) / p (b+j+1)) = p b / p (b+l) := by
  induction l with
  | zero =>
    have hb : p b ≠ 0 := by simpa using hp 0 (by omega)
    simp [hb]
  | succ l ih =>
    rw [Finset.prod_range_succ, ih (fun j hj => hp j (by omega))]
    rw [show b+(l+1)=b+l+1 by omega]
    have h1 := hp l (by omega)
    have h2 := hp (l+1) (by omega)
    rw [show b+(l+1)=b+l+1 by omega] at h2
    field_simp

end D5.S3.Quantum.Measurement.HigherUnbiased.SchurScalarRecursion
