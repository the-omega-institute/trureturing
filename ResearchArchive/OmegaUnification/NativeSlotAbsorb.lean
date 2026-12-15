import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic
namespace NativeSlotAbsorb
open Filter Asymptotics
noncomputable section

theorem reserve {p d : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 ≤ p n)
    (hd : ∀ᶠ n in atTop, 0 ≤ d n) (h : p =o[atTop] d)
    (k : ℕ) (B c : ℝ) (hb : 0 ≤ B) (hc : 0 < c) :
    ∀ᶠ n in atTop, B * p n ^ (k+1) ≤ c * d n * p n ^ k := by
  filter_upwards [hp,hd,h.def (show 0 < c/(B+1) by positivity)] with n a b e
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg a,abs_of_nonneg b,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < B+1)] at e
  rw [pow_succ',← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg a _)

theorem simultaneous {p D L : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 ≤ p n)
    (hd : ∀ᶠ n in atTop, 0 ≤ D n) (hl : ∀ᶠ n in atTop, 0 ≤ L n)
    (hD : p =o[atTop] D) (hL : p =o[atTop] (fun n => D n * L n))
    (A B c e : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ (low high shift : ℝ) (cost : Fin 22 → ℝ),
      c * D n * p n ^ 2 ≤ low → e * (D n * L n) * p n ^ 3 ≤ high →
      |shift| ≤ A * p n ^ 3 → (∀ i, cost i ≤ B * p n ^ 4) →
      low/2 ≤ low + shift ∧ high/2 ≤ high - ∑ i, cost i := by
  have pos : ∀ᶠ n in atTop, 0 ≤ D n * L n := by
    filter_upwards [hd,hl] with n a b using mul_nonneg a b
  filter_upwards [reserve hp hd hD 2 A (c/2) ha (by positivity),
    reserve hp pos hL 3 (22*B) (e/2) (by positivity) (by positivity)] with n l r
  intro low high shift cost u v w t
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => t i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  norm_num at s
  constructor
  · linarith [(abs_le.mp w).1]
  · linarith

#print axioms simultaneous
end
end NativeSlotAbsorb
