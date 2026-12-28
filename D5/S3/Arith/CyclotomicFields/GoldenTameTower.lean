/- GID: D5/S3/Arith/CyclotomicFields/GoldenTameTower
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenTameTower
   mirror-E: none(waiver:finite-tame-growth-arithmetic)
   anchors: []
   utility: none
   digest: Exact arithmetic crossing and additive growth after the principal-unit threshold, with finite signed weight refinement. -/
import D5.S3.Arith.CyclotomicFields.GoldenAnalyticMoment
import Mathlib.Tactic

open Finset
namespace D5.S3.Arith.CyclotomicFields.GoldenTameTower

theorem weighted_refinement (r : ℕ) (m b : ZMod 5)
    (hr : (r:ZMod 5) ≠ 0) (hm : m ≠ 0) (c : ℤ) :
    (∑ t ∈ Finset.range r, c * GoldenAnalyticMoment.weight ((r:ZMod 5)*m) (b+m*(t:ZMod 5))) =
      c * GoldenAnalyticMoment.weight m b := by
  rw [← Finset.mul_sum, GoldenAnalyticMoment.weight_full_distribution r m b hr hm]

theorem recurrence_strict (p a b : ℚ) (hp : 1 < p) (ha : 0 < a)
    (h : min (p*a) (a+1) ≤ b) : a < b := by
  have h1 : a < p*a := by nlinarith
  have h2 : a < a+1 := by linarith
  exact lt_of_lt_of_le (lt_min h1 h2) h

theorem recurrence_low (p a b : ℚ) (h : min (p*a) (a+1) ≤ b)
    (hlow : (p-1)*a ≤ 1) : p*a ≤ b := by
  have hle : p*a ≤ a+1 := by nlinarith
  rwa [min_eq_left hle] at h

theorem recurrence_positive (p : ℚ) (x : ℕ → ℚ) (hp : 1 < p)
    (h0 : 0 < x 0) (hstep : ∀ j, min (p*x j) (x j+1) ≤ x (j+1)) :
    ∀ j, 0 < x j := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    exact lt_trans ih (recurrence_strict p (x j) (x (j+1)) hp ih (hstep j))

theorem below_threshold_product (p : ℚ) (x : ℕ → ℚ) (hp : 1 < p)
    (h0 : 0 < x 0) (hstep : ∀ j, min (p*x j) (x j+1) ≤ x (j+1)) :
    ∀ j, (p-1)*x j ≤ 1 → p^j*x 0 ≤ x j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hlow
    have hpos := recurrence_positive p x hp h0 hstep j
    have hlt := recurrence_strict p (x j) (x (j+1)) hp hpos (hstep j)
    have hprev : (p-1)*x j ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hlt.le (by linarith)) hlow
    have hmul := mul_le_mul_of_nonneg_left (ih hprev) (show 0≤p by linarith)
    have hnext := recurrence_low p (x j) (x (j+1)) (hstep j) hprev
    calc
      p^(j+1)*x 0 = p*(p^j*x 0) := by rw [pow_succ]; ring
      _ ≤ p*x j := hmul
      _ ≤ x (j+1) := hnext

theorem rank_crossing (p lam : ℚ) (x : ℕ → ℚ) (R : ℕ) (hp : 1 < p)
    (_hlam : 0 < lam) (h0 : 0 < x 0) (hstart : 1 ≤ lam*x 0)
    (hstep : ∀ j, min (p*x j) (x j+1) ≤ x (j+1))
    (hR : lam < (p-1)*p^R) :
    1 < (p-1)*x R := by
  by_contra! hlow
  have hprod := below_threshold_product p x hp h0 hstep R hlow
  have hmul := mul_le_mul_of_nonneg_left hprod (show 0≤p-1 by linarith)
  have hstrict := mul_lt_mul_of_pos_right hR h0
  have hbad : (1:ℚ) < 1 := calc
    1 ≤ lam*x 0 := hstart
    _ < ((p-1)*p^R)*x 0 := hstrict
    _ = (p-1)*(p^R*x 0) := by ring
    _ ≤ (p-1)*x R := hmul
    _ ≤ 1 := hlow
  exact (lt_irrefl _ hbad)

theorem linear_after_threshold (p : ℚ) (x : ℕ → ℚ) (R : ℕ) (hp : 1 < p)
    (hR : 1 < (p-1)*x R)
    (hlinear : ∀ j, 1 < (p-1)*x j → x (j+1) = x j+1) :
    ∀ k, x (R+k) = x R + k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : (0:ℚ)≤k := by positivity
    have hthr : 1 < (p-1)*x (R+k) := by rw [ih]; nlinarith
    have h := hlinear (R+k) hthr
    rw [Nat.add_succ, h, ih, Nat.cast_succ]
    ring

theorem total_linear_growth {I : Type*} [Fintype I] (x : I → ℕ → ℚ) (R k : ℕ)
    (h : ∀ i, x i (R+k) = x i R + k) :
    (∑ i, x i (R+k)) = (∑ i, x i R)+(Fintype.card I:ℚ)*k := by
  simp [h, Finset.sum_add_distrib, nsmul_eq_mul]

end D5.S3.Arith.CyclotomicFields.GoldenTameTower
