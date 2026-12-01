/- GID: D5/S1/Dynamics/UniformRelativeRetention
   generality: G
   mirror-B: D5/B/S1/Dynamics/UniformRelativeRetention
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit uniform relative lower bound from local drift and contracting loss. -/

module

public import Mathlib.Analysis.ODE.DiscreteGronwall
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Local drift gives a bounded entry time; geometric loss controls every later horizon. -/

open Finset

namespace D5.S1.Dynamics.UniformRelativeRetention

private theorem positive_orbit {a : ℝ} {H : ℕ → ℝ} (ha : 0 < a)
    (h0 : 0 < H 0) (hlower : ∀ n, a * H n ≤ H (n + 1)) : ∀ n, 0 < H n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => exact lt_of_lt_of_le (mul_pos ha ih) (hlower n)

private theorem power_lower {a : ℝ} {H : ℕ → ℝ} (ha : 0 ≤ a)
    (hlower : ∀ n, a * H n ≤ H (n + 1)) (j n : ℕ) :
    a ^ n * H j ≤ H (j + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      a ^ (n + 1) * H j = a * (a ^ n * H j) := by ring
      _ ≤ a * H (j + n) := mul_le_mul_of_nonneg_left ih ha
      _ ≤ H (j + (n + 1)) := by simpa [Nat.add_assoc] using hlower (j + n)

private theorem tail_lower {a q tau K : ℝ} {H t : ℕ → ℝ}
    (ha : 0 < a) (hq : 0 ≤ q) (hq1 : q < 1) (htau : tau ≤ 1) (hK : 0 ≤ K)
    (hH : ∀ n, 0 < H n) (hlower : ∀ n, a * H n ≤ H (n + 1))
    (hcontract : ∀ n, tau ≤ t n → 1 - t (n + 1) ≤ q * (1 - t n))
    (hloss : ∀ n, tau ≤ t n → H n - H (n + 1) ≤ K * Real.sqrt (1 - t n) * H n)
    (ht0 : tau ≤ t 0) (n : ℕ) :
    H 0 * Real.exp (-K * Real.sqrt (1 - tau) / (a * (1 - Real.sqrt q))) ≤ H n := by
  let r := Real.sqrt q
  let s := Real.sqrt (1 - tau)
  let d := K * s / a
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hq1)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hd : 0 ≤ d := div_nonneg (mul_nonneg hK hs) ha.le
  have ht : ∀ k, tau ≤ t k := by
    intro k
    induction k with
    | zero => exact ht0
    | succ k ih =>
      have hc := hcontract k ih
      have hb := mul_le_mul_of_nonneg_left (show 1 - t k ≤ 1 - tau by linarith) hq
      have he := mul_le_of_le_one_left (show 0 ≤ 1 - tau by linarith) hq1.le
      linarith
  have hroot : ∀ k, Real.sqrt (1 - t k) ≤ s * r ^ k := by
    intro k
    induction k with
    | zero => simpa [s] using Real.sqrt_le_sqrt (show 1 - t 0 ≤ 1 - tau by linarith [ht0])
    | succ k ih =>
      calc
        Real.sqrt (1 - t (k + 1)) ≤ Real.sqrt (q * (1 - t k)) :=
          Real.sqrt_le_sqrt (hcontract k (ht k))
        _ = r * Real.sqrt (1 - t k) := Real.sqrt_mul hq _
        _ ≤ r * (s * r ^ k) := mul_le_mul_of_nonneg_left ih hr0
        _ = s * r ^ (k + 1) := by ring
  have hrec (k : ℕ) : 1 / H (k + 1) ≤ (1 + d * r ^ k) * (1 / H k) + 0 := by
    have hb := hlower k
    have hc := hloss k (ht k)
    have hs' := hroot k
    have hcs : H k - H (k + 1) ≤ K * (s * r ^ k) * H k :=
      hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' hK) (hH k).le)
    have heq : K * (s * r ^ k) = a * (d * r ^ k) := by
      dsimp [d]
      field_simp [ha.ne'] <;> ring
    rw [heq] at hcs
    have hp := mul_le_mul_of_nonneg_left hb (mul_nonneg hd (pow_nonneg hr0 k))
    have hbound : H k ≤ (1 + d * r ^ k) * H (k + 1) := by nlinarith
    have hb' : (1 : ℝ) / H (k + 1) ≤ (1 + d * r ^ k) / H k :=
      (div_le_div_iff₀ (hH (k + 1)) (hH k)).2 (by simpa using hbound)
    simpa only [mul_one_div, add_zero] using hb'
  have hg := discrete_gronwall (u := fun k => 1 / H k) (b := fun _ => 0)
    (c := fun k => d * r ^ k) (n₀ := 0) (div_nonneg zero_le_one (hH 0).le)
    (fun k _ => hrec k) (fun k _ => mul_nonneg hd (pow_nonneg hr0 k))
    (fun _ _ => le_rfl) (n := n) (Nat.zero_le n)
  have hsum : (∑ k ∈ Ico 0 n, d * r ^ k) ≤ K * s / (a * (1 - r)) := by
    rw [← mul_sum]
    have hb := mul_le_mul_of_nonneg_left
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hr0 hr1) hd
    simpa only [pow_zero, mul_one, d, div_mul_eq_div_mul_one_div] using hb
  have hgr : 1 / H n ≤ Real.exp (K * s / (a * (1 - r))) / H 0 := by
    calc
      1 / H n ≤ (1 / H 0) * Real.exp (∑ i ∈ Ico 0 n, d * r ^ i) := by simpa using hg
      _ ≤ (1 / H 0) * Real.exp (K * s / (a * (1 - r))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum)
          (div_nonneg zero_le_one (hH 0).le)
      _ = _ := by ring
  have hcross : H 0 ≤ Real.exp (K * s / (a * (1 - r))) * H n := by
    have hh := (div_le_div_iff₀ (hH n) (hH 0)).mp hgr
    simpa using hh
  have hh := mul_le_mul_of_nonneg_left hcross
    (Real.exp_pos (-(K * s / (a * (1 - r))))).le
  have he : Real.exp (-(K * s / (a * (1 - r)))) *
      Real.exp (K * s / (a * (1 - r))) = 1 := by rw [← Real.exp_add]; simp
  rw [← mul_assoc, he, one_mul] at hh
  simpa [r, s, neg_mul, neg_div, mul_comm] using hh

end D5.S1.Dynamics.UniformRelativeRetention
