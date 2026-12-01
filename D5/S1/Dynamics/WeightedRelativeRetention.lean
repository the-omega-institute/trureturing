/- GID: D5/S1/Dynamics/WeightedRelativeRetention
   generality: G
   mirror-B: D5/B/S1/Dynamics/WeightedRelativeRetention
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quadratic pre-entry loss and contracting tail loss give uniform relative retention. -/

module

public import D5.S1.Dynamics.UniformRelativeRetention
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Multiplicative progress controls stopped quadratic energy without bounding entry time. -/

open Finset

namespace D5.S1.Dynamics.WeightedRelativeRetention

/-- The terminal point of the stopped prefix, rather than the entry overshoot,
controls its entire quadratic energy. -/
private theorem stopped_quadratic_energy {gamma tau : ℝ} {t : ℕ → ℝ}
    (hgamma : 1 < gamma) (htau : 0 ≤ tau) (ht : ∀ k, 0 ≤ t k)
    (hprogress : ∀ k, t k < tau → gamma * t k ≤ t (k + 1))
    (N : ℕ) (hstop : ∀ k < N, t k < tau) :
    (∑ k ∈ range N, t k ^ 2) ≤ tau ^ 2 / (1 - (gamma⁻¹) ^ 2) := by
  let r := gamma⁻¹
  have hg : 0 < gamma := lt_trans zero_lt_one hgamma
  have hr0 : 0 ≤ r := (inv_pos.mpr hg).le
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hgamma
  have hd : 0 < 1 - r ^ 2 := by nlinarith
  have anchored : ∀ k, (∀ i < k, gamma * t i ≤ t (i + 1)) →
      (∑ i ∈ range (k + 1), t i ^ 2) ≤ t k ^ 2 / (1 - r ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [sum_range_succ, sum_range_zero, zero_add]
      apply (le_div_iff₀ hd).2
      nlinarith [sq_nonneg r, sq_nonneg (t 0), mul_nonneg (sq_nonneg r) (sq_nonneg (t 0))]
    | succ k ih =>
      intro hp
      have hi := ih (fun i hi => hp i (by omega))
      have hb := mul_le_mul_of_nonneg_left (hp k (by omega)) hr0
      have hb' : t k ≤ r * t (k + 1) := by
        simpa [r, ← mul_assoc, hg.ne'] using hb
      have hs := (sq_le_sq₀ (ht k) (mul_nonneg hr0 (ht (k + 1)))).2 hb'
      rw [mul_pow] at hs
      have hi' := (le_div_iff₀ hd).1 hi
      rw [sum_range_succ]
      apply (le_div_iff₀ hd).2
      nlinarith
  cases N with
  | zero =>
    change 0 ≤ tau ^ 2 / (1 - r ^ 2)
    exact div_nonneg (sq_nonneg tau) hd.le
  | succ k =>
    have hb := anchored k (fun i hi => hprogress i (hstop i (by omega)))
    have hs := (sq_le_sq₀ (ht k) htau).2 (hstop k (by omega)).le
    exact hb.trans (div_le_div_of_nonneg_right hs hd.le)

private theorem prefix_lower {a gamma tau L : ℝ} {H t : ℕ → ℝ}
    (ha : 0 < a) (hgamma : 1 < gamma) (htau : 0 ≤ tau) (hL : 0 ≤ L)
    (hH : ∀ k, 0 < H k) (hlower : ∀ k, a * H k ≤ H (k + 1))
    (hmono : ∀ k, H (k + 1) ≤ H k) (ht : ∀ k, 0 ≤ t k)
    (hprogress : ∀ k, t k < tau → gamma * t k ≤ t (k + 1))
    (hloss : ∀ k, t k < tau → H k - H (k + 1) ≤ L * t k ^ 2 * H k)
    (N : ℕ) (hstop : ∀ k < N, t k < tau) :
    H 0 * Real.exp (-(L * tau ^ 2 / (1 - (gamma⁻¹) ^ 2)) / a) ≤ H N := by
  let c := fun k => (H k - H (k + 1)) / (a * H k)
  have hc : ∀ k, 0 ≤ c k := fun k =>
    div_nonneg (sub_nonneg.mpr (hmono k)) (mul_pos ha (hH k)).le
  have hrec (k : ℕ) : 1 / H (k + 1) ≤ (1 + c k) * (1 / H k) + 0 := by
    have heq : H k - H (k + 1) = a * H k * c k := by
      dsimp [c]
      field_simp [ha.ne', (hH k).ne']
    have hp := mul_le_mul_of_nonneg_right (hlower k) (hc k)
    have hb : H k ≤ (1 + c k) * H (k + 1) := by nlinarith
    have hb' : (1 : ℝ) / H (k + 1) ≤ (1 + c k) / H k :=
      (div_le_div_iff₀ (hH (k + 1)) (hH k)).2 (by simpa using hb)
    simpa only [mul_one_div, add_zero] using hb'
  have hg := discrete_gronwall (u := fun k => 1 / H k) (b := fun _ => 0)
    (c := c) (n₀ := 0) (div_nonneg zero_le_one (hH 0).le)
    (fun k _ => hrec k) (fun k _ => hc k) (fun _ _ => le_rfl)
    (n := N) (Nat.zero_le N)
  have hsum : (∑ k ∈ Ico 0 N, c k) ≤
      (L * tau ^ 2 / (1 - (gamma⁻¹) ^ 2)) / a := by
    calc
      (∑ k ∈ Ico 0 N, c k) ≤ ∑ k ∈ Ico 0 N, (L / a) * t k ^ 2 := by
        apply sum_le_sum
        intro k hk
        have hkN := (mem_Ico.mp hk).2
        have hb := hloss k (hstop k hkN)
        change (H k - H (k + 1)) / (a * H k) ≤ (L / a) * t k ^ 2
        apply (div_le_iff₀ (mul_pos ha (hH k))).2
        calc
          H k - H (k + 1) ≤ L * t k ^ 2 * H k := hb
          _ = (L / a * t k ^ 2) * (a * H k) := by field_simp [ha.ne']
      _ = (L / a) * ∑ k ∈ range N, t k ^ 2 := by rw [← mul_sum]; simp
      _ ≤ (L / a) * (tau ^ 2 / (1 - (gamma⁻¹) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (stopped_quadratic_energy hgamma htau ht hprogress N hstop) (div_nonneg hL ha.le)
      _ = _ := by ring
  have hgr : 1 / H N ≤ Real.exp ((L * tau ^ 2 / (1 - (gamma⁻¹) ^ 2)) / a) / H 0 := by
    calc
      1 / H N ≤ (1 / H 0) * Real.exp (∑ k ∈ Ico 0 N, c k) := by simpa using hg
      _ ≤ (1 / H 0) * Real.exp ((L * tau ^ 2 / (1 - (gamma⁻¹) ^ 2)) / a) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum)
          (div_nonneg zero_le_one (hH 0).le)
      _ = _ := by ring
  have hcross : H 0 ≤ Real.exp ((L * tau ^ 2 / (1 - (gamma⁻¹) ^ 2)) / a) * H N := by
    simpa using (div_le_div_iff₀ (hH N) (hH 0)).1 hgr
  have hm := mul_le_mul_of_nonneg_left hcross
    (Real.exp_pos (-((L * tau ^ 2 / (1 - (gamma⁻¹) ^ 2)) / a))).le
  have he : Real.exp (-((L * tau ^ 2 / (1 - (gamma⁻¹) ^ 2)) / a)) *
      Real.exp ((L * tau ^ 2 / (1 - (gamma⁻¹) ^ 2)) / a) = 1 := by
    rw [← Real.exp_add]; simp
  rw [← mul_assoc, he, one_mul] at hm
  simpa [neg_div, mul_comm] using hm

private theorem strip_lower {a gamma q tau L K : ℝ} {H t : ℕ → ℝ}
    (ha : 0 < a) (hgamma : 1 < gamma) (hq : 0 ≤ q) (hq1 : q < 1)
    (htau : 0 < tau) (htau1 : tau ≤ 1) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hH : ∀ k, 0 < H k) (hlower : ∀ k, a * H k ≤ H (k + 1))
    (hmono : ∀ k, H (k + 1) ≤ H k) (ht : ∀ k, 0 < t k)
    (hprogress : ∀ k, t k < tau → gamma * t k ≤ t (k + 1))
    (hquad : ∀ k, t k < tau → H k - H (k + 1) ≤ L * t k ^ 2 * H k)
    (hcontract : ∀ k, tau ≤ t k → 1 - t (k + 1) ≤ q * (1 - t k))
    (hloss : ∀ k, tau ≤ t k → H k - H (k + 1) ≤ K * Real.sqrt (1 - t k) * H k)
    (n : ℕ) :
    H 0 * Real.exp (-(L * tau ^ 2 / (1 - (gamma⁻¹) ^ 2) +
      K * Real.sqrt (1 - tau) / (1 - Real.sqrt q)) / a) ≤ H n := by
  let B := L * tau ^ 2 / (1 - (gamma⁻¹) ^ 2)
  let T := K * Real.sqrt (1 - tau) / (1 - Real.sqrt q)
  have hr : 0 < 1 - Real.sqrt q := by
    have hh : Real.sqrt q < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hq1)
    linarith
  have hT : 0 ≤ T := div_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) hr.le
  have hsplit : Real.exp (-(B + T) / a) = Real.exp (-B / a) * Real.exp (-T / a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  by_cases hex : ∃ j ≤ n, tau ≤ t j
  · let j := Nat.find hex
    have hjn : j ≤ n := (Nat.find_spec hex).1
    have hjt : tau ≤ t j := (Nat.find_spec hex).2
    have hstop : ∀ k < j, t k < tau := by
      intro k hk
      by_contra hb
      exact Nat.find_min hex hk ⟨by omega, le_of_not_gt hb⟩
    have hpre := prefix_lower ha hgamma htau.le hL hH hlower hmono
      (fun k => (ht k).le) hprogress hquad j hstop
    have htail := UniformRelativeRetention.tail_lower
      (H := fun k => H (j + k)) (t := fun k => t (j + k))
      ha hq hq1 htau1 hK (fun k => hH (j + k))
      (fun k => by simpa [Nat.add_assoc] using hlower (j + k))
      (fun k hk => by simpa [Nat.add_assoc] using hcontract (j + k) hk)
      (fun k hk => by simpa [Nat.add_assoc] using hloss (j + k) hk)
      (by simpa using hjt) (n - j)
    have hteq : -K * Real.sqrt (1 - tau) / (a * (1 - Real.sqrt q)) = -T / a := by
      dsimp [T]
      rw [div_mul_eq_div_div]
      ring
    rw [hteq] at htail
    simp only [Nat.add_sub_of_le hjn, Nat.add_zero] at htail
    change H 0 * Real.exp (-(B + T) / a) ≤ H n
    rw [hsplit, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le).trans htail
  · have hstop : ∀ k < n, t k < tau := by
      intro k hk
      by_contra hb
      exact hex ⟨k, by omega, le_of_not_gt hb⟩
    have hpre := prefix_lower ha hgamma htau.le hL hH hlower hmono
      (fun k => (ht k).le) hprogress hquad n hstop
    have he : Real.exp (-(B + T) / a) ≤ Real.exp (-B / a) := by
      apply Real.exp_le_exp.mpr
      exact (div_le_div_of_nonneg_right (by linarith : -(B + T) ≤ -B) ha.le)
    exact (mul_le_mul_of_nonneg_left he (hH 0).le).trans hpre

/-- One coefficient works for every horizon and every pair of admissible sequences,
without an upper bound on progress or a bound on its entry time. -/
public theorem uniform_relative_retention
    (a h gamma q tau L K : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (hgamma : 1 < gamma) (hq : 0 ≤ q) (hq1 : q < 1)
    (htau : 0 < tau) (htau1 : tau ≤ 1) (hL : 0 ≤ L) (hK : 0 ≤ K) :
    let S := L * tau ^ 2 / (1 - (gamma⁻¹) ^ 2) +
      K * Real.sqrt (1 - tau) / (1 - Real.sqrt q)
    let C := a * h * Real.exp (-S / a)
    0 < C ∧ C ≤ 1 ∧
      ∀ H t : ℕ → ℝ,
        0 < H 0 → H 0 ≤ 1 →
        (∀ n, a * H n ≤ H (n + 1) ∧ H (n + 1) ≤ H n) →
        (∀ n, H n ≤ h → 0 < t n) →
        (∀ n, H n ≤ h → t n < tau → gamma * t n ≤ t (n + 1)) →
        (∀ n, H n ≤ h → t n < tau → H n - H (n + 1) ≤ L * t n ^ 2 * H n) →
        (∀ n, H n ≤ h → tau ≤ t n → 1 - t (n + 1) ≤ q * (1 - t n)) →
        (∀ n, H n ≤ h → tau ≤ t n →
          H n - H (n + 1) ≤ K * Real.sqrt (1 - t n) * H n) →
        ∀ n, C * H 0 ≤ H n := by
  let S := L * tau ^ 2 / (1 - (gamma⁻¹) ^ 2) +
    K * Real.sqrt (1 - tau) / (1 - Real.sqrt q)
  let e := Real.exp (-S / a)
  have hg : 0 < gamma := lt_trans zero_lt_one hgamma
  have hir : 0 ≤ gamma⁻¹ := (inv_pos.mpr hg).le
  have hir1 : gamma⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgamma
  have hd : 0 < 1 - (gamma⁻¹) ^ 2 := by nlinarith
  have hr : 0 < 1 - Real.sqrt q := by
    have hb : Real.sqrt q < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hq1)
    linarith
  have hS : 0 ≤ S := add_nonneg
    (div_nonneg (mul_nonneg hL (sq_nonneg tau)) hd.le)
    (div_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) hr.le)
  have he : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hS) ha.le)
  have hah : 0 < a * h := mul_pos ha hh
  have hah1 : a * h ≤ 1 :=
    (mul_le_mul_of_nonneg_right ha1 hh.le).trans (by simpa using hh1)
  refine ⟨mul_pos hah he, (mul_le_of_le_one_right hah.le he1).trans hah1, ?_⟩
  intro H t hH0 hH01 hstep ht hprogress hquad hcontract hloss n
  have hH : ∀ k, 0 < H k := by
    intro k
    induction k with
    | zero => exact hH0
    | succ k ih => exact lt_of_lt_of_le (mul_pos ha ih) (hstep k).1
  have hmono : Antitone H := antitone_nat_of_succ_le (fun k => (hstep k).2)
  have hsmall : a * h * e ≤ h := by
    have hb : a * e ≤ 1 := (mul_le_of_le_one_right ha.le he1).trans ha1
    simpa [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right hb hh.le
  by_cases hn : h < H n
  · exact ((mul_le_of_le_one_right (mul_pos hah he).le hH01).trans hsmall).trans hn.le
  · have hex : ∃ j, H j ≤ h := ⟨n, le_of_not_gt hn⟩
    let j := Nat.find hex
    have hj : H j ≤ h := Nat.find_spec hex
    have hjn : j ≤ n := Nat.find_min' hex (le_of_not_gt hn)
    have hbase : a * h * H 0 ≤ H j := by
      by_cases hj0 : j = 0
      · rw [hj0]
        exact mul_le_of_le_one_left hH0.le hah1
      · have hprev : h < H (j - 1) := lt_of_not_ge (Nat.find_min hex (by omega))
        have hs := (hstep (j - 1)).1
        have hidx : j - 1 + 1 = j := by omega
        rw [hidx] at hs
        exact (mul_le_of_le_one_right hah.le hH01).trans
          ((mul_le_mul_of_nonneg_left hprev.le ha.le).trans hs)
    have hstrip (k : ℕ) : H (j + k) ≤ h := (hmono (by omega)).trans hj
    have hlocal := strip_lower (H := fun k => H (j + k)) (t := fun k => t (j + k))
      ha hgamma hq hq1 htau htau1 hL hK (fun k => hH (j + k))
      (fun k => by simpa [Nat.add_assoc] using (hstep (j + k)).1)
      (fun k => by simpa [Nat.add_assoc] using (hstep (j + k)).2)
      (fun k => ht (j + k) (hstrip k))
      (fun k hk => by simpa [Nat.add_assoc] using hprogress (j + k) (hstrip k) hk)
      (fun k hk => by simpa [Nat.add_assoc] using hquad (j + k) (hstrip k) hk)
      (fun k hk => by simpa [Nat.add_assoc] using hcontract (j + k) (hstrip k) hk)
      (fun k hk => by simpa [Nat.add_assoc] using hloss (j + k) (hstrip k) hk)
      (n - j)
    simp only [Nat.add_sub_of_le hjn, Nat.add_zero] at hlocal
    have hm := mul_le_mul_of_nonneg_right hbase he.le
    calc
      (a * h * e) * H 0 = (a * h * H 0) * e := by ring
      _ ≤ H j * e := hm
      _ ≤ H n := hlocal

#print axioms uniform_relative_retention

end D5.S1.Dynamics.WeightedRelativeRetention
