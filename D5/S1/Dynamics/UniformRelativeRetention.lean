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
      field_simp [ha.ne']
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

private theorem strip_lower {a q tau K m : ℝ} {M : ℕ} {H t : ℕ → ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (htau : tau ≤ 1) (hK : 0 ≤ K) (hMm : 1 < (M : ℝ) * m)
    (hH0 : 0 < H 0) (hlower : ∀ n, a * H n ≤ H (n + 1))
    (hnonneg : ∀ n, 0 ≤ t n)
    (hprogress : ∀ n, t n < tau → t n + m ≤ t (n + 1))
    (hcontract : ∀ n, tau ≤ t n → 1 - t (n + 1) ≤ q * (1 - t n))
    (hloss : ∀ n, tau ≤ t n → H n - H (n + 1) ≤ K * Real.sqrt (1 - t n) * H n)
    (n : ℕ) :
    a ^ M * Real.exp (-K * Real.sqrt (1 - tau) / (a * (1 - Real.sqrt q))) * H 0 ≤ H n := by
  have hH := positive_orbit ha hH0 hlower
  have hm : 0 < m := by
    by_contra hh
    have hp := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
      (le_of_not_gt hh)
    linarith
  have hentry : ∃ N : ℕ, N ≤ M ∧ tau ≤ t N := by
    by_contra hh
    have hb (k : ℕ) (hk : k ≤ M) : t k < tau := by
      by_contra ht
      exact hh ⟨k, hk, le_of_not_gt ht⟩
    have hlin : ∀ k ≤ M, t 0 + (k : ℝ) * m ≤ t k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hi := ih (by omega)
        have hp := hprogress k (hb k (by omega))
        push_cast
        nlinarith [hm]
    have hf := hlin M le_rfl
    have ht := hb M le_rfl
    have hzero := hnonneg 0
    linarith
  obtain ⟨N, hNM, hNt⟩ := hentry
  let e := Real.exp (-K * Real.sqrt (1 - tau) / (a * (1 - Real.sqrt q)))
  have he : 0 < e := Real.exp_pos _
  have hr : 0 < 1 - Real.sqrt q := by
    have hh : Real.sqrt q < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hq1)
    linarith
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (Real.sqrt_nonneg _)
    · exact (mul_pos ha hr).le)
  by_cases hn : n < N
  · have hp : a ^ M ≤ a ^ n := pow_le_pow_of_le_one ha.le ha1 (by omega)
    have hh := power_lower ha.le hlower 0 n
    simp only [zero_add] at hh
    have he' : a ^ M * e ≤ a ^ n :=
      (mul_le_of_le_one_right (pow_nonneg ha.le M) he1).trans hp
    exact (mul_le_mul_of_nonneg_right he' hH0.le).trans hh
  · have hNn : N ≤ n := by omega
    have htail := tail_lower (H := fun k => H (N + k)) (t := fun k => t (N + k))
      ha hq hq1 htau hK (fun k => hH (N + k))
      (fun k => by simpa [Nat.add_assoc] using hlower (N + k))
      (fun k hk => by simpa [Nat.add_assoc] using hcontract (N + k) hk)
      (fun k hk => by simpa [Nat.add_assoc] using hloss (N + k) hk)
      (by simpa using hNt) (n - N)
    simp only [Nat.add_sub_of_le hNn, Nat.add_zero] at htail
    have hp := pow_le_pow_of_le_one ha.le ha1 hNM
    have hh := power_lower ha.le hlower 0 N
    simp only [zero_add] at hh
    have hbase : a ^ M * H 0 ≤ H N :=
      (mul_le_mul_of_nonneg_right hp hH0.le).trans hh
    have hprod := mul_le_mul_of_nonneg_right hbase he.le
    have hmid : a ^ M * e * H 0 ≤ H N * e := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hprod
    exact hmid.trans htail

/-- A single explicit positive relative lower bound for every admissible orbit.
The progress variable is only nonnegative in the small-height strip and has no
upper bound. In particular, overshoots beyond one use the usual real square root. -/
public theorem uniform_relative_retention
    (a h q tau K m : ℝ) (M : ℕ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (hq : 0 ≤ q) (hq1 : q < 1) (htau : tau ≤ 1) (hK : 0 ≤ K)
    (hMm : 1 < (M : ℝ) * m) :
    let C := a ^ (M + 1) * h *
      Real.exp (-K * Real.sqrt (1 - tau) / (a * (1 - Real.sqrt q)))
    0 < C ∧ C ≤ 1 ∧
      ∀ H t : ℕ → ℝ,
        0 < H 0 → H 0 ≤ 1 →
        (∀ n, a * H n ≤ H (n + 1) ∧ H (n + 1) ≤ H n) →
        (∀ n, H n ≤ h → 0 ≤ t n) →
        (∀ n, H n ≤ h → t n < tau → t n + m ≤ t (n + 1)) →
        (∀ n, H n ≤ h → tau ≤ t n → 1 - t (n + 1) ≤ q * (1 - t n)) →
        (∀ n, H n ≤ h → tau ≤ t n →
          H n - H (n + 1) ≤ K * Real.sqrt (1 - t n) * H n) →
        ∀ n, C * H 0 ≤ H n := by
  let e := Real.exp (-K * Real.sqrt (1 - tau) / (a * (1 - Real.sqrt q)))
  have he : 0 < e := Real.exp_pos _
  have hr : 0 < 1 - Real.sqrt q := by
    have hroot : Real.sqrt q < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hq1)
    linarith
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (Real.sqrt_nonneg _)
    · exact (mul_pos ha hr).le)
  have hp : 0 < a ^ (M + 1) * h := mul_pos (pow_pos ha _) hh
  have hp1 : a ^ (M + 1) * h ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ ha.le ha1) hh.le).trans (by simpa using hh1)
  refine ⟨mul_pos hp he, (mul_le_of_le_one_right hp.le he1).trans hp1, ?_⟩
  intro H t hH0 hH01 hstep hnonneg hprogress hcontract hloss n
  have hH := positive_orbit ha hH0 (fun k => (hstep k).1)
  have hmono : Antitone H := antitone_nat_of_succ_le (fun k => (hstep k).2)
  have hsmall : a ^ (M + 1) * h * e ≤ h := by
    have hp' : a ^ (M + 1) * e ≤ 1 :=
      (mul_le_of_le_one_right (pow_nonneg ha.le _) he1).trans (pow_le_one₀ ha.le ha1)
    nlinarith
  by_cases hn : h < H n
  · have hc : (a ^ (M + 1) * h * e) * H 0 ≤ h :=
      (mul_le_of_le_one_right (mul_pos hp he).le hH01).trans hsmall
    exact hc.trans hn.le
  · have hex : ∃ j, H j ≤ h := ⟨n, le_of_not_gt hn⟩
    let j := Nat.find hex
    have hj : H j ≤ h := Nat.find_spec hex
    have hjn : j ≤ n := Nat.find_min' hex (le_of_not_gt hn)
    have hbase : a * h * H 0 ≤ H j := by
      by_cases hj0 : j = 0
      · rw [hj0]
        have hah : a * h ≤ 1 :=
          (mul_le_mul_of_nonneg_right ha1 hh.le).trans (by simpa using hh1)
        exact mul_le_of_le_one_left hH0.le hah
      · have hprev : h < H (j - 1) := lt_of_not_ge (Nat.find_min hex (by omega))
        have hstep' := (hstep (j - 1)).1
        have hidx : j - 1 + 1 = j := by omega
        rw [hidx] at hstep'
        have hcross : a * h ≤ H j :=
          (mul_le_mul_of_nonneg_left hprev.le ha.le).trans hstep'
        exact (mul_le_of_le_one_right (mul_pos ha hh).le hH01).trans hcross
    have hstrip (k : ℕ) : H (j + k) ≤ h := (hmono (by omega)).trans hj
    have hlocal := strip_lower (H := fun k => H (j + k)) (t := fun k => t (j + k))
      ha ha1 hq hq1 htau hK hMm (by simpa using hH j)
      (fun k => by simpa [Nat.add_assoc] using (hstep (j + k)).1)
      (fun k => hnonneg (j + k) (hstrip k))
      (fun k hk => by simpa [Nat.add_assoc] using hprogress (j + k) (hstrip k) hk)
      (fun k hk => by simpa [Nat.add_assoc] using hcontract (j + k) (hstrip k) hk)
      (fun k hk => by simpa [Nat.add_assoc] using hloss (j + k) (hstrip k) hk)
      (n - j)
    simp only [Nat.add_sub_of_le hjn, Nat.add_zero] at hlocal
    have hmul := mul_le_mul_of_nonneg_left hbase (mul_nonneg (pow_nonneg ha.le M) he.le)
    calc
      (a ^ (M + 1) * h * e) * H 0 = (a ^ M * e) * (a * h * H 0) := by ring
      _ ≤ (a ^ M * e) * H j := hmul
      _ ≤ H n := hlocal

#print axioms uniform_relative_retention

end D5.S1.Dynamics.UniformRelativeRetention

