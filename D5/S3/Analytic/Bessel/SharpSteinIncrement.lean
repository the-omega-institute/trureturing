/- GID: D5/S3/Analytic/Bessel/SharpSteinIncrement
   generality: G
   mirror-B: D5/B/S3/Analytic/Bessel/SharpSteinIncrement
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exact Bessel indicator increment factor and unique maximizing index. -/

import OmegaBuild.Commands
import Mathlib.Analysis.SpecificLimits.Normed

compile_only_with_mathlib

namespace D5.Analytic.Bessel.SharpSteinIncrement

open Filter Finset
open scoped Topology

noncomputable section

private def death (k j : ℕ) : ℝ := (j : ℝ) * ((j : ℝ) + k)

private def weight (k : ℕ) (ν : ℝ) (j : ℕ) : ℝ :=
  ν ^ j / ((j.factorial : ℝ) * ((j + k).factorial : ℝ))

private def mass (k : ℕ) (ν : ℝ) (j : ℕ) : ℝ :=
  weight k ν j / ∑' i, weight k ν i

private def lowerMass (p : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range j, p i

private def tail (p : ℕ → ℝ) (j : ℕ) : ℝ := ∑' i : ℕ, p (i + j)

private def eventMass (p : ℕ → ℝ) (A : Set ℕ) (i : ℕ) : ℝ := by
  classical
  exact if i ∈ A then p i else 0

/-- The cumulative centered solution at argument `n + 1` in equation (7). -/
private def steinAtSucc (p : ℕ → ℝ) (ν : ℝ) (A : Set ℕ) (n : ℕ) : ℝ :=
  (lowerMass (eventMass p A) (n + 1) - lowerMass p (n + 1) * ∑' i, eventMass p A i) /
    (ν * p n)

private def envelope (k : ℕ) (p : ℕ → ℝ) (ν : ℝ) (j : ℕ) : ℝ :=
  tail p (j + 1) / ν + lowerMass p j / death k j

private def factor (k : ℕ) (ν : ℝ) : ℝ := (1 - mass k ν 0) / ν

private theorem death_pos (k n : ℕ) : 0 < death k (n + 1) := by
  unfold death
  positivity

private theorem death_mono (k : ℕ) : Monotone (death k) := by
  intro a b hab
  have h : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
  unfold death
  exact mul_le_mul h (add_le_add_left h _) (by positivity) (by positivity)

private theorem death_lt (k n : ℕ) : death k (n + 1) < death k (n + 2) := by
  have h : ((n + 1 : ℕ) : ℝ) < (n + 2 : ℕ) := by exact_mod_cast (show n + 1 < n + 2 by omega)
  unfold death
  exact (mul_lt_mul_of_pos_right h (by positivity)).trans_le
    (mul_le_mul_of_nonneg_left (add_le_add_left h.le _) (by positivity))

private theorem weight_pos {k : ℕ} {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    0 < weight k ν n := by
  have h₁ : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h₂ : 0 < ((n + k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + k)
  unfold weight
  positivity

private theorem weight_balance (k : ℕ) (ν : ℝ) (n : ℕ) :
    death k (n + 1) * weight k ν (n + 1) = ν * weight k ν n := by
  have h₁ : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have h₂ : ((n + k).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n + k)).ne'
  have h₃ : (n : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have h₄ : (n : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
  have hi : n + 1 + k = (n + k) + 1 := Nat.add_right_comm n 1 k
  unfold death weight
  rw [hi, Nat.factorial_succ n, Nat.factorial_succ (n + k), pow_succ]
  push_cast
  field_simp [h₁, h₂, h₃, h₄, add_right_comm (n : ℝ) 1 (k : ℝ)]
  ring

private theorem weight_summable (k : ℕ) {ν : ℝ} (hν : 0 < ν) :
    Summable (weight k ν) := by
  refine summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num) ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ν)
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hcast : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ n + 1 by omega)
  have hone : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + k := by
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  have hdeath : (2 : ℝ) * ν ≤ death k (n + 1) :=
    hN.le.trans (hcast.trans (le_mul_of_one_le_right (by positivity) hone))
  rw [Real.norm_of_nonneg (weight_pos hν (n + 1)).le, Real.norm_of_nonneg (weight_pos hν n).le]
  have hhalf : ν ≤ (1 / 2) * death k (n + 1) := by linarith only [hdeath]
  have hdiv : weight k ν (n + 1) = ν * weight k ν n / death k (n + 1) :=
    (eq_div_iff (death_pos k n).ne').2 (by rw [mul_comm, weight_balance])
  rw [hdiv]
  apply (div_le_iff₀ (death_pos k n)).2
  calc
    ν * weight k ν n ≤ ((1 / 2) * death k (n + 1)) * weight k ν n :=
      mul_le_mul_of_nonneg_right hhalf (weight_pos hν n).le
    _ = (1 / 2) * weight k ν n * death k (n + 1) := by ring

private theorem normalizer_pos (k : ℕ) {ν : ℝ} (hν : 0 < ν) :
    0 < ∑' n, weight k ν n :=
  (weight_pos hν 0).trans_le
    ((weight_summable k hν).le_tsum 0 (fun n _ => (weight_pos hν n).le))

private theorem mass_pos (k : ℕ) {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    0 < mass k ν n :=
  div_pos (weight_pos hν n) (normalizer_pos k hν)

private theorem mass_summable (k : ℕ) {ν : ℝ} (hν : 0 < ν) : Summable (mass k ν) :=
  (weight_summable k hν).div_const _

private theorem mass_total (k : ℕ) {ν : ℝ} (hν : 0 < ν) : (∑' n, mass k ν n) = 1 := by
  simp only [mass, div_eq_mul_inv, tsum_mul_right]
  exact mul_inv_cancel₀ (normalizer_pos k hν).ne'

private theorem mass_balance (k : ℕ) (ν : ℝ) (n : ℕ) :
    death k (n + 1) * mass k ν (n + 1) = ν * mass k ν n := by
  simp only [mass, mul_div_assoc', weight_balance]

private theorem prefix_step (p : ℕ → ℝ) (j : ℕ) :
    lowerMass p (j + 1) = lowerMass p j + p j := Finset.sum_range_succ p j

private theorem prefix_add_tail {p : ℕ → ℝ} (hp : Summable p) (j : ℕ) :
    lowerMass p j + tail p j = ∑' i, p i := hp.sum_add_tsum_nat_add j

private theorem prefix_nonneg {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (j : ℕ) :
    0 ≤ lowerMass p j := Finset.sum_nonneg fun i _ => hp i

private theorem tail_nonneg {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (j : ℕ) :
    0 ≤ tail p j := tsum_nonneg fun i => hp (i + j)

private theorem tail_step {p : ℕ → ℝ} (hp : Summable p) (j : ℕ) :
    tail p j = p j + tail p (j + 1) := by
  have h := prefix_add_tail hp (j + 1)
  rw [prefix_step] at h
  linarith only [h, prefix_add_tail hp j]

private theorem shifted_product_le (k : ℕ) {ν : ℝ} (hν : 0 < ν) {a b : ℕ} (hab : a ≤ b) :
    mass k ν (b + 1) * mass k ν a ≤ mass k ν (a + 1) * mass k ν b := by
  have step (n : ℕ) : mass k ν (n + 1) = ν * mass k ν n / death k (n + 1) :=
    (eq_div_iff (death_pos k n).ne').2 (by rw [mul_comm, mass_balance])
  rw [step a, step b]
  calc
    _ = (ν * mass k ν a * mass k ν b) / death k (b + 1) := by ring
    _ ≤ (ν * mass k ν a * mass k ν b) / death k (a + 1) :=
      div_le_div_of_nonneg_left (by have := mass_pos k hν a; have := mass_pos k hν b; positivity)
        (death_pos k a) (death_mono k (Nat.succ_le_succ hab))
    _ = _ := by ring

private theorem prefix_ratio (k : ℕ) {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    lowerMass (mass k ν) (n + 1) / (ν * mass k ν n) ≤
      lowerMass (mass k ν) (n + 2) / (ν * mass k ν (n + 1)) := by
  let p := mass k ν
  have hp (i : ℕ) : 0 < p i := mass_pos k hν i
  have hm : lowerMass p (n + 1) * p (n + 1) ≤ lowerMass p (n + 2) * p n := by
    unfold lowerMass
    rw [Finset.sum_range_succ' p (n + 1), add_mul, Finset.sum_mul, Finset.sum_mul]
    apply le_add_of_le_of_nonneg
    · refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_comm (p i)]
      exact shifted_product_le k hν (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    · exact mul_nonneg (hp 0).le (hp n).le
  change lowerMass p (n + 1) / (ν * p n) ≤ lowerMass p (n + 2) / (ν * p (n + 1))
  apply (div_le_div_iff₀ (mul_pos hν (hp _)) (mul_pos hν (hp _))).2
  calc
    _ = ν * (lowerMass p (n + 1) * p (n + 1)) := by ring
    _ ≤ ν * (lowerMass p (n + 2) * p n) := mul_le_mul_of_nonneg_left hm hν.le
    _ = _ := by ring

private theorem tail_ratio (k : ℕ) {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    tail (mass k ν) (n + 2) / (ν * mass k ν (n + 1)) ≤
      tail (mass k ν) (n + 1) / (ν * mass k ν n) := by
  let p := mass k ν
  have hp (i : ℕ) : 0 < p i := mass_pos k hν i
  have hs (j : ℕ) : Summable (fun i : ℕ => p (i + j)) :=
    (summable_nat_add_iff j).2 (mass_summable k hν)
  have hm : tail p (n + 2) * p n ≤ tail p (n + 1) * p (n + 1) := by
    unfold tail
    rw [← tsum_mul_right, ← tsum_mul_right]
    refine ((hs (n + 2)).mul_right _).tsum_le_tsum (fun i => ?_) ((hs (n + 1)).mul_right _)
    rw [mul_comm (p (i + (n + 1)))]
    exact shifted_product_le k hν (show n ≤ i + (n + 1) by omega)
  change tail p (n + 2) / (ν * p (n + 1)) ≤ tail p (n + 1) / (ν * p n)
  apply (div_le_div_iff₀ (mul_pos hν (hp _)) (mul_pos hν (hp _))).2
  calc
    _ = ν * (tail p (n + 2) * p n) := by ring
    _ ≤ ν * (tail p (n + 1) * p (n + 1)) := mul_le_mul_of_nonneg_left hm hν.le
    _ = _ := by ring

private theorem eventMass_bounds {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (A : Set ℕ) (i : ℕ) :
    0 ≤ eventMass p A i ∧ eventMass p A i ≤ p i := by
  classical
  by_cases hi : i ∈ A <;> simp [eventMass, hi, hp i]

private theorem indicator_bridge (k : ℕ) {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    IsGreatest (Set.range fun A : Set ℕ =>
      |steinAtSucc (mass k ν) ν A (n + 1) - steinAtSucc (mass k ν) ν A n|)
      (envelope k (mass k ν) ν (n + 1)) := by
  classical
  let p := mass k ν
  let j := n + 1
  let x := ν * p j
  let y := ν * p n
  let L := lowerMass p j
  let U := tail p (j + 1)
  let L' := lowerMass p (j + 1)
  let U' := tail p j
  let left := U / x - U' / y
  let middle := U / x + L / y
  let right := L / y - L' / x
  have hp (i : ℕ) : 0 < p i := mass_pos k hν i
  have hsum : Summable p := mass_summable k hν
  have hL : L' = L + p j := prefix_step p j
  have hU : U' = p j + U := tail_step hsum j
  have htot : L + U' = 1 := (prefix_add_tail hsum j).trans (mass_total k hν)
  have htot' : L' + U = 1 := (prefix_add_tail hsum (j + 1)).trans (mass_total k hν)
  have hx : 0 < x := mul_pos hν (hp j)
  have hy : 0 < y := mul_pos hν (hp n)
  have hleft : left ≤ 0 := sub_nonpos.mpr (tail_ratio k hν n)
  have hright : right ≤ 0 := sub_nonpos.mpr (prefix_ratio k hν n)
  have hmiddle : 0 ≤ middle := by
    dsimp [middle]
    exact add_nonneg (div_nonneg (tail_nonneg (fun i => (hp i).le) _) hx.le)
      (div_nonneg (prefix_nonneg (fun i => (hp i).le) _) hy.le)
  have hpoint₁ : p j / x = 1 / ν := by
    dsimp [x]
    field_simp [(hp j).ne']
  have hpoint₂ : p j / y = 1 / death k j := by
    have hb : death k j * p j = y := mass_balance k ν n
    rw [← hb]
    field_simp [(death_pos k n).ne', (hp j).ne']
  have hfactor : p j * middle = envelope k p ν j := by
    change p j * (U / x + L / y) = U / ν + L / death k j
    rw [mul_add]
    calc
      p j * (U / x) + p j * (L / y) = U * (p j / x) + L * (p j / y) := by ring
      _ = _ := by rw [hpoint₁, hpoint₂]; ring
  have hzero : L * left + p j * middle + U * right = 0 := by
    dsimp [left, middle, right]
    rw [hL, hU]
    ring
  have hdecomp (A : Set ℕ) :
      steinAtSucc p ν A j - steinAtSucc p ν A n =
        lowerMass (eventMass p A) j * left + eventMass p A j * middle +
          tail (eventMass p A) (j + 1) * right := by
    let q := eventMass p A
    have hq : Summable q := hsum.of_nonneg_of_le
      (fun i => (eventMass_bounds (fun i => (hp i).le) A i).1)
      (fun i => (eventMass_bounds (fun i => (hp i).le) A i).2)
    have hqtotal : (∑' i, q i) = lowerMass q j + q j + tail q (j + 1) := by
      rw [← prefix_add_tail hq (j + 1), prefix_step]
    change (lowerMass q (j + 1) - L' * ∑' i, q i) / x -
      (lowerMass q j - L * ∑' i, q i) / y =
        lowerMass q j * left + q j * middle + tail q (j + 1) * right
    rw [prefix_step, hqtotal]
    dsimp [left, middle, right]
    have hrem : U' = 1 - L := eq_sub_of_add_eq' htot
    have hrem' : U = 1 - L' := eq_sub_of_add_eq' htot'
    rw [hrem, hrem']
    ring
  refine ⟨?_, ?_⟩
  · refine ⟨{j}, ?_⟩
    change |steinAtSucc p ν {j} j - steinAtSucc p ν {j} n| = envelope k p ν j
    rw [hdecomp]
    have ha : lowerMass (eventMass p {j}) j = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i ≠ j := (Finset.mem_range.mp hi).ne
      simp [eventMass, hne]
    have hc : tail (eventMass p {j}) (j + 1) = 0 := by
      have hne (i : ℕ) : i + (j + 1) ≠ j := by omega
      simp [tail, eventMass, hne]
    rw [ha, hc]
    simp only [eventMass, Set.mem_singleton_iff, ite_true, zero_mul, zero_add, add_zero]
    rw [abs_of_nonneg (mul_nonneg (hp j).le hmiddle), hfactor]
  · rintro _ ⟨A, rfl⟩
    change |steinAtSucc p ν A j - steinAtSucc p ν A n| ≤ envelope k p ν j
    let q := eventMass p A
    have hq (i : ℕ) : 0 ≤ q i ∧ q i ≤ p i := eventMass_bounds (fun i => (hp i).le) A i
    have hs : Summable q := hsum.of_nonneg_of_le (fun i => (hq i).1) (fun i => (hq i).2)
    have ha : 0 ≤ lowerMass q j := prefix_nonneg (fun i => (hq i).1) _
    have haL : lowerMass q j ≤ L := Finset.sum_le_sum fun i _ => (hq i).2
    have hc : 0 ≤ tail q (j + 1) := tail_nonneg (fun i => (hq i).1) _
    have hcU : tail q (j + 1) ≤ U :=
      ((summable_nat_add_iff (j + 1)).2 hs).tsum_le_tsum
        (fun i => (hq (i + (j + 1))).2) ((summable_nat_add_iff (j + 1)).2 hsum)
    rw [hdecomp, ← hfactor]
    change |lowerMass q j * left + q j * middle + tail q (j + 1) * right| ≤ p j * middle
    exact abs_le.mpr ⟨by
      linarith only [hzero, mul_le_mul_of_nonpos_right haL hleft,
        mul_le_mul_of_nonpos_right hcU hright, mul_nonneg (hq j).1 hmiddle],
      by linarith only [mul_nonpos_of_nonneg_of_nonpos ha hleft,
        mul_nonpos_of_nonneg_of_nonpos hc hright, mul_le_mul_of_nonneg_right (hq j).2 hmiddle]⟩

private theorem envelope_step (k : ℕ) {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    envelope k (mass k ν) ν (n + 1) - envelope k (mass k ν) ν (n + 2) =
      lowerMass (mass k ν) (n + 1) * (1 / death k (n + 1) - 1 / death k (n + 2)) := by
  let p := mass k ν
  have hcancel : p (n + 2) / ν = p (n + 1) / death k (n + 2) := by
    apply (div_eq_div_iff hν.ne' (death_pos k (n + 1)).ne').2
    simpa only [mul_comm (p (n + 2)), mul_comm (p (n + 1))] using mass_balance k ν (n + 1)
  change tail p (n + 2) / ν + lowerMass p (n + 1) / death k (n + 1) -
      (tail p (n + 3) / ν + lowerMass p (n + 2) / death k (n + 2)) = _
  rw [tail_step (mass_summable k hν) (n + 2), prefix_step p (n + 1), add_div, add_div, hcancel]
  ring

private theorem envelope_at_one (k : ℕ) {ν : ℝ} (hν : 0 < ν) :
    envelope k (mass k ν) ν 1 = factor k ν := by
  let p := mass k ν
  have htotal : p 0 + p 1 + tail p 2 = 1 := by
    simpa [lowerMass, sum_range_succ] using
      (prefix_add_tail (mass_summable k hν) 2).trans (mass_total k hν)
  have hbalance : p 0 / death k 1 = p 1 / ν := by
    apply (div_eq_div_iff (death_pos k 0).ne' hν.ne').2
    simpa only [mul_comm (p 0), mul_comm (p 1)] using (mass_balance k ν 0).symm
  change tail p 2 / ν + lowerMass p 1 / death k 1 = (1 - p 0) / ν
  have hprefix : lowerMass p 1 = p 0 := by simp [lowerMass]
  rw [hprefix, hbalance, ← add_div]
  congr 1
  linarith only [htotal]

private theorem envelope_strict (k : ℕ) {ν : ℝ} (hν : 0 < ν) :
    StrictAnti (fun n : ℕ => envelope k (mass k ν) ν (n + 1)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  apply sub_pos.mp
  rw [envelope_step k hν n]
  have hprefix : mass k ν 0 ≤ lowerMass (mass k ν) (n + 1) :=
    Finset.single_le_sum (f := mass k ν) (fun i _ => (mass_pos k hν i).le)
      (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  exact mul_pos ((mass_pos k hν 0).trans_le hprefix)
    (sub_pos.mpr (one_div_lt_one_div_of_lt (death_pos k n) (death_lt k n)))

private theorem zero_mass_bound (k : ℕ) {ν : ℝ} (hν : 0 < ν) :
    mass k ν 0 ≤ ((k : ℝ) + 1) / ((k : ℝ) + 1 + ν) := by
  let p := mass k ν
  have htotal : p 0 + p 1 ≤ 1 := by
    have h := (prefix_add_tail (mass_summable k hν) 2).trans (mass_total k hν)
    rw [show lowerMass p 2 = p 0 + p 1 by simp [lowerMass, sum_range_succ]] at h
    linarith only [h, tail_nonneg (fun i => (mass_pos k hν i).le) 2]
  have hbal : ((k : ℝ) + 1) * p 1 = ν * p 0 := by
    simpa [death, add_comm] using mass_balance k ν 0
  have hk : 0 < (k : ℝ) + 1 := Nat.cast_add_one_pos k
  apply (le_div_iff₀ (add_pos hk hν)).2
  calc
    p 0 * ((k : ℝ) + 1 + ν) = ((k : ℝ) + 1) * (p 0 + p 1) := by
      linarith only [hbal]
    _ ≤ (k : ℝ) + 1 := by simpa using mul_le_mul_of_nonneg_left htotal hk.le

private theorem correction_tendsto (k : ℕ) :
    Tendsto (fun ν : ℝ => ν * factor k ν) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun ν : ℝ => ((k : ℝ) + 1) / ((k : ℝ) + 1 + ν)) atTop (𝓝 0) := by
    have hlinear : Tendsto (fun ν : ℝ => (k : ℝ) + 1 + ν) atTop atTop := by
      simpa only [id_eq, add_comm] using
        tendsto_atTop_add_const_right atTop ((k : ℝ) + 1) tendsto_id
    exact hlinear.const_div_atTop _
  have hpos : ∀ᶠ ν : ℝ in atTop, 0 < ν := eventually_gt_atTop 0
  have hzero : Tendsto (fun ν : ℝ => mass k ν 0) atTop (𝓝 0) :=
    squeeze_zero' (hpos.mono fun _ hν => (mass_pos k hν 0).le)
      (hpos.mono fun _ hν => zero_mass_bound k hν) hdiv
  have hc : Tendsto (fun ν : ℝ => 1 - mass k ν 0) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hzero
  apply hc.congr'
  filter_upwards [hpos] with ν hν
  unfold factor
  field_simp [hν.ne']

/-- The sharp factor in DeSalvo's Open Problem 8.1 and its positive-index scope. -/
def claim : Prop :=
  (∀ (k : ℕ) (ν : ℝ), 0 < ν →
    let p := mass k ν
    let sharp := factor k ν
    (∀ j : ℕ, 0 < j →
      IsGreatest (Set.range fun A : Set ℕ =>
        |steinAtSucc p ν A j - steinAtSucc p ν A (j - 1)|) (envelope k p ν j) ∧
      envelope k p ν j ≤ sharp ∧ (envelope k p ν j = sharp ↔ j = 1)) ∧
    IsGreatest {x : ℝ | ∃ (A : Set ℕ) (j : ℕ), 0 < j ∧
      x = |steinAtSucc p ν A j - steinAtSucc p ν A (j - 1)|} sharp ∧
    p 0 ≤ ((k : ℝ) + 1) / ((k : ℝ) + 1 + ν)) ∧
  ∀ k : ℕ, Tendsto (fun ν : ℝ => ν * factor k ν) atTop (𝓝 1)

theorem result : claim := by
  refine ⟨?_, correction_tendsto⟩
  intro k ν hν
  have hat (j : ℕ) (hj : 0 < j) :
      IsGreatest (Set.range fun A : Set ℕ =>
        |steinAtSucc (mass k ν) ν A j - steinAtSucc (mass k ν) ν A (j - 1)|)
        (envelope k (mass k ν) ν j) ∧
      envelope k (mass k ν) ν j ≤ factor k ν ∧
        (envelope k (mass k ν) ν j = factor k ν ↔ j = 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hs := envelope_strict k hν
    have h₁ := envelope_at_one k hν
    refine ⟨indicator_bridge k hν n, (hs.antitone (Nat.zero_le n)).trans h₁.le, ?_⟩
    constructor
    · intro he
      have hn : n = 0 := hs.injective (he.trans h₁.symm)
      simp [hn]
    · intro he
      rw [he, h₁]
  refine ⟨hat, ⟨?_, ?_⟩, zero_mass_bound k hν⟩
  · obtain ⟨A, hA⟩ := (hat 1 (by decide)).1.1
    exact ⟨A, 1, by decide, (envelope_at_one k hν).symm.trans hA.symm⟩
  · rintro _ ⟨A, j, hj, rfl⟩
    exact ((hat j hj).1.2 ⟨A, rfl⟩).trans (hat j hj).2.1

end

end D5.Analytic.Bessel.SharpSteinIncrement
