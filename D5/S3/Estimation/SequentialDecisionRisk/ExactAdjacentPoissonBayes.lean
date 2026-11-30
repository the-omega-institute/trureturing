/- GID: D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes
   generality: G
   mirror-B: D5/B/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Log.Deriv]
   utility: none
   digest: Bounded finite Poisson decision rewards, exact adjacent ties and signed reassignment. -/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic
import D5.S3.Estimation.DataProcessing.InversePreparationOscillation

/-!
The finite decision witness for the endpoint-augmented Poisson experiment
associated with Meyerovitch and Young, arXiv:2603.21449v1, Question 6.1.

The step interval is `[lo, hi]`, the action interval is `[lo, hi+1]`,
and the uniform grid is `[lo-h, hi+h]`. The posterior reward sum omits
the common positive row normalizer.
-/

open scoped BigOperators

namespace D5.S3.Estimation.SequentialDecisionRisk.ExactAdjacentPoissonBayes

noncomputable section

def powerDensity (c : ℕ → ℝ) (e : ℝ) (t : ℕ) : ℝ :=
  c t * (t : ℝ) ^ e

def poissonBase (t : ℕ) : ℝ := Real.exp (-(t : ℝ))

def tilt (c : ℕ → ℝ) (h j : ℕ) : ℝ :=
  powerDensity c (j : ℝ) (j - h) / powerDensity c (j : ℝ) (j + h)

def pairedStep (c : ℕ → ℝ) (h j t : ℕ) : ℝ :=
  (if j + h = t then tilt c h j else 0) - (if j - h = t then 1 else 0)

/-- On the action interval, this sums exactly the steps strictly below the action. -/
def partialReward (c : ℕ → ℝ) (lo h t i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico lo i, pairedStep c h j t

def reward (c : ℕ → ℝ) (lo hi h t i : ℕ) (hord : lo ≤ hi) : ℝ :=
  let values := (Finset.Icc lo (hi + 1)).image (partialReward c lo h t)
  partialReward c lo h t i -
    values.min' ((Finset.nonempty_Icc.mpr (show lo ≤ hi + 1 by omega)).image _)

def posteriorReward (c : ℕ → ℝ) (lo hi h : ℕ) (hord : lo ≤ hi)
    (e : ℝ) (i : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc (lo - h) (hi + h), powerDensity c e t * reward c lo hi h t i hord

def clampedAction (lo hi : ℕ) (e : ℝ) : ℕ :=
  max lo (min (hi + 1) (Nat.ceil e))

/-- The marked row with endpoint lengths `r,s` and count `k` has the
displayed power density, scaled by the positive reciprocal factorial. -/
theorem endpoint_density (t r s k L : ℕ) (ht : 0 < t) :
    (t : ℝ) ^ (((r + s : ℕ) : ℝ) / (L : ℝ)) *
        (poissonBase t * (t : ℝ) ^ k / (k.factorial : ℝ)) =
      powerDensity poissonBase ((k : ℝ) + ((r + s : ℕ) : ℝ) / (L : ℝ)) t /
        (k.factorial : ℝ) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [powerDensity, Real.rpow_add ht', Real.rpow_natCast]
  ring

private theorem powerDensity_pos {c : ℕ → ℝ} {t : ℕ} (hc : 0 < c t) (ht : 0 < t)
    (e : ℝ) : 0 < powerDensity c e t :=
  mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast ht) _)

/-- An adjacent reward increment factors by the likelihood ratio at exponent `e - j`. -/
theorem posterior_step
    {c : ℕ → ℝ} {lo hi h j : ℕ} (hord : lo ≤ hi) (hh : 0 < h)
    (hlo : h < lo) (hjl : lo ≤ j) (hju : j ≤ hi)
    (hc : ∀ t ∈ Finset.Icc (lo - h) (hi + h), 0 < c t) (e : ℝ) :
    posteriorReward c lo hi h hord e (j + 1) - posteriorReward c lo hi h hord e j =
      powerDensity c e (j - h) *
        ((((j + h : ℕ) : ℝ) / ((j - h : ℕ) : ℝ)) ^ (e - (j : ℝ)) - 1) := by
  have hlow : j - h ∈ Finset.Icc (lo - h) (hi + h) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hhigh : j + h ∈ Finset.Icc (lo - h) (hi + h) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hreward (t : ℕ) :
      reward c lo hi h t (j + 1) hord - reward c lo hi h t j hord =
        pairedStep c h j t := by
    simp only [reward, partialReward, Finset.sum_Ico_succ_top hjl]
    ring
  have hsum :
      posteriorReward c lo hi h hord e (j + 1) - posteriorReward c lo hi h hord e j =
        tilt c h j * powerDensity c e (j + h) - powerDensity c e (j - h) := by
    unfold posteriorReward
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, hreward, pairedStep, mul_sub, mul_ite, mul_zero, mul_one]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq_of_mem _ _ _ hhigh,
      Finset.sum_ite_eq_of_mem _ _ _ hlow]
    ring
  have hlowPos : (0 : ℝ) < ((j - h : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < j - h by omega)
  have hhighPos : (0 : ℝ) < ((j + h : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < j + h by omega)
  have hsplit (t : ℕ) (ht : (0 : ℝ) < t) :
      powerDensity c e t = powerDensity c (j : ℝ) t * (t : ℝ) ^ (e - (j : ℝ)) := by
    unfold powerDensity
    rw [mul_assoc, ← Real.rpow_add ht, show (j : ℝ) + (e - (j : ℝ)) = e by ring]
  have hn : powerDensity c (j : ℝ) (j + h) ≠ 0 :=
    (powerDensity_pos (hc _ hhigh) (by omega) _).ne'
  rw [hsum]
  have hproduct :
      tilt c h j * powerDensity c e (j + h) =
        powerDensity c e (j - h) *
          ((((j + h : ℕ) : ℝ) / ((j - h : ℕ) : ℝ)) ^ (e - (j : ℝ))) := by
    rw [hsplit _ hhighPos, hsplit _ hlowPos, tilt, ← mul_assoc,
      div_mul_cancel₀ _ hn, Real.div_rpow hhighPos.le hlowPos.le]
    have hpow := (Real.rpow_pos_of_pos hlowPos (e - (j : ℝ))).ne'
    field_simp [hpow]
  rw [hproduct]
  ring

private theorem step_sign
    {c : ℕ → ℝ} {lo hi h j : ℕ} (hord : lo ≤ hi) (hh : 0 < h)
    (hlo : h < lo) (hjl : lo ≤ j) (hju : j ≤ hi)
    (hc : ∀ t ∈ Finset.Icc (lo - h) (hi + h), 0 < c t) (e : ℝ) :
    (posteriorReward c lo hi h hord e j < posteriorReward c lo hi h hord e (j + 1) ↔
      (j : ℝ) < e) ∧
    (posteriorReward c lo hi h hord e (j + 1) < posteriorReward c lo hi h hord e j ↔
      e < (j : ℝ)) := by
  have hbase : 1 < ((j + h : ℕ) : ℝ) / ((j - h : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < ((j - h : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < j - h by omega)
    rw [lt_div_iff₀ hp, one_mul]
    exact_mod_cast (show j - h < j + h by omega)
  have hd : 0 < powerDensity c e (j - h) :=
    powerDensity_pos (hc _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (by omega) _
  have hstep := posterior_step hord hh hlo hjl hju hc e
  have hmul (z : ℝ) : powerDensity c e (j - h) * z < 0 ↔ z < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (b := z) (c := 0) hd)
  have hone : (((j + h : ℕ) : ℝ) / ((j - h : ℕ) : ℝ)) ^ (0 : ℝ) = 1 :=
    Real.rpow_zero _
  constructor
  · rw [← sub_pos, hstep, mul_pos_iff_of_pos_left hd, sub_pos, ← hone,
      Real.rpow_lt_rpow_left_iff hbase, sub_pos]
  · rw [← sub_neg, hstep, hmul, sub_neg, ← hone,
      Real.rpow_lt_rpow_left_iff hbase, sub_neg]

private theorem clampedAction_mem {lo hi : ℕ} (hord : lo ≤ hi) (e : ℝ) :
    clampedAction lo hi e ∈ Finset.Icc lo (hi + 1) :=
  Finset.mem_Icc.mpr ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩

/-- Every admissible reassignment has nonpositive posterior gain. Real exponents
allow `e = k + (r+s)/L` for every pair of endpoint lengths. -/
theorem clamped_optimizer_and_reassignment
    {c : ℕ → ℝ} {lo hi h : ℕ} (hord : lo ≤ hi) (hh : 0 < h) (hlo : h < lo)
    (hc : ∀ t ∈ Finset.Icc (lo - h) (hi + h), 0 < c t) (e : ℝ) :
    clampedAction lo hi e ∈ Finset.Icc lo (hi + 1) ∧
      ∀ i ∈ Finset.Icc lo (hi + 1),
        posteriorReward c lo hi h hord e i -
          posteriorReward c lo hi h hord e (clampedAction lo hi e) ≤ 0 := by
  let q := clampedAction lo hi e
  have hq := clampedAction_mem hord e
  have hq' := Finset.mem_Icc.mp hq
  refine ⟨hq, ?_⟩
  intro i hiMem
  have hi' := Finset.mem_Icc.mp hiMem
  change posteriorReward c lo hi h hord e i - posteriorReward c lo hi h hord e q ≤ 0
  apply sub_nonpos.mpr
  rcases le_total i q with hiq | hqi
  · have hmono : MonotoneOn (posteriorReward c lo hi h hord e) (Set.Icc lo q) := by
      apply monotoneOn_of_le_add_one Set.ordConnected_Icc
      intro j _ hj hnext
      have hjq : j < q := by
        have := hnext.2
        omega
      have hjhi : j ≤ hi := by omega
      have hceil : j < Nat.ceil e := by
        have hm : j < max lo (min (hi + 1) (Nat.ceil e)) := hjq
        rcases lt_max_iff.mp hm with hbad | hmin
        · exact (not_lt_of_ge hj.1 hbad).elim
        · exact hmin.trans_le (min_le_right _ _)
      exact ((step_sign hord hh hlo hj.1 hjhi hc e).1.mpr (Nat.lt_ceil.mp hceil)).le
    exact hmono ⟨hi'.1, hiq⟩ ⟨hq'.1, le_rfl⟩ hiq
  · have hanti : AntitoneOn (posteriorReward c lo hi h hord e) (Set.Icc q (hi + 1)) := by
      apply antitoneOn_of_add_one_le Set.ordConnected_Icc
      intro j _ hj hnext
      have hjhi : j ≤ hi := by
        have := hnext.2
        omega
      have hm : min (hi + 1) (Nat.ceil e) ≤ j := (le_max_right _ _).trans hj.1
      have hceil : Nat.ceil e ≤ j := by
        rcases min_le_iff.mp hm with hbad | hceil
        · omega
        · exact hceil
      apply le_of_not_gt
      intro hlt
      exact (not_lt_of_ge (Nat.ceil_le.mp hceil))
        ((step_sign hord hh hlo (hq'.1.trans hj.1) hjhi hc e).1.mp hlt)
    exact hanti ⟨le_rfl, hq'.2⟩ ⟨hqi, hi'.2⟩ hqi

/-- A mark-free birth evaluates both actions under the source row's exponent
`k`. Clamping gives identical actions outside the step interval. -/
theorem mark_free_birth_equality
    {c : ℕ → ℝ} {lo hi h : ℕ} (hord : lo ≤ hi) (hh : 0 < h) (hlo : h < lo)
    (hc : ∀ t ∈ Finset.Icc (lo - h) (hi + h), 0 < c t) (k : ℕ) :
    posteriorReward c lo hi h hord (k : ℝ) (clampedAction lo hi ((k + 1 : ℕ) : ℝ)) =
      posteriorReward c lo hi h hord (k : ℝ) (clampedAction lo hi (k : ℝ)) := by
  simp only [clampedAction, Nat.ceil_natCast]
  by_cases hkl : k < lo
  · have hk : k ≤ hi + 1 := by omega
    have hk' : k + 1 ≤ hi + 1 := by omega
    simp [min_eq_right hk, min_eq_right hk', max_eq_left hkl.le,
      max_eq_left (show k + 1 ≤ lo by omega)]
  by_cases hku : k ≤ hi
  · have hkl' : lo ≤ k := by omega
    rw [min_eq_right (show k ≤ hi + 1 by omega),
      min_eq_right (show k + 1 ≤ hi + 1 by omega), max_eq_right hkl',
      max_eq_right (show lo ≤ k + 1 by omega)]
    apply sub_eq_zero.mp
    rw [posterior_step hord hh hlo hkl' hku hc, sub_self, Real.rpow_zero, sub_self, mul_zero]
  · have hk : hi + 1 ≤ k := by omega
    have hk' : hi + 1 ≤ k + 1 := by omega
    simp [min_eq_left hk, min_eq_left hk']

private theorem poisson_tilt_bounds {h j : ℕ} (hh : 0 < h) (hj : h < j) :
    0 < tilt poissonBase h j ∧ tilt poissonBase h j ≤ 1 := by
  have hlo : (0 : ℝ) < ((j - h : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < j - h by omega)
  have hhi : (0 : ℝ) < ((j + h : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < j + h by omega)
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hh' : (h : ℝ) < j := by exact_mod_cast hj
  have x₀ : 0 ≤ (h : ℝ) / (j : ℝ) := by positivity
  have x₁ : (h : ℝ) / (j : ℝ) < 1 := (div_lt_one hj').2 hh'
  have hratio :
      (1 + (h : ℝ) / (j : ℝ)) / (1 - (h : ℝ) / (j : ℝ)) =
        ((j + h : ℕ) : ℝ) / ((j - h : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hj.le]
    have hsub : (j : ℝ) - h ≠ 0 := (sub_pos.mpr hh').ne'
    have hden : 1 - (h : ℝ) / (j : ℝ) ≠ 0 := (sub_pos.mpr x₁).ne'
    field_simp [hj'.ne', hsub, hden]
  have hlog : (h : ℝ) / (j : ℝ) ≤
      1 / 2 * Real.log (((j + h : ℕ) : ℝ) / ((j - h : ℕ) : ℝ)) := by
    simpa [hratio] using Real.sum_range_le_log_div x₀ x₁ 1
  have hlog' := (div_le_iff₀ hj').mp hlog
  rw [Real.log_div hhi.ne' hlo.ne', Nat.cast_add, Nat.cast_sub hj.le] at hlog'
  constructor
  · exact div_pos (powerDensity_pos (Real.exp_pos _) (by omega) _)
      (powerDensity_pos (Real.exp_pos _) (by omega) _)
  · unfold tilt powerDensity poissonBase
    rw [div_le_one (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hhi _)),
      Real.rpow_def_of_pos hlo, Real.rpow_def_of_pos hhi,
      ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Nat.cast_add, Nat.cast_sub hj.le]
    nlinarith only [hlog']

/-- Every subinterval of steps has total between `-1` and `1` at a fixed
parameter. Each endpoint equation can select at most one step. -/
private theorem paired_sum_bounds {h lo t : ℕ} (hh : 0 < h) (hlo : h < lo)
    (s : Finset ℕ) (hs : ∀ j ∈ s, lo ≤ j) :
    -(1 : ℝ) ≤ (∑ j ∈ s, pairedStep poissonBase h j t) ∧
      (∑ j ∈ s, pairedStep poissonBase h j t) ≤ 1 := by
  have hplus :
      (∑ j ∈ s, if j + h = t then tilt poissonBase h j else 0) =
        if t - h ∈ s ∧ h ≤ t then tilt poissonBase h (t - h) else 0 := by
    by_cases ht : h ≤ t
    · have he (j : ℕ) : j + h = t ↔ j = t - h := by omega
      simp_rw [he]
      rw [Finset.sum_ite_eq']
      simp [ht]
    · have he (j : ℕ) : j + h ≠ t := by omega
      simp [he, ht]
  have hminus :
      (∑ j ∈ s, if j - h = t then (1 : ℝ) else 0) = if t + h ∈ s then 1 else 0 := by
    calc
      _ = ∑ j ∈ s, if j = t + h then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := hs j hj
        have he : j - h = t ↔ j = t + h := by omega
        simp only [he]
      _ = _ := Finset.sum_ite_eq' _ _ _
  have hp : 0 ≤ (if t - h ∈ s ∧ h ≤ t then tilt poissonBase h (t - h) else 0) ∧
      (if t - h ∈ s ∧ h ≤ t then tilt poissonBase h (t - h) else 0) ≤ 1 := by
    split_ifs with ht
    · have hj := hs _ ht.1
      obtain ⟨hpos, hle⟩ := poisson_tilt_bounds hh (show h < t - h by omega)
      exact ⟨hpos.le, hle⟩
    · norm_num
  have hm : 0 ≤ (if t + h ∈ s then (1 : ℝ) else 0) ∧
      (if t + h ∈ s then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  simp only [pairedStep, Finset.sum_sub_distrib, hplus, hminus]
  constructor <;> linarith only [hp.1, hp.2, hm.1, hm.2]

/-- The Poisson reward is a shift by the attained pointwise minimum and
lies in `[0,1]` on every action, including at the grid boundaries. -/
theorem poisson_reward_bounds {lo hi h : ℕ} (hord : lo ≤ hi) (hh : 0 < h)
    (hlo : h < lo) (t i : ℕ) (hi' : i ∈ Finset.Icc lo (hi + 1)) :
    0 ≤ reward poissonBase lo hi h t i hord ∧ reward poissonBase lo hi h t i hord ≤ 1 := by
  classical
  let f := partialReward poissonBase lo h t
  let A := Finset.Icc lo (hi + 1)
  have hA : A.Nonempty := ⟨lo, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let q := (A.image f).min' (hA.image f)
  obtain ⟨i₀, hmem, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hA.image f))
  have hmin : q ≤ f i :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, hi', rfl⟩)
  have hi₀ := Finset.mem_Icc.mp hmem
  have hi₁ := Finset.mem_Icc.mp hi'
  have hdiff : f i - f i₀ ≤ 1 := by
    rcases le_total i₀ i with hle | hle
    · have hs := Finset.sum_Ico_consecutive (fun j => pairedStep poissonBase h j t) hi₀.1 hle
      have hb := (paired_sum_bounds (t := t) hh hlo (Finset.Ico i₀ i)
        (fun j hj => hi₀.1.trans (Finset.mem_Ico.mp hj).1)).2
      change f i₀ + (∑ j ∈ Finset.Ico i₀ i, pairedStep poissonBase h j t) = f i at hs
      linarith only [hs, hb]
    · have hs := Finset.sum_Ico_consecutive (fun j => pairedStep poissonBase h j t) hi₁.1 hle
      have hb := (paired_sum_bounds (t := t) hh hlo (Finset.Ico i i₀)
        (fun j hj => hi₁.1.trans (Finset.mem_Ico.mp hj).1)).1
      change f i + (∑ j ∈ Finset.Ico i i₀, pairedStep poissonBase h j t) = f i₀ at hs
      linarith only [hs, hb]
  change 0 ≤ f i - q ∧ f i - q ≤ 1
  exact ⟨sub_nonneg.mpr hmin, by
    have heq' : f i₀ = q := heq
    simpa only [heq'] using hdiff⟩

/-- The power exponent of an endpoint row of private return length `L`. -/
def markedExponent {L : ℕ} (x : Fin L × Fin L × ℕ) : ℝ :=
  (x.2.2 : ℝ) + ((x.1.val + x.2.1.val : ℕ) : ℝ) / (L : ℝ)

/-- The unnormalized physical row-weighted reward on the finite label grid. -/
def markedReward {L : ℕ} (lo hi h : ℕ) (hord : lo ≤ hi)
    (x : Fin L × Fin L × ℕ) (i : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc (lo - h) (hi + h),
    ((t : ℝ) ^ (((x.1.val + x.2.1.val : ℕ) : ℝ) / (L : ℝ)) *
      (poissonBase t * (t : ℝ) ^ x.2.2 / (x.2.2.factorial : ℝ))) *
        reward poissonBase lo hi h t i hord

private theorem markedReward_eq {L lo hi h : ℕ} (hord : lo ≤ hi) (hlo : h < lo)
    (x : Fin L × Fin L × ℕ) (i : ℕ) :
    markedReward lo hi h hord x i =
      posteriorReward poissonBase lo hi h hord (markedExponent x) i /
        (x.2.2.factorial : ℝ) := by
  unfold markedReward posteriorReward
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := (Finset.mem_Icc.mp ht).1
  rw [endpoint_density t x.1.val x.2.1.val x.2.2 L (by omega), markedExponent]
  ring

/-- Nonnegative rates give nonpositive aggregate physical reassignment gain.
Unmarked births have zero aggregate gain for arbitrary real birth rates. -/
theorem finite_reassignment_and_birth
    {ι : Type*} {L lo hi h : ℕ} (hord : lo ≤ hi) (hh : 0 < h) (hlo : h < lo)
    (moves : Finset ι) (source destination : ι → Fin L × Fin L × ℕ)
    (rate : ι → ℝ) (hRate : ∀ x ∈ moves, 0 ≤ rate x)
    (zeroEndpoint : Fin L) (hzero : zeroEndpoint.val = 0)
    (counts : Finset ℕ) (birthRate : ℕ → ℝ) :
    (∑ x ∈ moves, rate x *
      (markedReward lo hi h hord (source x) (clampedAction lo hi (markedExponent (destination x))) -
        markedReward lo hi h hord (source x) (clampedAction lo hi (markedExponent (source x))))) ≤ 0 ∧
    (∑ k ∈ counts, birthRate k *
      (markedReward lo hi h hord (zeroEndpoint, zeroEndpoint, k)
        (clampedAction lo hi ((k + 1 : ℕ) : ℝ)) -
        markedReward lo hi h hord (zeroEndpoint, zeroEndpoint, k) (clampedAction lo hi (k : ℝ)))) =
      0 := by
  have hc : ∀ t ∈ Finset.Icc (lo - h) (hi + h), 0 < poissonBase t :=
    fun t _ => Real.exp_pos (-(t : ℝ))
  constructor
  · apply Finset.sum_nonpos
    intro x hx
    apply mul_nonpos_of_nonneg_of_nonpos (hRate x hx)
    rw [markedReward_eq hord hlo, markedReward_eq hord hlo, ← sub_div]
    exact div_nonpos_of_nonpos_of_nonneg
      ((clamped_optimizer_and_reassignment hord hh hlo hc (markedExponent (source x))).2 _
        (clampedAction_mem hord (markedExponent (destination x)))) (by positivity)
  · simp only [markedReward_eq hord hlo, markedExponent, hzero, Nat.add_zero, Nat.cast_zero,
      zero_div, add_zero, mark_free_birth_equality hord hh hlo hc, sub_self, mul_zero,
      Finset.sum_const_zero]

/-- The pointwise half-l1 estimate in Section 3, using the repository's
zero-mass bounded-oscillation pairing theorem. -/
theorem poisson_zero_mass_pairing
    {X : Type*} [Fintype X] [Nonempty X] {lo hi h : ℕ}
    (hord : lo ≤ hi) (hh : 0 < h) (hlo : h < lo) (t : ℕ)
    (e : X → ℝ) (S : X → ℝ) (hzero : ∑ x, S x = 0) :
    -(∑ x, S x * reward poissonBase lo hi h t (clampedAction lo hi (e x)) hord) ≤
      (1 / 2 : ℝ) * ∑ x, |S x| := by
  let g (x : X) := reward poissonBase lo hi h t (clampedAction lo hi (e x)) hord
  have hbound (x : X) : 0 ≤ g x ∧ g x ≤ 1 :=
    poisson_reward_bounds hord hh hlo t _ (clampedAction_mem hord (e x))
  have habs :=
    D5.S3.Estimation.DataProcessing.InversePreparationOscillation.zero_sum_pairing_bound
      S g 1 hzero (fun i j => by linarith only [(hbound i).2, (hbound j).1])
  exact (neg_le_abs (∑ x, S x * g x)).trans habs

end

end D5.S3.Estimation.SequentialDecisionRisk.ExactAdjacentPoissonBayes
