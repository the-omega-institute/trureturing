/- GID: D5/S3/Analytic/QiGuoMatrixParameters/Result
   generality: G
   mirror-B: D5/B/S3/Analytic/QiGuoMatrixParameters/Result
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exact parameter range for the Qi–Guo exponential matrix inequality. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The parameter range in the Qi–Guo matrix inequality

The [journal question in §1, “Motivations”](https://pmc.ncbi.nlm.nih.gov/articles/PMC7416756/#pr0180)
is followed by [Eq. (1.12)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7416756/#fm0150).
The matrix inequality is equation (1.13) in arXiv:2001.02175v1.
This module classifies the parameters uniformly over all positive rectangular sizes,
entrywise positive real matrices, and positive arguments.
-/

namespace D5.S3.Analytic.QiGuoMatrixParameters.Result

open scoped BigOperators Topology
open Filter

/-- The summand in Qi–Guo §1, Eq. (1.12). -/
noncomputable def summand (α x u : ℝ) : ℝ :=
  u ^ α / (Real.exp (x / u) - 1)

private noncomputable def rowColumnSum {m n : ℕ} (α : ℝ)
    (μ : Matrix (Fin m) (Fin n) ℝ) (x : ℝ) : ℝ :=
  (∑ i, summand α x (∑ j, μ i j)) + (∑ j, summand α x (∑ i, μ i j))

private noncomputable def entrySum {m n : ℕ} (α : ℝ)
    (μ : Matrix (Fin m) (Fin n) ℝ) (x : ℝ) : ℝ :=
  ∑ i, ∑ j, summand α x (μ i j)

private def allOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun _ _ => 1

private theorem exp_sub_one_pos {t : ℝ} (ht : 0 < t) :
    0 < Real.exp t - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)

private theorem summand_pos {α x u : ℝ} (hx : 0 < x) (hu : 0 < u) : 0 < summand α x u :=
  div_pos (Real.rpow_pos_of_pos hu α) (exp_sub_one_pos (div_pos hx hu))

/-- The quotients are the secant slopes of `exp` based at zero. -/
private theorem exp_secant_strictMonoOn :
    StrictMonoOn (fun t : ℝ => (Real.exp t - 1) / t) (Set.Ioi 0) := by
  intro s hs t ht hst
  simpa only [Real.exp_zero, sub_zero] using
    strictConvexOn_exp.secant_strict_mono (a := (0 : ℝ))
      (Set.mem_univ 0) (Set.mem_univ s) (Set.mem_univ t)
      (Set.mem_Ioi.mp hs).ne' (Set.mem_Ioi.mp ht).ne' hst

private theorem summand_div_eq {α x u : ℝ} (hx : 0 < x) :
    summand α x u / u = u ^ α / (x * ((Real.exp (x / u) - 1) / (x / u))) := by
  rw [summand, div_div]
  congr 1
  rw [mul_div_left_comm, div_div_cancel₀ hx.ne']

/-- The member per unit mass is monotone for nonnegative exponents. -/
private theorem summand_div_monotoneOn {α x : ℝ} (hα : 0 ≤ α) (hx : 0 < x) :
    MonotoneOn (fun u : ℝ => summand α x u / u) (Set.Ioi 0) := by
  intro u hu X hX huX
  change 0 < u at hu
  change 0 < X at hX
  have ht : 0 < x / u := div_pos hx hu
  have hT : 0 < x / X := div_pos hx hX
  have harg : x / X ≤ x / u := div_le_div_of_nonneg_left hx.le hu huX
  have hden :
      x * ((Real.exp (x / X) - 1) / (x / X)) ≤
        x * ((Real.exp (x / u) - 1) / (x / u)) :=
    mul_le_mul_of_nonneg_left (exp_secant_strictMonoOn.monotoneOn hT ht harg) hx.le
  have hden_pos : 0 < x * ((Real.exp (x / X) - 1) / (x / X)) :=
    mul_pos hx (div_pos (exp_sub_one_pos hT) hT)
  have hpow : u ^ α ≤ X ^ α := Real.rpow_le_rpow hu.le huX hα
  calc
    summand α x u / u = u ^ α / (x * ((Real.exp (x / u) - 1) / (x / u))) :=
      summand_div_eq hx
    _ ≤ u ^ α / (x * ((Real.exp (x / X) - 1) / (x / X))) :=
      div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hu α).le hden_pos hden
    _ ≤ X ^ α / (x * ((Real.exp (x / X) - 1) / (x / X))) :=
      div_le_div_of_nonneg_right hpow hden_pos.le
    _ = summand α x X / X := (summand_div_eq hx).symm

private theorem summand_le_mul_share {α x u X : ℝ} (hα : 0 ≤ α) (hx : 0 < x)
    (hu : 0 < u) (huX : u ≤ X) : summand α x u ≤ summand α x X * (u / X) := by
  have hX : 0 < X := hu.trans_le huX
  calc
    summand α x u = (summand α x u / u) * u := (div_mul_cancel₀ _ hu.ne').symm
    _ ≤ (summand α x X / X) * u :=
      mul_le_mul_of_nonneg_right (summand_div_monotoneOn hα hx hu hX huX) hu.le
    _ = summand α x X * (u / X) := by rw [div_mul_eq_mul_div₀, mul_div_assoc]

/-- Summing the entrywise shares recovers the member at the total mass. -/
private theorem sum_summand_le {ι : Type*} {α x : ℝ} (hα : 0 ≤ α) (hx : 0 < x)
    {s : Finset ι} (hs : s.Nonempty) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i) :
    (∑ i ∈ s, summand α x (a i)) ≤ summand α x (∑ i ∈ s, a i) := by
  have htotal : 0 < ∑ i ∈ s, a i := Finset.sum_pos ha hs
  calc
    (∑ i ∈ s, summand α x (a i)) ≤
        ∑ i ∈ s, summand α x (∑ k ∈ s, a k) * (a i / (∑ k ∈ s, a k)) := by
      refine Finset.sum_le_sum fun i hi => summand_le_mul_share hα hx (ha i hi) ?_
      exact Finset.single_le_sum (fun j hj => (ha j hj).le) hi
    _ = summand α x (∑ i ∈ s, a i) := by
      rw [← Finset.mul_sum, ← Finset.sum_div, div_self htotal.ne', mul_one]

/-- Sufficiency for Qi–Guo §1, Eq. (1.12), with positive rectangular dimensions. -/
private theorem sufficiency {α ρ x : ℝ} {m n : ℕ}
    (hρ : ρ ≤ 0 ∨ (0 ≤ α ∧ ρ ≤ 2)) (hm : 0 < m) (hn : 0 < n)
    (hx : 0 < x) (a : Matrix (Fin m) (Fin n) ℝ) (ha : ∀ i j, 0 < a i j) :
    ρ * entrySum α a x ≤ rowColumnSum α a x := by
  unfold entrySum rowColumnSum
  have hrow_indices : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hcol_indices : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hentries : 0 ≤ ∑ i, ∑ j, summand α x (a i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (summand_pos hx (ha i j)).le
  rcases hρ with hρ | ⟨hα, hρ⟩
  · have hrows : 0 ≤ ∑ i, summand α x (∑ j, a i j) :=
      Finset.sum_nonneg fun i _ =>
        (summand_pos hx (Finset.sum_pos (fun j _ => ha i j) hcol_indices)).le
    have hcols : 0 ≤ ∑ j, summand α x (∑ i, a i j) :=
      Finset.sum_nonneg fun j _ =>
        (summand_pos hx (Finset.sum_pos (fun i _ => ha i j) hrow_indices)).le
    exact (mul_nonpos_of_nonpos_of_nonneg hρ hentries).trans (add_nonneg hrows hcols)
  · have hrows : (∑ i, ∑ j, summand α x (a i j)) ≤ ∑ i, summand α x (∑ j, a i j) :=
      Finset.sum_le_sum fun i _ =>
        sum_summand_le hα hx hcol_indices (fun j _ => ha i j)
    have hcols : (∑ i, ∑ j, summand α x (a i j)) ≤ ∑ j, summand α x (∑ i, a i j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ =>
        sum_summand_le hα hx hrow_indices (fun i _ => ha i j)
    calc
      ρ * (∑ i, ∑ j, summand α x (a i j)) ≤ 2 * (∑ i, ∑ j, summand α x (a i j)) :=
        mul_le_mul_of_nonneg_right hρ hentries
      _ ≤ (∑ i, summand α x (∑ j, a i j)) + (∑ j, summand α x (∑ i, a i j)) := by
        rw [two_mul]
        exact add_le_add hrows hcols

private theorem allOnes_pos (n : ℕ) (i j : Fin n) : 0 < allOnes n i j :=
  one_pos

private theorem rowColumnSum_allOnes (α x : ℝ) (n : ℕ) :
    rowColumnSum α (allOnes n) x =
      2 * ((n : ℝ) * ((n : ℝ) ^ α / (Real.exp (x / (n : ℝ)) - 1))) := by
  simp [rowColumnSum, allOnes, summand, two_mul, nsmul_eq_mul]

private theorem entrySum_allOnes (α x : ℝ) (n : ℕ) :
    entrySum α (allOnes n) x =
      (n : ℝ) * ((n : ℝ) * (1 / (Real.exp x - 1))) := by
  simp [entrySum, allOnes, summand, nsmul_eq_mul]

private theorem exp_one_sub_one_pos : 0 < Real.exp 1 - 1 :=
  exp_sub_one_pos one_pos

private theorem entrySum_allOnes_pos (α : ℝ) {x : ℝ} (hx : 0 < x)
    {n : ℕ} (hn : 0 < n) : 0 < entrySum α (allOnes n) x := by
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [entrySum_allOnes]
  exact mul_pos hnReal (mul_pos hnReal (div_pos one_pos (exp_sub_one_pos hx)))

/-- At `x = 1` the ratio for the all-ones square is bounded by a multiple of `n ^ α`. -/
private theorem allOnes_ratio_le (α : ℝ) {n : ℕ} (hn : 0 < n) :
    rowColumnSum α (allOnes n) 1 / entrySum α (allOnes n) 1 ≤
      2 * (Real.exp 1 - 1) * (n : ℝ) ^ α := by
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrecip : 0 < 1 / (n : ℝ) := div_pos one_pos hnReal
  have hexp : 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) - 1 := by
    linarith only [Real.add_one_le_exp (1 / (n : ℝ))]
  have hden : 0 < Real.exp (1 / (n : ℝ)) - 1 := hrecip.trans_le hexp
  have hfactor : 0 ≤ 2 * (Real.exp 1 - 1) / (n : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) exp_one_sub_one_pos.le) hnReal.le
  calc
    rowColumnSum α (allOnes n) 1 / entrySum α (allOnes n) 1 =
        (2 * (Real.exp 1 - 1) / (n : ℝ)) *
          ((n : ℝ) ^ α / (Real.exp (1 / (n : ℝ)) - 1)) := by
      rw [rowColumnSum_allOnes, entrySum_allOnes]
      field_simp [hnReal.ne', exp_one_sub_one_pos.ne', hden.ne']
    _ ≤ (2 * (Real.exp 1 - 1) / (n : ℝ)) * ((n : ℝ) ^ α / (1 / (n : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (Real.rpow_nonneg hnReal.le _) hrecip hexp) hfactor
    _ = 2 * (Real.exp 1 - 1) * (n : ℝ) ^ α := by
      rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div, ← mul_assoc,
        mul_div_cancel_right₀ _ hnReal.ne']

private theorem singleton_counterexample (α : ℝ) {ρ : ℝ} (hρ : 2 < ρ) :
    rowColumnSum α (allOnes 1) 1 < ρ * entrySum α (allOnes 1) 1 := by
  rw [rowColumnSum_allOnes, entrySum_allOnes]
  simpa using mul_lt_mul_of_pos_right hρ (div_pos one_pos exp_one_sub_one_pos)

private theorem negative_exponent_counterexample {α ρ : ℝ} (hα : α < 0) (hρ : 0 < ρ) :
    ∃ n : ℕ, 0 < n ∧ rowColumnSum α (allOnes n) 1 < ρ * entrySum α (allOnes n) 1 := by
  have hpow : Tendsto (fun t : ℝ => t ^ α) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hα)
  have hlimit : Tendsto (fun n : ℕ => 2 * (Real.exp 1 - 1) * (n : ℝ) ^ α) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (hpow.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 * (Real.exp 1 - 1))
  obtain ⟨n, hn, hsmall⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hlimit.eventually_lt_const hρ)).exists
  exact ⟨n, hn, (div_lt_iff₀ (entrySum_allOnes_pos α one_pos hn)).mp
    ((allOnes_ratio_le α hn).trans_lt hsmall)⟩

/-- At exponent zero the exact ratio for the all-ones two-by-two matrix
at `x = 2 * Real.log (ρ / 2)` is `1 + ρ / 2`. -/
private theorem two_by_two_counterexample {ρ : ℝ} (hρ : 2 < ρ) :
    let x := 2 * Real.log (ρ / 2)
    0 < x ∧ rowColumnSum 0 (allOnes 2) x < ρ * entrySum 0 (allOnes 2) x := by
  dsimp only
  let y := ρ / 2
  let x := 2 * Real.log y
  change 0 < x ∧ rowColumnSum 0 (allOnes 2) x < ρ * entrySum 0 (allOnes 2) x
  have hy : 1 < y := by dsimp [y]; linarith
  have hx : 0 < x := mul_pos (by norm_num) (Real.log_pos hy)
  have hhalf : x / 2 = Real.log y := by dsimp [x]; ring
  have hexp_half : Real.exp (x / 2) = y :=
    hhalf ▸ Real.exp_log (zero_lt_one.trans hy)
  have hexp : Real.exp x = y * y := by
    calc
      Real.exp x = Real.exp (x / 2 + x / 2) := congrArg Real.exp (by ring)
      _ = y * y := by rw [Real.exp_add, hexp_half]
  have hden : 0 < y - 1 := sub_pos.mpr hy
  have hden_sq : 0 < y * y - 1 := hexp ▸ exp_sub_one_pos hx
  have hL : rowColumnSum 0 (allOnes 2) x = 4 / (y - 1) := by
    rw [rowColumnSum_allOnes]
    push_cast
    rw [Real.rpow_zero, hexp_half]
    ring
  have hB : entrySum 0 (allOnes 2) x = 4 / (y * y - 1) := by
    rw [entrySum_allOnes]
    push_cast
    rw [hexp]
    ring
  have hentries : 0 < entrySum 0 (allOnes 2) x :=
    entrySum_allOnes_pos 0 hx (by decide)
  have hratio : rowColumnSum 0 (allOnes 2) x / entrySum 0 (allOnes 2) x = 1 + y := by
    apply (div_eq_iff hentries.ne').2
    rw [hL, hB, ← mul_div_assoc, div_eq_div_iff hden.ne' hden_sq.ne']
    ring
  refine ⟨hx, (div_lt_iff₀ hentries).1 ?_⟩
  rw [hratio]
  dsimp [y]
  linarith

private theorem necessity {α ρ : ℝ}
    (h : ∀ (m n : ℕ), 0 < m → 0 < n →
      ∀ (a : Matrix (Fin m) (Fin n) ℝ), (∀ i j, 0 < a i j) →
      ∀ (x : ℝ), 0 < x → ρ * entrySum α a x ≤ rowColumnSum α a x) :
    ρ ≤ 0 ∨ (0 ≤ α ∧ ρ ≤ 2) := by
  by_cases hρ : ρ ≤ 0
  · exact Or.inl hρ
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · obtain ⟨n, hn, hlt⟩ := negative_exponent_counterexample hα (lt_of_not_ge hρ)
    exact False.elim ((not_le_of_gt hlt) (h n n hn hn (allOnes n) (allOnes_pos n) 1 one_pos))
  · refine Or.inr ⟨le_rfl, le_of_not_gt ?_⟩
    intro hlarge
    obtain ⟨hx, hlt⟩ := two_by_two_counterexample hlarge
    exact (not_le_of_gt hlt) (h 2 2 (by decide) (by decide) (allOnes 2) (allOnes_pos 2) _ hx)
  · refine Or.inr ⟨hα.le, le_of_not_gt ?_⟩
    intro hlarge
    exact (not_le_of_gt (singleton_counterexample α hlarge))
      (h 1 1 Nat.zero_lt_one Nat.zero_lt_one (allOnes 1) (allOnes_pos 1) 1 one_pos)

/-- Exact parameter region for the matrix inequality in Qi–Guo §1, Eq. (1.12). -/
theorem result (α ρ : ℝ) :
    (∀ (m n : ℕ), 0 < m → 0 < n →
      ∀ (a : Matrix (Fin m) (Fin n) ℝ), (∀ i j, 0 < a i j) →
      ∀ (x : ℝ), 0 < x →
        ρ * (∑ i, ∑ j, summand α x (a i j)) ≤
          (∑ i, summand α x (∑ j, a i j)) + (∑ j, summand α x (∑ i, a i j))) ↔
      ρ ≤ 0 ∨ (0 ≤ α ∧ ρ ≤ 2) :=
  ⟨necessity, fun h _ _ hm hn a ha _ hx => sufficiency h hm hn hx a ha⟩

end D5.S3.Analytic.QiGuoMatrixParameters.Result
