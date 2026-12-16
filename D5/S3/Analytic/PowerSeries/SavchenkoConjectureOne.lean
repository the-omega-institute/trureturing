/- GID: D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne
   generality: G
   mirror-B: D5/B/S3/Analytic/PowerSeries/SavchenkoConjectureOne
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Ring.GeomSum, mathlib/module/Mathlib.Topology.Algebra.InfiniteSum.Real, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Topology.Order.IntermediateValue, mathlib/module/Mathlib.Analysis.Complex.Exponential, mathlib/module/Mathlib.Analysis.SpecialFunctions.Pow.Real, mathlib/module/Mathlib.Order.Interval.Finset.Nat]
   utility: none
   digest: Weighted summability of finite-section root displacements is equivalent to unit mass and a finite coefficient moment. -/

/- proof_shape: content
   admission_basis: open-problem-resolution
   Savchenko, arXiv:2612.17583v1, Section 4, Conjecture 1. Preregistration: #44801. -/

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Filter
open scoped BigOperators Topology

namespace D5.S3.Analytic.PowerSeries.SavchenkoConjectureOne

/-- The section through index n, with the paper's indexing encoded by f 0 = 0. -/
private def finiteSection (f : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), f k * x ^ k

private def deficit (f : ℕ → ℝ) (n : ℕ) : ℝ := 1 - finiteSection f n 1

private def deficitSum (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, deficit f i

private def IsSectionRoot (f : ℕ → ℝ) (n : ℕ) (θ : ℝ) : Prop :=
  0 < θ ∧ finiteSection f n (1 + θ) = 1

private theorem section_one (f : ℕ → ℝ) (n : ℕ) :
    finiteSection f n 1 = ∑ k ∈ range (n + 1), f k := by simp [finiteSection]

private theorem deficit_nonneg {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hs : Summable f)
    (hmass : ∑' k, f k ≤ 1) (n : ℕ) : 0 ≤ deficit f n := by
  rw [deficit, sub_nonneg, section_one]
  exact (hs.sum_le_tsum _ (fun k _ => hf k)).trans hmass

private theorem section_strict_below_one {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hs : Summable f)
    (hmass : ∑' k, f k ≤ 1) (hsupp : ∀ n, ∃ k > n, 0 < f k) (n : ℕ) :
    finiteSection f n 1 < 1 := by
  obtain ⟨k, hnk, hk⟩ := hsupp n
  rw [section_one]
  have hnot : k ∉ range (n + 1) := by simp; omega
  have hbound := hs.sum_le_tsum (insert k (range (n + 1))) (fun i _ => hf i)
  rw [sum_insert hnot] at hbound
  linarith

private theorem deficit_expansion {f : ℕ → ℝ} {n : ℕ} {θ : ℝ}
    (heq : finiteSection f n (1 + θ) = 1) :
    deficit f n = θ * ∑ k ∈ range (n + 1), f k * ∑ j ∈ range k, (1 + θ) ^ j := by
  calc
    deficit f n = finiteSection f n (1 + θ) - finiteSection f n 1 := by rw [deficit, heq]
    _ = ∑ k ∈ range (n + 1), (f k * (1 + θ) ^ k - f k) := by
      rw [section_one, finiteSection, sum_sub_distrib]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      have h : (∑ j ∈ range k, (1 + θ) ^ j) * θ = (1 + θ) ^ k - 1 := by
        rw [← geom_sum_mul]
        congr 1
        ring
      calc
        f k * (1 + θ) ^ k - f k = f k * ((1 + θ) ^ k - 1) := by ring
        _ = θ * (f k * ∑ j ∈ range k, (1 + θ) ^ j) := by rw [← h]; ring

/-- The preregistered two-sided deficit estimate at an actual section root. -/
private theorem deficit_bounds {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {m n : ℕ} (hmn : m ≤ n)
    {θ : ℝ} (hroot : IsSectionRoot f n θ) :
    (m : ℝ) * f m * θ ≤ deficit f n ∧ deficit f n ≤ θ * deficitSum f n := by
  obtain ⟨hθ, heq⟩ := hroot
  have hx : 1 ≤ 1 + θ := by linarith
  refine ⟨?_, ?_⟩
  · rw [deficit_expansion heq]
    have hm : m ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le hmn)
    have hterm : f m * (∑ j ∈ range m, (1 + θ) ^ j) ≤
        ∑ k ∈ range (n + 1), f k * ∑ j ∈ range k, (1 + θ) ^ j :=
      single_le_sum (fun k _ => mul_nonneg (hf k)
        (sum_nonneg fun j _ => pow_nonneg (by linarith) j)) hm
    have hgeom : (m : ℝ) ≤ ∑ j ∈ range m, (1 + θ) ^ j := by
      simpa using (sum_le_sum (s := range m)
        (fun j _ => one_le_pow₀ hx (n := j)) :
          (∑ _j ∈ range m, (1 : ℝ)) ≤ ∑ j ∈ range m, (1 + θ) ^ j)
    calc
      (m : ℝ) * f m * θ = θ * (f m * m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hgeom (hf m)).trans hterm) hθ.le
  · rw [deficit_expansion heq]
    apply mul_le_mul_of_nonneg_left _ hθ.le
    calc
      (∑ k ∈ range (n + 1), f k * ∑ j ∈ range k, (1 + θ) ^ j)
        ≤ ∑ k ∈ range (n + 1), ∑ i ∈ range n,
            if i < k then f k * (1 + θ) ^ k else 0 := by
          apply sum_le_sum
          intro k hk
          have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
          rw [mul_sum]
          calc
            _ ≤ ∑ _j ∈ range k, f k * (1 + θ) ^ k := sum_le_sum (fun j hj =>
              mul_le_mul_of_nonneg_left (pow_right_mono₀ hx (mem_range.mp hj).le) (hf k))
            _ = _ := by
              rw [← sum_filter]
              have hfilter : (range n).filter (fun i => i < k) = range k := by
                ext i
                simp only [mem_range, mem_filter]
                omega
              rw [hfilter]
      _ ≤ deficitSum f n := by
        rw [sum_comm, deficitSum]
        apply sum_le_sum
        intro i hi
        have hin := mem_range.mp hi
        rw [deficit, section_one, ← sum_filter]
        have hsplit := sum_filter_add_sum_filter_not (s := range (n + 1))
          (p := fun k => i < k) (f := fun k => f k * (1 + θ) ^ k)
        have hsplit := eq_sub_of_add_eq hsplit
        calc
          _ = (∑ k ∈ range (n + 1), f k * (1 + θ) ^ k) -
              ∑ k ∈ range (i + 1), f k * (1 + θ) ^ k := by
                have hfilter : (range (n + 1)).filter (fun k => ¬ i < k) =
                    range (i + 1) := by
                  ext k
                  simp only [mem_filter, mem_range]
                  omega
                rw [hfilter] at hsplit
                exact hsplit
          _ ≤ _ := by
            rw [← finiteSection, heq]
            exact sub_le_sub_left (sum_le_sum fun k _ => by
              simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hx (n := k)) (hf k)) _

def HasUnboundedSupport (f : ℕ → ℝ) : Prop := ∀ n, ∃ k > n, 0 < f k

private theorem exists_positive_coeff {f : ℕ → ℝ} (hsupp : HasUnboundedSupport f) :
    ∃ k, 0 < f k := by
  obtain ⟨k, _, hk⟩ := hsupp 0
  exact ⟨k, hk⟩

noncomputable def firstPositive (f : ℕ → ℝ) (hsupp : HasUnboundedSupport f) : ℕ :=
  Nat.find (exists_positive_coeff hsupp)

private theorem coeff_firstPositive_pos {f : ℕ → ℝ} (hsupp : HasUnboundedSupport f) :
    0 < f (firstPositive f hsupp) := Nat.find_spec (exists_positive_coeff hsupp)

private theorem coeff_eq_zero_before_firstPositive {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hsupp : HasUnboundedSupport f) {k : ℕ} (hk : k < firstPositive f hsupp) : f k = 0 :=
  le_antisymm (le_of_not_gt (Nat.find_min (exists_positive_coeff hsupp) hk)) (hf k)

private theorem firstPositive_pos {f : ℕ → ℝ} (h0 : f 0 = 0) (hsupp : HasUnboundedSupport f) :
    0 < firstPositive f hsupp := by
  have hp := coeff_firstPositive_pos hsupp
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, h0] at hp
  exact (lt_irrefl _ hp)

private theorem finiteSection_strictMonoOn {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    {m n : ℕ} (hm0 : 0 < m) (hmn : m ≤ n) (hm : 0 < f m) :
    StrictMonoOn (finiteSection f n) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := hx
  unfold finiteSection
  exact sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx0 hxy.le k) (hf k))
    ⟨m, mem_range.mpr (Nat.lt_succ_of_le hmn),
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx0 hm0.ne') hm⟩

/-- Each section through a positive coefficient at a positive index has a unique positive displacement. -/
private theorem existsUnique_sectionRoot {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hs : Summable f)
    (hmass : (∑' k, f k) ≤ 1) (hsupp : HasUnboundedSupport f)
    {m n : ℕ} (hm0 : 0 < m) (hmn : m ≤ n) (hm : 0 < f m) :
    ∃! θ, IsSectionRoot f n θ := by
  let u : ℝ := 1 + (f m)⁻¹
  have hu : 1 ≤ u := le_add_of_nonneg_right (inv_nonneg.mpr hm.le)
  have hsection : Continuous (finiteSection f n) := by
    unfold finiteSection
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_id.pow k)
  have hstart := section_strict_below_one hf hs hmass hsupp n
  have hend : 1 ≤ finiteSection f n u := by
    have hinv : f m * (f m)⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
    have hterm : f m * u ^ m ≤ finiteSection f n u :=
      single_le_sum (fun k _ => mul_nonneg (hf k) (pow_nonneg (zero_le_one.trans hu) k))
        (mem_range.mpr (Nat.lt_succ_of_le hmn))
    calc
      1 ≤ f m * u := by dsimp [u]; rw [mul_add, mul_one, hinv]; linarith
      _ ≤ f m * u ^ m := mul_le_mul_of_nonneg_left
        (by simpa using pow_right_mono₀ hu (show 1 ≤ m by omega)) hm.le
      _ ≤ _ := hterm
  obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc hu hsection.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (finiteSection f n 1) (finiteSection f n u) from ⟨hstart.le, hend⟩)
  have hxgt : 1 < x := lt_of_le_of_ne hx.1 (by
    intro he
    exact (ne_of_lt hstart) ((congrArg (finiteSection f n) he).trans hxeq))
  have harg : 1 + (x - 1) = x := by ring
  refine ⟨x - 1, ⟨sub_pos.mpr hxgt, ?_⟩, ?_⟩
  · rw [harg, hxeq]
  · intro θ hθ
    have hinj := (finiteSection_strictMonoOn hf hm0 hmn hm).injOn
    have hxeq' : 1 + θ = x := hinj (by change 0 ≤ 1 + θ; linarith [hθ.1])
      (by exact zero_le_one.trans hx.1) (hθ.2.trans hxeq.symm)
    linarith

private theorem existsUnique_sectionRoot_from_firstPositive {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (h0 : f 0 = 0) (hs : Summable f) (hmass : (∑' k, f k) ≤ 1)
    (hsupp : HasUnboundedSupport f) {n : ℕ} (hn : firstPositive f hsupp ≤ n) :
    ∃! θ, IsSectionRoot f n θ :=
  existsUnique_sectionRoot hf hs hmass hsupp
    (firstPositive_pos h0 hsupp) hn (coeff_firstPositive_pos hsupp)

/-- Extend the positive-root displacement sequence by zero at indices without a root. -/
noncomputable def theta (f : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if h : ∃ θ, IsSectionRoot f n θ then Classical.choose h else 0

private theorem theta_isSectionRoot {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (h0 : f 0 = 0) (hs : Summable f) (hmass : (∑' k, f k) ≤ 1)
    (hsupp : HasUnboundedSupport f) {n : ℕ} (hn : firstPositive f hsupp ≤ n) :
    IsSectionRoot f n (theta f n) := by
  have hex := (existsUnique_sectionRoot_from_firstPositive hf h0 hs hmass hsupp hn).exists
  unfold theta
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

private theorem theta_eq_zero_before_firstPositive {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hsupp : HasUnboundedSupport f) {n : ℕ} (hn : n < firstPositive f hsupp) :
    theta f n = 0 := by
  have hsection (x : ℝ) : finiteSection f n x = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [coeff_eq_zero_before_firstPositive hf hsupp
      ((Nat.le_of_lt_succ (mem_range.mp hk)).trans_lt hn), zero_mul]
  unfold theta
  rw [dite_eq_right]
  rintro ⟨θ, _, hθ⟩
  rw [hsection] at hθ
  exact zero_ne_one hθ

/-- An exponential majorant for the recurrence starting at m. -/
private theorem deficitSum_le_exp {f θ : ℕ → ℝ} {m : ℕ}
    (hd : ∀ n, 0 ≤ deficit f n) (hθ : ∀ n, 0 ≤ θ n)
    (hupper : ∀ n ≥ m, deficit f n ≤ θ n * deficitSum f n) (n : ℕ) :
    deficitSum f n ≤ deficitSum f m * Real.exp (∑ i ∈ range n, θ i) := by
  have hS (k : ℕ) : 0 ≤ deficitSum f k := sum_nonneg fun i _ => hd i
  have hearly (k : ℕ) (hk : k ≤ m) :
      deficitSum f k ≤ deficitSum f m * Real.exp (∑ i ∈ range k, θ i) := by
    calc
      deficitSum f k ≤ deficitSum f m :=
        sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => hd i)
      _ = deficitSum f m * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.one_le_exp (sum_nonneg fun i _ => hθ i)) (hS m)
  induction n with
  | zero => exact hearly 0 (Nat.zero_le m)
  | succ n ih =>
    by_cases hmn : m ≤ n
    · have hrec : deficitSum f (n + 1) ≤ (1 + θ n) * deficitSum f n := by
        change (∑ i ∈ range (n + 1), deficit f i) ≤ _
        rw [sum_range_succ, ← deficitSum, add_mul, one_mul]
        exact add_le_add_right (hupper n hmn) _
      calc
        deficitSum f (n + 1) ≤ (1 + θ n) * deficitSum f n := hrec
        _ ≤ Real.exp (θ n) * deficitSum f n := mul_le_mul_of_nonneg_right
          (by simpa [add_comm] using Real.add_one_le_exp (θ n)) (hS n)
        _ ≤ Real.exp (θ n) * (deficitSum f m * Real.exp (∑ i ∈ range n, θ i)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = _ := by rw [sum_range_succ, Real.exp_add]; ring
    · exact hearly (n + 1) (by omega)

private theorem deficitSum_uniform {f θ : ℕ → ℝ} {m : ℕ}
    (hd : ∀ n, 0 ≤ deficit f n) (hθ : ∀ n, 0 ≤ θ n) (hsθ : Summable θ)
    (hupper : ∀ n ≥ m, deficit f n ≤ θ n * deficitSum f n) :
    ∀ n, deficitSum f n ≤ deficitSum f m * Real.exp (∑' i, θ i) := by
  intro n
  apply (deficitSum_le_exp hd hθ hupper n).trans
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (hsθ.sum_le_tsum _ (fun i _ => hθ i)))
    (sum_nonneg fun i _ => hd i)

private theorem mass_eq_one_of_summable_deficit {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hs : Summable f) (hmass : (∑' k, f k) ≤ 1) (hd : Summable (deficit f)) :
    (∑' k, f k) = 1 := by
  have hle : 1 - (∑' k, f k) ≤ 0 := by
    apply ge_of_tendsto' hd.tendsto_atTop_zero
    intro n
    rw [deficit, section_one]
    exact sub_le_sub_left (hs.sum_le_tsum _ (fun k _ => hf k)) _
  linarith

private theorem prefix_weight_upper (α : ℝ) (hα : 0 ≤ α) (k : ℕ) :
    (∑ n ∈ range k, (n : ℝ) ^ α) ≤ (k : ℝ) ^ (α + 1) := by
  calc
    _ ≤ ∑ _n ∈ range k, (k : ℝ) ^ α := sum_le_sum fun n hn =>
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast (mem_range.mp hn).le) hα
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul,
        Real.rpow_add_of_nonneg (Nat.cast_nonneg k) hα zero_le_one, Real.rpow_one, mul_comm]

/-- For k ≥ 2, at least half the indices are ≥ k / 3. -/
private theorem prefix_weight_lower (α : ℝ) (hα : 0 ≤ α) (k : ℕ) (hk : 2 ≤ k) :
    (k : ℝ) ^ (α + 1) ≤
      (2 * (3 : ℝ) ^ α) * ∑ n ∈ range k, (n : ℝ) ^ α := by
  have hcard : (k : ℝ) / 2 ≤ ((k - k / 2 : ℕ) : ℝ) := by
    have h : k ≤ 2 * (k - k / 2) := by omega
    have hr : (k : ℝ) ≤ 2 * ((k - k / 2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have hbase (n : ℕ) (hn : n ∈ Ico (k / 2) k) : (k : ℝ) / 3 ≤ n := by
    have h : k ≤ 3 * n := by have := (mem_Ico.mp hn).1; omega
    have hr : (k : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast h
    linarith
  have hsub : Ico (k / 2) k ⊆ range k := fun n hn => mem_range.mpr (mem_Ico.mp hn).2
  have hsum : ((k : ℝ) / 2) * ((k : ℝ) / 3) ^ α ≤ ∑ n ∈ range k, (n : ℝ) ^ α := by
    calc
      _ ≤ ((k - k / 2 : ℕ) : ℝ) * ((k : ℝ) / 3) ^ α :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) α)
      _ = ∑ _n ∈ Ico (k / 2) k, ((k : ℝ) / 3) ^ α := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Ico (k / 2) k, (n : ℝ) ^ α := sum_le_sum fun n hn =>
        Real.rpow_le_rpow (by positivity) (hbase n hn) hα
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ =>
        Real.rpow_nonneg (Nat.cast_nonneg n) α)
  have hpow : (3 : ℝ) ^ α * ((k : ℝ) / 3) ^ α = (k : ℝ) ^ α := by
    rw [← Real.mul_rpow (by norm_num : 0 ≤ (3 : ℝ)) (by positivity)]
    congr 1
    ring
  calc
    (k : ℝ) ^ (α + 1) = (2 * (3 : ℝ) ^ α) * (((k : ℝ) / 2) * ((k : ℝ) / 3) ^ α) := by
      rw [Real.rpow_add_of_nonneg (Nat.cast_nonneg k) hα zero_le_one, Real.rpow_one, ← hpow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

private noncomputable def weightedTailEntry (f : ℕ → ℝ) (α : ℝ) (n k : ℕ) : ℝ :=
  if n < k then (n : ℝ) ^ α * f k else 0

private theorem entry_nonneg {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (α : ℝ) (n k : ℕ) :
    0 ≤ weightedTailEntry f α n k := by
  unfold weightedTailEntry
  split
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α) (hf k)
  · exact le_rfl

private theorem row_summable {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hs : Summable f)
    (α : ℝ) (n : ℕ) : Summable (weightedTailEntry f α n) :=
  Summable.of_nonneg_of_le (entry_nonneg hf α n) (fun k => by
    unfold weightedTailEntry
    split
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α) (hf k))
    (hs.mul_left ((n : ℝ) ^ α))

private theorem row_sum {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hs : Summable f)
    (hmass : (∑' k, f k) = 1) (α : ℝ) (n : ℕ) :
    (∑' k, weightedTailEntry f α n k) = (n : ℝ) ^ α * deficit f n := by
  have hsplit := (row_summable hf hs α n).sum_add_tsum_nat_add (n + 1)
  have hzero : (∑ k ∈ range (n + 1), weightedTailEntry f α n k) = 0 := by
    apply sum_eq_zero
    intro k hk
    unfold weightedTailEntry
    rw [ite_eq_right (by have := mem_range.mp hk; omega)]
  have hshift (k : ℕ) :
      weightedTailEntry f α n (k + (n + 1)) = (n : ℝ) ^ α * f (k + (n + 1)) := by
    simp [weightedTailEntry, show n < k + (n + 1) by omega]
  rw [hzero, zero_add] at hsplit
  simp_rw [hshift] at hsplit
  rw [← hsplit, tsum_mul_left, deficit, section_one]
  have htail := hs.sum_add_tsum_nat_add (n + 1)
  rw [hmass] at htail
  rw [eq_sub_of_add_eq' htail]

private theorem column_summable (f : ℕ → ℝ) (α : ℝ) (k : ℕ) :
    Summable (fun n => weightedTailEntry f α n k) :=
  summable_of_ne_finset_zero (s := range k) fun n hn => by
    unfold weightedTailEntry
    exact ite_eq_right fun h => hn (mem_range.mpr h)

private theorem column_sum (f : ℕ → ℝ) (α : ℝ) (k : ℕ) :
    (∑' n, weightedTailEntry f α n k) = (∑ n ∈ range k, (n : ℝ) ^ α) * f k := by
  classical
  unfold weightedTailEntry
  rw [tsum_eq_sum (s := range k) (fun _n hn => ite_eq_right fun h => hn (mem_range.mpr h)), sum_mul]
  exact sum_congr rfl fun _n hn => ite_eq_left (mem_range.mp hn)

/-- Nonnegative summation interchange and two-sided bounds give the exact exponent. -/
private theorem summable_weighted_deficit_iff_moment {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hs : Summable f)
    (hmass : (∑' k, f k) = 1) {α : ℝ} (hα : 0 ≤ α) :
    Summable (fun n : ℕ => (n : ℝ) ^ α * deficit f n) ↔
      Summable (fun k : ℕ => (k : ℝ) ^ (α + 1) * f k) := by
  let entry : ℕ × ℕ → ℝ := fun p => weightedTailEntry f α p.1 p.2
  let swapped : ℕ × ℕ → ℝ := fun p => weightedTailEntry f α p.2 p.1
  have hrows : Summable entry ↔ Summable (fun n : ℕ => (n : ℝ) ^ α * deficit f n) := by
    rw [summable_prod_of_nonneg (f := entry) (fun p => entry_nonneg hf α p.1 p.2)]
    simp only [entry, row_summable hf hs, forall_const, true_and, row_sum hf hs hmass]
  have hcols : Summable swapped ↔ Summable
      (fun k => (∑ n ∈ range k, (n : ℝ) ^ α) * f k) := by
    rw [summable_prod_of_nonneg (f := swapped) (fun p => entry_nonneg hf α p.2 p.1)]
    simp only [swapped, column_summable, forall_const, true_and, column_sum]
  have hswap : Summable swapped ↔ Summable entry :=
    (Equiv.prodComm ℕ ℕ).summable_iff (f := entry)
  refine ((hrows.symm.trans hswap.symm).trans hcols).trans ?_
  have hprefix (k : ℕ) : 0 ≤ (∑ n ∈ range k, (n : ℝ) ^ α) * f k :=
    mul_nonneg (sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) α) (hf k)
  constructor
  · intro h
    apply (summable_nat_add_iff 2).mp
    have hscaled := ((summable_nat_add_iff 2).mpr h).mul_left (2 * (3 : ℝ) ^ α)
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg (k + 2)) _) (hf (k + 2))) (fun k => ?_) hscaled
    calc
      _ ≤ ((2 * (3 : ℝ) ^ α) * ∑ n ∈ range (k + 2), (n : ℝ) ^ α) * f (k + 2) :=
        mul_le_mul_of_nonneg_right (prefix_weight_lower α hα (k + 2) (by omega)) (hf _)
      _ = _ := by ring
  · intro h
    exact Summable.of_nonneg_of_le hprefix (fun k =>
      mul_le_mul_of_nonneg_right (prefix_weight_upper α hα k) (hf k)) h

private theorem weighted_term_nonneg {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (α : ℝ) (n : ℕ) : 0 ≤ (n : ℝ) ^ α * g n :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α) (hg n)

private theorem mass_and_moment_of_summable_roots {f θ : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hs : Summable f) (hmass : (∑' k, f k) ≤ 1) {m : ℕ} (hm : 0 < m)
    (hroot : ∀ n ≥ m, IsSectionRoot f n (θ n)) (hzero : ∀ n < m, θ n = 0)
    {α : ℝ} (hα : 0 ≤ α) (hw : Summable (fun n : ℕ => (n : ℝ) ^ α * θ n)) :
    (∑' k, f k) = 1 ∧ Summable (fun k : ℕ => (k : ℝ) ^ (α + 1) * f k) := by
  have hθ (n : ℕ) : 0 ≤ θ n := by
    by_cases hn : m ≤ n
    · exact (hroot n hn).1.le
    · rw [hzero n (by omega)]
  have hd := deficit_nonneg hf hs hmass
  have hsθ : Summable θ := by
    refine Summable.of_nonneg_of_le hθ (fun n => ?_) hw
    by_cases hn : m ≤ n
    · calc
        θ n = 1 * θ n := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) hα) (hθ n)
    · rw [hzero n (by omega), mul_zero]
  have hu : ∀ n ≥ m, deficit f n ≤ θ n * deficitSum f n :=
    fun n hn => (deficit_bounds hf hn (hroot n hn)).2
  let C := deficitSum f m * Real.exp (∑' k, θ k)
  have hC (n : ℕ) : deficitSum f n ≤ C := deficitSum_uniform hd hθ hsθ hu n
  have hsD : Summable (deficit f) := summable_of_sum_range_le hd hC
  have hmass' := mass_eq_one_of_summable_deficit hf hs hmass hsD
  refine ⟨hmass', (summable_weighted_deficit_iff_moment hf hs hmass' hα).mp ?_⟩
  apply (summable_nat_add_iff m).mp
  have hmajor := ((summable_nat_add_iff m).mpr hw).mul_right C
  refine Summable.of_nonneg_of_le (fun n => weighted_term_nonneg hd α (n + m))
    (fun n => ?_) hmajor
  have hbound := (hu (n + m) (by omega)).trans
    (mul_le_mul_of_nonneg_left (hC (n + m)) (hθ (n + m)))
  calc
    _ ≤ ((n + m : ℕ) : ℝ) ^ α * (θ (n + m) * C) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (Nat.cast_nonneg (n + m)) α)
    _ = _ := by ring

private theorem summable_roots_of_mass_and_moment {f θ : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hs : Summable f) (hmass : (∑' k, f k) = 1) {m : ℕ} (hm : 0 < m) (hfm : 0 < f m)
    (hroot : ∀ n ≥ m, IsSectionRoot f n (θ n))
    {α : ℝ} (hα : 0 ≤ α) (hM : Summable (fun k : ℕ => (k : ℝ) ^ (α + 1) * f k)) :
    Summable (fun n : ℕ => (n : ℝ) ^ α * θ n) := by
  have hD := (summable_weighted_deficit_iff_moment hf hs hmass hα).mpr hM
  let c : ℝ := (m : ℝ) * f m
  have hc : 0 < c := mul_pos (Nat.cast_pos.mpr hm) hfm
  apply (summable_nat_add_iff m).mp
  have hmajor := ((summable_nat_add_iff m).mpr hD).mul_right c⁻¹
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg (n + m)) α) (hroot (n + m) (by omega)).1.le)
    (fun n => ?_) hmajor
  have hbound : θ (n + m) ≤ deficit f (n + m) * c⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hc, mul_comm (θ (n + m)) c]
    exact (deficit_bounds hf (show m ≤ n + m by omega) (hroot (n + m) (by omega))).1
  calc
    _ ≤ ((n + m : ℕ) : ℝ) ^ α * (deficit f (n + m) * c⁻¹) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (Nat.cast_nonneg (n + m)) α)
    _ = _ := by ring

/-- Savchenko's Conjecture 1, with the root sum starting at m and the moment at 1. -/
theorem conjecture_one {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (h0 : f 0 = 0)
    (hs : Summable f) (hmass : (∑' k, f k) ≤ 1) (hsupp : HasUnboundedSupport f)
    {α : ℝ} (hα : 0 ≤ α) :
    let m := firstPositive f hsupp
    Summable (fun j : ℕ => ((j + m : ℕ) : ℝ) ^ α * theta f (j + m)) ↔
      (∑' k, f (k + 1)) = 1 ∧
        Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (α + 1) * f (k + 1)) := by
  let m := firstPositive f hsupp
  change Summable (fun j : ℕ => ((j + m : ℕ) : ℝ) ^ α * theta f (j + m)) ↔ _
  have hm : 0 < m := firstPositive_pos h0 hsupp
  have hfm : 0 < f m := coeff_firstPositive_pos hsupp
  have hroot (n : ℕ) (hn : m ≤ n) : IsSectionRoot f n (theta f n) :=
    theta_isSectionRoot hf h0 hs hmass hsupp hn
  have hzero (n : ℕ) (hn : n < m) : theta f n = 0 :=
    theta_eq_zero_before_firstPositive hf hsupp hn
  have hshift : (∑' k, f (k + 1)) = ∑' k, f k := by
    simpa [h0] using hs.sum_add_tsum_nat_add 1
  rw [hshift]
  constructor
  · intro h
    obtain ⟨hmass', hM⟩ := mass_and_moment_of_summable_roots hf hs hmass hm hroot hzero hα
      ((summable_nat_add_iff m).mp h)
    exact ⟨hmass', (summable_nat_add_iff 1).mpr hM⟩
  · rintro ⟨hmass', hM⟩
    exact (summable_nat_add_iff m).mpr
      (summable_roots_of_mass_and_moment hf hs hmass' hm hfm hroot hα
        ((summable_nat_add_iff 1).mp hM))

end D5.S3.Analytic.PowerSeries.SavchenkoConjectureOne
