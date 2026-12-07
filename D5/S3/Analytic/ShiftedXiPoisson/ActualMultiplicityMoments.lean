/- GID: D5/S3/Analytic/ShiftedXiPoisson/ActualMultiplicityMoments
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/ActualMultiplicityMoments
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Finite higher moments of actual Cauchy-weighted zeta multiplicities. -/

import D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import D5.S3.Weil.ZeroData.ExplicitLargeHeightZeroCount
import Mathlib.Analysis.PSeries

/-! The signed zero data are partitioned into unit windows in absolute ordinate.
A window's total analytic multiplicity controls the sum of its positive integer
powers. The Cauchy density supplies a reciprocal-square factor, so logarithmic
window growth yields summability at every fixed order. Grouping the summable
series recovers the exact weights indexed by multiplicity minus one. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.ActualMultiplicityMoments

open Zeta23 Zeta23.RvM
open D5.S3.Weil.ZeroData.ExplicitLargeHeightZeroCount
open D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
open D5.S3.Weil.ZetaBridge.ZeroDataNonemptyIffInfinite
open Complex Set
open ProbabilityTheory
open scoped NNReal

open scoped BigOperators
open Finset Filter

private theorem sum_pos_power_le_power_sum {α : Type*} (s : Finset α)
    (f : α → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) (q : ℕ) :
    (∑ x ∈ s, f x ^ (q + 1)) ≤ (∑ x ∈ s, f x) ^ (q + 1) := by
  classical
  let mass := ∑ x ∈ s, f x
  calc
    (∑ x ∈ s, f x ^ (q + 1)) ≤ ∑ x ∈ s, f x * mass ^ q := by
      apply Finset.sum_le_sum
      intro x hx
      have hle : f x ≤ mass := Finset.single_le_sum hf hx
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf x hx) hle q) (hf x hx)
    _ = _ := by rw [← Finset.sum_mul, pow_succ']

private theorem summable_window_log_kernel (q : ℕ) :
    Summable (fun n : ℕ => Real.log ((n : ℝ) + 13) ^ q / ((n : ℝ) + 10) ^ 2) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 13) atTop atTop :=
    tendsto_atTop_add_const_right atTop (13 : ℝ) tendsto_natCast_atTop_atTop
  have hlittle := isLittleO_log_rpow_rpow_atTop (q : ℝ) (show (0 : ℝ) < 1/2 by norm_num)
  have hlog := (hlittle.comp_tendsto ht).eventuallyLE
  have hmajor : Summable (fun n : ℕ => 4 * (((n : ℝ) + 13) ^ (3/2 : ℝ))⁻¹) := by
    have hbase := Real.summable_nat_rpow_inv (p := 3/2) |>.mpr (by norm_num)
    have hshift := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ (3/2 : ℝ))⁻¹) 13).2 hbase
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hshift.mul_left 4
  exact hmajor.of_norm_bounded_eventually_nat <| hlog.mono fun n hn => by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    let x := (n : ℝ) + 13
    let y := (n : ℝ) + 10
    have hx : 0 < x := by dsimp [x]; positivity
    have hy : 0 < y := by dsimp [y]; positivity
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by dsimp [x]; linarith)
    change ‖Real.log x ^ q / y ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hlogx _) (sq_nonneg _))]
    have hxy : x / 2 ≤ y := by dsimp [x, y]; linarith
    have hden : x ^ 2 / 4 ≤ y ^ 2 := by
      have hp := pow_le_pow_left₀ (show 0 ≤ x / 2 by positivity) hxy 2
      norm_num [div_pow] at hp
      exact hp
    have hn' : Real.log x ^ q ≤ x ^ (1/2 : ℝ) := by
      change ‖Real.log x ^ (q : ℝ)‖ ≤ ‖x ^ (1/2 : ℝ)‖ at hn
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogx (q : ℝ)),
        Real.norm_of_nonneg (Real.rpow_nonneg hx.le (1/2 : ℝ)), Real.rpow_natCast] at hn
      exact hn
    change Real.log x ^ q / y ^ 2 ≤ 4 * (x ^ (3/2 : ℝ))⁻¹
    calc
      _ ≤ x ^ (1/2 : ℝ) / y ^ 2 :=
        div_le_div_of_nonneg_right hn' (by positivity)
      _ ≤ x ^ (1/2 : ℝ) / (x ^ 2 / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = _ := by
        rw [show x ^ 2 / 4 = x ^ (2 : ℝ) / 4 by norm_num]
        rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.rpow_sub hx]
        congr 1
        rw [← Real.rpow_neg hx.le]
        norm_num


private theorem cell_mass_pos (s : Finset ℕ) (u : ℝ) (hu : 4 ≤ u)
    (hs : ∀ k ∈ s, u < (zetaZeroData.zero k).im ∧ (zetaZeroData.zero k).im ≤ u + 1) :
    (∑ k ∈ s, (zetaZeroData.multiplicity k : ℝ)) ≤ 128 * Real.log (u + 3) := by
  classical
  let W := zetaZeroConfig.window u (u+1)
  have hW : W.Finite := zetaZeroConfig.window_finite u _
  have hsub : s.image zetaZeroData.zero ⊆ hW.toFinset := by
    intro ρ hρ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
    have hz : Zeta23.IsNontrivialZero (zetaZeroData.zero k) := by
      simpa [D5.S3.Weil.ZeroSum.IsNontrivialZero,
        D5.S3.Weil.Convention.classicalZeta, Zeta23.IsNontrivialZero] using
        zetaZeroData.zero_isNontrivial k
    exact hW.mem_toFinset.mpr ⟨hz, hs k hk⟩
  calc
    _ = ∑ ρ ∈ s.image zetaZeroData.zero, (zetaZeroConfig.mult ρ : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ h => zetaZeroData.zero_injective h)]
      apply Finset.sum_congr rfl
      intro k _
      have ho := (hasZetaZeroMultiplicity_iff_analyticOrderAt_eq
        (zetaZeroData.zero_isNontrivial k)).mp (zetaZeroData.multiplicity_spec k)
      simp [zeroMult, ho]
    _ ≤ ∑ ρ ∈ hW.toFinset, (zetaZeroConfig.mult ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = (zetaZeroConfig.N u (u+1) : ℝ) := by
      unfold ZeroConfig.N
      rw [finsum_mem_eq_finite_toFinset_sum _ hW, Nat.cast_sum]
    _ ≤ _ := by
      have hu0 : 0 ≤ u := by linarith
      simpa only [abs_of_nonneg hu0] using
        zetaZeroConfig_large_count_explicit u (by rwa [abs_of_nonneg hu0])

private theorem cell_mass_abs (s : Finset ℕ) (u : ℝ) (hu : 4 ≤ u)
    (hs : ∀ k ∈ s, u < |(zetaZeroData.zero k).im| ∧ |(zetaZeroData.zero k).im| ≤ u + 1) :
    (∑ k ∈ s, (zetaZeroData.multiplicity k : ℝ)) ≤ 256 * Real.log (u+3) := by
  classical
  let A := s.filter (fun k => 0 ≤ (zetaZeroData.zero k).im)
  let B := s.filter (fun k => ¬ 0 ≤ (zetaZeroData.zero k).im)
  have ha := cell_mass_pos A u hu (by
    intro k hk
    have h := Finset.mem_filter.mp hk
    simpa only [abs_of_nonneg h.2] using hs k h.1)
  have hb := cell_mass_pos (B.image zetaZeroData.conjugation) u hu (by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have h := Finset.mem_filter.mp hj
    rw [zetaZeroData.zero_conjugation, Complex.conj_im]
    simpa only [abs_of_neg (lt_of_not_ge h.2)] using hs j h.1)
  rw [Finset.sum_image (fun a _ b _ h => zetaZeroData.conjugation.injective h)] at hb
  simp only [zetaZeroData.multiplicity_conjugation] at hb
  have he := Finset.sum_filter_add_sum_filter_not s
    (fun k => 0 ≤ (zetaZeroData.zero k).im) (fun k => (zetaZeroData.multiplicity k : ℝ))
  change (∑ k ∈ A, _) + (∑ k ∈ B, _) = _ at he
  linarith


private theorem cell_pdf_le (a : ℝ≥0) {u x : ℝ} (hu : 4 ≤ u) (hx : u < |x|) :
    cauchyPDFReal 0 a x ≤ (Real.pi⁻¹ * (a : ℝ)) / u ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hb : u ^ 2 ≤ x ^ 2 + (a : ℝ) ^ 2 := by
    calc
      _ ≤ |x| ^ 2 := pow_le_pow_left₀ hu0.le hx.le 2
      _ = x ^ 2 := sq_abs x
      _ ≤ _ := le_add_of_nonneg_right (sq_nonneg _)
  rw [cauchyPDFReal_def, sub_zero, div_eq_mul_inv]
  have hu2 := pow_pos hu0 2
  have hinv := (inv_le_inv₀ (hu2.trans_le hb) hu2).mpr hb
  exact mul_le_mul_of_nonneg_left hinv (by positivity)

private theorem cell_moment_le (a : ℝ≥0) (q : ℕ) (s : Finset ℕ) (u : ℝ) (hu : 4 ≤ u)
    (hs : ∀ k ∈ s, u < |(zetaZeroData.zero k).im| ∧ |(zetaZeroData.zero k).im| ≤ u + 1) :
    (∑ k ∈ s, (zetaZeroData.multiplicity k : ℝ) ^ (q + 1) *
      cauchyPDFReal 0 a (zetaZeroData.zero k).im) ≤
        (Real.pi⁻¹ * (a : ℝ) * (256 : ℝ) ^ (q + 1)) *
          (Real.log (u + 3) ^ (q + 1) / u ^ 2) := by
  have hp : 0 ≤ (Real.pi⁻¹ * (a : ℝ)) / u ^ 2 := by positivity
  calc
    _ ≤ ∑ k ∈ s, (zetaZeroData.multiplicity k : ℝ) ^ (q + 1) *
        ((Real.pi⁻¹ * (a : ℝ)) / u ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (cell_pdf_le a hu (hs k hk).1) (by positivity)
    _ ≤ (256 * Real.log (u+3)) ^ (q+1) * ((Real.pi⁻¹ * (a : ℝ)) / u ^ 2) := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ hp
      apply (sum_pos_power_le_power_sum s _ (fun _ _ => by positivity) q).trans
      exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity))
        (cell_mass_abs s u hu hs) _
    _ = _ := by rw [mul_pow]; ring

private theorem exists_unique_ordinate_cell {x : ℝ} (hx : 10 < x) :
    ∃! n : ℕ, (n : ℝ) + 10 < x ∧ x ≤ (n : ℝ) + 10 + 1 := by
  have hx0 : 0 < x - 10 := by linarith
  let n := Nat.ceil (x - 10) - 1
  have hn1 : 1 ≤ Nat.ceil (x - 10) := by
    exact Nat.one_le_iff_ne_zero.mpr (fun hh => by
      have hc := Nat.le_ceil (x - 10)
      rw [hh, Nat.cast_zero] at hc
      linarith)
  have heq : n + 1 = Nat.ceil (x - 10) := Nat.sub_add_cancel hn1
  have hcast : (n : ℝ) + 1 = (Nat.ceil (x - 10) : ℝ) := by exact_mod_cast heq
  have hl := Nat.ceil_lt_add_one hx0.le
  have hr := Nat.le_ceil (x - 10)
  have hn : (n : ℝ) + 10 < x ∧ x ≤ (n : ℝ) + 10 + 1 := by
    rw [← hcast] at hl hr
    constructor <;> linarith
  refine ⟨n, hn, fun j hj => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hjn | hnj
  · have h : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hjn)
    linarith [hn.1, hj.2]
  · have h : (n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hnj)
    linarith [hj.1, hn.2]


private theorem actual_cauchy_moment (a : ℝ≥0) (q : ℕ) :
    Summable (fun k : ℕ => (zetaZeroData.multiplicity k : ℝ) ^ (q + 1) *
      cauchyPDFReal 0 a (zetaZeroData.zero k).im) := by
  classical
  let term := fun k : ℕ => (zetaZeroData.multiplicity k : ℝ) ^ (q + 1) *
    cauchyPDFReal 0 a (zetaZeroData.zero k).im
  let high : Set ℕ := {k | 10 < |(zetaZeroData.zero k).im|}
  let shell (n : ℕ) : Set high := {k | (n : ℝ) + 10 < |(zetaZeroData.zero k).im| ∧
    |(zetaZeroData.zero k).im| ≤ (n : ℝ) + 10 + 1}
  let A := Real.pi⁻¹ * (a : ℝ) * (256 : ℝ) ^ (q + 1)
  let bound := fun n : ℕ =>
    A * (Real.log ((n : ℝ) + 13) ^ (q + 1) / ((n : ℝ) + 10) ^ 2)
  have hn : 0 ≤ term := by
    intro k
    change 0 ≤ (zetaZeroData.multiplicity k : ℝ) ^ (q + 1) *
      cauchyPDFReal 0 a (zetaZeroData.zero k).im
    rw [cauchyPDFReal_def]
    positivity
  have huniq : ∀ k, ∃! n, k ∈ shell n :=
    fun k => exists_unique_ordinate_cell k.property
  have hs (n : ℕ) (t : Finset (shell n)) : (∑ k ∈ t, term (k : high)) ≤ bound n := by
    let e : shell n ↪ ℕ := ⟨fun k => (k : high), fun i j hij =>
      Subtype.ext (Subtype.ext hij)⟩
    let s := t.map e
    have he : (∑ k ∈ t, term (k : high)) = ∑ k ∈ s, term k :=
      (Finset.sum_map t e term).symm
    rw [he]
    have hs₀ : ∀ k ∈ s,
        (n : ℝ) + 10 < |(zetaZeroData.zero k).im| ∧
          |(zetaZeroData.zero k).im| ≤ (n : ℝ) + 10 + 1 := by
      intro k hk
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
      exact j.property
    have hb := cell_moment_le a q s ((n : ℝ) + 10) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs₀
    simpa only [term, bound, A, add_assoc, show (10 : ℝ) + 3 = 13 by norm_num] using hb
  have hhigh : Summable (fun k : high => term k) := by
    rw [summable_partition (fun k : high => hn k) huniq]
    refine ⟨fun n => summable_of_sum_le (fun k => hn (k : high)) (hs n), ?_⟩
    exact ((summable_window_log_kernel (q + 1)).mul_left A).of_nonneg_of_le
      (fun n => tsum_nonneg fun k => hn (k : high))
      (fun n => Real.tsum_le_of_sum_le (fun k => hn (k : high)) (hs n))
  have hfinite : highᶜ.Finite := by
    apply ((zetaZeroConfig.window_finite (-11) 10).preimage
      zetaZeroData.zero_injective.injOn).subset
    intro k hk
    have him : |(zetaZeroData.zero k).im| ≤ 10 := le_of_not_gt hk
    have hzero : Zeta23.IsNontrivialZero (zetaZeroData.zero k) := by
      simpa [D5.S3.Weil.ZeroSum.IsNontrivialZero,
        D5.S3.Weil.Convention.classicalZeta, Zeta23.IsNontrivialZero] using
        zetaZeroData.zero_isNontrivial k
    exact ⟨hzero, by linarith [(abs_le.mp him).1], (abs_le.mp him).2⟩
  have hsum : Summable (high.indicator term) :=
    summable_subtype_iff_indicator.mp hhigh
  exact hsum.congr_cofinite (hfinite.subset fun k hk => by
    by_contra hh
    apply hk
    exact Set.indicator_of_mem (not_not.mp hh) _)

/-- The index of a positive analytic multiplicity, with multiplicity one at zero. -/
private noncomputable def multiplicityIndex (k : ℕ) : ℕ := zetaZeroData.multiplicity k - 1

private theorem index_succ (k : ℕ) : multiplicityIndex k + 1 = zetaZeroData.multiplicity k :=
  Nat.sub_add_cancel (zetaZeroData_multiplicity_pos k)

/-- Actual Cauchy mass at multiplicity j+1. Both signs of the ordinate are included. -/
noncomputable def actualMultiplicityWeight (a : ℝ≥0) (j : ℕ) : ℝ :=
  ∑' k : multiplicityIndex ⁻¹' {j}, cauchyPDFReal 0 a (zetaZeroData.zero k).im

private theorem actual_grouped_moment (a : ℝ≥0) (q : ℕ) :
    HasSum (fun j : ℕ => (j + 1 : ℝ) ^ (q + 1) * actualMultiplicityWeight a j)
      (∑' k : ℕ, (zetaZeroData.multiplicity k : ℝ) ^ (q + 1) *
        cauchyPDFReal 0 a (zetaZeroData.zero k).im) := by
  have h := (actual_cauchy_moment a q).hasSum.tsum_fiberwise multiplicityIndex
  refine h.congr_fun fun j => ?_
  rw [actualMultiplicityWeight, ← tsum_mul_left]
  apply tsum_congr
  intro k
  have hj : multiplicityIndex k = j := k.property
  have hm : (j + 1 : ℝ) = (zetaZeroData.multiplicity k : ℝ) := by
    have he := index_succ (k : ℕ)
    rw [hj] at he
    exact_mod_cast he
  rw [hm]

/-- Every positive integer moment of the actual weights is summable.
The grouped moment has exactly the same sum as the signed zero series. -/
theorem actual_multiplicity_moment (a : ℝ≥0) (q : ℕ) (hq : 1 ≤ q) :
    Summable (fun k : ℕ => (zetaZeroData.multiplicity k : ℝ) ^ q *
      cauchyPDFReal 0 a (zetaZeroData.zero k).im) ∧
    HasSum (fun j : ℕ => (j + 1 : ℝ) ^ q * actualMultiplicityWeight a j)
      (∑' k : ℕ, (zetaZeroData.multiplicity k : ℝ) ^ q *
        cauchyPDFReal 0 a (zetaZeroData.zero k).im) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  exact ⟨actual_cauchy_moment a r, actual_grouped_moment a r⟩

end D5.S3.Analytic.ShiftedXiPoisson.ActualMultiplicityMoments
