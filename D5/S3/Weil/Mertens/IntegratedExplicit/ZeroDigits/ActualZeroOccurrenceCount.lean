/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/ActualZeroOccurrenceCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Multiplicity and local counting bounds for the actual zeta ordinates. -/
import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.CenteredCosine
import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.EndpointTransfer
import D5.S3.Weil.ZetaBridge.ClassicExplicitFormula
import D5.S3.Weil.ZetaRvm.NcountWindow
import D5.S3.Weil.ZetaRvm.LocalCount
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory Set
open scoped ENNReal
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open D5.S3.Weil.ZetaBridge.ClassicExplicitFormula (zeroEquiv multiplicity_eq_zeroMult)
open private cosineTransformFixed smoothedOccurrenceDensity summable_shifted_cosineTransformFixed
  from D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.CenteredCosine

set_option autoImplicit false

noncomputable section

namespace Hyman40234

/-- The ordinate of a zeta-zero occurrence, with one index for each copy of a zero. -/
def ordinate (n : ℕ) : ℝ := (actualZero n).im

/-- Counting measure pushed forward from the actual occurrence enumeration. -/
def ordinateMeasure : Measure ℝ := Measure.map ordinate Measure.count

/-- The counting measure of actual occurrences with strictly positive ordinate. -/
def positiveOrdinateMeasure : Measure ℝ := ordinateMeasure.restrict (Ioi 0)

theorem ordinateMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    ordinateMeasure s = ∑' n : ℕ, if ordinate n ∈ s then (1 : ℝ≥0∞) else 0 := by
  classical
  rw [ordinateMeasure, Measure.map_apply (measurable_of_countable _) hs,
    Measure.count_apply (measurable_of_countable ordinate hs), ← ENNReal.tsum_set_one]
  simpa only [Set.indicator, Pi.one_apply, mem_preimage] using
    (tsum_subtype (ordinate ⁻¹' s) (1 : ℕ → ℝ≥0∞))

theorem positiveOrdinateMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    positiveOrdinateMeasure s =
      ∑' n : ℕ, if ordinate n ∈ s ∧ 0 < ordinate n then (1 : ℝ≥0∞) else 0 := by
  classical
  rw [positiveOrdinateMeasure, Measure.restrict_apply hs,
    ordinateMeasure_apply (hs.inter measurableSet_Ioi)]
  simp only [mem_inter_iff, mem_Ioi]

private theorem ordinateMeasure_apply_finite {s : Set ℝ} (hs : MeasurableSet s)
    (hfinite : {ρ : ℂ | Zeta23.IsNontrivialZero ρ ∧ ρ.im ∈ s}.Finite) :
    ordinateMeasure s = (↑(∑ ρ ∈ hfinite.toFinset, Zeta23.zeroMult ρ) : ℝ≥0∞) := by
  classical
  let J : Finset ℕ :=
    (hfinite.preimage (fun _ _ _ _ h => actualData.zero_injective h)).toFinset
  have hJ (n : ℕ) : n ∈ J ↔ (actualData.zero n).im ∈ s := by
    rw [Set.Finite.mem_toFinset]
    exact and_iff_right ((zeroEquiv actualData n).property)
  rw [ordinateMeasure_apply hs]
  calc
    _ = ∑' p : ActualZeroOccurrence, if (actualData.zero p.1).im ∈ s then 1 else 0 :=
      actualOccurrenceEquiv.tsum_eq _
    _ = ∑' n : ℕ, if (actualData.zero n).im ∈ s then (actualData.multiplicity n : ℝ≥0∞) else 0 := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro n
      by_cases h : (actualData.zero n).im ∈ s <;> simp [h, tsum_fintype]
    _ = ∑ n ∈ J, (actualData.multiplicity n : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := J) (fun n hn => ite_eq_right (fun h => hn ((hJ n).2 h)))]
      exact Finset.sum_congr rfl (fun n hn => ite_eq_left ((hJ n).1 hn))
    _ = _ := by
      rw [Nat.cast_sum]
      refine Finset.sum_bij (fun n _ => actualData.zero n) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Set.Finite.mem_toFinset]
        exact ⟨(zeroEquiv actualData n).property, (hJ n).1 hn⟩
      · intro n _ m _ h
        exact actualData.zero_injective h
      · intro ρ hρ
        have hm := hfinite.mem_toFinset.mp hρ
        let n := (zeroEquiv actualData).symm ⟨ρ, hm.1⟩
        have hn : actualData.zero n = ρ :=
          congrArg Subtype.val ((zeroEquiv actualData).apply_symm_apply ⟨ρ, hm.1⟩)
        exact ⟨n, (hJ n).2 (hn.symm ▸ hm.2), hn⟩
      · intro n _
        rw [multiplicity_eq_zeroMult]

theorem ordinateMeasure_Ioc (a b : ℝ) :
    ordinateMeasure (Ioc a b) = (Zeta23.Ncount a b : ℝ≥0∞) := by
  have hf : {ρ : ℂ | Zeta23.IsNontrivialZero ρ ∧ ρ.im ∈ Ioc a b}.Finite :=
    Zeta23.zerosIn_finite a b
  rw [ordinateMeasure_apply_finite measurableSet_Ioc hf, Zeta23.Ncount,
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite a b)]
  congr 2

/-- Restriction to strictly positive ordinates clips the lower endpoint at zero. -/
theorem positiveOrdinateMeasure_Ioc (a b : ℝ) :
    positiveOrdinateMeasure (Ioc a b) = (Zeta23.Ncount (max 0 a) b : ℝ≥0∞) := by
  rw [positiveOrdinateMeasure, Measure.restrict_apply measurableSet_Ioc]
  have h : Ioc a b ∩ Ioi (0 : ℝ) = Ioc (max 0 a) b := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi, max_lt_iff]
    tauto
  rw [h, ordinateMeasure_Ioc]

instance : IsLocallyFiniteMeasure ordinateMeasure where
  finiteAtNhds x := ⟨Ioc (x - 1) (x + 1),
    Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Ioo_subset_Ioc_self,
    by rw [ordinateMeasure_Ioc]; exact ENNReal.natCast_lt_top _⟩

instance : IsLocallyFiniteMeasure positiveOrdinateMeasure := by
  unfold positiveOrdinateMeasure
  infer_instance

/-- The atom at a positive ordinate includes the orders of all zeros on that ordinate. -/
theorem positiveOrdinateMeasure_singleton {x : ℝ} (hx : 0 < x) :
    positiveOrdinateMeasure {x} =
      (↑(∑ ρ ∈ ((Zeta23.zerosIn_finite (x - 1) x).subset
        (show {ρ : ℂ | Zeta23.IsNontrivialZero ρ ∧ ρ.im ∈ ({x} : Set ℝ)} ⊆
            Zeta23.zerosIn (x - 1) x from by
          intro ρ hρ
          have he : ρ.im = x := hρ.2
          exact ⟨hρ.1, by rw [he]; linarith, he.le⟩)).toFinset, Zeta23.zeroMult ρ) : ℝ≥0∞) := by
  have h : ({x} : Set ℝ) ∩ Ioi 0 = {x} := inter_eq_left.mpr (by simpa using hx)
  rw [positiveOrdinateMeasure, Measure.restrict_apply (measurableSet_singleton x), h]
  exact ordinateMeasure_apply_finite (measurableSet_singleton x) _

/-- Passing from the frozen right-closed convention to the left-closed convention
replaces the upper atom by the lower atom, with both masses evaluated in the same measure. -/
theorem positiveOrdinateMeasure_Ico {a b : ℝ} (hab : a ≤ b) :
    positiveOrdinateMeasure.real (Ico a b) =
      (Zeta23.Ncount (max 0 a) b : ℝ) +
        positiveOrdinateMeasure.real {a} - positiveOrdinateMeasure.real {b} := by
  have hmass : positiveOrdinateMeasure.real (Ioc a b) =
      (Zeta23.Ncount (max 0 a) b : ℝ) := by
    simp [Measure.real, positiveOrdinateMeasure_Ioc]
  rcases hab.eq_or_lt with rfl | h
  · simpa using hmass
  have hleft : Ico a b ∪ ({b} : Set ℝ) = Icc a b := by
    ext x
    simp only [mem_union, mem_Ico, mem_singleton_iff, mem_Icc]
    constructor
    · rintro (⟨ha, hb⟩ | rfl)
      · exact ⟨ha, hb.le⟩
      · exact ⟨h.le, le_rfl⟩
    · intro hx
      exact hx.2.eq_or_lt.elim Or.inr (fun hb => Or.inl ⟨hx.1, hb⟩)
  have hright : Ioc a b ∪ ({a} : Set ℝ) = Icc a b := by
    ext x
    simp only [mem_union, mem_Ioc, mem_singleton_iff, mem_Icc]
    constructor
    · rintro (⟨ha, hb⟩ | rfl)
      · exact ⟨ha.le, hb⟩
      · exact ⟨le_rfl, h.le⟩
    · intro hx
      exact hx.1.eq_or_lt.elim (fun ha => Or.inr ha.symm) (fun ha => Or.inl ⟨ha, hx.2⟩)
  have hdleft : Disjoint (Ico a b) ({b} : Set ℝ) := by simp
  have hdright : Disjoint (Ioc a b) ({a} : Set ℝ) := by simp
  have hs (t : ℝ) : positiveOrdinateMeasure {t} ≠ ∞ :=
    (isCompact_singleton.measure_lt_top (μ := positiveOrdinateMeasure) (K := {t})).ne
  have h₁ := measureReal_union hdleft (measurableSet_singleton b)
    (measure_Ico_lt_top (μ := positiveOrdinateMeasure)).ne (hs b)
  have h₂ := measureReal_union hdright (measurableSet_singleton a)
    (measure_Ioc_lt_top (μ := positiveOrdinateMeasure)).ne (hs a)
  rw [hleft] at h₁
  rw [hright, hmass] at h₂
  linarith

theorem measurable_positiveOrdinateMeasure_closed :
    Measurable (fun p : ℝ × ℝ => positiveOrdinateMeasure.real (Icc p.1 p.2)) := by
  let s : Set ((ℝ × ℝ) × ℝ) := {p | p.1.1 ≤ p.2} ∩ {p | p.2 ≤ p.1.2}
  have hs : MeasurableSet s := (measurableSet_le (by fun_prop) measurable_snd).inter
    (measurableSet_le measurable_snd (by fun_prop))
  exact (measurable_measure_prodMk_left (ν := positiveOrdinateMeasure) hs).ennreal_toReal

private theorem count_nat_window_le {A : ℝ} (hA : 0 ≤ A)
    (hunit : ∀ t : ℝ, (Zeta23.Ncount t (t + 1) : ℝ) ≤ A * Real.log (|t| + 3))
    {l B : ℝ} {n : ℕ} (hlog : ∀ m : ℕ, m < n → Real.log (|l + m| + 3) ≤ B) :
    (Zeta23.Ncount l (l + n) : ℝ) ≤ n * (A * B) := by
  have hbound (m : ℕ) (hm : m ≤ n) :
      (Zeta23.Ncount l (l + m) : ℝ) ≤ m * (A * B) := by
    induction m with
    | zero =>
      have hz : Zeta23.Ncount l l = 0 := by
        have he : Zeta23.zerosIn l l = ∅ := by
          ext ρ
          simp only [Zeta23.zerosIn, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun h => (not_lt_of_ge h.2.2) h.2.1
        simp [Zeta23.Ncount, he]
      simp [hz]
    | succ m ih =>
      have hm' : m < n := Nat.lt_of_succ_le hm
      have hsplit := Zeta23.Ncount_add (a := l) (b := l + (m : ℝ))
        (c := l + (m : ℝ) + 1) (le_add_of_nonneg_right (Nat.cast_nonneg m)) (le_add_of_nonneg_right zero_le_one)
      push_cast
      rw [← add_assoc, hsplit, Nat.cast_add]
      have hu := (hunit (l + m)).trans (mul_le_mul_of_nonneg_left (hlog m hm') hA)
      linarith [ih hm'.le]
  exact hbound n le_rfl

/-- Closed endpoint neighborhoods for the full occurrence measure. -/
theorem ordinateMeasure_closed_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T x r : ℝ), 0 ≤ x → x ≤ T → 0 ≤ r →
      ordinateMeasure.real (Icc (x - r) (x + r)) ≤
        C * (1 + r) * Real.log (2 + T + r) := by
  obtain ⟨A, hA, hunit⟩ := Zeta23.RvM.zeta_local_zero_count
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  refine ⟨4 * A, by positivity, ?_⟩
  intro T x r hx hxT hr
  let l := x - r - 1
  let n := ⌈2 * r + 1⌉₊
  let X := 2 + T + r
  have hX : 2 ≤ X := by dsimp [X]; linarith
  have hX₀ : 0 < X := by linarith
  have hnlo : 2 * r + 1 ≤ (n : ℝ) := Nat.le_ceil _
  have hnhi : (n : ℝ) < 2 * r + 2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * r + 1 by positivity)
    dsimp [n]
    linarith
  have hlog (m : ℕ) (hm : m < n) : Real.log (|l + m| + 3) ≤ 2 * Real.log X := by
    have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hm)
    have ht : |l + (m : ℝ)| ≤ T + r + 1 :=
      abs_le.mpr ⟨by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) m],
        by dsimp [l]; linarith⟩
    calc
      _ ≤ Real.log (X ^ 2) := by
        apply Real.log_le_log (by positivity)
        have hproduct := mul_nonneg (show 0 ≤ X - 2 by linarith) (show 0 ≤ X + 1 by linarith)
        dsimp [X] at *
        nlinarith only [ht, hproduct]
      _ = _ := by rw [Real.log_pow]; norm_num
  have hs : Icc (x - r) (x + r) ⊆ Ioc l (l + n) := by
    intro y hy
    exact ⟨by dsimp [l]; linarith [hy.1], by dsimp [l]; linarith [hy.2]⟩
  calc
    _ ≤ ordinateMeasure.real (Ioc l (l + n)) :=
      measureReal_mono hs measure_Ioc_lt_top.ne
    _ = (Zeta23.Ncount l (l + n) : ℝ) := by simp [Measure.real, ordinateMeasure_Ioc]
    _ ≤ n * (A * (2 * Real.log X)) := count_nat_window_le hA₀ hunit hlog
    _ ≤ (2 * r + 2) * (A * (2 * Real.log X)) :=
      mul_le_mul_of_nonneg_right hnhi.le
        (mul_nonneg hA₀ (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))))
    _ = _ := by change _ = 4 * A * (1 + r) * Real.log X; ring

/-- Closed endpoint neighborhoods include the atoms even when the radius is zero. -/
theorem positiveOrdinateMeasure_closed_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T x r : ℝ), 0 ≤ x → x ≤ T → 0 ≤ r →
      positiveOrdinateMeasure.real (Icc (x - r) (x + r)) ≤
        C * (1 + r) * Real.log (2 + T + r) := by
  obtain ⟨C, hC, hlocal⟩ := ordinateMeasure_closed_bound
  refine ⟨C, hC, fun T x r hx hxT hr => ?_⟩
  have h := Measure.restrict_le_self (μ := ordinateMeasure) (s := Ioi 0)
  exact (ENNReal.toReal_mono measure_Icc_lt_top.ne (Measure.le_iff'.mp h _)).trans
    (hlocal T x r hx hxT hr)

/-- A sharp window strictly above zero has the same mass before and after positive restriction. -/
theorem ordinateMeasure_Ico_eq_positive {a b : ℝ} (ha : 0 < a) :
    ordinateMeasure.real (Ico a b) = positiveOrdinateMeasure.real (Ico a b) := by
  have hs : Ico a b ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans_le hx.1
  rw [positiveOrdinateMeasure, measureReal_restrict_apply measurableSet_Ico, inter_eq_left.mpr hs]

/-- The upper-boundary atom restores the inclusive count at the decimal cutoff. -/
theorem positiveOrdinateMeasure_inclusive_cutoff {T : ℝ} (hT : 1 ≤ T) :
    positiveOrdinateMeasure.real (Ico 1 T) + positiveOrdinateMeasure.real {T} =
      (Zeta23.Ncount 0 T : ℝ) := by
  have hsmall : positiveOrdinateMeasure (Iic (10 : ℝ)) = 0 := by
    rw [positiveOrdinateMeasure_apply measurableSet_Iic]
    calc
      _ = ∑' _ : ℕ, (0 : ℝ≥0∞) := by
        apply tsum_congr
        intro n
        have h := actual_height_gt_ten (actualZero n)
          (actualData.zero_isNontrivial (actualOccurrenceEquiv n).1)
        change 10 < |ordinate n| at h
        apply ite_eq_right
        rintro ⟨hle, hpos⟩
        exact (not_lt_of_ge hle) (by simpa [abs_of_pos hpos] using h)
      _ = 0 := tsum_zero
  have ha : positiveOrdinateMeasure {1} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr (by norm_num)) hsmall
  have h01 : Zeta23.Ncount 0 1 = 0 := by
    have hz := measure_mono_null
      (show Ioc (0 : ℝ) 1 ⊆ Iic 10 from fun _ hx => hx.2.trans (by norm_num)) hsmall
    rw [positiveOrdinateMeasure_Ioc, max_self] at hz
    exact_mod_cast hz
  have he := Zeta23.Ncount_add (show (0 : ℝ) ≤ 1 by norm_num) hT
  rw [h01, zero_add] at he
  have har : positiveOrdinateMeasure.real {1} = 0 := by simp [Measure.real, ha]
  rw [positiveOrdinateMeasure_Ico hT, max_eq_right (by norm_num), har,
    add_zero, sub_add_cancel, he]

/-- The frequency kernel in the cosine transform convention used by the restricted test. -/
def frequencyKernel (κ : ℝ → ℝ) (t : ℝ) : ℝ := cosineTransformFixed κ t / (2 * Real.pi)

/-- The full signed measure groups the same occurrence sum used in the centered cosine proof. -/
private theorem integral_cosineTransform_eq {κ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ)
    (hs : tsupport κ ⊆ Ioo (-Real.log 2) (Real.log 2)) (y : ℝ) :
    (∫ t, cosineTransformFixed κ (y - t) ∂ordinateMeasure) = smoothedOccurrenceDensity κ y := by
  have hmeas : Measurable (cosineTransformFixed κ) := by
    have hc : Continuous (fun p : ℝ × ℝ => Real.cos (p.1 * p.2) * κ p.2) :=
      (by fun_prop : Continuous (fun p : ℝ × ℝ => Real.cos (p.1 * p.2))).mul
        (hκ.continuous.comp continuous_snd)
    exact (hc.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hm : Measurable (fun t => cosineTransformFixed κ (y - t)) :=
    hmeas.comp (measurable_const.sub measurable_id)
  have hneg (t : ℝ) : cosineTransformFixed κ (-t) = cosineTransformFixed κ t := by
    simp [cosineTransformFixed]
  have hsum : Summable (fun n => cosineTransformFixed κ (y - ordinate n)) := by
    have h := summable_shifted_cosineTransformFixed hκ hs (-y)
    convert h using 1
    funext n
    rw [show y - ordinate n = -((actualZero n).im + -y) by simp [ordinate]; ring, hneg]
  have hint : Integrable (fun n => cosineTransformFixed κ (y - ordinate n)) Measure.count :=
    integrable_count_iff.2 hsum.norm
  rw [ordinateMeasure, integral_map_of_stronglyMeasurable (measurable_of_countable ordinate)
    hm.stronglyMeasurable, integral_countable hint]
  simp [smoothedOccurrenceDensity, ordinate, Measure.real]

open D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest (archimedeanKernel)

/-- The centered integrated explicit formula for the measure used by endpoint transfer. -/
theorem centered_ordinateMeasure_frequencyKernel {κ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ)
    (he : Function.Even κ) (hs : tsupport κ ⊆ Ioo (-Real.log 2) (Real.log 2)) (y : ℝ) :
    (∫ t, frequencyKernel κ (y - t) ∂ordinateMeasure) -
        (∫ t, frequencyKernel κ (0 - t) ∂ordinateMeasure) =
      (∫ u in Ioi (0 : ℝ),
        (Real.exp (u / 2) - archimedeanKernel u) * (κ u * (Real.cos (y * u) - 1))) /
        Real.pi := by
  simp only [frequencyKernel, integral_div, integral_cosineTransform_eq hκ hs, ← sub_div]
  rw [centered_smoothed_occurrence_density hκ he hs]
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

end Hyman40234
