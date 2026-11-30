/- GID: D5/S3/Topology/Measures/AtomlessNestedCuts
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/AtomlessNestedCuts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Measure.Real]
   utility: none
   digest: Compatible measurable cuts with exact masses and symmetric-difference distances -/

module

public import D5.S3.Topology.Measures.AtomlessMassPort
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# Compatible cuts in an atomless finite carrier

Successive halving produces compatible dyadic partitions. Ordered prefixes of the
partitions increase under refinement and approximate every prescribed proportion
of the carrier's measure.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped symmDiff
open Omega.Topology.Measures.AtomlessMassPort

namespace Omega.Topology.Measures.AtomlessNestedCuts

variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ] (hA : IsAtomless μ)

private noncomputable def halfSet (u : Set X) : Set X := by
  classical
  exact if hu : MeasurableSet u then
    Classical.choose (isAtomless_exists_subset_measure_eq hA hu
      (t := μ u / 2) ENNReal.half_le_self)
  else ∅

private theorem halfSet_spec (u : Set X) (hu : MeasurableSet u) :
    halfSet μ hA u ⊆ u ∧ MeasurableSet (halfSet μ hA u) ∧
      μ (halfSet μ hA u) = μ u / 2 := by
  simpa only [halfSet, dite_eq_left hu] using
    (Classical.choose_spec (isAtomless_exists_subset_measure_eq hA hu
      (t := μ u / 2) ENNReal.half_le_self))

private theorem halfSet_real (u : Set X) (hu : MeasurableSet u) :
    μ.real (halfSet μ hA u) = μ.real u / 2 := by
  simp only [measureReal_def, (halfSet_spec μ hA u hu).2.2,
    ENNReal.toReal_div, ENNReal.toReal_ofNat]

private theorem remainder_real (u : Set X) (hu : MeasurableSet u) :
    μ.real (u \ halfSet μ hA u) = μ.real u / 2 := by
  rw [measureReal_sdiff (halfSet_spec μ hA u hu).1
      (halfSet_spec μ hA u hu).2.1, halfSet_real μ hA u hu]
  ring

private noncomputable def cell (s : Set X) : ℕ → ℕ → Set X
  | 0, _ => s
  | n + 1, k =>
      if k % 2 = 0 then halfSet μ hA (cell s n (k / 2))
      else cell s n (k / 2) \ halfSet μ hA (cell s n (k / 2))

private theorem cell_measurable (s : Set X) (hs : MeasurableSet s) (n k : ℕ) :
    MeasurableSet (cell μ hA s n k) := by
  induction n generalizing k with
  | zero => simpa only [cell] using hs
  | succ n ih =>
      simp only [cell]
      split_ifs
      · exact (halfSet_spec μ hA _ (ih (k / 2))).2.1
      · exact (ih (k / 2)).diff (halfSet_spec μ hA _ (ih (k / 2))).2.1

private theorem cell_succ_subset (s : Set X) (hs : MeasurableSet s) (n k : ℕ) :
    cell μ hA s (n + 1) k ⊆ cell μ hA s n (k / 2) := by
  simp only [cell]
  split_ifs
  · exact (halfSet_spec μ hA _ (cell_measurable μ hA s hs n (k / 2))).1
  · exact sdiff_subset

private theorem cell_subset (s : Set X) (hs : MeasurableSet s) (n k : ℕ) :
    cell μ hA s n k ⊆ s := by
  induction n generalizing k with
  | zero => exact Subset.rfl
  | succ n ih => exact (cell_succ_subset μ hA s hs n k).trans (ih (k / 2))

private theorem cell_real (s : Set X) (hs : MeasurableSet s) (n k : ℕ) :
    μ.real (cell μ hA s n k) = (1 / 2 : ℝ) ^ n * μ.real s := by
  induction n generalizing k with
  | zero => simp only [cell, pow_zero, one_mul]
  | succ n ih =>
      simp only [cell]
      split_ifs
      · rw [halfSet_real μ hA _ (cell_measurable μ hA s hs n (k / 2)), ih]
        rw [pow_succ]
        ring
      · rw [remainder_real μ hA _ (cell_measurable μ hA s hs n (k / 2)), ih]
        rw [pow_succ]
        ring

private theorem cells_disjoint (s : Set X) (hs : MeasurableSet s) (n : ℕ) :
    ∀ {i j : ℕ}, i < 2 ^ n → j < 2 ^ n → i ≠ j →
      Disjoint (cell μ hA s n i) (cell μ hA s n j) := by
  induction n with
  | zero =>
      intro i j hi hj hij
      simp only [pow_zero] at hi hj
      omega
  | succ n ih =>
      intro i j hi hj hij
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      by_cases heq : i / 2 = j / 2
      · have himod : i % 2 < 2 := Nat.mod_lt _ (by decide)
        have hjmod : j % 2 < 2 := Nat.mod_lt _ (by decide)
        simp only [cell, heq] at hxi hxj
        split_ifs at hxi hxj with hi0 hj0
        · omega
        · exact hxj.2 hxi
        · exact hxi.2 hxj
        · omega
      · have hip : i / 2 < 2 ^ n := by
          rw [pow_succ] at hi
          omega
        have hjp : j / 2 < 2 ^ n := by
          rw [pow_succ] at hj
          omega
        exact Set.disjoint_left.mp (ih hip hjp heq)
          (cell_succ_subset μ hA s hs n i hxi)
          (cell_succ_subset μ hA s hs n j hxj)

private def dyadicPrefix (s : Set X) (n m : ℕ) : Set X :=
  ⋃ k < m, cell μ hA s n k

private theorem prefix_measurable (s : Set X) (hs : MeasurableSet s) (n m : ℕ) :
    MeasurableSet (dyadicPrefix μ hA s n m) := by
  exact MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => cell_measurable μ hA s hs n k

private theorem prefix_subset (s : Set X) (hs : MeasurableSet s) (n m : ℕ) :
    dyadicPrefix μ hA s n m ⊆ s := by
  intro x hx
  simp only [dyadicPrefix, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨k, _, hxk⟩ := hx
  exact cell_subset μ hA s hs n k hxk

private theorem prefix_mono (s : Set X) (n : ℕ) {m l : ℕ} (hml : m ≤ l) :
    dyadicPrefix μ hA s n m ⊆ dyadicPrefix μ hA s n l := by
  intro x hx
  simp only [dyadicPrefix, Set.mem_iUnion, exists_prop] at hx ⊢
  obtain ⟨k, hk, hxk⟩ := hx
  exact ⟨k, lt_of_lt_of_le hk hml, hxk⟩

private theorem prefix_refine (s : Set X) (hs : MeasurableSet s) (n m : ℕ) :
    dyadicPrefix μ hA s n m = dyadicPrefix μ hA s (n + 1) (2 * m) := by
  ext x
  simp only [dyadicPrefix, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hk, hxk⟩
    by_cases hxl : x ∈ halfSet μ hA (cell μ hA s n k)
    · refine ⟨2 * k, by omega, ?_⟩
      have hmod : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      simpa only [cell, hmod, hdiv, ite_true] using hxl
    · refine ⟨2 * k + 1, by omega, ?_⟩
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simpa only [cell, hmod, hdiv, one_ne_zero, ite_false] using
        (show x ∈ cell μ hA s n k \ halfSet μ hA (cell μ hA s n k) from ⟨hxk, hxl⟩)
  · rintro ⟨k, hk, hxk⟩
    exact ⟨k / 2, by omega, cell_succ_subset μ hA s hs n k hxk⟩

private theorem prefix_real (s : Set X) (hs : MeasurableSet s) (n m : ℕ)
    (hm : m ≤ 2 ^ n) :
    μ.real (dyadicPrefix μ hA s n m) = (m : ℝ) * ((1 / 2 : ℝ) ^ n * μ.real s) := by
  have hd : Set.PairwiseDisjoint (↑(Finset.range m)) (cell μ hA s n) := by
    intro i hi j hj hij
    exact cells_disjoint μ hA s hs n
      (lt_of_lt_of_le (Finset.mem_range.mp hi) hm)
      (lt_of_lt_of_le (Finset.mem_range.mp hj) hm) hij
  calc
    μ.real (dyadicPrefix μ hA s n m) = ∑ k ∈ Finset.range m, μ.real (cell μ hA s n k) := by
      simpa only [dyadicPrefix, Finset.mem_range] using
        (measureReal_biUnion_finset (μ := μ) hd
          (fun k _ => cell_measurable μ hA s hs n k))
    _ = ∑ _k ∈ Finset.range m, (1 / 2 : ℝ) ^ n * μ.real s := by
      apply Finset.sum_congr rfl
      intro k _
      exact cell_real μ hA s hs n k
    _ = (m : ℝ) * ((1 / 2 : ℝ) ^ n * μ.real s) := by simp [nsmul_eq_mul]

private def cutStage (s : Set X) (t : ℝ) (n : ℕ) : Set X :=
  dyadicPrefix μ hA s n ⌊t * (2 : ℝ) ^ n⌋₊

private theorem cutStage_measurable (s : Set X) (hs : MeasurableSet s) (t : ℝ) (n : ℕ) :
    MeasurableSet (cutStage μ hA s t n) :=
  prefix_measurable μ hA s hs n _

private theorem cutStage_subset (s : Set X) (hs : MeasurableSet s) (t : ℝ) (n : ℕ) :
    cutStage μ hA s t n ⊆ s :=
  prefix_subset μ hA s hs n _

private theorem cutStage_mono_level (s : Set X) {t u : ℝ} (htu : t ≤ u) (n : ℕ) :
    cutStage μ hA s t n ⊆ cutStage μ hA s u n := by
  apply prefix_mono
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right htu (pow_nonneg (by norm_num) n))

private theorem cutStage_mono_depth (s : Set X) (hs : MeasurableSet s) {t : ℝ}
    (ht : 0 ≤ t) : Monotone (cutStage μ hA s t) := by
  apply monotone_nat_of_le_succ
  intro n
  change dyadicPrefix μ hA s n _ ⊆ dyadicPrefix μ hA s (n + 1) _
  rw [prefix_refine μ hA s hs]
  apply prefix_mono
  apply Nat.le_floor
  simp only [Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  have hf := Nat.floor_le (mul_nonneg ht (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n))
  nlinarith

private theorem cutStage_real (s : Set X) (hs : MeasurableSet s) {t : ℝ}
    (ht : t ≤ 1) (n : ℕ) :
    μ.real (cutStage μ hA s t n) =
      ((⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n) * μ.real s := by
  have hm : ⌊t * (2 : ℝ) ^ n⌋₊ ≤ 2 ^ n := by
    apply Nat.floor_le_of_le
    simpa only [Nat.cast_pow, Nat.cast_ofNat, one_mul] using
      mul_le_mul_of_nonneg_right ht (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
  rw [cutStage, prefix_real μ hA s hs n _ hm]
  simp only [div_pow, one_pow]
  ring

private def cutCore (s : Set X) (t : ℝ) : Set X :=
  ⋃ n, cutStage μ hA s t n

private theorem cutCore_measurable (s : Set X) (hs : MeasurableSet s) (t : ℝ) :
    MeasurableSet (cutCore μ hA s t) :=
  MeasurableSet.iUnion (cutStage_measurable μ hA s hs t)

private theorem cutCore_subset (s : Set X) (hs : MeasurableSet s) (t : ℝ) :
    cutCore μ hA s t ⊆ s := by
  apply iUnion_subset
  intro n
  exact cutStage_subset μ hA s hs t n

private theorem cutCore_mono (s : Set X) : Monotone (cutCore μ hA s) := by
  intro t u htu
  exact iUnion_mono (fun n => cutStage_mono_level μ hA s htu n)

private theorem cutCore_real (s : Set X) (hs : MeasurableSet s) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    μ.real (cutCore μ hA s t) = t * μ.real s := by
  have hm : Tendsto (fun n => μ.real (cutStage μ hA s t n)) atTop
      (𝓝 (μ.real (cutCore μ hA s t))) := by
    simpa only [measureReal_def, Function.comp_def, cutCore] using
      (ENNReal.tendsto_toReal (measure_ne_top μ (cutCore μ hA s t))).comp
        (tendsto_measure_iUnion_atTop (μ := μ) (cutStage_mono_depth μ hA s hs ht0))
  have hp : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hl := ((tendsto_nat_floor_mul_div_atTop ht0).comp hp).mul_const (μ.real s)
  have hl' : Tendsto (fun n => μ.real (cutStage μ hA s t n)) atTop
      (𝓝 (t * μ.real s)) := by
    simpa only [cutStage_real μ hA s hs ht1, Function.comp_def] using hl
  exact tendsto_nhds_unique hm hl'

private noncomputable def cutFamily (s : Set X) (t : ℝ) : Set X := by
  classical
  exact if t = 1 then s else cutCore μ hA s t

private theorem cutFamily_zero (s : Set X) : cutFamily μ hA s 0 = ∅ := by
  simp [cutFamily, cutCore, cutStage, dyadicPrefix]

private theorem cutFamily_one (s : Set X) : cutFamily μ hA s 1 = s := by
  simp [cutFamily]

private theorem cutFamily_measurable (s : Set X) (hs : MeasurableSet s) (t : ℝ) :
    MeasurableSet (cutFamily μ hA s t) := by
  classical
  by_cases ht : t = 1
  · simpa [cutFamily, ht] using hs
  · simpa [cutFamily, ht] using cutCore_measurable μ hA s hs t

private theorem cutFamily_subset (s : Set X) (hs : MeasurableSet s) (t : ℝ) :
    cutFamily μ hA s t ⊆ s := by
  classical
  by_cases ht : t = 1
  · simp [cutFamily, ht]
  · simpa [cutFamily, ht] using cutCore_subset μ hA s hs t

private theorem cutFamily_mono (s : Set X) (hs : MeasurableSet s) {t u : ℝ}
    (htu : t ≤ u) (hu : u ≤ 1) : cutFamily μ hA s t ⊆ cutFamily μ hA s u := by
  classical
  by_cases hu1 : u = 1
  · simpa [cutFamily, hu1] using cutFamily_subset μ hA s hs t
  by_cases ht1 : t = 1
  · have : u = 1 := le_antisymm hu (ht1 ▸ htu)
    exact (hu1 this).elim
  simpa [cutFamily, ht1, hu1] using cutCore_mono μ hA s htu

private theorem cutFamily_real (s : Set X) (hs : MeasurableSet s) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    μ.real (cutFamily μ hA s t) = t * μ.real s := by
  classical
  by_cases ht : t = 1
  · simp [cutFamily, ht]
  · simpa [cutFamily, ht] using cutCore_real μ hA s hs ht0 ht1

private theorem cutFamily_distance (s : Set X) (hs : MeasurableSet s) {t u : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    μ.real (cutFamily μ hA s t ∆ cutFamily μ hA s u) = |t - u| * μ.real s := by
  have hmt := cutFamily_measurable μ hA s hs t
  have hmu := cutFamily_measurable μ hA s hs u
  rcases le_total t u with htu | hut
  · have hsub := cutFamily_mono μ hA s hs htu hu1
    have he : cutFamily μ hA s t \ cutFamily μ hA s u = ∅ := by
      ext x
      simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false]
      intro hx
      exact hx.2 (hsub hx.1)
    rw [measureReal_symmDiff_eq hmt hmu, he, measureReal_empty, zero_add,
      measureReal_sdiff hsub hmt, cutFamily_real μ hA s hs hu0 hu1,
      cutFamily_real μ hA s hs ht0 ht1, abs_of_nonpos (sub_nonpos.mpr htu)]
    ring
  · have hsub := cutFamily_mono μ hA s hs hut ht1
    have he : cutFamily μ hA s u \ cutFamily μ hA s t = ∅ := by
      ext x
      simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false]
      intro hx
      exact hx.2 (hsub hx.1)
    rw [measureReal_symmDiff_eq hmt hmu, he, measureReal_empty, add_zero,
      measureReal_sdiff hsub hmu, cutFamily_real μ hA s hs ht0 ht1,
      cutFamily_real μ hA s hs hu0 hu1, abs_of_nonneg (sub_nonneg.mpr hut)]
    ring

include hA in
private theorem finite_carrier_cuts (s : Set X) (hs : MeasurableSet s) :
    ∃ F : ℝ → Set X, F 0 = ∅ ∧ F 1 = s ∧
      (∀ t, MeasurableSet (F t) ∧ F t ⊆ s) ∧
      (∀ t u, t ≤ u → u ≤ 1 → F t ⊆ F u) ∧
      (∀ t, 0 ≤ t → t ≤ 1 → μ.real (F t) = t * μ.real s) ∧
      (∀ t u, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 →
        μ.real (F t ∆ F u) = |t - u| * μ.real s) := by
  refine ⟨cutFamily μ hA s, cutFamily_zero μ hA s, cutFamily_one μ hA s, ?_, ?_, ?_, ?_⟩
  · intro t
    exact ⟨cutFamily_measurable μ hA s hs t, cutFamily_subset μ hA s hs t⟩
  · intro t u htu hu
    exact cutFamily_mono μ hA s hs htu hu
  · intro t ht0 ht1
    exact cutFamily_real μ hA s hs ht0 ht1
  · intro t u ht0 ht1 hu0 hu1
    exact cutFamily_distance μ hA s hs ht0 ht1 hu0 hu1

/-- A finite genuinely atomless measurable carrier admits a single nested family
with exact masses, literal endpoints and exact symmetric-difference distances. -/
theorem exists_nested_cuts (ν : Measure X) (s : Set X) (hs : MeasurableSet s)
    (hfin : ν s ≠ ⊤) (hat : IsAtomless (ν.restrict s)) :
    ∃ F : ℝ → Set X, F 0 = ∅ ∧ F 1 = s ∧
      (∀ t, MeasurableSet (F t) ∧ F t ⊆ s) ∧
      (∀ t u, t ≤ u → u ≤ 1 → F t ⊆ F u) ∧
      (∀ t, 0 ≤ t → t ≤ 1 → ν.real (F t) = t * ν.real s) ∧
      (∀ t u, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 →
        ν.real (F t ∆ F u) = |t - u| * ν.real s) := by
  letI : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.mpr hfin
  obtain ⟨F, h0, h1, hms, hmono, hmass, hdist⟩ :=
    finite_carrier_cuts (ν.restrict s) hat s hs
  have heq (w : Set X) (hw : w ⊆ s) : (ν.restrict s) w = ν w := by
    rw [Measure.restrict_apply' hs, inter_eq_self_of_subset_left hw]
  refine ⟨F, h0, h1, hms, hmono, ?_, ?_⟩
  · intro t ht0 ht1
    simpa only [measureReal_def, heq (F t) (hms t).2, Measure.restrict_apply_self] using
      hmass t ht0 ht1
  · intro t u ht0 ht1 hu0 hu1
    have hsub : F t ∆ F u ⊆ s :=
      symmDiff_subset_union.trans (union_subset (hms t).2 (hms u).2)
    simpa only [measureReal_def, heq (F t ∆ F u) hsub, Measure.restrict_apply_self] using
      hdist t u ht0 ht1 hu0 hu1

end Omega.Topology.Measures.AtomlessNestedCuts
