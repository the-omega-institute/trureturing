/- GID: D5/S3/Topology/Measures/WeightedLpGeodesics
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/WeightedLpGeodesics
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality, mathlib/module/Mathlib.MeasureTheory.Measure.WithDensity]
   utility: none
   digest: Weighted atomlessness and constant-speed paths in integral-power Lp metrics -/

module

public import D5.S3.Topology.Measures.AtomlessNestedCuts
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Path
import Mathlib.Tactic.Positivity

/-!
# Weighted splitting and integral-power paths

A finite measure obtained by integrating a density inherits strict splitting
from the finite positive measurable pieces of its ambient measure. Lower density
levels isolate the finite pieces needed for the construction.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal symmDiff

namespace Omega.Topology.Measures.WeightedLpGeodesics

variable {X : Type*} [MeasurableSpace X]

/-- Every finite positive measurable set has a strict positive measurable split. -/
def SplitsFiniteSets (μ : Measure X) : Prop :=
  ∀ s, MeasurableSet s → 0 < μ s → μ s < ⊤ →
    ∃ t, t ⊆ s ∧ MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s

private def lowerLevel (w : X → ℝ≥0∞) (n : ℕ) : Set X :=
  {x | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ w x}

private theorem lowerLevel_measurable (w : X → ℝ≥0∞) (hw : Measurable w) (n : ℕ) :
    MeasurableSet (lowerLevel w n) :=
  measurableSet_le measurable_const hw

private theorem withDensity_lower (μ : Measure X) (w : X → ℝ≥0∞)
    {r : ℝ≥0∞} {s : Set X} (hs : MeasurableSet s) (hr : ∀ x ∈ s, r ≤ w x) :
    r * μ s ≤ (μ.withDensity w) s := by
  rw [withDensity_apply w hs, ← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  exact hr x hx

private theorem positive_lowerLevel (μ : Measure X) (w : X → ℝ≥0∞)
    (hw : Measurable w) {s : Set X} (hs : MeasurableSet s)
    (hpos : 0 < (μ.withDensity w) s) :
    ∃ n, 0 < (μ.withDensity w) (s ∩ lowerLevel w n) := by
  classical
  have hz : MeasurableSet {x | w x = 0} := measurableSet_eq_fun hw measurable_const
  have hzν : (μ.withDensity w) {x | w x = 0} = 0 := by
    rw [withDensity_apply w hz]
    calc
      _ = ∫⁻ _ in {x | w x = 0}, (0 : ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hz] with x hx
        exact hx
      _ = 0 := by simp
  by_contra hn
  have hall (n : ℕ) : (μ.withDensity w) (s ∩ lowerLevel w n) = 0 := by
    by_contra hne
    exact hn ⟨n, pos_iff_ne_zero.mpr hne⟩
  have hcover : s ⊆ (⋃ n, s ∩ lowerLevel w n) ∪ {x | w x = 0} := by
    intro x hx
    by_cases hzero : w x = 0
    · exact Or.inr hzero
    · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hzero
      apply Or.inl
      refine mem_iUnion.mpr ⟨n, hx, ?_⟩
      exact (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)).trans hn.le
  have hunion : (μ.withDensity w) (⋃ n, s ∩ lowerLevel w n) = 0 :=
    measure_iUnion_null hall
  exact hpos.ne' (measure_mono_null hcover (measure_union_null hunion hzν))

/-- A finite density measure is genuinely atomless whenever every finite positive
ambient measurable set splits. The ambient measure need not be semifinite. -/
theorem isAtomless_withDensity_of_finite (μ : Measure X) (hμ : SplitsFiniteSets μ)
    (w : X → ℝ≥0∞) (hw : Measurable w) (hfin : ∫⁻ x, w x ∂μ ≠ ⊤) :
    AtomlessMassPort.IsAtomless (μ.withDensity w) := by
  letI : IsFiniteMeasure (μ.withDensity w) := isFiniteMeasure_withDensity hfin
  intro s hs hpos
  obtain ⟨n, hn⟩ := positive_lowerLevel μ w hw hs hpos
  let C := s ∩ lowerLevel w n
  have hC : MeasurableSet C := hs.inter (lowerLevel_measurable w hw n)
  have hCs : C ⊆ s := inter_subset_left
  have hCpos : 0 < (μ.withDensity w) C := hn
  by_cases hlt : (μ.withDensity w) C < (μ.withDensity w) s
  · exact ⟨C, hCs, hC, hCpos, hlt⟩
  have hCeq : (μ.withDensity w) C = (μ.withDensity w) s :=
    le_antisymm (measure_mono hCs) (not_lt.mp hlt)
  let r : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hlower (B : Set X) (hB : MeasurableSet B) (hBC : B ⊆ C) :
      r * μ B ≤ (μ.withDensity w) B :=
    withDensity_lower μ w hB fun x hx => (hBC hx).2
  have hμCpos : 0 < μ C := by
    apply pos_iff_ne_zero.mpr
    intro hzero
    exact hCpos.ne' (withDensity_absolutelyContinuous μ w hzero)
  have hμCfin : μ C < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro htop
    have h := hlower C hC Subset.rfl
    rw [htop, ENNReal.mul_top hrpos.ne'] at h
    exact (measure_ne_top (μ.withDensity w) C) (top_unique h)
  obtain ⟨B, hBC, hB, hBpos, hBlt⟩ := hμ C hC hμCpos hμCfin
  have hBfin : μ B ≠ ⊤ := (hBlt.trans hμCfin).ne
  have hDpos : 0 < μ (C \ B) := by
    rw [measure_sdiff hBC hB.nullMeasurableSet hBfin]
    exact tsub_pos_iff_lt.mpr hBlt
  have hνBpos : 0 < (μ.withDensity w) B := by
    exact (mul_pos hrpos hBpos).trans_le (hlower B hB hBC)
  have hνDpos : 0 < (μ.withDensity w) (C \ B) := by
    exact (mul_pos hrpos hDpos).trans_le (hlower (C \ B) (hC.diff hB) sdiff_subset)
  have hνBlt : (μ.withDensity w) B < (μ.withDensity w) C := by
    have h := hνDpos
    rw [measure_sdiff hBC hB.nullMeasurableSet
      (measure_ne_top (μ.withDensity w) B)] at h
    exact tsub_pos_iff_lt.mp h
  exact ⟨B, hBC.trans hCs, hB, hνBpos, hνBlt.trans_eq hCeq⟩

end Omega.Topology.Measures.WeightedLpGeodesics
