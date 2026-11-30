/- GID: D5/S3/Topology/Measures/WeightedLpGeodesics
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/WeightedLpGeodesics
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Measure.WithDensity]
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

set_option autoImplicit false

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
    (hw : Measurable w) {s : Set X}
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
  let : IsFiniteMeasure (μ.withDensity w) := isFiniteMeasure_withDensity hfin
  intro s hs hpos
  obtain ⟨n, hn⟩ := positive_lowerLevel μ w hw hpos
  let C := s ∩ lowerLevel w n
  have hC : MeasurableSet C := hs.inter (lowerLevel_measurable w hw n)
  have hCs : C ⊆ s := inter_subset_left
  have hCpos : 0 < (μ.withDensity w) C := hn
  by_cases hlt : (μ.withDensity w) C < (μ.withDensity w) s
  · exact ⟨C, hCs, hC, hCpos, hlt⟩
  have hCeq : (μ.withDensity w) C = (μ.withDensity w) s :=
    le_antisymm (measure_mono hCs) (not_lt.mp hlt)
  let r : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hrpos : 0 < r := ENNReal.inv_pos.mpr (by simp)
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
    exact (ENNReal.mul_pos hrpos.ne' hBpos.ne').trans_le (hlower B hB hBC)
  have hνDpos : 0 < (μ.withDensity w) (C \ B) := by
    exact (ENNReal.mul_pos hrpos.ne' hDpos.ne').trans_le (hlower (C \ B) (hC.diff hB) sdiff_subset)
  have hνBlt : (μ.withDensity w) B < (μ.withDensity w) C := by
    have h := hνDpos
    rw [measure_sdiff hBC hB.nullMeasurableSet
      (measure_ne_top (μ.withDensity w) B)] at h
    exact tsub_pos_iff_lt.mp h
  exact ⟨B, hBC.trans hCs, hB, hνBpos, hνBlt.trans_eq hCeq⟩

variable {E : Type*} [NormedAddCommGroup E]

/-- The native almost-everywhere Lp class, with a separate integral-power metric. -/
structure PowerLp (E : Type*) [NormedAddCommGroup E]
    (p : Ioc (0 : ℝ≥0∞) 1) (μ : Measure X) where
  toLp : Lp E p.1 μ

private theorem exponent_pos (p : Ioc (0 : ℝ≥0∞) 1) : 0 < p.1.toReal :=
  ENNReal.toReal_pos p.2.1.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top p.2.2)

noncomputable def powerMass (p : Ioc (0 : ℝ≥0∞) 1) (μ : Measure X)
    (f : X → E) : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ^ p.1.toReal ∂μ

private theorem powerMass_eq (p : Ioc (0 : ℝ≥0∞) 1) (μ : Measure X)
    {f : X → E} (hf : MemLp f p.1 μ) :
    powerMass p μ f = inhmgELpNorm f p.1 μ :=
  (inhmgELpNorm_eq_lintegral p.2.2 p.2.1.ne' hf.aestronglyMeasurable).symm

private theorem powerMass_ne_top (p : Ioc (0 : ℝ≥0∞) 1) (μ : Measure X)
    {f : X → E} (hf : MemLp f p.1 μ) : powerMass p μ f ≠ ⊤ := by
  rw [powerMass_eq p μ hf, inhmgELpNorm_eq_eLpNorm_pow p.2.2 p.2.1.ne']
  exact ENNReal.rpow_ne_top_of_nonneg (exponent_pos p).le hf.eLpNorm_ne_top

private theorem powerMass_triangle (p : Ioc (0 : ℝ≥0∞) 1) (μ : Measure X)
    (f g h : Lp E p.1 μ) :
    powerMass p μ ((f : X → E) - (h : X → E)) ≤
      powerMass p μ ((f : X → E) - (g : X → E)) + powerMass p μ ((g : X → E) - (h : X → E)) := by
  rw [powerMass_eq p μ ((Lp.memLp f).sub (Lp.memLp h)),
    powerMass_eq p μ ((Lp.memLp f).sub (Lp.memLp g)),
    powerMass_eq p μ ((Lp.memLp g).sub (Lp.memLp h))]
  have he : ((f : X → E) - (h : X → E)) = ((f : X → E) - (g : X → E)) + ((g : X → E) - (h : X → E)) := by
    funext x
    simp
  rw [he]
  exact inhmgELpNorm_add_le

/-- A genuine finite metric, including the exponents below one. -/
noncomputable instance (p : Ioc (0 : ℝ≥0∞) 1) (μ : Measure X) :
    MetricSpace (PowerLp E p μ) where
  dist f g := (powerMass p μ ((f.toLp : X → E) - (g.toLp : X → E))).toReal
  dist_self f := by simp [powerMass, ENNReal.zero_rpow_of_pos (exponent_pos p)]
  dist_comm f g := by
    congr 1
    apply lintegral_congr
    intro x
    simp only [Pi.sub_apply]
    rw [enorm_sub_rev]
  dist_triangle f g h := by
    rw [← ENNReal.toReal_add
      (powerMass_ne_top p μ ((Lp.memLp f.toLp).sub (Lp.memLp g.toLp)))
      (powerMass_ne_top p μ ((Lp.memLp g.toLp).sub (Lp.memLp h.toLp)))]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨powerMass_ne_top p μ ((Lp.memLp f.toLp).sub (Lp.memLp g.toLp)),
        powerMass_ne_top p μ ((Lp.memLp g.toLp).sub (Lp.memLp h.toLp))⟩)
      (powerMass_triangle p μ f.toLp g.toLp h.toLp)
  eq_of_dist_eq_zero := by
    intro f g h
    have hz : powerMass p μ ((f.toLp : X → E) - (g.toLp : X → E)) = 0 := by
      exact ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right
        (powerMass_ne_top p μ ((Lp.memLp f.toLp).sub (Lp.memLp g.toLp)))
    rw [powerMass_eq p μ ((Lp.memLp f.toLp).sub (Lp.memLp g.toLp)),
      inhmgELpNorm_eq_eLpNorm_pow p.2.2 p.2.1.ne',
      ENNReal.rpow_eq_zero_iff_of_pos (exponent_pos p)] at hz
    have hae := (eLpNorm_eq_zero_iff p.2.1.ne').mp hz
    have heq : f.toLp = g.toLp := by
      apply Lp.ext
      filter_upwards [hae] with x hx
      exact sub_eq_zero.mp hx
    cases f
    cases g
    exact congrArg PowerLp.mk heq

end Omega.Topology.Measures.WeightedLpGeodesics
