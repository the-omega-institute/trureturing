/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Operator/Sobolev
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Sobolev. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Operator.Physical
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section
open Set MeasureTheory SimpleGraph PinedaMetric
open scoped Sym2 BigOperators
namespace Pineda42339

private theorem ac_of_continuous_derivative {L : ℝ} (hL : 0 ≤ L) {u d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc 0 L))
    (h : ∀ t ∈ Icc 0 L, HasDerivWithinAt u (d t) (Icc 0 L) t) :
    AbsolutelyContinuousOnInterval u 0 L := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  have hbound (t : ℝ) (ht : t ∈ Icc 0 L) : ‖d t‖₊ ≤ Real.toNNReal C := by
    exact_mod_cast (hC t ht).trans (Real.le_coe_toNNReal C)
  have hLip := (convex_Icc (0 : ℝ) L).lipschitzOnWith_of_nnnorm_hasDerivWithin_le h hbound
  have hLip' : LipschitzOnWith (Real.toNNReal C) u (uIcc 0 L) := by simpa only [uIcc_of_le hL] using hLip
  exact hLip'.absolutelyContinuousOnInterval

private theorem ae_derivative_of_closed {L : ℝ} {u d : ℝ → ℝ}
    (h : ∀ t ∈ Icc 0 L, HasDerivWithinAt u (d t) (Icc 0 L) t) :
    deriv u =ᵐ[volume.restrict (Icc 0 L)] d := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  exact ((h t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)).deriv

variable {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [DecidableRel G.Adj]
variable (ht : G.IsTree) {w : Sym2 V → ℝ}
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

/-- The edgewise absolutely continuous representatives of the Sobolev
eigen-equation. The graph value identifies the endpoint traces, and the
derivative traces at the two ends are taken in the outward orientations. -/
structure SobolevGraphEigenfunction (u : Realization ht w → ℝ) (ev : ℝ) where
  slope : ∀ {x y : V}, G.Adj x y → ℝ → ℝ
  value_ac : ∀ {x y : V} (h : G.Adj x y),
    AbsolutelyContinuousOnInterval (edgeValues ht hw u h) 0 (w s(x,y))
  slope_ac : ∀ {x y : V} (h : G.Adj x y),
    AbsolutelyContinuousOnInterval (slope h) 0 (w s(x,y))
  value_ae : ∀ {x y : V} (h : G.Adj x y),
    deriv (edgeValues ht hw u h) =ᵐ[volume.restrict (Icc 0 (w s(x,y)))] slope h
  slope_ae : ∀ {x y : V} (h : G.Adj x y),
    deriv (slope h) =ᵐ[volume.restrict (Icc 0 (w s(x,y)))] fun t => -ev * edgeValues ht hw u h t
  kirchhoff : ∀ v, ∑ y : G.neighborSet v, slope y.property 0 = 0

namespace SobolevGraphEigenfunction
variable {ht hw}
variable {u : Realization ht w → ℝ} {ev : ℝ}

def toClassical (U : SobolevGraphEigenfunction ht hw u ev) :
    ClassicalGraphEigenfunction ht hw u ev where
  slope := U.slope
  valueDeriv h := (closed_interval_eigen_derivatives (hw _ h).le (U.value_ac h) (U.slope_ac h)
    (U.value_ae h) (U.slope_ae h)).1
  slopeDeriv h := (closed_interval_eigen_derivatives (hw _ h).le (U.value_ac h) (U.slope_ac h)
    (U.value_ae h) (U.slope_ae h)).2
  kirchhoff := U.kirchhoff

def ofClassical (U : ClassicalGraphEigenfunction ht hw u ev) :
    SobolevGraphEigenfunction ht hw u ev where
  slope := U.slope
  value_ac h := ac_of_continuous_derivative (hw _ h).le
    (fun t ht' => (U.slopeDeriv h t ht').continuousWithinAt) (U.valueDeriv h)
  slope_ac h := ac_of_continuous_derivative (hw _ h).le
    (continuousOn_const.mul (fun t ht' => (U.valueDeriv h t ht').continuousWithinAt)) (U.slopeDeriv h)
  value_ae h := ae_derivative_of_closed (U.valueDeriv h)
  slope_ae h := ae_derivative_of_closed (U.slopeDeriv h)
  kirchhoff := U.kirchhoff

end SobolevGraphEigenfunction

def sobolevPositiveSpectrum : Set ℝ :=
  {ev | 0 < ev ∧ ∃ u : Realization ht w → ℝ,
    Nonempty (SobolevGraphEigenfunction ht hw u ev) ∧ ∃ x, u x ≠ 0}

theorem sobolevPositiveSpectrum_eq :
    sobolevPositiveSpectrum ht hw = physicalPositiveSpectrum ht hw := by
  ext ev
  constructor
  · rintro ⟨hev,u,⟨U⟩,hne⟩
    exact ⟨hev,u,⟨U.toClassical⟩,hne⟩
  · rintro ⟨hev,u,⟨U⟩,hne⟩
    exact ⟨hev,u,⟨SobolevGraphEigenfunction.ofClassical U⟩,hne⟩

theorem first_sobolev_eigenfunction_all_extrema
    {D : ℝ} (hD : 0 < D) (γ : Icc 0 D → Realization ht w) (hγ : Isometry γ)
    (hbound : ∀ P Q : Realization ht w, dist P Q ≤ D)
    (hbranch : ∀ v, 3 ≤ G.degree v → vertex ht w v ∈ range γ)
    {ev : ℝ} (hfirst : IsLeast (sobolevPositiveSpectrum ht hw) ev)
    {u : Realization ht w → ℝ} (U : SobolevGraphEigenfunction ht hw u ev)
    (hne : ∃ x, u x ≠ 0) (p q : Realization ht w)
    (hp : ∀ r, u r ≤ u p) (hq : ∀ r, u q ≤ u r) :
    dist p q = Metric.diam (univ : Set (Realization ht w)) := by
  rw [sobolevPositiveSpectrum_eq ht hw] at hfirst
  exact first_physical_eigenfunction_all_extrema ht hw hD γ hγ hbound hbranch
    hfirst U.toClassical hne p q hp hq

end Pineda42339
