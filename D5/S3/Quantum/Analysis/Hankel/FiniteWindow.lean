/- GID: D5/S3/Quantum/Analysis/Hankel/FiniteWindow
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Restriction, zero extension, and reflection on the finite Lebesgue cell. -/

import D5.S3.Quantum.Analysis.Hankel.CompressionError

/-! Restriction, zero extension, and reflection on the finite Lebesgue cell. -/

section

open MeasureTheory Set
open scoped ENNReal

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

abbrev cellMeasure (ell : ℝ) : Measure ℝ := volume.restrict (Ioo 0 ell)

abbrev Cell (ell : ℝ) := Lp ℂ 2 (cellMeasure ell)

theorem cellMeasure_eq_front (ell : ℝ) : cellMeasure ell = μ.restrict (Iic ell) := by
  rw [show μ.restrict (Iic ell) = volume.restrict (Ioc 0 ell) by
    change (volume.restrict (Ioi (0 : ℝ))).restrict (Iic ell) = _
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc

theorem cellReflection_measurePreserving (ell : ℝ) :
    MeasurePreserving (fun x : ℝ => ell - x) (cellMeasure ell) (cellMeasure ell) := by
  have h := (volume : Measure ℝ).measurePreserving_sub_left ell
  have hpre : (fun x : ℝ => ell - x) ⁻¹' Ioo 0 ell = Ioo 0 ell := by
    ext x
    change (0 < ell - x ∧ ell - x < ell) ↔ (0 < x ∧ x < ell)
    constructor
    · intro ⟨ha,hb⟩
      constructor <;> linarith
    · intro ⟨ha,hb⟩
      constructor <;> linarith
  refine ⟨h.measurable, ?_⟩
  let f : ℝ → ℝ := fun x => ell - x
  change Measure.map f ((volume : Measure ℝ).restrict (Ioo 0 ell)) =
    (volume : Measure ℝ).restrict (Ioo 0 ell)
  calc
    _ = Measure.map f ((volume : Measure ℝ).restrict (f ⁻¹' Ioo 0 ell)) :=
      congrArg (fun s => Measure.map f ((volume : Measure ℝ).restrict s)) hpre.symm
    _ = (Measure.map f volume).restrict (Ioo 0 ell) :=
      (Measure.restrict_map h.measurable measurableSet_Ioo).symm
    _ = _ := by rw [h.map_eq]

def cellReflectionLinear (ell : ℝ) : Cell ell →ₗᵢ[ℂ] Cell ell :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => ell - x) (cellReflection_measurePreserving ell)

theorem cellReflectionLinear_ae (ell : ℝ) (u : Cell ell) :
    (cellReflectionLinear ell u : ℝ → ℂ) =ᵐ[cellMeasure ell] fun x => u (ell - x) :=
  Lp.coeFn_compMeasurePreserving u (cellReflection_measurePreserving ell)

private theorem cellReflectionLinear_square (ell : ℝ) (u : Cell ell) :
    cellReflectionLinear ell (cellReflectionLinear ell u) = u := by
  apply Lp.ext
  filter_upwards [cellReflectionLinear_ae ell (cellReflectionLinear ell u),
    (cellReflection_measurePreserving ell).quasiMeasurePreserving.ae (cellReflectionLinear_ae ell u)]
    with x hx hy
  rw [hx, hy, sub_sub_cancel]

def cellReflection (ell : ℝ) : Cell ell ≃ₗᵢ[ℂ] Cell ell := by
  let J := cellReflectionLinear ell
  have hJ : J.toLinearMap ∘ₗ J.toLinearMap = LinearMap.id := by
    ext1 u
    exact cellReflectionLinear_square ell u
  exact LinearIsometryEquiv.ofLinearIsometry J J hJ hJ

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem restricted_cell_eq (ell : ℝ) : μ.restrict (Ioo 0 ell) = cellMeasure ell :=
  Measure.restrict_restrict_of_subset (fun _ h => h.1)

private theorem cellIndicator_memLp (ell : ℝ) (u : Cell ell) :
    MemLp ((Ioo 0 ell).indicator (u : ℝ → ℂ)) 2 μ := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet, restricted_cell_eq ell]
  exact Lp.memLp u

def cellExtend (ell : ℝ) : Cell ell →ₗᵢ[ℂ] H where
  toFun u := (cellIndicator_memLp ell u).toLp _
  map_add' u v := by
    have h : ∀ᵐ x ∂μ.restrict (Ioo 0 ell), (u + v : Cell ell) x = u x + v x := by
      rw [restricted_cell_eq ell]
      exact Lp.coeFn_add u v
    apply Lp.ext
    filter_upwards [(cellIndicator_memLp ell (u + v)).coeFn_toLp,
      Lp.coeFn_add ((cellIndicator_memLp ell u).toLp _) ((cellIndicator_memLp ell v).toLp _),
      (cellIndicator_memLp ell u).coeFn_toLp, (cellIndicator_memLp ell v).coeFn_toLp,
      ae_imp_of_ae_restrict h] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, h₄]
    by_cases hx : x ∈ Ioo 0 ell
    · simpa only [indicator_of_mem hx] using h₅ hx
    · simp only [indicator_of_notMem hx, add_zero]
  map_smul' c u := by
    have h : ∀ᵐ x ∂μ.restrict (Ioo 0 ell), (c • u : Cell ell) x = c • u x := by
      rw [restricted_cell_eq ell]
      exact Lp.coeFn_smul c u
    apply Lp.ext
    filter_upwards [(cellIndicator_memLp ell (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((cellIndicator_memLp ell u).toLp _),
      (cellIndicator_memLp ell u).coeFn_toLp, ae_imp_of_ae_restrict h] with x h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₂, Pi.smul_apply, h₃]
    by_cases hx : x ∈ Ioo 0 ell
    · simpa only [indicator_of_mem hx] using h₄ hx
    · simp only [indicator_of_notMem hx, smul_zero]
  norm_map' u := by
    change ‖(cellIndicator_memLp ell u).toLp ((Ioo 0 ell).indicator (u : ℝ → ℂ))‖ = ‖u‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
      restricted_cell_eq ell, Lp.norm_def]

theorem cellExtend_ae (ell : ℝ) (u : Cell ell) :
    (cellExtend ell u : ℝ → ℂ) =ᵐ[μ] (Ioo 0 ell).indicator (u : ℝ → ℂ) :=
  (cellIndicator_memLp ell u).coeFn_toLp

def cellRestrict (ell : ℝ) : H →L[ℂ] Cell ell :=
  (cellExtend ell).toContinuousLinearMap.adjoint

private theorem restrictedMemLp (ell : ℝ) (u : H) : MemLp (u : ℝ → ℂ) 2 (cellMeasure ell) := by
  rw [← restricted_cell_eq ell]
  exact (Lp.memLp u).restrict _

theorem cellRestrict_ae (ell : ℝ) (u : H) :
    (cellRestrict ell u : ℝ → ℂ) =ᵐ[cellMeasure ell] (u : ℝ → ℂ) := by
  let z := (restrictedMemLp ell u).toLp (u : ℝ → ℂ)
  have hz : (z : ℝ → ℂ) =ᵐ[cellMeasure ell] (u : ℝ → ℂ) :=
    (restrictedMemLp ell u).coeFn_toLp
  have heq : cellRestrict ell u = z := by
    apply ext_inner_left ℂ
    intro v
    change ⟪v, (cellExtend ell).toContinuousLinearMap.adjoint u⟫_ℂ = _
    rw [adjoint_inner_right, L2.inner_def, L2.inner_def]
    calc
      _ = ∫ x, (Ioo 0 ell).indicator (fun t => ⟪v t, u t⟫_ℂ) x ∂μ := by
        apply integral_congr_ae
        filter_upwards [cellExtend_ae ell v] with x hx
        change ⟪cellExtend ell v x, u x⟫_ℂ = _
        rw [hx]
        by_cases hs : x ∈ Ioo 0 ell
        · rw [indicator_of_mem hs, indicator_of_mem hs]
        · rw [indicator_of_notMem hs, indicator_of_notMem hs, inner_zero_left]
      _ = _ := by
        rw [integral_indicator measurableSet_Ioo, restricted_cell_eq ell]
        apply integral_congr_ae
        filter_upwards [hz] with x hx
        rw [hx]
  rw [heq]
  exact hz

theorem cellExtend_restrict (ell : ℝ) (he : 0 ≤ ell) (u : H) :
    cellExtend ell (cellRestrict ell u) = frontProjection ell he u := by
  apply Lp.ext
  have restrictAE : (cellRestrict ell u : ℝ → ℂ) =ᵐ[μ.restrict (Ioo 0 ell)] (u : ℝ → ℂ) := by
    rw [restricted_cell_eq ell]
    exact cellRestrict_ae ell u
  have sameFront : Ioo 0 ell =ᵐ[μ] Iic ell := by
    have hpos : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ) :=
      ae_restrict_mem measurableSet_Ioi
    have hnone : ∀ᵐ x ∂μ, x ≠ ell := by
      have h : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ ell := by
        rw [ae_iff]
        simpa only [not_ne_iff, ofPred_eq_eq_singleton] using measure_singleton ell
      exact ae_restrict_of_ae h
    filter_upwards [hpos, hnone] with x hp hn
    change (0 < x ∧ x < ell) = (x ≤ ell)
    exact propext ⟨fun h => h.2.le, fun h => ⟨hp, lt_of_le_of_ne h hn⟩⟩
  filter_upwards [cellExtend_ae ell (cellRestrict ell u), frontProjection_apply_ae ell he u,
    ae_imp_of_ae_restrict restrictAE, sameFront] with x hx hy hz hset
  rw [hx, hy]
  by_cases hs : x ∈ Ioo 0 ell
  · rw [indicator_of_mem hs, indicator_of_mem (hset.mp hs), hz hs]
  · rw [indicator_of_notMem hs, indicator_of_notMem (hs ∘ hset.mpr)]

end
end D5.S3.Quantum.Analysis.Hankel

end
