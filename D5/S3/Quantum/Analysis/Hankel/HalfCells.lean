/- GID: D5/S3/Quantum/Analysis/Hankel/HalfCells
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The orthogonal decomposition of a double cell into its two halves. -/

import D5.S3.Quantum.Analysis.Hankel.FiniteWindow
import D5.S3.Quantum.Analysis.TraceClass.IsometricTransport
import D5.S3.Quantum.Analysis.TraceClass.Dilation

/-! The orthogonal decomposition of a double cell into its two halves. -/

section

open MeasureTheory Set ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem cellMeasure_le_halfline (r : ℝ) : cellMeasure r ≤ μ :=
  Measure.restrict_mono (fun _ h => h.1) le_rfl

def initialCellEmbedCLM (r ell : ℝ) : Cell r →L[ℂ] Cell ell :=
  (cellRestrict ell).comp (cellExtend r).toContinuousLinearMap

theorem initialCellEmbed_ae (r ell : ℝ) (u : Cell r) :
    (initialCellEmbedCLM r ell u : ℝ → ℂ) =ᵐ[cellMeasure ell]
      (Ioo 0 r).indicator (u : ℝ → ℂ) := by
  exact (cellRestrict_ae ell (cellExtend r u)).trans
    (ae_mono (cellMeasure_le_halfline ell) (cellExtend_ae r u))

private theorem initialCellEmbed_zero_extends (r ell : ℝ) (hre : r ≤ ell) (u : Cell r) :
    cellExtend ell (initialCellEmbedCLM r ell u) = cellExtend r u := by
  apply Lp.ext
  let b : Cell ell := initialCellEmbedCLM r ell u
  have hmeasure : μ.restrict (Ioo 0 ell) = cellMeasure ell :=
    Measure.restrict_restrict_of_subset (fun _ h => h.1)
  have hbeq : (b : ℝ → ℂ) =ᵐ[μ.restrict (Ioo 0 ell)]
      (Ioo 0 r).indicator (u : ℝ → ℂ) :=
    (congrArg (fun ν => (b : ℝ → ℂ) =ᵐ[ν] (Ioo 0 r).indicator (u : ℝ → ℂ))
      hmeasure).mpr (initialCellEmbed_ae r ell u)
  filter_upwards [cellExtend_ae ell b, cellExtend_ae r u, ae_imp_of_ae_restrict hbeq] with x hx hy hz
  change cellExtend ell b x = cellExtend r u x
  rw [hx, hy]
  by_cases h : x ∈ Ioo 0 ell
  · exact (indicator_of_mem h _).trans (hz h)
  · have hnot : x ∉ Ioo 0 r :=
      fun h' => h ⟨h'.1, h'.2.trans_le hre⟩
    rw [indicator_of_notMem h, indicator_of_notMem hnot]

def initialCellEmbed (r ell : ℝ) (hre : r ≤ ell) : Cell r →ₗᵢ[ℂ] Cell ell where
  toLinearMap := (initialCellEmbedCLM r ell).toLinearMap
  norm_map' u := by
    change ‖initialCellEmbedCLM r ell u‖ = ‖u‖
    rw [← (cellExtend ell).norm_map, initialCellEmbed_zero_extends r ell hre,
      (cellExtend r).norm_map]

def reflectedCellEmbed (r ell : ℝ) (hre : r ≤ ell) : Cell r →ₗᵢ[ℂ] Cell ell :=
  (cellReflectionLinear ell).comp (initialCellEmbed r ell hre)

theorem reflectedCellEmbed_ae (r ell : ℝ) (hre : r ≤ ell) (u : Cell r) :
    (reflectedCellEmbed r ell hre u : ℝ → ℂ) =ᵐ[cellMeasure ell] fun x =>
      (Ioo 0 r).indicator (u : ℝ → ℂ) (ell - x) :=
  (cellReflectionLinear_ae ell (initialCellEmbed r ell hre u)).trans
    ((cellReflection_measurePreserving ell).quasiMeasurePreserving.ae (initialCellEmbed_ae r ell u))

theorem splitCellOrthogonal (r : ℝ) (hr : 0 ≤ r) (u v : Cell r) :
    ⟪initialCellEmbed r (2*r) (by linarith) u, reflectedCellEmbed r (2*r) (by linarith) v⟫_ℂ = 0 := by
  have hh : r ≤ 2*r := by linarith
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [initialCellEmbed_ae r (2*r) u, reflectedCellEmbed_ae r (2*r) hh v] with x hx hy
  change ⟪initialCellEmbedCLM r (2*r) u x, reflectedCellEmbed r (2*r) hh v x⟫_ℂ = 0
  rw [hx, hy]
  by_cases hs : x ∈ Ioo 0 r
  · have hnot : 2*r-x ∉ Ioo 0 r := by
      intro ht
      linarith [hs.2, ht.2]
    rw [indicator_of_notMem hnot, inner_zero_right]
  · rw [indicator_of_notMem hs, inner_zero_left]

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open MeasureTheory Set ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

private theorem cellMeasure_nested (r ell : ℝ) (hre : r ≤ ell) :
    (cellMeasure ell).restrict (Ioo 0 r) = cellMeasure r :=
  Measure.restrict_restrict_of_subset (fun _ h => ⟨h.1, h.2.trans_le hre⟩)

theorem initialCellEmbed_adjoint_ae (r ell : ℝ) (hre : r ≤ ell) (u : Cell ell) :
    ((initialCellEmbed r ell hre).toContinuousLinearMap.adjoint u : ℝ → ℂ) =ᵐ[cellMeasure r]
      (u : ℝ → ℂ) := by
  have hAdj : (initialCellEmbed r ell hre).toContinuousLinearMap.adjoint =
      (cellRestrict r).comp (cellExtend ell).toContinuousLinearMap := by
    change (initialCellEmbedCLM r ell).adjoint = _
    unfold initialCellEmbedCLM
    rw [adjoint_comp]
    change _ ∘L ((cellExtend ell).toContinuousLinearMap.adjoint).adjoint = _
    rw [adjoint_adjoint]
    rfl
  rw [hAdj]
  have hsub : cellMeasure r ≤ μ := Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  have ha := (cellRestrict_ae r (cellExtend ell u)).trans (ae_mono hsub (cellExtend_ae ell u))
  filter_upwards [ha, (ae_restrict_mem measurableSet_Ioo :
    ∀ᵐ x ∂cellMeasure r, x ∈ Ioo (0 : ℝ) r)] with x hx h
  change cellRestrict r (cellExtend ell u) x = u x
  exact hx.trans (indicator_of_mem (show x ∈ Ioo 0 ell from ⟨h.1, h.2.trans_le hre⟩) _)

private theorem cellReflection_adjoint (ell : ℝ) :
    (cellReflectionLinear ell).toContinuousLinearMap.adjoint =
      (cellReflectionLinear ell).toContinuousLinearMap := by
  change (adjoint (cellReflection ell : Cell ell →L[ℂ] Cell ell)) = _
  rw [(cellReflection ell).adjoint_eq_symm]
  rfl

private theorem cellReflection_is_involution (ell : ℝ) (u : Cell ell) :
    cellReflectionLinear ell (cellReflectionLinear ell u) = u := by
  exact (cellReflection ell).symm_apply_apply u

theorem initialCell_projection_ae (r ell : ℝ) (hre : r ≤ ell) (u : Cell ell) :
    (initialCellEmbed r ell hre
      ((initialCellEmbed r ell hre).toContinuousLinearMap.adjoint u) : ℝ → ℂ)
      =ᵐ[cellMeasure ell] (Ioo 0 r).indicator (u : ℝ → ℂ) := by
  let v := (initialCellEmbed r ell hre).toContinuousLinearMap.adjoint u
  have h : (v : ℝ → ℂ) =ᵐ[(cellMeasure ell).restrict (Ioo 0 r)] (u : ℝ → ℂ) :=
    (congrArg (fun ν => (v : ℝ → ℂ) =ᵐ[ν] (u : ℝ → ℂ))
      (cellMeasure_nested r ell hre)).mpr (initialCellEmbed_adjoint_ae r ell hre u)
  filter_upwards [initialCellEmbed_ae r ell v, ae_imp_of_ae_restrict h] with x hx hs
  change initialCellEmbedCLM r ell v x = _
  rw [hx]
  by_cases hm : x ∈ Ioo 0 r
  · rw [indicator_of_mem hm, indicator_of_mem hm, hs hm]
  · rw [indicator_of_notMem hm, indicator_of_notMem hm]

theorem reflectedCell_projection_ae (r ell : ℝ) (hre : r ≤ ell) (u : Cell ell) :
    (reflectedCellEmbed r ell hre
      ((reflectedCellEmbed r ell hre).toContinuousLinearMap.adjoint u) : ℝ → ℂ)
      =ᵐ[cellMeasure ell] (Ioo (ell - r) ell).indicator (u : ℝ → ℂ) := by
  let J := cellReflectionLinear ell
  let E := initialCellEmbed r ell hre
  have href : (reflectedCellEmbed r ell hre).toContinuousLinearMap.adjoint =
      E.toContinuousLinearMap.adjoint.comp J.toContinuousLinearMap := by
    change (J.toContinuousLinearMap.comp E.toContinuousLinearMap).adjoint = _
    rw [adjoint_comp, cellReflection_adjoint]
  rw [href]
  let p := E (E.toContinuousLinearMap.adjoint (J u))
  change (J p : ℝ → ℂ) =ᵐ[cellMeasure ell] _
  have hR := (cellReflection_measurePreserving ell).quasiMeasurePreserving
  filter_upwards [cellReflectionLinear_ae ell p,
    hR.ae (initialCell_projection_ae r ell hre (J u)),
    hR.ae (cellReflectionLinear_ae ell u)] with x hx hy hz
  change p (ell-x) = (Ioo 0 r).indicator (J u : ℝ → ℂ) (ell-x) at hy
  rw [hx, hy]
  change (J u) (ell-x) = u (ell-(ell-x)) at hz
  have hequiv : ell - x ∈ Ioo 0 r ↔ x ∈ Ioo (ell-r) ell := by
    change (0 < ell - x ∧ ell - x < r) ↔ (ell-r < x ∧ x < ell)
    constructor
    · intro ⟨ha,hb⟩
      constructor <;> linarith
    · intro ⟨ha,hb⟩
      constructor <;> linarith
  by_cases hm : x ∈ Ioo (ell-r) ell
  · rw [indicator_of_mem (hequiv.mpr hm), indicator_of_mem hm, hz, sub_sub_cancel]
  · rw [indicator_of_notMem (hm ∘ hequiv.mp), indicator_of_notMem hm]

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open MeasureTheory Set ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

variable (r : ℝ) (hr : 0 ≤ r)

private abbrev E₁ : Cell r →ₗᵢ[ℂ] Cell (2*r) := initialCellEmbed r (2*r) (by linarith)
private abbrev E₂ : Cell r →ₗᵢ[ℂ] Cell (2*r) := reflectedCellEmbed r (2*r) (by linarith)

theorem splitCell_projections (u : Cell (2*r)) :
    E₁ r hr ((E₁ r hr).toContinuousLinearMap.adjoint u) +
      E₂ r hr ((E₂ r hr).toContinuousLinearMap.adjoint u) = u := by
  let U := E₁ r hr ((E₁ r hr).toContinuousLinearMap.adjoint u)
  let V := E₂ r hr ((E₂ r hr).toContinuousLinearMap.adjoint u)
  have hne : ∀ᵐ x ∂cellMeasure (2*r), x ≠ r := by
    have h : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ r := by
      rw [ae_iff]
      simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using measure_singleton r
    exact ae_restrict_of_ae h
  have hs : ∀ᵐ x ∂cellMeasure (2*r), x ∈ Ioo (0 : ℝ) (2*r) :=
    ae_restrict_mem measurableSet_Ioo
  have h1 := initialCell_projection_ae r (2*r) (by linarith) u
  have h2 := reflectedCell_projection_ae r (2*r) (by linarith) u
  have heq : Ioo (2*r-r) (2*r) = Ioo r (2*r) :=
    congrArg (fun x => Ioo x (2*r)) (by ring)
  rw [heq] at h2
  apply Lp.ext
  filter_upwards [Lp.coeFn_add U V, h1, h2, hne, hs] with x hx hU hV hn hI
  change (U + V : Cell (2*r)) x = u x
  rw [hx]
  change U x + V x = u x
  rw [hU, hV]
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · rw [indicator_of_mem (show x ∈ Ioo (0 : ℝ) r from ⟨hI.1,hlt⟩),
      indicator_of_notMem (show x ∉ Ioo r (2*r) from fun h => (lt_asymm hlt h.1)), add_zero]
  · rw [indicator_of_notMem (show x ∉ Ioo (0 : ℝ) r from fun h => (lt_asymm hgt h.2)),
      indicator_of_mem (show x ∈ Ioo r (2*r) from ⟨hgt,hI.2⟩), zero_add]

def splitCellIsometry : WithLp 2 (Cell r × Cell r) →ₗᵢ[ℂ] Cell (2*r) where
  toFun x := E₁ r hr x.fst + E₂ r hr x.snd
  map_add' x y := by
    change E₁ r hr (x.fst + y.fst) + E₂ r hr (x.snd + y.snd) = _
    simp only [map_add]
    abel
  map_smul' c x := by
    change E₁ r hr (c • x.fst) + E₂ r hr (c • x.snd) = _
    simp only [RingHom.id_apply, map_smul, smul_add]
  norm_map' x := by
    change ‖E₁ r hr x.fst + E₂ r hr x.snd‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (splitCellOrthogonal r hr x.fst x.snd)
    simpa only [← pow_two, LinearIsometry.norm_map] using h


theorem splitCellIsometry_surjective : Function.Surjective (splitCellIsometry r hr) := by
  intro u
  refine ⟨WithLp.toLp 2 ((E₁ r hr).toContinuousLinearMap.adjoint u,
    (E₂ r hr).toContinuousLinearMap.adjoint u), ?_⟩
  exact splitCell_projections r hr u

def splitCellUnitary : WithLp 2 (Cell r × Cell r) ≃ₗᵢ[ℂ] Cell (2*r) :=
  LinearIsometryEquiv.ofSurjective (splitCellIsometry r hr) (splitCellIsometry_surjective r hr)

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open ContinuousLinearMap
open D5.S3.Quantum.Analysis.NullConeGravity.CCRAbsoluteValueHS
open D5.S3.Quantum.Analysis.TraceClass

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

variable (r : ℝ) (hr : 0 ≤ r)

private abbrev firstCell : Cell r →ₗᵢ[ℂ] Cell (2*r) := initialCellEmbed r (2*r) (by linarith)
private abbrev secondCell : Cell r →ₗᵢ[ℂ] Cell (2*r) := reflectedCellEmbed r (2*r) (by linarith)

theorem splitCellUnitary_symm_apply (u : Cell (2*r)) :
    (splitCellUnitary r hr).symm u = WithLp.toLp 2
      ((firstCell r hr).toContinuousLinearMap.adjoint u,
        (secondCell r hr).toContinuousLinearMap.adjoint u) := by
  apply (splitCellUnitary r hr).injective
  rw [(splitCellUnitary r hr).apply_symm_apply]
  exact (splitCell_projections r hr u).symm

def adjacentCrossingBlock (T : Cell r →L[ℂ] Cell r) : Cell (2*r) →L[ℂ] Cell (2*r) :=
  (secondCell r hr).toContinuousLinearMap.comp
    (T.comp (firstCell r hr).toContinuousLinearMap.adjoint)

theorem adjacentCrossingBlock_dilation (T : Cell r →L[ℂ] Cell r) :
    isometricSandwich (splitCellUnitary r hr).toLinearIsometry (dilation T) =
      (adjacentCrossingBlock r hr T).adjoint + adjacentCrossingBlock r hr T := by
  let U := splitCellUnitary r hr
  have hAdj : U.toLinearIsometry.toContinuousLinearMap.adjoint = U.symm :=
    U.adjoint_eq_symm
  ext1 u
  change U (dilation T (U.toLinearIsometry.toContinuousLinearMap.adjoint u)) = _
  rw [hAdj]
  change U (dilation T ((splitCellUnitary r hr).symm u)) = _
  rw [splitCellUnitary_symm_apply]
  have hD (x : WithLp 2 (Cell r × Cell r)) :
      dilation T x = WithLp.toLp 2 (T.adjoint x.snd, T x.fst) := rfl
  rw [hD]
  change firstCell r hr (T.adjoint ((secondCell r hr).toContinuousLinearMap.adjoint u)) +
    secondCell r hr (T ((firstCell r hr).toContinuousLinearMap.adjoint u)) = _
  simp only [adjacentCrossingBlock, adjoint_comp, adjoint_adjoint, add_apply, comp_apply]
  rfl

theorem adjacentCrossingBlock_traceNorm (T : Cell r →L[ℂ] Cell r) (hT : IsTraceClass T) :
    ∃ h : IsTraceClass ((adjacentCrossingBlock r hr T).adjoint + adjacentCrossingBlock r hr T),
      traceNorm ((adjacentCrossingBlock r hr T).adjoint + adjacentCrossingBlock r hr T) h =
        2 * traceNorm T hT := by
  obtain ⟨hD, hDnorm⟩ := D5.S3.Quantum.Analysis.TraceClass.Dilation.traceClass_dilation hT
  obtain ⟨hU, hUnorm⟩ := unitary_traceNorm (splitCellUnitary r hr) (dilation T) hD
  have heq := adjacentCrossingBlock_dilation r hr T
  exact ⟨heq ▸ hU, (traceNorm_transport heq hU).symm.trans (hUnorm.trans hDnorm)⟩

end
end D5.S3.Quantum.Analysis.Hankel

end
