/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamVolumeTransfer
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/SeamVolumeTransfer
   mirror-E: none(waiver:weighted-gram-measure-atlas)
   anchors: []
   utility: none
   digest: Positive-denominator Gram chart transitions preserve the actual physical measure on every measurable overlap; compatible chart measures have a unique atlas extension. -/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.SeamVolumeTransfer

noncomputable section

abbrev Ambient := Fin 4 → ℝ
abbrev Chart := Fin 3 → ℝ

def mass (x : Ambient) : ℝ := ∑ i, x i

def affine (u : Chart) : Ambient :=
  Fin.lastCases (1 - ∑ i, u i) u

@[simp] theorem mass_affine (u : Chart) : mass (affine u) = 1 := by
  rw [mass, Fin.sum_univ_castSucc]
  change (∑ i : Fin 3, affine u i.castSucc) + affine u (Fin.last 3) = 1
  simp only [affine, Fin.lastCases_castSucc, Fin.lastCases_last]
  ring

theorem mass_smul (s : ℝ) (x : Ambient) : mass (s • x) = s * mass x := by
  simp [mass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

def drop (x : Ambient) : Chart := fun i => x i.castSucc

theorem affine_drop (x : Ambient) (h : mass x = 1) : affine (drop x) = x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [mass, Fin.sum_univ_castSucc] at h
    simp only [affine, drop, Fin.lastCases_last]
    linarith
  · simp [affine, drop]

def denom (A : Ambient ≃ₗ[ℝ] Ambient) (u : Chart) := mass (A (affine u))

def project (A : Ambient ≃ₗ[ℝ] Ambient) (u : Chart) : Chart :=
  drop ((denom A u)⁻¹ • A (affine u))

theorem affine_project (A : Ambient ≃ₗ[ℝ] Ambient) (u : Chart)
    (h : denom A u ≠ 0) :
    affine (project A u) = (denom A u)⁻¹ • A (affine u) := by
  apply affine_drop
  rw [mass_smul]
  exact inv_mul_cancel₀ h

theorem project_injOn (A : Ambient ≃ₗ[ℝ] Ambient) :
    Set.InjOn (project A) {u | denom A u ≠ 0} := by
  intro u hu v hv huv
  have ha := congrArg affine huv
  rw [affine_project A u hu, affine_project A v hv] at ha
  have hb := congrArg A.symm ha
  simp only [map_smul, LinearEquiv.symm_apply_apply] at hb
  have hc := congrArg mass hb
  simp only [mass_smul, mass_affine, mul_one] at hc
  rw [hc] at hb
  have hdn : (denom A v)⁻¹ ≠ 0 := inv_ne_zero hv
  have he : affine u = affine v := by
    funext i
    have hf := congrFun hb i
    exact mul_left_cancel₀ hdn hf
  funext j
  have hf := congrFun he j.castSucc
  simpa only [affine, Fin.lastCases_castSucc] using hf

theorem denom_project (A C : Ambient ≃ₗ[ℝ] Ambient) (u : Chart)
    (h : denom A u ≠ 0) :
    denom C (project A u) = (denom A u)⁻¹ * denom (A.trans C) u := by
  unfold denom
  rw [affine_project A u h, map_smul, mass_smul]
  rfl

theorem project_comp (A C : Ambient ≃ₗ[ℝ] Ambient) (u : Chart)
    (hA : denom A u ≠ 0) (hAC : denom (A.trans C) u ≠ 0) :
    project C (project A u) = project (A.trans C) u := by
  change drop ((denom C (project A u))⁻¹ • C (affine (project A u))) =
    drop ((denom (A.trans C) u)⁻¹ • (A.trans C) (affine u))
  rw [affine_project A u hA, denom_project A C u hA, map_smul, smul_smul]
  have hscalar :
      ((denom A u)⁻¹ * denom (A.trans C) u)⁻¹ * (denom A u)⁻¹ =
        (denom (A.trans C) u)⁻¹ := by
    field_simp
  rw [hscalar]
  rfl

theorem project_inverse (A : Ambient ≃ₗ[ℝ] Ambient) (u : Chart)
    (hA : denom A u ≠ 0) :
    project A.symm (project A u) = u := by
  have htrans : A.trans A.symm = LinearEquiv.refl ℝ Ambient := by ext x i; simp
  rw [project_comp A A.symm u hA (by simp [htrans, denom]), htrans]
  simp [project, denom]
  funext j
  simp only [drop, affine, Fin.lastCases_castSucc]

def hGram (B : LinearMap.BilinForm ℝ Ambient) (u : Chart) : ℝ :=
  - B (affine u) (affine u)

def gramDensity (B : LinearMap.BilinForm ℝ Ambient) (r : ℝ) (u : Chart) : ℝ :=
  r / (hGram B u) ^ 2

theorem hGram_project (A : Ambient ≃ₗ[ℝ] Ambient)
    (H G : LinearMap.BilinForm ℝ Ambient)
    (hform : ∀ x y, G (A x) (A y) = H x y) (u : Chart) (hu : denom A u ≠ 0) :
    hGram G (project A u) = hGram H u / (denom A u)^2 := by
  rw [hGram, affine_project A u hu, LinearMap.BilinForm.smul_left, map_smul, hform, hGram]
  simp only [smul_eq_mul]
  field_simp

private theorem determinant_times_density
    (A : Ambient ≃ₗ[ℝ] Ambient) (H G : LinearMap.BilinForm ℝ Ambient)
    (hform : ∀ x y, G (A x) (A y) = H x y)
    (u : Chart) (hd : denom A u ≠ 0) (hh : hGram H u ≠ 0)
    (r j : ℝ) :
    (j / (denom A u)^4) * gramDensity G r (project A u) =
      gramDensity H (j * r) u := by
  rw [gramDensity, gramDensity, hGram_project A H G hform u hd]
  field_simp

/-- The actual projective transition preserves the physical Gram volume of
every Borel overlap. Its signed derivative determinant and the density
numerator relation are the local inputs; no pre-supplied image measure,
global atlas or normalization of the Lebesgue measure is used. -/
theorem overlap_volume
    (A : Ambient ≃ₗ[ℝ] Ambient) (H G : LinearMap.BilinForm ℝ Ambient)
    (hform : ∀ x y, G (A x) (A y) = H x y)
    (s : Set Chart) (hs : MeasurableSet s)
    (hd : ∀ u ∈ s, 0 < denom A u)
    (hh : ∀ u ∈ s, 0 < hGram H u)
    (r j : ℝ) (hj : 0 ≤ j)
    (L : Chart → Chart →L[ℝ] Chart)
    (hder : ∀ u ∈ s, HasFDerivWithinAt (project A) (L u) s u)
    (hdet : ∀ u ∈ s, |(L u).det| = j / (denom A u)^4) :
    (∫⁻ v in project A '' s, ENNReal.ofReal (gramDensity G r v)) =
      ∫⁻ u in s, ENNReal.ofReal (gramDensity H (j * r) u) := by
  have hinj : Set.InjOn (project A) s :=
    (project_injOn A).mono (fun u hu => (hd u hu).ne')
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure Chart)) hs hder hinj]
  apply setLIntegral_congr_fun hs
  intro u hu
  dsimp only
  rw [hdet u hu, ← ENNReal.ofReal_mul (div_nonneg hj (pow_nonneg (hd u hu).le 4))]
  exact congrArg ENNReal.ofReal (determinant_times_density A H G hform
    u (hd u hu).ne' (hh u hu).ne' r j)

theorem project_measurable (A : Ambient ≃ₗ[ℝ] Ambient) : Measurable (project A) := by
  have ha : Continuous affine := continuous_pi fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [affine, Fin.lastCases_last]
      exact continuous_const.sub (continuous_finsetSum _ fun j _ => continuous_apply j)
    · simpa only [affine, Fin.lastCases_castSucc] using
        (continuous_apply j : Continuous (fun u : Chart => u j))
  have hc : Continuous (fun u : Chart => A (affine u)) :=
    A.toLinearMap.continuous_of_finiteDimensional.comp ha
  have hm : Continuous (denom A) := by
    unfold denom mass
    exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).comp hc
  refine measurable_pi_iff.2 fun i => ?_
  change Measurable (fun u => (denom A u)⁻¹ * (A (affine u)) i.castSucc)
  exact hm.measurable.inv.mul (((continuous_apply i.castSucc).comp hc).measurable)

/-- Compatibility as measures, not just equality of the total overlap masses:
every target Borel test set sees the same transported physical volume. -/
theorem map_overlap_volume
    (A : Ambient ≃ₗ[ℝ] Ambient) (H G : LinearMap.BilinForm ℝ Ambient)
    (hform : ∀ x y, G (A x) (A y) = H x y)
    (s : Set Chart) (hs : MeasurableSet s)
    (hd : ∀ u ∈ s, 0 < denom A u)
    (hh : ∀ u ∈ s, 0 < hGram H u)
    (r j : ℝ) (hj : 0 ≤ j)
    (L : Chart → Chart →L[ℝ] Chart)
    (hder : ∀ u ∈ s, HasFDerivWithinAt (project A) (L u) s u)
    (hdet : ∀ u ∈ s, |(L u).det| = j / (denom A u)^4) :
    Measure.map (project A) ((volume.restrict s).withDensity
        (fun u => ENNReal.ofReal (gramDensity H (j * r) u))) =
      (volume.restrict (project A '' s)).withDensity
        (fun v => ENNReal.ofReal (gramDensity G r v)) := by
  apply Measure.ext
  intro t ht
  have hm := project_measurable A
  have ht' : MeasurableSet (project A ⁻¹' t) := hm ht
  rw [Measure.map_apply hm ht, withDensity_apply _ ht, withDensity_apply _ ht',
    Measure.restrict_restrict ht', Measure.restrict_restrict ht]
  have E : project A '' ((project A ⁻¹' t) ∩ s) = t ∩ (project A '' s) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨hx, ⟨x, hx', rfl⟩⟩
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨hy, hx⟩, rfl⟩
  rw [← E]
  exact (overlap_volume A H G hform _ (ht'.inter hs)
    (fun u hu => hd u hu.2) (fun u hu => hh u hu.2) r j hj L
    (fun u hu => (hder u hu.2).mono (fun _ h => h.2))
    (fun u hu => hdet u hu.2)).symm

/-- Finite subdivision into measurable overlaps transports the sum of physical
volume contributions, independently of whether the given charts already close
around an edge. -/
theorem finite_overlap_volume {I : Type*} (ids : Finset I)
    (A : I → Ambient ≃ₗ[ℝ] Ambient)
    (H G : I → LinearMap.BilinForm ℝ Ambient)
    (S : I → Set Chart)
    (r j : I → ℝ)
    (L : I → Chart → Chart →L[ℝ] Chart)
    (hform : ∀ i, ∀ x y, G i (A i x) (A i y) = H i x y)
    (hs : ∀ i, MeasurableSet (S i))
    (hd : ∀ i, ∀ u ∈ S i, 0 < denom (A i) u)
    (hh : ∀ i, ∀ u ∈ S i, 0 < hGram (H i) u)
    (hj : ∀ i, 0 ≤ j i)
    (hder : ∀ i, ∀ u ∈ S i, HasFDerivWithinAt (project (A i)) (L i u) (S i) u)
    (hdet : ∀ i, ∀ u ∈ S i, |(L i u).det| = j i / (denom (A i) u)^4) :
    (∑ i ∈ ids, ∫⁻ v in project (A i) '' S i, ENNReal.ofReal (gramDensity (G i) (r i) v)) =
      ∑ i ∈ ids, ∫⁻ u in S i, ENNReal.ofReal (gramDensity (H i) (j i * r i) u) := by
  apply Finset.sum_congr rfl
  intro i _
  exact overlap_volume (A i) (H i) (G i) (hform i) (S i) (hs i)
    (hd i) (hh i) (r i) (j i) (hj i) (L i) (hder i) (hdet i)

/-- Compatible local measures on an already supplied measurable atlas have
one global measure. The least-index cover refinement is built here, rather
than assumed as a source of global compatibility. -/
theorem glue_measurable_atlas {X : Type*} [MeasurableSpace X]
    (U : ℕ → Set X) (loc : ℕ → Measure X)
    (hu : ∀ i, MeasurableSet (U i))
    (hcover : ⋃ i, U i = univ)
    (hcompat : ∀ i k, (loc i).restrict (U i ∩ U k) =
      (loc k).restrict (U i ∩ U k)) :
    ∃! vol : Measure X, ∀ i, vol.restrict (U i) = (loc i).restrict (U i) := by
  let T := disjointed U
  have hT : ∀ i, MeasurableSet (T i) := fun i => MeasurableSet.disjointed hu i
  have ht : ∀ i, T i ⊆ U i := disjointed_subset U
  have hTcover : ⋃ i, T i = univ := iUnion_disjointed.trans hcover
  let vol := Measure.sum fun i => (loc i).restrict (T i)
  have hvol : ∀ k, vol.restrict (U k) = (loc k).restrict (U k) := by
    intro k
    change ((Measure.sum fun i => (loc i).restrict (T i)).restrict (U k)) = _
    rw [Measure.restrict_sum _ (hu k)]
    have heq : (fun i => ((loc i).restrict (T i)).restrict (U k)) =
        fun i => ((loc k).restrict (U k)).restrict (T i) := by
      funext i
      have hset : T i ∩ (U i ∩ U k) = U k ∩ T i := by
        ext x
        exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, ht i h.2, h.1⟩⟩
      have eq := congrArg (fun m : Measure X => m.restrict (T i)) (hcompat i k)
      rw [Measure.restrict_restrict (hT i), Measure.restrict_restrict (hT i), hset] at eq
      rw [Measure.restrict_restrict (hu k), Measure.restrict_restrict (hT i),
        inter_comm (T i) (U k)]
      exact eq
    rw [heq, ← Measure.restrict_iUnion (disjoint_disjointed U) hT, hTcover,
      Measure.restrict_univ]
  refine ⟨vol, hvol, ?_⟩
  intro other hother
  exact Measure.ext_of_iUnion_eq_univ hcover fun i => (hother i).trans (hvol i).symm

end

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.SeamVolumeTransfer
