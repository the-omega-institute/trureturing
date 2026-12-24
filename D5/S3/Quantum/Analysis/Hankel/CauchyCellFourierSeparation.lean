/- GID: D5/S3/Quantum/Analysis/Hankel/CauchyCellFourierSeparation
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Vanishing integer-frequency cell overlaps imply almost-everywhere disjoint support. -/

import D5.S3.Quantum.Analysis.Hankel.CauchyCellPhaseAveraging
import D5.S3.Analysis.FourierTestSeparation
import Mathlib.Analysis.Fourier.AddCircle

/-!
The unit-cell interval realizes the unit Haar circle after ignoring its
endpoints. The Fourier coefficients of the product of two square-integrable
cell vectors are their modulated inner products. Density of trigonometric
polynomials gives uniqueness for this integrable product.
-/

open ContinuousMap MeasureTheory Filter Set Real
open D5.S3.Quantum.Analysis.Hankel
open scoped InnerProductSpace ENNReal Topology

namespace D5.S3.Quantum.Analysis.Hankel.CauchyCell

noncomputable section

/-- The Fourier coefficients determine an integrable function up to Haar-null sets. -/
private theorem ae_eq_zero_of_fourierCoeff_eq_zero {T : ℝ} [Fact (0 < T)]
    {f : AddCircle T → ℂ} (hf : Integrable f AddCircle.haarAddCircle)
    (hcoeff : ∀ n, fourierCoeff f n = 0) :
    f =ᵐ[AddCircle.haarAddCircle] 0 := by
  let μ := @AddCircle.haarAddCircle T _
  have hprod (g : C(AddCircle T, ℂ)) : Integrable (fun x => g x * f x) μ :=
    hf.bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
  let L : C(AddCircle T, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ x, g x * f x ∂μ
      map_add' := fun g k => by
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (hprod g) (hprod k)
      map_smul' := fun c g => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul c _ }
  have hbound (g : C(AddCircle T, ℂ)) : ‖L g‖ ≤ (∫ x, ‖f x‖ ∂μ) * ‖g‖ := by
    change ‖∫ x, g x * f x ∂μ‖ ≤ _
    calc
      _ ≤ ∫ x, ‖g‖ * ‖f x‖ ∂μ := norm_integral_le_of_norm_le
        (hf.norm.const_mul ‖g‖) (ae_of_all _ fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg _))
      _ = _ := by rw [integral_const_mul, mul_comm]
  let A := L.mkContinuous _ hbound
  have hspan : Submodule.span ℂ (range (@fourier T)) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    simpa [L, μ, fourierCoeff, smul_eq_mul] using hcoeff (-n)
  have htop : (⊤ : Submodule ℂ C(AddCircle T, ℂ)) ≤ LinearMap.ker L := by
    rw [← span_fourier_closure_eq_top]
    exact Submodule.topologicalClosure_minimal _ hspan A.isClosed_ker
  have hall (g : C(AddCircle T, ℂ)) : (∫ x, g x * f x ∂μ) = 0 := by
    exact htop (show g ∈ (⊤ : Submodule ℂ C(AddCircle T, ℂ)) from trivial)
  apply Omega.ae_eq_zero_of_lipschitz_pairing hf
  intro u hu _
  let g : C(AddCircle T, ℂ) := ⟨u, hu.choose_spec.continuous⟩
  simpa only [g, ContinuousMap.coe_mk, mul_comm] using hall g

section CircleOverlap

variable {T : ℝ} [Fact (0 < T)]

/-- If the modulated overlaps of two square-integrable vectors vanish at
every integer frequency, the two vectors have disjoint supports almost everywhere. -/
private theorem ae_disjoint_of_modulated_overlaps_zero
    (f g : Lp ℂ 2 (@AddCircle.haarAddCircle T _))
    (h : ∀ k : ℤ, (∫ x, fourier k x * (star (f x) * g x) ∂AddCircle.haarAddCircle) = 0) :
    ∀ᵐ x ∂AddCircle.haarAddCircle, f x = 0 ∨ g x = 0 := by
  let hprod (x : AddCircle T) := star (f x) * g x
  have hi : Integrable hprod AddCircle.haarAddCircle :=
    (Lp.memLp f).star.integrable_mul (Lp.memLp g)
  have ht (k : ℤ) : fourierCoeff hprod k = 0 := by
    simpa only [fourierCoeff, hprod, smul_eq_mul] using h (-k)
  filter_upwards [ae_eq_zero_of_fourierCoeff_eq_zero hi ht] with x hx
  change star (f x) * g x = 0 at hx
  simpa only [mul_eq_zero, star_eq_zero] using hx

end CircleOverlap

local instance onePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local notation "μ₁" => (volume.restrict (Ioo (0 : ℝ) 1))
local notation "Haar₁" => (@AddCircle.haarAddCircle (1 : ℝ) onePeriod)

private def toCircle (x : ℝ) : AddCircle (1 : ℝ) := (x : AddCircle (1 : ℝ))

private theorem toCircle_preserving : MeasurePreserving toCircle μ₁ Haar₁ := by
  have hv : (volume : Measure (AddCircle (1 : ℝ))) = Haar₁ := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  rw [← hv, show μ₁ = volume.restrict (Ioc (0 : ℝ) 1) from restrict_Ioo_eq_restrict_Ioc]
  change MeasurePreserving QuotientAddGroup.mk (volume.restrict (Ioc (0 : ℝ) 1)) volume
  simpa only [zero_add] using AddCircle.measurePreserving_mk (1 : ℝ) 0

private abbrev HaarCellOne := Lp ℂ 2 Haar₁

private theorem volume_eq_Haar₁ : (volume : Measure (AddCircle (1 : ℝ))) = Haar₁ := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

private def haarToCellIso : HaarCellOne →ₗᵢ[ℂ] Cell 1 :=
  Lp.compMeasurePreservingₗᵢ ℂ toCircle toCircle_preserving

private theorem haarToCellIso_surjective : Function.Surjective haarToCellIso := by
  intro u
  have hu : MemLp (u : ℝ → ℂ) 2 (volume.restrict (Ioc 0 (0 + 1))) := by
    simpa only [zero_add, ← restrict_Ioo_eq_restrict_Ioc] using Lp.memLp u
  let vfun := AddCircle.liftIoc 1 0 (u : ℝ → ℂ)
  have hvvol : MemLp vfun 2 (volume : Measure (AddCircle (1 : ℝ))) := hu.memLp_liftIoc
  have hv : MemLp vfun 2 Haar₁ := volume_eq_Haar₁ ▸ hvvol
  let v := hv.toLp vfun
  refine ⟨v, ?_⟩
  apply Lp.ext
  have h₁ := Lp.coeFn_compMeasurePreserving v toCircle_preserving
  have h₂ := toCircle_preserving.quasiMeasurePreserving.ae hv.coeFn_toLp
  filter_upwards [h₁, h₂, ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) 1)
    measurableSet_Ioo] with x hx hy hxset
  change ((Lp.compMeasurePreserving toCircle toCircle_preserving v) : ℝ → ℂ) x = u x
  rw [hx]
  change v (toCircle x) = _
  change v (toCircle x) = _ at hy
  rw [hy]
  exact AddCircle.liftIoc_coe_apply (by
    simpa only [zero_add] using (Ioo_subset_Ioc_self hxset))

private def haarToCell : HaarCellOne ≃ₗᵢ[ℂ] Cell 1 :=
  LinearIsometryEquiv.ofSurjective haarToCellIso haarToCellIso_surjective

private theorem haarToCell_ae (u : HaarCellOne) :
    (haarToCell u : ℝ → ℂ) =ᵐ[μ₁] fun x => u (toCircle x) :=
  Lp.coeFn_compMeasurePreserving _ toCircle_preserving

private theorem unit_fourier_exp (k : ℤ) (x : ℝ) :
    fourier k (toCircle x) = Complex.exp (((2 * π * (k : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
  unfold toCircle
  rw [fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one]
  congr 1
  push_cast
  ring

/-- The physical cell inner product after integer-frequency modulation is
exactly the corresponding Fourier overlap in normalized Haar coordinates. -/
private theorem modulation_inner_eq_fourier_overlap (u v : HaarCellOne) (k : ℤ) :
    ⟪haarToCell u, rotationUnitary 1 (2 * π * (k : ℝ)) (haarToCell v)⟫_ℂ =
      ∫ x, fourier k x * (star (u x) * v x) ∂Haar₁ := by
  let g : AddCircle (1 : ℝ) → ℂ := fun x => fourier k x * (star (u x) * v x)
  have hg : AEStronglyMeasurable g Haar₁ := by
    exact (fourier k).continuous.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u).star.mul (Lp.aestronglyMeasurable v))
  have hi := integral_map toCircle_preserving.measurable.aemeasurable
    (f := g) (toCircle_preserving.map_eq.symm ▸ hg)
  rw [toCircle_preserving.map_eq] at hi
  change _ = ∫ x, g x ∂Haar₁
  rw [hi, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [haarToCell_ae u, haarToCell_ae v,
    rotationUnitary_ae 1 (2 * π * (k : ℝ)) (haarToCell v)] with x hx hy hz
  rw [hx, hz, hy]
  change _ = fourier k (toCircle x) * (star (u (toCircle x)) * v (toCircle x))
  rw [unit_fourier_exp]
  rw [RCLike.inner_apply']
  simp only [starRingEnd_apply]
  ring

/-- Vanishing physical integer-frequency overlaps force a.e. disjointness. -/
theorem ae_cell_disjoint_of_modulations_zero (f g : Cell 1)
    (h : ∀ k : ℤ, ⟪f, rotationUnitary 1 (2 * π * (k : ℝ)) g⟫_ℂ = 0) :
    ∀ᵐ x ∂μ₁, f x = 0 ∨ g x = 0 := by
  obtain ⟨u, rfl⟩ := haarToCell.surjective f
  obtain ⟨v, rfl⟩ := haarToCell.surjective g
  have hH (k : ℤ) : (∫ x, fourier k x * (star (u x) * v x) ∂Haar₁) = 0 :=
    (modulation_inner_eq_fourier_overlap u v k).symm.trans (h k)
  have hp := toCircle_preserving.quasiMeasurePreserving.ae
    (ae_disjoint_of_modulated_overlaps_zero u v hH)
  filter_upwards [hp, haarToCell_ae u, haarToCell_ae v] with x hh hx hy
  simpa only [hx, hy] using hh

end
end D5.S3.Quantum.Analysis.Hankel.CauchyCell
