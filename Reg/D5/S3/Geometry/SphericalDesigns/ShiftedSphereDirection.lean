import D5.S3.Geometry.SphericalDesigns.ShiftedSphereDirection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open MeasureTheory Set Metric
open scoped RealInnerProductSpace ENNReal
open _root_.D5.S3.Geometry.SphericalDesigns.ShiftedSphereDirection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.Geometry.SphericalDesigns.ShiftedSphereDirection

noncomputable section

universe u

private abbrev Params :=
  Σ E : Type u, Σ _ : NormedAddCommGroup E, Σ _ : InnerProductSpace ℝ E, E

private abbrev sphereState (p : Params.{u}) : Type u :=
  letI := p.2.1
  ↥(Sphere p.1)

private def observeDensity (p : Params.{u}) (x : sphereState p) : ℝ :=
  letI := p.2.1
  letI := p.2.2.1
  directionDensity p.2.2.2 x

private abbrev X (n : ℕ) := EuclideanSpace ℝ (ULift.{u} (Fin n))

private def vector (n : ℕ) (i : Fin n) : X.{u} n :=
  EuclideanSpace.single ⟨i⟩ 1

private theorem norm_vector (n : ℕ) (i : Fin n) : ‖(vector n i : X.{u} n)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := ULift.{u} (Fin n))).norm_eq_one ⟨i⟩

private theorem density_zero {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y : Sphere E) : directionDensity (0 : E) y = 1 := by
  simp [directionDensity, radius, root]

private def observeInner (p : Params.{u}) (x : sphereState p) : ℝ :=
  letI := p.2.1
  letI := p.2.2.1
  inner ℝ p.2.2.2 (x : p.1)

namespace DirectionLaw

private abbrev sig := signature Params.{u} sphereState (fun _ => ℝ)

private def actual : Realization sig.{u} :=
  realize sig.{u} (fun _ p x => observeDensity p x) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig.{u} (fun _ _ _ => (-1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (v : E) (hv : ‖v‖ < 1),
    Measure.map (shift v hv) roundMeasure =
      roundMeasure.withDensity (fun y =>
        ENNReal.ofReal (R.readout () ⟨E, inferInstance, inferInstance, v⟩ y))

private theorem bad : ¬ arena.{u}.Law rejected.{u} := by
  intro H
  let E := X.{u} 1
  have hz : ‖(0 : E)‖ < 1 := by simp
  have h := H (0 : E) hz
  have h0 := map_shift (0 : E) hz
  change Measure.map (shift (0 : E) hz) roundMeasure =
    roundMeasure.withDensity (fun _ => ENNReal.ofReal (-1 : ℝ)) at h
  have hD : (fun y : Sphere E => ENNReal.ofReal (directionDensity (0 : E) y)) = 1 := by
    funext y
    simp [density_zero]
  rw [hD, withDensity_one, h] at h0
  have hzD : (fun _ : Sphere E => ENNReal.ofReal (-1 : ℝ)) = 0 := by
    funext y
    norm_num
  rw [hzD, withDensity_zero] at h0
  let : NeZero (volume : Measure E).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  let : IsProbabilityMeasure (roundMeasure (E := E)) := by
    unfold roundMeasure
    infer_instance
  have hmass := congrArg (fun m : Measure (Sphere E) => m univ) h0
  simp at hmass

def source : Registration arena.{u} (type_of% @map_shift.{u}) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨@map_shift.{u}, rejected.{u}, bad.{u}⟩
  sensitivity := sensitivity arena.{u}.Law actual.{u} rejected.{u} bad.{u}
  dependence := by
    intro _
    let E := X.{u} 4
    let e : E := vector 4 0
    have hn : ‖e‖ = 1 := norm_vector _ _
    let a : Sphere E := ⟨e, mem_sphere_zero_iff_norm.mpr hn⟩
    let b : Sphere E := ⟨-e, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, hn])⟩
    refine ⟨⟨E, inferInstance, inferInstance, (1/2 : ℝ) • e⟩, a, b, ?_⟩
    change directionDensity ((1/2 : ℝ) • e) a ≠ directionDensity ((1/2 : ℝ) • e) b
    have hdim : Module.finrank ℝ E - 1 = 3 := by simp [E, X, finrank_euclideanSpace]
    have ha : (a : E) = e := rfl
    have hb : (b : E) = -e := rfl
    norm_num [directionDensity, radius, root, hdim, norm_smul, hn, ha, hb,
      real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@map_shift.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``map_shift "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ p x => observeDensity p x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.SphericalDesigns.ShiftedSphereDirection
    definition := none
    coordinates := #[0, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "body", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DirectionLaw

namespace EvenIntegral

private abbrev sig := signature Params.{u} sphereState (fun _ => ℝ)

private def actual : Realization sig.{u} :=
  realize sig.{u} (fun _ p x => observeInner p x) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig.{u} (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hd : Module.finrank ℝ E = 4) (v : E) (hv : ‖v‖ < 1),
    letI : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_eq_succ hd
    ∀ {f : Sphere E → ℝ}, Integrable f roundMeasure →
      (∀ᵐ u ∂roundMeasure, f (antipode u) = f u) →
      (∫ u, f (shift v hv u) ∂roundMeasure) =
        ∫ u, (1 - ‖v‖ ^ 2 + 4 * (R.readout () ⟨E, inferInstance, inferInstance, v⟩ u) ^ 2) *
          f u ∂roundMeasure

private theorem bad : ¬ arena.{u}.Law rejected.{u} := by
  intro H
  let E := X.{u} 4
  let : NeZero (volume : Measure E).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  let : IsProbabilityMeasure (roundMeasure (E := E)) := by unfold roundMeasure; infer_instance
  have hd : Module.finrank ℝ E = 4 := by simp [E, X, finrank_euclideanSpace]
  have hz : ‖(0 : E)‖ < 1 := by simp
  have h := H hd (0 : E) hz (f := fun _ => 1) (integrable_const _) (ae_of_all _ fun _ => rfl)
  change (∫ _ : Sphere E, (1 : ℝ) ∂roundMeasure) =
    ∫ _ : Sphere E, (1 - ‖(0 : E)‖ ^ 2 + 4 * (1 : ℝ) ^ 2) * 1 ∂roundMeasure at h
  norm_num at h

def source : Registration arena.{u} (type_of% @integral_shift_even.{u}) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨@integral_shift_even.{u}, rejected.{u}, bad.{u}⟩
  sensitivity := sensitivity arena.{u}.Law actual.{u} rejected.{u} bad.{u}
  dependence := by
    intro _
    let E := X.{u} 4
    let x : E := vector 4 0
    let z : E := vector 4 1
    have hx : ‖x‖ = 1 := norm_vector _ _
    have hz : ‖z‖ = 1 := norm_vector _ _
    let y₀ : Sphere E := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
    let y₁ : Sphere E := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    refine ⟨⟨E, inferInstance, inferInstance, (1/2 : ℝ) • x⟩, y₀, y₁, ?_⟩
    change inner ℝ ((1/2 : ℝ) • x) x ≠ inner ℝ ((1/2 : ℝ) • x) z
    have hxz : inner ℝ x z = 0 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := ULift.{u} (Fin 4))).inner_eq_zero
        (show (⟨0⟩ : ULift.{u} (Fin 4)) ≠ ⟨1⟩ by decide)
    rw [real_inner_smul_left, real_inner_smul_left, hxz, real_inner_self_eq_norm_sq, hx]
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_shift_even.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``integral_shift_even "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ p x => observeInner p x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.SphericalDesigns.ShiftedSphereDirection
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "body", "fn", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvenIntegral

end

end Reg.D5.S3.Geometry.SphericalDesigns.ShiftedSphereDirection
