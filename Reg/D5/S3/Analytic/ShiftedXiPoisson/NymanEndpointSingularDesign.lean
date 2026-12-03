import D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointSingularDesign
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The existence of a zero at the right endpoint depends on the leading coefficient readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointSingularDesign

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointSingularDesign (singular_right_endpoint_exists)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient
  (translationCoeff translated_sampling_classification)
open Set

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun n => Fin (n + 2) → ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ n x => translationCoeff n x 0) (fun e => nomatch e)

private def bad : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ), Even (n + 1) →
    ∃ (x : Fin (n + 2) → ℝ), StrictMono x ∧ 0 < x 0 ∧ x (Fin.last (n + 1)) = 1 ∧
      R.readout () n x = 0

private theorem rejected_law : ¬ arena.Law bad := by
  intro h
  obtain ⟨_, _, _, _, hfalse⟩ := h 1 (by decide)
  change (1 : ℝ) = 0 at hfalse
  norm_num at hfalse

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨x, hx, hx₀, hlast, hzero⟩ := singular_right_endpoint_exists 1 (by decide)
  let b := x 0
  let u (i : Fin 3) := x i - b
  have hu : StrictMono u := fun _ _ hij => sub_lt_sub_right (hx hij) b
  have hu₀ : u 0 = 0 := sub_self _
  have hlastU : u (Fin.last 2) = 1 - b := by simp only [u, hlast]
  have hmax : u (Fin.last 2) < 1 := by rw [hlastU]; linarith
  have hbound : 1 - u (Fin.last 2) = b := by rw [hlastU]; ring
  have hshift (t : ℝ) :
      translationCoeff 1 u t = translationCoeff 1 (fun i => t + u i) 0 := by
    simp only [translationCoeff, zero_add]
  have heq : (fun i => b + u i) = x := by
    funext i
    dsimp [u]
    ring
  have hzeroU : translationCoeff 1 u b = 0 := by rw [hshift, heq, hzero]
  have hclass := translated_sampling_classification 1 (by decide) u hu hu₀ hmax
  have hslope := hclass.2.1
  rw [hbound] at hslope
  have hb : 0 < b := hx₀
  have hhalf : b / 2 ∈ Ioc (0 : ℝ) b := ⟨by linarith, by linarith⟩
  have hlt : b / 2 < b := by linarith
  have horder := hslope (b / 2) hhalf b ⟨hb, le_rfl⟩ hlt
  have hpos : 0 < translationCoeff 1 u (b / 2) := by linarith
  refine ⟨1, x, (fun i => b / 2 + u i), ?_⟩
  change translationCoeff 1 x 0 ≠ translationCoeff 1 (fun i => b / 2 + u i) 0
  rw [hzero, ← hshift]
  exact hpos.ne

def family : Registration arena (type_of% @singular_right_endpoint_exists) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@singular_right_endpoint_exists, bad, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual bad rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@singular_right_endpoint_exists) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointSingularDesign.singular_right_endpoint_exists.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointSingularDesign.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointSingularDesign
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointSingularDesign
