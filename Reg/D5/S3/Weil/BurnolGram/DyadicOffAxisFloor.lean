import LeanInformationAuditInterface.Contract.Registration
import LeanInformationAuditInterface.Contract.Analysis.Source
import Reg.Support.SingleDependentReadout
import D5.S3.Weil.BurnolGram.DyadicOffAxisFloor

/-! The right-hand norm of the actual pole-multiplied dyadic transform. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Weil.BurnolGram.DyadicOffAxisFloor

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Fourier.DyadicConvolutionDensity
open _root_.D5.S3.Weil.BurnolGram.DyadicOffAxisFloor

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law A := ∀ (R : ℝ) (hR : 0 < R) (z : ℂ) (J : ℕ)
      (hcut : R * |z.re| ≤ (2 : ℝ) ^ J),
    (1 - (R * z.re) ^ 2 / (18 * (4 : ℝ) ^ J)) * ‖z ^ 2 + 1 / 4‖ *
        (|z.im| / ‖z‖) ^ J ≤
      A.readout () ()
        ((z ^ 2 + 1 / 4) * densityFourierLaplace (dyadicConvolutionDensity (2 * R)) z)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h 1 (by norm_num) 0 0 (by norm_num)
  change _ ≤ (0 : ℝ) at hz
  norm_num at hz

private theorem norm_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), (0 : ℂ), (1 : ℂ), ?_⟩
  change ‖(0 : ℂ)‖ ≠ ‖(1 : ℂ)‖
  norm_num

private def reconstruction : Analysis.Reconstruction
    (type_of% @pole_multiplied_dyadic_floor) (arena.Law actual) := .exact

def family : Registration arena (type_of% @pole_multiplied_dyadic_floor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pole_multiplied_dyadic_floor, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := norm_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pole_multiplied_dyadic_floor) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.BurnolGram.DyadicOffAxisFloor.pole_multiplied_dyadic_floor.__information_unit
  realizationName := `Reg.D5.S3.Weil.BurnolGram.DyadicOffAxisFloor.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.BurnolGram.DyadicOffAxisFloor
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end Reg.D5.S3.Weil.BurnolGram.DyadicOffAxisFloor
