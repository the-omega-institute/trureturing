import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Weil.ZetaExplicit.LandauFixed.HeightTransfer
import D5.S3.Zeros.GRH

/-! Source-bound logarithm in the nearby cutoff estimate. -/

namespace Reg.D5.S3.Weil.ZetaExplicit.LandauFixed.HeightTransfer

open Complex
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.ZetaExplicit.LandauFixed.HeightTransfer
open _root_.Reg.Support
open LeanInformationAudit

noncomputable section

abbrev signature := UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature := realize signature (fun _ _ => Real.log) (fun e => nomatch e)

def rejected : Realization signature := realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law observation := ∀ (rh : RiemannHypothesis),
    ∃ C : ℝ, 0 < C ∧ ∀ {V U t : ℝ}, 1 ≤ V → V ≤ U → U ≤ V + 2 →
      ‖cutoffScore rh U t - cutoffScore rh V t‖ ≤ C * observation.readout () () (V + 9)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have rh : RiemannHypothesis := riemannHypothesis
  obtain ⟨C, hC, h⟩ := law rh
  have bad := h (V := 1) (U := 1) (t := 0) (by norm_num) (by norm_num) (by norm_num)
  dsimp [rejected, realize] at bad
  have := (norm_nonneg _).trans bad
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 1, 2, ?_⟩
  change Real.log 1 ≠ Real.log 2
  rw [Real.log_one]
  exact (Real.log_pos (x := 2) (by norm_num)).ne

def evidence : Registration arena (type_of% @cutoffScore_sub_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cutoffScore_sub_bound, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@cutoffScore_sub_bound) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaExplicit.LandauFixed.HeightTransfer.cutoffScore_sub_bound.audit
  realizationName := `Reg.D5.S3.Weil.ZetaExplicit.LandauFixed.HeightTransfer.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => Real.log) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaExplicit.LandauFixed.HeightTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaExplicit.LandauFixed.HeightTransfer
