import D5.S1.FixedPoints.FairPruningStabilization
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The window length readout measures whether all indexed labels can fit. -/

namespace Reg.D5.S1.FixedPoints.FairPruningStabilization

open _root_.D5.S1.FixedPoints.FairPruningStabilization
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev feasibilitySignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => Bool)

def fits : Realization feasibilitySignature :=
  realize feasibilitySignature (fun _ m B => decide (m ≤ B)) (fun e => nomatch e)

def neverFits : Realization feasibilitySignature :=
  realize feasibilitySignature (fun _ _ _ => false) (fun e => nomatch e)

abbrev feasibilityArena : Arena where
  signature := feasibilitySignature
  Law obs := ∀ {m B : ℕ}, 0 < m →
    ((∃ σ : ℕ → Fin m, Bounded B σ) ↔ obs.readout () m B = true)

private theorem never_fits_rejected : ¬ feasibilityArena.Law neverFits := by
  intro h
  have hsample : ∃ σ : ℕ → Fin 1, Bounded 1 σ :=
    (bounded_schedule_exists_iff (by omega)).mpr le_rfl
  have bad := (h (m := 1) (B := 1) (by omega)).mp hsample
  change false = true at bad
  contradiction

def feasibilityFamily :
    Registration feasibilityArena (type_of% @bounded_schedule_exists_iff) where
  actual := fits
  bridge := by simp only [fits, realize, decide_eq_true_eq]
  variation := ⟨by
    simpa only [feasibilityArena, fits, realize, decide_eq_true_eq] using
      (@bounded_schedule_exists_iff), neverFits, never_fits_rejected⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity feasibilityArena.Law fits
      neverFits never_fits_rejected
  dependence := by
    intro i
    refine ⟨1, 0, 1, ?_⟩
    change false ≠ true
    exact Bool.noConfusion

def feasibilityRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@bounded_schedule_exists_iff) (Realization feasibilitySignature) Unit Unit where
  unitName := `D5.S1.FixedPoints.FairPruningStabilization.bounded_schedule_exists_iff.__information_unit
  realizationName :=
    `Reg.D5.S1.FixedPoints.FairPruningStabilization.feasibilityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨feasibilityArena⟩
  objectArena := .source ⟨feasibilityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source feasibilityArena ⟨feasibilityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize feasibilitySignature (fun _ m B => decide (m ≤ B)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.FixedPoints.FairPruningStabilization
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.FixedPoints.FairPruningStabilization
