import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.Dynamics.Symbolic.PlanarBooleanOR

/-! Observe the full-shift entropy as a function of the global update map. -/

namespace Reg.D5.S1.Dynamics.Symbolic.PlanarBooleanOR

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S1.Dynamics.Symbolic.MonoidCADichotomyRefutation (Config orCA or_entropy_zero)
open _root_.D5.S1.Dynamics.Symbolic.PlanarBooleanOR
open _root_.Dynamics Set

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Config → Config) (fun _ => EReal)

def actual : Realization signature :=
  realize signature (fun _ _ F => coverEntropy F univ) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ F : Config → Config,
    (∀ x z, F x z = (x (z + east) || x (z + north) || x (z + east + north))) →
      R.readout () () F = ((4 * Real.log 2 : ℝ) : EReal)

private theorem pos : (0 : EReal) < ((4 * Real.log 2 : ℝ) : EReal) :=
  EReal.coe_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact pos.ne (h rule (fun _ _ => rfl))

def evidence : Registration arena (type_of% (@exact_entropy)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_entropy, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), orCA, rule, ?_⟩
    change coverEntropy (orCA : Config → Config) univ ≠ coverEntropy rule univ
    rw [or_entropy_zero, exact_entropy rule (fun _ _ => rfl)]
    exact pos.ne

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@exact_entropy) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Symbolic.PlanarBooleanOR.exact_entropy.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Symbolic.PlanarBooleanOR.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => coverEntropy F univ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.PlanarBooleanOR
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S1.Dynamics.Symbolic.PlanarBooleanOR
