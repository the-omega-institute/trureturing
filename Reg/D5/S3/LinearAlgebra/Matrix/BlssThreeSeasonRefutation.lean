import LeanInformationAuditInterface.Contract.Registration
import D5.S3.LinearAlgebra.Matrix.BlssThreeSeasonRefutation
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.LinearAlgebra.Matrix.BlssThreeSeasonRefutation

open _root_.D5.S3.LinearAlgebra.Matrix.BlssThreeSeasonRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter LeanInformationAudit
open scoped Topology

noncomputable section

/-- The observation takes a proposed long-period limit to its neighborhood filter. -/
private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => Filter ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ z => 𝓝 z) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊥) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law observation := ∀ a b : ℝ, b ≤ a →
    (∀ T : ℝ, 0 < T → Tendsto (fun m => growth a b m T) atTop (𝓝 b)) ∧
    (∀ m : ℝ, 0 < m →
      Tendsto (growth a b m) atTop (observation.readout () () (max b ((a + b - m) / 2))))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbot : Tendsto (growth 0 0 1) atTop (⊥ : Filter ℝ) :=
    (h 0 0 le_rfl).2 1 zero_lt_one
  exact atTop_neBot.ne (tendsto_bot_right_iff.mp hbot)

def family : Registration arena (type_of% @correctedLimits) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨correctedLimits, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    exact nhds_injective.ne zero_ne_one

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@correctedLimits) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.LinearAlgebra.Matrix.BlssThreeSeasonRefutation.unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.BlssThreeSeasonRefutation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => 𝓝 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.BlssThreeSeasonRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.LinearAlgebra.Matrix.BlssThreeSeasonRefutation
