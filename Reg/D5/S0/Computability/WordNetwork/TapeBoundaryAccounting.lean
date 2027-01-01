import D5.S0.Computability.WordNetwork.TapeBoundaryAccounting
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.TapeBoundaryAccounting

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.TapeBoundaryAccounting
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev Params := Σ states : Nat, Σ _ : Program states, Config

private abbrev port : Signature :=
  signature Params (fun _ => Nat) (fun _ => Option (Config × Counts))

private def actual : Realization port :=
  realize port (fun _ param fuel => tally param.2.1 fuel param.2.2) (fun e => nomatch e)

private def exhausted : Realization port :=
  realize port (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := port
  Law O := ∀ {states : Nat} (p : Program states) (start : Config) (n : Nat) (last : Config),
    Advances p n start last ↔
      ∃ e, O.readout () ⟨states,p,start⟩ n = some (last,e) ∧
        last.tape.size = start.tape.size + e.leftEdges + e.implicitWrites ∧
        last.tape.left.length + e.leftMoves =
          start.tape.left.length + e.rightMoves + e.leftEdges ∧
        e.leftMoves + e.rightMoves ≤ n ∧ e.leftEdges ≤ e.leftMoves

private def halter : Program 1 :=
  ⟨by decide, 0, Vector.replicate 1 (Vector.replicate 4 (.halt true))⟩

private theorem exhausted_fails : ¬ arena.Law exhausted := by
  intro law
  let start := initial halter []
  obtain ⟨e, h, _⟩ := (law halter start 0 start).mp (.zero _)
  change none = some (start,e) at h
  cases h

private theorem depends : ObservationalDependence port actual := by
  intro role
  cases role
  let start := initial halter []
  refine ⟨⟨1,halter,start⟩,0,1,?_⟩
  intro h
  change some (start, (⟨0,0,0,0⟩ : Counts)) = none at h
  cases h

private theorem source_law : (type_of% @tally_account) ↔ arena.Law actual := by
  rfl

def family : Registration arena (type_of% @tally_account) where
  actual := actual
  bridge := source_law
  variation := ⟨source_law.mp @tally_account, exhausted, exhausted_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted exhausted_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tally_account) (Realization port) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.TapeBoundaryAccounting.tally_account.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.TapeBoundaryAccounting.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize port (fun _ param fuel => tally param.2.1 fuel param.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.TapeBoundaryAccounting
    definition := none
    coordinates := #[0,1,2]
    readouts := #[{
      path := #["body","body","body","body","body","arg","arg","body","fn","arg","fn","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S0.Computability.WordNetwork.TapeBoundaryAccounting
