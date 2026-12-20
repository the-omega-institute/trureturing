import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S0.Computability.LogicalLutWiring

namespace Reg.D5.S0.Computability.LogicalLutWiring

open _root_.LogicalLutWiring
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Fin 64) (fun _ => Bool)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let read := R.readout () ()
    topological firstCone ∧
    topological secondCone ∧
    (evaluate firstCone)[21]? = some 0x82D7D7D77D282828 ∧
    (evaluate secondCone)[25]? = some 0x82D7D7D77D282828 ∧
    table scalar = 0x82D7D7D77D282828 ∧
    (∀ m : Fin 64, read m = scalar m) ∧
    ((List.finRange 64).filter read).length = 32

private def actual : Realization signature :=
  realize signature (fun _ _ => selectLUT 0x82D7D7D77D282828) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have h32 := h.2.2.2.2.2.2
  change ((List.finRange 64).filter (fun _ => false)).length = 32 at h32
  have empty : ((List.finRange 64).filter (fun _ => false)).length = 0 := by decide
  rw [empty] at h32
  contradiction

def family : Registration arena (type_of% logical_lut_init) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨logical_lut_init, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 5, ?_⟩
    change selectLUT 0x82D7D7D77D282828 0 ≠ selectLUT 0x82D7D7D77D282828 5
    decide

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      logical_lut_init (Realization signature) Unit Unit where
  unitName := `LogicalLutWiring.logical_lut_init.__information_unit
  realizationName := `Reg.D5.S0.Computability.LogicalLutWiring.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => selectLUT 0x82D7D7D77D282828) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.LogicalLutWiring
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Computability.LogicalLutWiring
