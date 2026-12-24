import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.RestrictedPacking
import Reg.Support.DependentFamily

/-! Observe the chosen interior packing. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane.RestrictedPacking

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.RestrictedPacking

noncomputable section

abbrev signature : Signature where
  Params := Type
  State E := Finset E
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ E := Finset E
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law O := ∀ {E V : Type} [DecidableEq E] [DecidableEq V]
    (q : E → Finset V) (G M : Finset E), optimal q (interior q G) (O.readout () E M) →
    ∃ S, M ⊆ S ∧ optimal q G S ∧
      S.card = (freeEdges q G).card + (boundary q G).card + M.card

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let q : Unit → Finset Unit := fun _ => ∅
  have h : optimal q (interior q ∅) ∅ := by
    simp [interior, optimal, feasible]
  obtain ⟨S,hs,ho,_⟩ := law q ∅ {()} h
  exact Finset.notMem_empty () (ho.1 (hs (Finset.mem_singleton_self ())))

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨Unit, ∅, {()}, ?_⟩
  change (∅ : Finset Unit) ≠ {()}
  decide

def source_registration : Registration arena (type_of% (@exact_capacity)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_capacity, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j hj
        exact (hj (@Subsingleton.elim Unit _ j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exact_capacity) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.RestrictedPacking.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.RestrictedPacking.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.RestrictedPacking
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","domain","arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.RestrictedPacking
