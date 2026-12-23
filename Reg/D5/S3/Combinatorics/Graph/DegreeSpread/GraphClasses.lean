import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.DegreeSpread.GraphClasses
import Reg.Support.SingleDependentReadout

/-! The insertion index determines the cardinality of the earlier vertex set, although
its members depend on the insertion order. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.DegreeSpread.GraphClasses.EarlierVertexCount

open CaroZarb LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support

noncomputable section

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Σ n : ℕ, Fin n)
    (fun p => Fin p.1 ≃ Fin p.1) (fun p => Finset (Fin p.1))

private def actual : Realization signature :=
  realize signature (fun _ p order => earlierVertices order p.2) (fun e => nomatch e)

private def emptyReadout : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (order : Fin n ≃ Fin n) (i : Fin n),
    (R.readout () ⟨n, i⟩ order).card = i.val

private theorem emptyReadout_fails : ¬ arena.Law emptyReadout := by
  intro law
  have h := law (n := 2) (Equiv.refl (Fin 2)) (1 : Fin 2)
  change (0 : ℕ) = 1 at h
  exact Nat.zero_ne_one h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let identity := Equiv.refl (Fin 2)
  let swap := Equiv.swap (0 : Fin 2) 1
  refine ⟨⟨2, 1⟩, identity, swap, ?_⟩
  change earlierVertices identity 1 ≠ earlierVertices swap 1
  intro h
  have hIdentity : (0 : Fin 2) ∈ earlierVertices identity 1 := by
    apply mem_earlierVertices.mpr
    change (0 : Fin 2) < 1
    decide
  rw [h] at hIdentity
  have hSwap := mem_earlierVertices.mp hIdentity
  change (Equiv.swap (0 : Fin 2) 1).symm 0 < (1 : Fin 2) at hSwap
  rw [Equiv.symm_swap, Equiv.swap_apply_left] at hSwap
  exact (lt_irrefl _) hSwap

def family : Registration arena (type_of% @card_earlierVertices) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_earlierVertices, emptyReadout, emptyReadout_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual emptyReadout emptyReadout_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@card_earlierVertices) (Realization signature) Unit Unit where
  unitName := `CaroZarb.card_earlierVertices.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.DegreeSpread.GraphClasses.EarlierVertexCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p order => earlierVertices order p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.DegreeSpread.GraphClasses
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.DegreeSpread.GraphClasses.EarlierVertexCount
