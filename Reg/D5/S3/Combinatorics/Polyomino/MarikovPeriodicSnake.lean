import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Polyomino.MarikovPeriodicSnake

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Polyomino.MarikovPeriodicSnake

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Polyomino.MarikovPeriodicSnake

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => List Move) (fun _ => List Move)

private def actual : Realization signature :=
  realize signature (fun _ _ Q => Q ++ Q) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev implicationArena : Arena where
  signature := signature
  Law R := ∀ (Q : List Move) (hQ : 0 < Q.length),
    SnakeWord (R.readout () () Q) → InfiniteSnake (repeatMoves Q hQ)

private abbrev equivalenceArena : Arena where
  signature := signature
  Law R := ∀ (Q : List Move) (hQ : 0 < Q.length),
    SnakeWord (R.readout () () Q) ↔ InfiniteSnake (repeatMoves Q hQ)

private theorem erased_rejected : ¬ implicationArena.Law erased := by
  intro h
  have empty : SnakeWord [] := by
    constructor
    · intro i hi
      change i < 0 at hi
      omega
    · intro i j hij hj
      change j ≤ 0 at hj
      omega
  have bounce := h [.east, .west] (by decide) empty
  exact (bounce.2 0 2 (by decide)).1 (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), [], [.east], ?_⟩
  decide

def implicationFamily : Registration implicationArena (type_of% @marikov_8_4) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@marikov_8_4, erased, erased_rejected⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity implicationArena.Law actual erased erased_rejected
  dependence := dependence

private theorem erased_equivalence_rejected : ¬ equivalenceArena.Law erased := by
  intro h
  exact erased_rejected (fun Q hQ => (h Q hQ).mp)

def equivalenceFamily : Registration equivalenceArena (type_of% @marikov_8_4_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@marikov_8_4_iff, erased, erased_equivalence_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity equivalenceArena.Law
    actual erased erased_equivalence_rejected
  dependence := dependence

def implicationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@marikov_8_4) (Realization signature) Unit Unit where
  unitName := .str ``marikov_8_4 "__information_unit"
  realizationName := ``implicationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨implicationArena⟩
  objectArena := .source ⟨implicationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source implicationArena ⟨implicationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ Q => Q ++ Q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polyomino.MarikovPeriodicSnake
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def equivalenceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@marikov_8_4_iff) (Realization signature) Unit Unit where
  unitName := .str ``marikov_8_4_iff "__information_unit"
  realizationName := ``equivalenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨equivalenceArena⟩
  objectArena := .source ⟨equivalenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source equivalenceArena ⟨equivalenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ Q => Q ++ Q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polyomino.MarikovPeriodicSnake
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms implicationAudit
#print axioms equivalenceAudit

end Reg.D5.S3.Combinatorics.Polyomino.MarikovPeriodicSnake
