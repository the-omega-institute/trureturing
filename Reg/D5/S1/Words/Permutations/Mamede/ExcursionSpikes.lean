import LeanInformationAuditInterface.Contract.Registration
import D5.S1.Words.Permutations.Mamede.ExcursionSpikes
import Reg.Support.DependentFamily

/-! Source-bound observations and whole-family interventions. -/

open LeanInformationAudit
open _root_.D5.S1.Words.Permutations.MamedeAdjacentWords
open _root_.D5.S1.Words.Permutations.Mamede.ExcursionSpikes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S1.Words.Permutations.Mamede.ExcursionSpikes

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := List Nat
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ w => by
    classical
    exact decide (oscillation w)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (m M i j : Nat) (w p q : List Nat),
    m < i → i < M → m < j → j < M →
    sourceShape m M i j w p q → consecutive w → ¬ (R.readout () () w = true)

private theorem sample_shape : sourceShape 1 3 2 2 [2, 1, 2, 3, 2] [] [] := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp

private theorem sample_consecutive : consecutive [2, 1, 2, 3, 2] := by simp [consecutive]

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  h 1 3 2 2 [2, 1, 2, 3, 2] [] [] (by decide) (by decide) (by decide) (by decide)
    sample_shape sample_consecutive rfl

def family : Registration arena (type_of% (@shaped_word_nonoscillating)) where
  actual := actual
  bridge := by
    classical
    constructor <;> intro h m M i j w p q hmi hiM hmj hjM hshape hc
    · exact fun ho => h m M i j w p q hmi hiM hmj hjM hshape hc (of_decide_eq_true ho)
    · exact fun ho => h m M i j w p q hmi hiM hmj hjM hshape hc (decide_eq_true ho)
  variation := ⟨by
    classical
    intro m M i j w p q hmi hiM hmj hjM hshape hc ho
    exact shaped_word_nonoscillating m M i j w p q hmi hiM hmj hjM hshape hc
      (of_decide_eq_true ho), rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨(), [], [2, 1, 2, 3, 2], ?_⟩
    classical
    change decide (oscillation []) ≠ decide (oscillation [2, 1, 2, 3, 2])
    have hnil : oscillation [] := Or.inl trivial
    have hn := shaped_word_nonoscillating 1 3 2 2 [2, 1, 2, 3, 2] [] []
      (by decide) (by decide) (by decide) (by decide) sample_shape sample_consecutive
    simp [hnil, hn]

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@shaped_word_nonoscillating) (Realization signature) Type Unit where
  unitName :=
    `D5.S1.Words.Permutations.Mamede.ExcursionSpikes.shaped_word_nonoscillating.__information_unit
  realizationName := `Reg.D5.S1.Words.Permutations.Mamede.ExcursionSpikes.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => by
    classical
    exact decide (oscillation w)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.Permutations.Mamede.ExcursionSpikes
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S1.Words.Permutations.Mamede.ExcursionSpikes
