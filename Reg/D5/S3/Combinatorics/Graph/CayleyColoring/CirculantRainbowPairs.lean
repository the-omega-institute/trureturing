import D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowPairs
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Representation cardinalities over all positive cyclic orders and shifts. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowPairs

open _root_.CirculantRainbow
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature where
  Params := Σ' n : ℕ, Σ' _ : NeZero n, ZMod n
  State p := Finset (ZMod p.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p S => by
    letI : NeZero p.1 := p.2.1
    exact (representations S p.2.2).card) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} [h : NeZero n] (S : Finset (ZMod n)) (t : ZMod n),
    2 * S.card ≤ n + R.readout () ⟨n, h, t⟩ S

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h ({0} : Finset (ZMod 1)) (0 : ZMod 1)
  change 2 * ({0} : Finset (ZMod 1)).card ≤ 1 + 0 at hbad
  simp at hbad

def family : Registration arena (type_of% @card_representations_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_representations_lower, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨1, inferInstance, 0⟩, ∅, {0}, ?_⟩
    change (representations (∅ : Finset (ZMod 1)) 0).card ≠
      (representations ({0} : Finset (ZMod 1)) 0).card
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@card_representations_lower) (Realization signature) ℕ Unit where
  unitName := `CirculantRainbow.card_representations_lower.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowPairs.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p S => by
    letI : NeZero p.1 := p.2.1
    exact (representations S p.2.2).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowPairs
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowPairs
