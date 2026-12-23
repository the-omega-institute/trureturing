import D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowStability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Translation cardinalities over arbitrary cyclic orders and shifts. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowStability

open _root_.CirculantRainbow
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature where
  Params := Σ n : ℕ, ZMod n
  State p := Finset (ZMod p.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p S => (translate S p.2).card) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (S : Finset (ZMod n)) (t : ZMod n),
    R.readout () ⟨n, t⟩ S = S.card

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h ({0} : Finset (ZMod 1)) (0 : ZMod 1)
  change 0 = ({0} : Finset (ZMod 1)).card at hbad
  simp at hbad

def family : Registration arena (type_of% @card_translate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_translate, rejected, rejected_law⟩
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
    refine ⟨⟨1, 0⟩, ∅, {0}, ?_⟩
    change (translate (∅ : Finset (ZMod 1)) 0).card ≠
      (translate ({0} : Finset (ZMod 1)) 0).card
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@card_translate) (Realization signature) ℕ Unit where
  unitName := `CirculantRainbow.card_translate.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowStability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p S => (translate S p.2).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowStability
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowStability
