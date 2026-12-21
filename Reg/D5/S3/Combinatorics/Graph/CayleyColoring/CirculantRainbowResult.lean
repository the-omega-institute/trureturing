import D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowResult
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The degree observation on the complete positive-order cyclic family. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowResult

open _root_.CirculantRainbow
open _root_.D5.S3.Combinatorics.Graph.CayleyColoring.BaratBoyadzhiyskaFreschiQuestion67Refutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph

abbrev signature : Signature where
  Params := Σ' n : ℕ, NeZero n
  State p := Set (ZMod p.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ S => S.ncard) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ => p.1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∃ C : ℝ, ∀ (n : ℕ) [h : NeZero n] (S : Set (ZMod n)),
    0 ∉ S → (∀ x ∈ S, -x ∈ S) →
    (n : ℝ) / 2 + C ≤ (R.readout () ⟨n, h⟩ S : ℝ) → GeneratorBasedRC2 S

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨C, hC⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let n := 2 * k + 2
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  have : Fact (1 < n) := ⟨by dsimp [n]; omega⟩
  have hbound : (n : ℝ) / 2 + C ≤ (n : ℝ) := by
    dsimp [n]
    push_cast
    linarith
  have hc := hC n ∅ (by simp) (by simp) hbound
  obtain ⟨c, _, _, hr⟩ := hc
  have hadj (u v : ZMod n) : ¬ (addCayley (∅ : Set (ZMod n))).Adj u v := by
    rw [CayleySquare.cayley_adj_iff (∅ : Set (ZMod n)) (by simp) (by simp)]
    simp
  obtain ⟨w, hw, _, _⟩ := hr 0 1 zero_ne_one (hadj 0 1)
  exact hadj 0 w hw

noncomputable def family : Registration arena (type_of% @_root_.CirculantRainbow.result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.CirculantRainbow.result, rejected, rejected_law⟩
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
    refine ⟨⟨1, inferInstance⟩, ∅, {0}, ?_⟩
    change (∅ : Set (ZMod 1)).ncard ≠ ({0} : Set (ZMod 1)).ncard
    simp

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@_root_.CirculantRainbow.result) (Realization signature) ℕ Unit where
  unitName := `CirculantRainbow.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowResult.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => S.ncard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowResult
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["arg", "body", "body", "body", "body", "body", "body", "type", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowResult
