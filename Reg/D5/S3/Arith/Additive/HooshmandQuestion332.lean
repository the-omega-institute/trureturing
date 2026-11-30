import D5.S3.Arith.Additive.HooshmandQuestion332
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Cardinality of the actual maximal direct-addition complements is the readout. -/

namespace Reg.D5.S3.Arith.Additive.HooshmandQuestion332

open _root_.D5.S3.Arith.Additive.HooshmandQuestion332
open _root_.D5.S3.Arith.Additive.HooshmandG1Refutation (rightSubfactor)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set Cardinal

set_option autoImplicit false

private abbrev signature : Signature.{0, 0, 0, 1, 0} where
  Params := Unit
  State _ := Set ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Cardinal.{0}
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ B => Cardinal.mk B) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena.{0, 0, 0, 1, 0} where
  signature := signature
  Law R := ∀ k : Cardinal, 1 ≤ k → k ≤ ℵ₀ →
    ∃ A : Set ℝ, IsOpen A ∧ (∀ t : ℝ, ∃ a ∈ A, t < a) ∧ ¬ A.Countable ∧
      (∃ l u : ℝ, l < u ∧ Ioo l u ⊆ A) ∧
      (∃ B : Set ℝ, rightSubfactor (G := Multiplicative ℝ) A B) ∧
      ∀ B : Set ℝ, rightSubfactor (G := Multiplicative ℝ) A B → R.readout () () B = k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨A, _, _, _, _, ⟨B, hB⟩, hcard⟩ :=
    h 1 le_rfl Cardinal.one_lt_aleph0.le
  have he := hcard B hB
  change (0 : Cardinal) = 1 at he
  exact zero_ne_one he

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨(), (∅ : Set ℝ), ({0} : Set ℝ), ?_⟩
    change Cardinal.mk (∅ : Set ℝ) ≠ Cardinal.mk ({0} : Set ℝ)
    simp

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Additive.HooshmandQuestion332.result.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.HooshmandQuestion332.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => Cardinal.mk B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.HooshmandQuestion332
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "arg", "arg", "arg",
        "arg", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Additive.HooshmandQuestion332
