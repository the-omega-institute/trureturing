import D5.S3.Combinatorics.Graph.Products.BoyerWellHuedFirstGap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The second order as a function of the gap at a fixed first order. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Products.BoyerWellHuedFirstGap

open _root_.D5.S3.Combinatorics.Graph.Products.BoyerWellHuedFirstGap (result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ a j => a + j) (fun e => nomatch e)

private def zeroSecondOrder : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ a j : ℕ, 4 ≤ j → j + 2 ≤ a →
    ∃ (V : Type) (F : Fintype V) (G : SimpleGraph V) (order : ℕ → ℕ),
      @Fintype.card V F = 2 * a ∧ G.Connected ∧ order 1 = a ∧
        order 2 = R.readout () a j ∧
          ∀ k : ℕ, 1 ≤ k →
            (∃ S : Finset V, Maximal (fun T : Finset V => (G.induce (T : Set V)).Colorable k) S) ∧
            ∀ S : Finset V,
              Maximal (fun T : Finset V => (G.induce (T : Set V)).Colorable k) S →
                S.card = order k

private theorem zero_second_order_invalid : ¬ arena.Law zeroSecondOrder := by
  intro h
  obtain ⟨V, F, G, order, _, _, h1, h2, profile⟩ := h 6 4 (by decide) (by decide)
  have one := profile 1 (by decide)
  have two := profile 2 (by decide)
  obtain ⟨S, hS⟩ := one.1
  obtain ⟨T, hT⟩ := two.1
  have hScard := (one.2 S hS).trans h1
  have hTcard : T.card = 0 := (two.2 T hT).trans h2
  have hT0 := Finset.card_eq_zero.mp hTcard
  have hsub : S ⊆ T := hT.2 (hS.1.mono (by decide)) (by simp [hT0])
  have := Finset.card_le_card hsub
  omega

def evidence : Registration arena (type_of% result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, zeroSecondOrder, zero_second_order_invalid⟩
  sensitivity := sensitivity arena.Law actual zeroSecondOrder zero_second_order_invalid
  dependence := by
    intro role
    refine ⟨(7 : ℕ), (4 : ℕ), (5 : ℕ), ?_⟩
    change (7 + 4 : ℕ) ≠ 7 + 5
    decide

/-- At fixed first order, the gap determines the target second order. -/
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      result (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Products.BoyerWellHuedFirstGap.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Products.BoyerWellHuedFirstGap.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a j => a + j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Products.BoyerWellHuedFirstGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg",
        "body", "arg", "body", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Products.BoyerWellHuedFirstGap
