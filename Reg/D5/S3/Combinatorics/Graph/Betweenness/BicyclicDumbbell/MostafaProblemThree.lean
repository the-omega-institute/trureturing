import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.MostafaProblemThree
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Edge cardinality in the attaining clause of Mostafa Problem 3. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.MostafaProblemThree

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph MostafaLeaf MostafaSubdivision MostafaLeafless
open MostafaPerfectReversal MostafaSpearmanGraph

universe u

private abbrev edgeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Finset (Sym2 (Fin n))) (fun _ => ℕ)

private def actual : Realization edgeSignature :=
  realize edgeSignature (fun _ _ edges => edges.card) (fun e => nomatch e)

private def zero : Realization edgeSignature :=
  realize edgeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := edgeSignature
  Law R :=
    ∀ n : ℕ, 10 ≤ n →
      let D := canonicalBarbell n
      let bound := (10 - (n : ℝ)) / ((n : ℝ) - 2)
      let dD := fun v => D.degree v
      let bD := betweenness D
      D.Connected ∧ R.readout () n D.edgeFinset = n + 1 ∧
        (∃ u v, MostafaBarbell.TriangleBarbell D u v) ∧
        0 < (concordant dD bD : ℝ) + discordant dD bD ∧
        gamma dD bD = bound ∧
        ∀ (V : Type u) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
          Fintype.card V = n → G.Connected → G.edgeFinset.card = n + 1 →
          let d := fun v => G.degree v
          let b := betweenness G
          0 < (concordant d b : ℝ) + discordant d b ∧
            bound ≤ gamma d b ∧
            (gamma d b = bound ↔ Nonempty (G ≃g D)) ∧
            ((∃ v, G.degree v = 1) → bound < gamma d b)

private theorem zeroFails : ¬ arena.{u}.Law zero := by
  intro h
  have hcard : (0 : ℕ) = 10 + 1 := (h 10 (by decide)).2.1
  omega

private theorem dependence : ObservationalDependence edgeSignature actual := by
  intro i
  refine ⟨10, ∅, {s(0, 1)}, ?_⟩
  simp [actual, realize]

def family : Registration arena.{u}
    (type_of% @_root_.MostafaFinal.mostafa_problem_3.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.MostafaFinal.mostafa_problem_3, zero, zeroFails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.{u}.Law actual zero zeroFails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.MostafaFinal.mostafa_problem_3.{u})
    (Realization edgeSignature) Unit Unit where
  unitName := `MostafaFinal.mostafa_problem_3.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize edgeSignature (fun _ _ edges => edges.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.MostafaProblemThree
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- Order, lower-bound hypothesis and four lets, then the attained card function.
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.MostafaProblemThree
