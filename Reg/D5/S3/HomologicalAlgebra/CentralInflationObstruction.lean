import D5.S3.HomologicalAlgebra.CentralInflationObstruction
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration

/-! Source audit for the bar telescoping formula with arbitrary two-cochains. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.HomologicalAlgebra.CentralInflationObstruction
open LeanInformationAudit

noncomputable section
namespace Reg.D5.S3.HomologicalAlgebra.CentralInflationObstruction

structure Parameters where
  J : Type
  M : Type
  group : Group J
  coefficients : AddCommGroup M
  x : J
  n : ℕ

abbrev signature : Signature where
  Params := Parameters
  State p := p.J → p.J → p.M
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.M
  Anchor := Empty
  finiteAnchor := inferInstance

def endpoint (p : Parameters) (B : signature.State p) : p.M := by
  letI := p.group
  letI := p.coefficients
  exact alternating B (p.x ^ p.n) p.x + B 1 p.x - B p.x 1

def actual : Realization signature :=
  realize signature (fun _ p B => endpoint p B) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ => by letI := p.coefficients; exact 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (J M : Type) [Group J] [AddCommGroup M] (B : J → J → M) (x : J) (n : ℕ),
    (∑ j ∈ Finset.range n, coboundary B x (x ^ j) x) =
      R.readout () ⟨J, M, inferInstance, inferInstance, x, n⟩ B

private def sampleB (a b : Multiplicative ℤ) : ℤ := a.toAdd * b.toAdd ^ 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h (Multiplicative ℤ) ℤ sampleB (Multiplicative.ofAdd 1) 2
  norm_num [rejected, realize, coboundary, sampleB, Finset.sum_range_succ] at hh

def source_registration : Registration arena (type_of% @bar_sum_coboundary) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bar_sum_coboundary, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨Multiplicative ℤ, ℤ, inferInstance, inferInstance,
      Multiplicative.ofAdd 1, 2⟩, (fun _ _ => 0), sampleB, ?_⟩
    change (0 : ℤ) ≠ 2
    decide

def bar_sum_registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@bar_sum_coboundary) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.HomologicalAlgebra.CentralInflationObstruction.bar_sum_coboundary
  realizationName := `Reg.D5.S3.HomologicalAlgebra.CentralInflationObstruction.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p B => endpoint p B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.CentralInflationObstruction
    definition := none
    coordinates := #[0, 1, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source_registration
#print axioms bar_sum_registration

end Reg.D5.S3.HomologicalAlgebra.CentralInflationObstruction
