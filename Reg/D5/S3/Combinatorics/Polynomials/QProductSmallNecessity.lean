import D5.S3.Combinatorics.Polynomials.QProductSmallNecessity
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audit of the polynomial observation in restricted necessity. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Combinatorics.Polynomials.QProductSmallNecessity

open Polynomial LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Polynomials.QProductSmallNecessity
open _root_.D5.S0.Certificates.Polynomials.QProductNecessityRefutation
  (qProduct qInteger qStride Unimodal necessaryCondition)
open scoped BigOperators

abbrev signature : Signature where
  Params := Σ _ : ℕ, Σ k : ℕ, Fin k → ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ[X]
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actual : Realization signature :=
  realize signature (fun _ p b => qProduct p.1 p.2.2 b) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (r k : ℕ) (a : Fin k → ℕ) (b : ℕ),
    2 ≤ r → 1 ≤ k → k ≤ 3 → (∀ i, 1 ≤ a i) → 1 ≤ b →
    Unimodal (R.readout () ⟨r, k, a⟩ b) → necessaryCondition r a b

abbrev rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hone : Unimodal (1 : ℕ[X]) := by
    refine ⟨0, by omega, ?_⟩
    intro i _
    simp [coeff_one]
  have hf := h 2 1 (fun _ => 1) 2 (by decide) (by decide) (by decide)
    (fun _ => Nat.le_refl 1) (by decide) hone
  norm_num [necessaryCondition] at hf

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨2, 1, fun _ => 1⟩, 1, 2, ?_⟩
  intro h
  change qProduct 2 (fun _ : Fin 1 => 1) 1 = qProduct 2 (fun _ : Fin 1 => 1) 2 at h
  have hc := congrArg (fun p : ℕ[X] => p.coeff 2) h
  norm_num [qProduct, qInteger, qStride, Finset.sum_range_succ, coeff_add, coeff_one,
    coeff_X_pow] at hc

def evidence : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@result) (Realization signature) Type Unit where
  unitName := .str ``result "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p b => qProduct p.1 p.2.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polynomials.QProductSmallNecessity
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "domain", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polynomials.QProductSmallNecessity
