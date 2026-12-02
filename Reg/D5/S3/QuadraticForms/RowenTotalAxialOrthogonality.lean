import D5.S3.QuadraticForms.RowenTotalAxialOrthogonality
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

open D5.S3.QuadraticForms.RowenTotalAxialOrthogonality
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.QuadraticForms.RowenTotalAxialOrthogonality

private abbrev Carrier := Fin 3 → ℚ
private abbrev Multiplication := Carrier →ₗ[ℚ] Module.End ℚ Carrier

abbrev signature : Signature where
  Params := Multiplication
  State _ := Carrier
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Module.End ℚ Carrier
  Anchor := Empty
  finiteAnchor := inferInstance

/-- Read the left-multiplication operator in the zero-eigenspace clause. -/
def actual : Realization signature :=
  realize signature (fun _ L x => L x) Empty.elim

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) Empty.elim

abbrev arena : Arena where
  signature := signature
  Law observations :=
    let S : Finset ℚ := {0, 1, 2, 3}
    ∃ (L : Multiplication) (X : Set Carrier),
      Nontrivial Carrier ∧ FaithfulSMul ℚ Carrier ∧
      Module.finrank ℚ Carrier = 3 ∧
      0 ∈ S ∧ 1 ∈ S ∧ IsUnit (2 : ℚ) ∧
      (∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν → IsUnit (μ - ν)) ∧
      (∀ x y, L x y = L y x) ∧ X.Finite ∧
      OmegaMath.RationalSpinFactor.Generates L X ∧
      (∀ x ∈ X, IsAxis L x ∧ Module.End.eigenspace (observations.readout () L x) 0 = ⊥ ∧
        Module.End.eigenspace (L x) 1 = ℚ ∙ x ∧ BasicFusion S L x) ∧
      Admissible S L X (canonical S L X) ∧
      {x : Carrier | ∀ y : Carrier, canonical S L X x y} = Set.univ

private theorem exists_axis (L : Multiplication) (X : Set Carrier)
    (generates : OmegaMath.RationalSpinFactor.Generates L X) : X.Nonempty := by
  by_contra noAxis
  have empty : X = ∅ := Set.not_nonempty_iff_eq_empty.mp noAxis
  have inBottom : X ⊆ (⊥ : Submodule ℚ Carrier) := by simp [empty]
  have closed : ∀ x ∈ (⊥ : Submodule ℚ Carrier), ∀ y ∈ (⊥ : Submodule ℚ Carrier),
      L x y ∈ (⊥ : Submodule ℚ Carrier) := by
    intro x hx y hy
    have hyZero : y = 0 := by simpa using hy
    rw [hyZero, map_zero]
    exact Submodule.zero_mem _
  exact bot_ne_top (generates ⊥ inBottom closed)

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨L, X, _, _, _, _, _, _, _, _, _, generates, axes, _, _⟩
  obtain ⟨x, hx⟩ := exists_axis L X generates
  have zeroEigenspace := (axes x hx).2.1
  change Module.End.eigenspace (0 : Module.End ℚ Carrier) 0 = ⊥ at zeroEigenspace
  rw [Module.End.eigenspace_zero, LinearMap.ker_zero] at zeroEigenspace
  exact top_ne_bot zeroEigenspace

def evidence : Registration arena claim where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j role)).elim, rfl, rejected_law⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    obtain ⟨L, X, _, _, _, _, _, _, _, _, _, generates, axes, _, _⟩ := result
    obtain ⟨x, hx⟩ := exists_axis L X generates
    have axis : IsAxis L x := (axes x hx).1
    refine ⟨L, x, 0, ?_⟩
    change L x ≠ L 0
    rw [map_zero]
    intro zeroOperator
    have idempotent := axis.2.1
    rw [zeroOperator, LinearMap.zero_apply] at idempotent
    exact axis.1 idempotent.symm

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    result (Realization signature) Unit Unit where
  unitName := `D5.S3.QuadraticForms.RowenTotalAxialOrthogonality.result.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.RowenTotalAxialOrthogonality.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.RowenTotalAxialOrthogonality
    definition := some {
      path := #[]
      owner := `D5.S3.QuadraticForms.RowenTotalAxialOrthogonality
      name := `D5.S3.QuadraticForms.RowenTotalAxialOrthogonality.claim }
    coordinates := #[1]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg",
        "arg", "arg", "arg", "arg", "fn", "arg", "body", "body", "arg", "fn", "arg", "fn", "arg",
        "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.QuadraticForms.RowenTotalAxialOrthogonality
