import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.LinearGroups.RepresentationIndependence
import Reg.Support.DependentFamily

/-! Source-bound audits of the theorems on homomorphisms of groups and of their Lie algebras. -/

namespace Reg.D5.S3.Quantum.Analysis.LinearGroups.RepresentationIndependence

open _root_.D5.S3.Quantum.Analysis.LinearGroups.RepresentationIndependence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.LinearGroups.OneParameterGenerators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section
universe u v w x

attribute [local instance] LieRing.ofAssociativeRing

/-! ## The trivial group in the units of a copy of the real numbers -/

/-- The exponential of the copy of `1` is not `1`. -/
theorem exp_one_ne : NormedSpace.exp (1 : ULift.{v} ℝ) ≠ 1 := by
  intro h
  have h1 := NormedSpace.map_exp (ULift.ringEquiv : ULift.{v} ℝ ≃+* ℝ) continuous_uliftDown
    (1 : ULift.{v} ℝ)
  rw [h, map_one, ← Real.exp_eq_exp_ℝ] at h1
  exact one_ne_zero ((Real.exp_eq_one_iff _).mp h1.symm)

/-- The trivial homomorphism on the trivial group is injective. -/
theorem trivial_injective {A : Type*} [NormedRing A] :
    Function.Injective (1 : PUnit.{u + 1} →* Aˣ) := fun _ _ _ => Subsingleton.elim _ _

/-! ## `existsUnique_generatorSubalgebra_hom`: the exponential of the image -/
namespace Induced

set_option linter.checkUnivs false in
/-- The exponential function of the second complete normed ring. -/
abbrev signature : Signature where
  Params := Σ C : Type w, NormedRing C
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{w} :=
  realize signature (fun _ p x => letI := p.2; NormedSpace.exp x)
    (fun e => nomatch e)

/-- The zero map. -/
def rejected : Realization signature.{w} :=
  realize signature (fun _ p _ => letI := p.2; 0)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `existsUnique_generatorSubalgebra_hom` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{w}
  Law r := ∀ {G : Type u} [TopologicalSpace G] [Group G] {A : Type v} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] {C : Type w} [iN : NormedRing C] [NormedAlgebra ℝ C]
    [CompleteSpace C] [IsTopologicalGroup G] [LocallyCompactSpace G]
    {H : Type x} [TopologicalSpace H] [Group H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    (φ : G →* H) (_ : Continuous φ) (ρ : G →* Aˣ) (hρ : Continuous ρ)
    (hρi : Function.Injective ρ) (σ : H →* Cˣ) (hσ : Continuous σ) (hσi : Function.Injective σ),
    ∃! f : generatorSubalgebra ρ hρ hρi →ₗ⁅ℝ⁆ generatorSubalgebra σ hσ hσi,
      ∀ (X : generatorSubalgebra ρ hρ hρi) (g : G),
        ((ρ g : Aˣ) : A) = NormedSpace.exp (X : A) →
          ((σ (φ g) : Cˣ) : C) = r.readout () ⟨C, iN⟩ (f X : C)

/-- The unit of a group is the exponential of zero, and its image is invertible, hence not zero. -/
theorem rejected_law : ¬ arena.{u, v, w, x}.Law rejected := by
  intro h
  obtain ⟨f, hf, -⟩ := h (1 : PUnit.{u + 1} →* PUnit.{x + 1}) continuous_const
    (1 : PUnit.{u + 1} →* (ULift.{v} ℝ)ˣ) continuous_const trivial_injective
    (1 : PUnit.{x + 1} →* (ULift.{w} ℝ)ˣ) continuous_const trivial_injective
  have h1 : (1 : ULift.{w} ℝ) = 0 := hf 0 PUnit.unit (by
    rw [ZeroMemClass.coe_zero, NormedSpace.exp_zero]
    rfl)
  exact one_ne_zero h1

theorem dependence : ObservationalDependence signature.{w} actual := by
  intro i
  cases i
  refine ⟨⟨ULift.{w} ℝ, inferInstance⟩, (1 : ULift.{w} ℝ), (0 : ULift.{w} ℝ), ?_⟩
  change NormedSpace.exp (1 : ULift.{w} ℝ) ≠ NormedSpace.exp (0 : ULift.{w} ℝ)
  rw [NormedSpace.exp_zero]
  exact exp_one_ne

/-- The exact statement of the source theorem. -/
abbrev sourceStatement : Prop := type_of% @existsUnique_generatorSubalgebra_hom.{u, v, w, x}

def source_registration :
    Registration arena.{u, v, w, x} sourceStatement.{u, v, w, x} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@existsUnique_generatorSubalgebra_hom.{u, v, w, x}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Induced

def existsUnique_generatorSubalgebra_hom_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@existsUnique_generatorSubalgebra_hom.{u, v, w, x}) (Realization Induced.signature.{w}) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Analysis.LinearGroups.RepresentationIndependence.existsUnique_generatorSubalgebra_hom_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.LinearGroups.RepresentationIndependence.Induced.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Induced.arena.{u, v, w, x}⟩
  objectArena := .source ⟨Induced.arena.{u, v, w, x}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Induced.arena.{u, v, w, x} ⟨Induced.source_registration.{u, v, w, x}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Induced.signature.{w}
    (fun _ p x => letI := p.2; NormedSpace.exp x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.LinearGroups.RepresentationIndependence
    definition := none
    coordinates := #[7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "body", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! ## `existsUnique_generatorSubalgebra_equiv`: the exponential function -/
namespace Curve

set_option linter.checkUnivs false in
/-- The exponential function of a complete normed ring. -/
abbrev signature : Signature where
  Params := Σ A : Type v, NormedRing A
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{v} :=
  realize signature (fun _ p x => letI := p.2; NormedSpace.exp x)
    (fun e => nomatch e)

/-- The zero map. -/
def rejected : Realization signature.{v} :=
  realize signature (fun _ p _ => letI := p.2; 0)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `existsUnique_generatorSubalgebra_equiv` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{v}
  Law r := ∀ {G : Type u} [TopologicalSpace G] [Group G] {A : Type v} [iN : NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] {C : Type w} [NormedRing C] [NormedAlgebra ℝ C]
    [CompleteSpace C] [IsTopologicalGroup G] [LocallyCompactSpace G] (ρ : G →* Aˣ)
    (hρ : Continuous ρ) (hρi : Function.Injective ρ) (σ : G →* Cˣ) (hσ : Continuous σ)
    (hσi : Function.Injective σ),
    ∃! e : generatorSubalgebra ρ hρ hρi ≃ₗ⁅ℝ⁆ generatorSubalgebra σ hσ hσi,
      ∀ (X : generatorSubalgebra ρ hρ hρi) (g : G),
        ((ρ g : Aˣ) : A) = r.readout () ⟨A, iN⟩ (X : A) ↔
          ((σ g : Cˣ) : C) = NormedSpace.exp (e X : C)

/-- An invertible element is not zero, while the unit of a group is the exponential of zero. -/
theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  obtain ⟨e, he, -⟩ := h (1 : PUnit.{u + 1} →* (ULift.{v} ℝ)ˣ) continuous_const trivial_injective
    (1 : PUnit.{u + 1} →* (ULift.{w} ℝ)ˣ) continuous_const trivial_injective
  have h0 : ((e 0 : generatorSubalgebra _ _ _) : ULift.{w} ℝ) = 0 := congrArg Subtype.val (map_zero e)
  have h1 := (he 0 PUnit.unit).mpr (by
    rw [h0, NormedSpace.exp_zero]
    rfl)
  have h2 : (1 : ULift.{v} ℝ) = 0 := h1
  exact one_ne_zero h2

theorem dependence : ObservationalDependence signature.{v} actual := by
  intro i
  cases i
  refine ⟨⟨ULift.{v} ℝ, inferInstance⟩, (1 : ULift.{v} ℝ), (0 : ULift.{v} ℝ), ?_⟩
  change NormedSpace.exp (1 : ULift.{v} ℝ) ≠ NormedSpace.exp (0 : ULift.{v} ℝ)
  rw [NormedSpace.exp_zero]
  exact exp_one_ne

/-- The exact statement of the source theorem. -/
abbrev sourceStatement : Prop := type_of% @existsUnique_generatorSubalgebra_equiv.{u, v, w}

def source_registration :
    Registration arena.{u, v, w} sourceStatement.{u, v, w} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@existsUnique_generatorSubalgebra_equiv.{u, v, w}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Curve

def existsUnique_generatorSubalgebra_equiv_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@existsUnique_generatorSubalgebra_equiv.{u, v, w}) (Realization Curve.signature.{v}) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Analysis.LinearGroups.RepresentationIndependence.existsUnique_generatorSubalgebra_equiv_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.LinearGroups.RepresentationIndependence.Curve.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Curve.arena.{u, v, w}⟩
  objectArena := .source ⟨Curve.arena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Curve.arena.{u, v, w} ⟨Curve.source_registration.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Curve.signature.{v}
    (fun _ p x => letI := p.2; NormedSpace.exp x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.LinearGroups.RepresentationIndependence
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "body", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Quantum.Analysis.LinearGroups.RepresentationIndependence
