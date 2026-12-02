import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.F2MinimalEnvelope
import Reg.Support.UniverseSingleReadout

/-! Source-bound observation of the first ordered product in the commutativity premise. -/

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.F2MinimalEnvelope
open Reg.Support.UniverseSingleReadout (sensitivity)

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.F2MinimalEnvelope

universe u v w z

abbrev Inputs :=
  Σ (A : Type u) (group : AddCommGroup A)
    (module : @Module F A inferInstance group.toAddCommMonoid)
    (_ : @Product A group module), A

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{u} (fun p => p.1) (fun p => p.1)

def actual : Realization signature.{u} :=
  realize signature (fun _ p y => p.2.2.2.1 p.2.2.2.2 y) (fun e => nomatch e)

def reversed : Realization signature.{u} :=
  realize signature (fun _ p y => p.2.2.2.1 y p.2.2.2.2) (fun e => nomatch e)

/-- The full existence and uniqueness law, with one ordered evaluation observed. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {A : Type u} [group : AddCommGroup A] [module : Module F A]
    (μ : Product A) (_hA : Module.finrank F A = 2),
    (∀ x y, R.readout () ⟨A, group, module, μ, x⟩ y = μ y x) →
    (∃ (n : ℕ) (ν : Product (Fin n → F)) (f : A →ₗ[F] (Fin n → F)),
      IsMinimalEnvelope.{u, 0, z} μ ν f) ∧
    ∀ (E : Type v) [AddCommGroup E] [Module F E] [FiniteDimensional F E]
      (G : Type w) [AddCommGroup G] [Module F G] [FiniteDimensional F G]
      (ν : Product E) (ξ : Product G) (f : A →ₗ[F] E) (g : A →ₗ[F] G),
      IsMinimalEnvelope.{u, v, z} μ ν f → IsMinimalEnvelope.{u, w, z} μ ξ g →
        EquivalentOver ν ξ f g

private abbrev BinarySpace := ULift.{u} (Fin 2 → F)

private def coordinates : BinarySpace.{u} ≃ₗ[F] (Fin 2 → F) := ULift.moduleEquiv

private def asymmetric : Product BinarySpace.{u} :=
  ((LinearMap.proj (0 : Fin 2)).comp coordinates.toLinearMap).smulRight LinearMap.id

private noncomputable def basis : Module.Basis (Fin 2) F BinarySpace.{u} :=
  (Pi.basisFun F (Fin 2)).map coordinates.symm

private theorem asymmetric_apply_basis (j : Fin 2) : asymmetric (basis 0) (basis j) = basis j := by
  simp [asymmetric, basis, Pi.basisFun_apply]

private theorem asymmetric_one_zero : asymmetric (basis 1) (basis 0) = 0 := by
  simp [asymmetric, basis, Pi.basisFun_apply, Pi.single_apply]

private theorem reversed_law : ¬ arena.{u, v, w, z}.Law reversed.{u} := by
  intro h
  have hdim : Module.finrank F BinarySpace.{u} = 2 := by rw [coordinates.finrank_eq]; simp
  obtain ⟨n, ν, f, hmin⟩ := (h asymmetric.{u} hdim (fun _ _ => rfl)).1
  obtain ⟨hevol, hf, hm, _⟩ := hmin.1
  have eq := hf ((hm (basis 0) (basis 1)).trans
    ((hevol.1 (f (basis 0)) (f (basis 1))).trans (hm (basis 1) (basis 0)).symm))
  rw [asymmetric_apply_basis, asymmetric_one_zero] at eq
  exact basis.ne_zero 1 eq

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro role
  refine ⟨⟨BinarySpace.{u}, inferInstance, inferInstance, asymmetric, basis 0⟩, basis 1, 0, ?_⟩
  change asymmetric (basis 0) (basis 1) ≠ asymmetric (basis 0) 0
  rw [asymmetric_apply_basis, map_zero]
  exact basis.ne_zero 1

def evidence : Registration arena.{u, v, w, z} (type_of% @result.{u, v, w, z}) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨result, reversed.{u}, reversed_law⟩
  sensitivity := sensitivity _ _ _ reversed_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result.{u, v, w, z}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.QuadraticForms.EvolutionAlgebras.F2MinimalEnvelope.result.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.F2MinimalEnvelope.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w, z}⟩
  objectArena := .source ⟨arena.{u, v, w, z}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w, z} ⟨evidence.{u, v, w, z}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p y => p.2.2.2.1 p.2.2.2.2 y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.F2MinimalEnvelope
    definition := none
    coordinates := #[0, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.F2MinimalEnvelope
