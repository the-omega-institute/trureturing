import D5.S3.QuantumBounds.CHSHEndpointMultiplicity
import Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity

/-! Source observation for the positive CHSH endpoint multiplicity. -/

set_option autoImplicit false

namespace Reg.D5.S3.QuantumBounds.CHSHEndpointMultiplicity

open _root_.D5.S3.QuantumBounds.CHSHEndpointMultiplicity (endpointMultiplicity)
open _root_.D5.S3.QuantumBounds.CHSHSectorMultiplicity (chsh sector)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity (EqualitySignature)
open Reg.Support.UniverseSingleReadout (sensitivity)
open LeanInformationAudit Matrix

noncomputable section
universe u v

-- The source uses a Fintype and DecidableEq for each index type in this order.
abbrev EndpointIndices :=
  Σ m : Type u, Σ n : Type v, Σ _ : Fintype m, Σ _ : DecidableEq m,
    Σ _ : Fintype n, DecidableEq n

abbrev endpointSignature := EqualitySignature (fun _ : EndpointIndices.{u, v} => ℕ)

def endpointActual : Realization endpointSignature.{u, v} :=
  realize endpointSignature (fun _ _ k q => 4 * k = q) (fun e => nomatch e)

def endpointRejected : Realization endpointSignature.{u, v} :=
  realize endpointSignature (fun _ _ k q => 4 * k + 1 = q) (fun e => nomatch e)

def endpointLaw (R : Realization endpointSignature.{u, v}) : Prop :=
  ∀ {m : Type u} {n : Type v}
    [fm : Fintype m] [dm : DecidableEq m] [fn : Fintype n] [dn : DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (_hA₀ : A₀.IsHermitian ∧ A₀ ^ 2 = 1) (_hA₁ : A₁.IsHermitian ∧ A₁ ^ 2 = 1)
    (_hB₀ : B₀.IsHermitian ∧ B₀ ^ 2 = 1) (_hB₁ : B₁.IsHermitian ∧ B₁ ^ 2 = 1),
    let a := Module.finrank ℂ (LinearMap.ker (A₀ * A₁ + A₁ * A₀).toLin')
    let b := Module.finrank ℂ (LinearMap.ker (B₀ * B₁ + B₁ * B₀).toLin')
    let r : ℂ := ((2 * Real.sqrt 2 : ℝ) : ℂ)
    let S := chsh A₀ A₁ B₀ B₁
    Even a ∧ Even b ∧
      R.readout () ⟨m, n, fm, dm, fn, dn⟩ (Module.finrank ℂ (sector S r)) (a * b) ∧
      4 * Module.finrank ℂ (sector S (-r)) = a * b

abbrev endpointArena : Arena where
  signature := endpointSignature.{u, v}
  Law := endpointLaw

private abbrev singletonIndices : EndpointIndices.{u, v} :=
  ⟨PUnit.{u+1}, PUnit.{v+1}, inferInstance, inferInstance, inferInstance, inferInstance⟩

private theorem identityObservable {i : Type u} [Fintype i] [DecidableEq i] :
    (1 : Matrix i i ℂ).IsHermitian ∧ (1 : Matrix i i ℂ) ^ 2 = 1 :=
  ⟨Matrix.isHermitian_one, one_pow _⟩

private theorem endpointRejectedLaw : ¬ endpointArena.{u, v}.Law endpointRejected.{u, v} := by
  intro h
  let A : Matrix PUnit.{u+1} PUnit.{u+1} ℂ := 1
  let B : Matrix PUnit.{v+1} PUnit.{v+1} ℂ := 1
  have bad := (h A A B B identityObservable identityObservable
    identityObservable identityObservable).2.2.1
  have good := (endpointMultiplicity A A B B identityObservable identityObservable
    identityObservable identityObservable).2.2.1
  change _ + 1 = _ at bad
  exact Nat.succ_ne_self _ (bad.trans good.symm)

def endpointFamily : Registration endpointArena.{u, v}
    (type_of% (@endpointMultiplicity.{u, v})) where
  actual := endpointActual
  bridge := Iff.rfl
  variation := ⟨@endpointMultiplicity.{u, v}, endpointRejected.{u, v}, endpointRejectedLaw⟩
  sensitivity := sensitivity _ endpointActual endpointRejected endpointRejectedLaw
  dependence := by
    intro i
    refine ⟨singletonIndices, 0, 1, ?_⟩
    intro h
    have hzero : 4 * (1 : ℕ) = 0 := Eq.mp (congrFun h 0) rfl
    exact (by decide : 4 * (1 : ℕ) ≠ 0) hzero

def endpointAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@endpointMultiplicity.{u, v}) (Realization endpointSignature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.CHSHEndpointMultiplicity.endpointUnit
  realizationName := `Reg.D5.S3.QuantumBounds.CHSHEndpointMultiplicity.endpointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena.{u, v}⟩
  objectArena := .source ⟨endpointArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena.{u, v} ⟨endpointFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature.{u, v} (fun _ _ k q => 4 * k = q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHEndpointMultiplicity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- Enter the fourteen source binders and the lets a, b, r and S.
      -- Select the positive endpoint's partial equality and abstract its finrank operand.
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.QuantumBounds.CHSHEndpointMultiplicity
