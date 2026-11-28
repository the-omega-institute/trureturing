import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.EvolutionEnvelopeBound
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.ULift

/-! Source-bound registration of the dimension readout for evolution envelopes. -/

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.EvolutionEnvelopeBound (result)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction
  (IsEvolutionAlgebra)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction.Annihilator
  (square)

set_option autoImplicit false

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.EvolutionEnvelopeBound

universe u v

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => n * (n + 1) / 2 - 1) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- The dimension bound is the observation. The law retains the full input
algebra, natural basis, embedding and product-span conditions. -/
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {K : Type u} {A : Type v} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (μ : A →ₗ[K] A →ₗ[K] A)
    (_comm : ∀ x y, μ x y = μ y x) {n : ℕ}
    (_hdim : Module.finrank K A = n) (_hn : 5 ≤ n),
    ∃ (I : Type) (_ : Fintype I)
      (ν : (I → K) →ₗ[K] (I → K) →ₗ[K] (I → K)) (f : A →ₗ[K] (I → K)),
      IsEvolutionAlgebra ν ∧ Function.Injective f ∧
        (∀ x y, f (μ x y) = ν (f x) (f y)) ∧
        square ν ≤ LinearMap.range f ∧
        Module.finrank K (I → K) ≤ R.readout () () n

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  let K := ULift.{u} ℚ
  let A := Fin 5 → ULift.{v} ℚ
  let scalarEquiv : K ≃ₗ[K] ULift.{v} ℚ :=
    { toFun := fun x => ⟨x.down⟩
      invFun := fun x => ⟨x.down⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e : (Fin 5 → K) ≃ₗ[K] A := LinearEquiv.piCongrRight (fun _ => scalarEquiv)
  let : FiniteDimensional K A := Module.Finite.equiv e
  have hdim : Module.finrank K A = 5 := e.finrank_eq.symm.trans (by simp)
  obtain ⟨I, _, _, f, _, hf, _, _, hbound⟩ :=
    h (K := K) (A := A) 0 (by simp) hdim (le_refl 5)
  have hdim_le := LinearMap.finrank_le_finrank_of_injective hf
  change Module.finrank K (I → K) ≤ 0 at hbound
  omega

def evidence : Registration arena.{u,v} (type_of% @result.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result.{u,v}, rejected, rejected_law.{u,v}⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law
    actual rejected rejected_law.{u,v}
  dependence := by
    intro i
    refine ⟨(), 5, 6, ?_⟩
    change (14 : ℕ) ≠ 20
    decide

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result.{u,v}) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.EvolutionEnvelopeBound.unit
  realizationName := `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.EvolutionEnvelopeBound.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨evidence.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n * (n + 1) / 2 - 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.EvolutionEnvelopeBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.EvolutionEnvelopeBound
