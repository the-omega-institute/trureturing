import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.TernaryOddFieldEnvelope
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod

/-! Source-bound observation of the first ordered product in the commutativity premise. -/

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.TernaryOddFieldEnvelope
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction
  (IsEvolutionAlgebra)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction.Annihilator
  (square)

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.TernaryOddFieldEnvelope

universe k v

private abbrev BilinearProduct (K : Type k) (V : Type v)
    [Field K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V →ₗ[K] V

set_option linter.checkUnivs false in
abbrev Inputs :=
  Σ (K : Type k) (V : Type v) (field : Field K) (group : AddCommGroup V)
    (module : @Module K V field.toSemiring group.toAddCommMonoid)
    (_ : @BilinearProduct K V field group module), V

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{k,v} (fun p => p.2.1) (fun p => p.2.1)

def actual : Realization signature.{k,v} :=
  realize signature (fun _ p y => p.2.2.2.2.2.1 p.2.2.2.2.2.2 y) (fun e => nomatch e)

def reversed : Realization signature.{k,v} :=
  realize signature (fun _ p y => p.2.2.2.2.2.1 y p.2.2.2.2.2.2) (fun e => nomatch e)

/-- Reverse the arguments at one occurrence of the source product.
The altered premise becomes reflexive even for a noncommutative product. -/
def envelopeLaw (r : Realization signature.{k,v}) : Prop :=
  ∀ {K : Type k} {V : Type v} [field : Field K] [group : AddCommGroup V]
    [module : Module K V] (_two : (2 : K) ≠ 0) (_width : (4 : Cardinal) ≤ Cardinal.mk K)
    (μ : V →ₗ[K] V →ₗ[K] V) (_hdim : Module.finrank K V = 3),
    (∀ x y, r.readout () ⟨K, V, field, group, module, μ, x⟩ y = μ y x) →
    ∃ (ν : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K)) (f : V →ₗ[K] (Fin 5 → K)),
      Module.finrank K (Fin 5 → K) = 5 ∧ IsEvolutionAlgebra ν ∧
      (∀ i j : Fin 5, i ≠ j →
        ν (Pi.basisFun K (Fin 5) i) (Pi.basisFun K (Fin 5) j) = 0) ∧
      Function.Injective f ∧ (∀ x y, f (μ x y) = ν (f x) (f y)) ∧
      square ν ≤ LinearMap.range f

abbrev arena : Arena where
  signature := signature.{k,v}
  Law := envelopeLaw

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev Scalars := ULift.{k} (ZMod 5)
private abbrev Coordinates := Fin 3 → ULift.{v} (ZMod 5)

private def coordEquiv : Coordinates.{v} ≃ₗ[Scalars.{k}] (Fin 3 → Scalars.{k}) where
  toFun x i := ⟨(x i).down⟩
  invFun x i := ⟨(x i).down⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def asymmetric : Coordinates.{v} →ₗ[Scalars.{k}] Coordinates.{v} →ₗ[Scalars.{k}] Coordinates.{v} :=
  ((LinearMap.proj (0 : Fin 3)).comp coordEquiv.{k,v}.toLinearMap).smulRight LinearMap.id

private theorem reversed_law : ¬ arena.{k,v}.Law reversed.{k,v} := by
  intro h
  have htwo : (2 : Scalars.{k}) ≠ 0 := by decide
  have hwidth : (4 : Cardinal) ≤ Cardinal.mk Scalars.{k} := by
    rw [Cardinal.mk_fintype, Fintype.card_ulift, ZMod.card]
    norm_num
  have hdim : Module.finrank Scalars.{k} Coordinates.{v} = 3 := by
    rw [coordEquiv.{k,v}.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨ν, f, _, hevol, _, hf, hmul, _⟩ :=
    h htwo hwidth asymmetric.{k,v} hdim (fun _ _ => rfl)
  let b := (Pi.basisFun Scalars.{k} (Fin 3)).map coordEquiv.{k,v}.symm
  have hcomm := hf ((hmul (b 0) (b 1)).trans
    ((hevol.1 (f (b 0)) (f (b 1))).trans (hmul (b 1) (b 0)).symm))
  have hleft : asymmetric.{k,v} (b 0) (b 1) = b 1 := by
    simp [asymmetric, b, Pi.basisFun_apply]
  have hright : asymmetric.{k,v} (b 1) (b 0) = 0 := by
    simp [asymmetric, b, Pi.basisFun_apply]
  rw [hleft, hright] at hcomm
  exact b.ne_zero 1 hcomm

private theorem dependence : ObservationalDependence signature.{k,v} actual.{k,v} := by
  intro role
  let b := (Pi.basisFun Scalars.{k} (Fin 3)).map coordEquiv.{k,v}.symm
  refine ⟨⟨Scalars.{k}, Coordinates.{v}, inferInstance, inferInstance, inferInstance,
    asymmetric.{k,v}, b 0⟩, b 1, 0, ?_⟩
  change asymmetric.{k,v} (b 0) (b 1) ≠ asymmetric.{k,v} (b 0) 0
  simp [asymmetric, b, Pi.basisFun_apply, Pi.single_apply]

def family : Registration arena.{k,v} (type_of% @five_dimensional_envelope.{k,v}) where
  actual := actual.{k,v}
  bridge := Iff.rfl
  variation := ⟨five_dimensional_envelope, reversed.{k,v}, reversed_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ reversed_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@five_dimensional_envelope.{k,v}) (Realization signature.{k,v}) Unit Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.TernaryOddFieldEnvelope.five_dimensional_envelope.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.TernaryOddFieldEnvelope.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{k,v}⟩
  objectArena := .source ⟨arena.{k,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{k,v} ⟨family.{k,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p y => p.2.2.2.2.2.1 p.2.2.2.2.2.2 y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.TernaryOddFieldEnvelope
    definition := none
    coordinates := #[0, 1, 7, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "body", "body", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.TernaryOddFieldEnvelope
