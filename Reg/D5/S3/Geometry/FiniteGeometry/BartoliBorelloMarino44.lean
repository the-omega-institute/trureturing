import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.FiniteGeometry.BartoliBorelloMarino44
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.GaloisField
import Reg.Support.DependentFamily

/-! Source registration for the dimension of a competing two-covering subspace. -/
open LeanInformationAudit
open _root_.D5.S3.Geometry.FiniteGeometry.BartoliBorelloMarino44
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped LinearAlgebra.Projectivization

namespace Reg.D5.S3.Geometry.FiniteGeometry.BartoliBorelloMarino44

universe u v

noncomputable section

set_option linter.checkUnivs false in
abbrev Parameters :=
  Σ (F : Type u) (E : Type v) (base : Field F) (extension : Field E),
    letI := base
    letI := extension
    Algebra F E

abbrev signature : Signature where
  Params := Parameters.{u, v}
  State p := letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2; Submodule p.1 (Ambient p.2.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u, v} :=
  realize signature (fun _ p V => by
    letI := p.2.2.1
    letI := p.2.2.2.1
    letI := p.2.2.2.2
    exact Module.finrank p.1 V) (fun e => nomatch e)

def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

local instance {E : Type*} [Field E] (σ : E ≃+* E) :
    RingHomInvPair (σ : E →+* E) (σ.symm : E →+* E) :=
  RingHomInvPair.of_ringEquiv σ

/-- Vary the dimension of the competing two-covering subspace in its original scope. -/
abbrev arena : Arena where
  signature := signature.{u, v}
  Law r := ∀ (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E],
    Module.finrank F E = 5 → Odd (Fintype.card F) →
    let U := system F E (difference F E)
    Module.finrank F U = 7 ∧ CoversTwo F E U ∧ ¬ CoversOne F E U ∧
      (∀ V : Submodule F (Ambient E), CoversTwo F E V →
        Module.finrank F U ≤ r.readout () ⟨F, E, inferInstance, inferInstance, inferInstance⟩ V) ∧
      ∀ (s : Fin 4) (σ : E ≃+* E) (T : Ambient E ≃ₛₗ[(σ : E →+* E)] Ambient E),
        ¬ Projectivization.map T.toLinearMap T.injective '' projectivePoints F E U ⊆
          projectivePoints F E (system F E (frob F E (s.val + 1)).toLinearMap)

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
attribute [local instance] ULift.algebra'

private abbrev Base := ULift.{u} (ZMod 3)
private abbrev Extension := ULift.{v} (GaloisField 3 5)

private theorem degree_five : Module.finrank Base.{u} Extension.{v} = 5 := by
  have h := Module.natCard_eq_pow_finrank (K := Base.{u}) (V := Extension.{v})
  have hcard := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := GaloisField 3 5)
  rw [Nat.card_zmod, GaloisField.finrank 3 (by decide)] at hcard
  rw [Nat.card_ulift, Nat.card_ulift, Nat.card_zmod, hcard] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 3) h.symm

private theorem odd_base : Odd (Fintype.card Base.{u}) := by
  rw [Fintype.card_ulift, ZMod.card]
  decide

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have hmain := result Base.{u} Extension.{v} degree_five odd_base
  let U := system Base.{u} Extension.{v} (difference Base.{u} Extension.{v})
  have hbound := (h Base.{u} Extension.{v} degree_five odd_base).2.2.2.1 U hmain.2.1
  change Module.finrank Base.{u} U ≤ 0 at hbound
  rw [hmain.1] at hbound
  omega

private theorem actual_dependence : ObservationalDependence signature.{u, v} actual := by
  intro ⟨⟩
  let U := system Base.{u} Extension.{v} (difference Base.{u} Extension.{v})
  refine ⟨⟨Base.{u}, Extension.{v}, inferInstance, inferInstance, inferInstance⟩, ⊥, U, ?_⟩
  change Module.finrank Base.{u} (⊥ : Submodule Base.{u} (Ambient Extension.{v})) ≠
    Module.finrank Base.{u} U
  rw [finrank_bot, (result Base.{u} Extension.{v} degree_five odd_base).1]
  decide

def sourceRegistration : Registration arena.{u, v} (type_of% (@result.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.FiniteGeometry.BartoliBorelloMarino44.unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGeometry.BartoliBorelloMarino44.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p V => by
    letI := p.2.2.1
    letI := p.2.2.2.1
    letI := p.2.2.2.2
    exact Module.finrank p.1 V) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.BartoliBorelloMarino44
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "fn", "arg", "body", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.FiniteGeometry.BartoliBorelloMarino44
