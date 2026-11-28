import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoOddExtension
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.GaloisField

/-! Source-bound audit of the trace kernel dimension for an extension of odd degree greater
than one in characteristic two. -/

open LeanInformationAudit Module
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoOddExtension
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction
  (IsEvolutionAlgebra)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction.Annihilator
  (square)

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoOddExtension

abbrev Inputs.{u,v} :=
  Σ K : Type u, Σ L : Type v, Σ baseField : Field K, Σ extField : Field L,
    @Algebra K L baseField.toCommSemiring extField.toSemiring

abbrev signature.{u,v} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{u,v} (fun _ => ℕ) (fun _ => ℕ)

def actual.{u,v} : Realization signature.{u,v} :=
  realize signature.{u,v} (fun _ _ d => d - 1) (fun e => nomatch e)

def rejected.{u,v} : Realization signature.{u,v} :=
  realize signature.{u,v} (fun _ _ _ => 0) (fun e => nomatch e)

/-- The observed input is the extension degree at the dimension target.
The field hypotheses and all conclusions about the product stay in the law. -/
abbrev arena.{u,v} : Arena where
  signature := signature.{u,v}
  Law R := ∀ {K : Type u} {L : Type v}
    [baseField : Field K] [extField : Field L] [algebra : Algebra K L]
    [CharP K 2]
    (_hodd : Odd (finrank K L)) (_hdegree : 1 < finrank K L),
    let V := (Algebra.trace K L).ker
    finrank K V = R.readout () ⟨K, L, baseField, extField, algebra⟩ (finrank K L) ∧
      0 < finrank K V ∧ ∃ μ : V →ₗ[K] V →ₗ[K] V,
        IsEvolutionAlgebra μ ∧ square μ = ⊤ ∧
          (∀ x : V, (μ x x : L) = (x : L) ^ 2) ∧
          ∀ (a : K) (x : V), μ x x = a • x ↔ x = 0

private theorem rejected_law.{u,v} : ¬ arena.{u,v}.Law rejected.{u,v} := by
  intro h
  let K := ULift.{u} (ZMod 2)
  let L := ULift.{v} (GaloisField 2 3)
  let : Algebra K L := ULift.algebra' (ZMod 2) L
  have hdegree : finrank K L = 3 := by
    calc
      finrank K L = finrank (ZMod 2) (GaloisField 2 3) :=
        Algebra.finrank_eq_of_equiv_equiv ULift.ringEquiv ULift.ringEquiv rfl
      _ = 3 := GaloisField.finrank 2 (by decide)
  have hodd : Odd (finrank K L) := by rw [hdegree]; decide
  have hgt : 1 < finrank K L := by rw [hdegree]; decide
  obtain ⟨hzero, hpos, _⟩ := h (K := K) (L := L) hodd hgt
  exact (Nat.ne_of_gt hpos) hzero

def source_registration.{u,v} :
    Registration arena.{u,v} (type_of% @exists_perfect_evolution_algebra.{u,v}) where
  actual := actual.{u,v}
  bridge := Iff.rfl
  variation := ⟨exists_perfect_evolution_algebra, rejected.{u,v}, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law
    actual.{u,v} rejected.{u,v} rejected_law
  dependence := by
    intro i
    let K := ULift.{u} (ZMod 2)
    let L := ULift.{v} (GaloisField 2 3)
    let : Algebra K L := ULift.algebra' (ZMod 2) L
    refine ⟨⟨K, L, inferInstance, inferInstance, inferInstance⟩, 3, 5, ?_⟩
    change (2 : ℕ) ≠ 4
    decide

def registration.{u,v} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_perfect_evolution_algebra.{u,v}) (Realization signature.{u,v}) Type Unit where
  unitName := `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoOddExtension.unit
  realizationName := ``source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source_registration.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u,v} (fun _ _ d => d - 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoOddExtension
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoOddExtension
