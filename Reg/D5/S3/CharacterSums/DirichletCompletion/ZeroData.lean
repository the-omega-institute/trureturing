import LeanInformationAuditInterface.Contract.Registration
import D5.S3.CharacterSums.DirichletCompletion
import Reg.Support.SingleDependentReadout
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open Complex Filter
open scoped Topology
open _root_.D5.S3.CharacterSums.DirichletCompletion
open _root_.D5.S3.CharacterSums.DirichletTrivialZeros
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
namespace Reg.D5.S3.CharacterSums.DirichletCompletion.ZeroData

theorem nonprincipal_example : ∃ χ : DirichletCharacter ℂ 3, χ ≠ 1 := by
  obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ
    (show (-1 : ZMod 3) ≠ 1 by decide)
  refine ⟨χ, ?_⟩
  rintro rfl
  exact hχ (MulChar.one_apply_coe (-1 : (ZMod 3)ˣ))

theorem primitive_example : ∃ q : ℕ, q ≠ 0 ∧
    ∃ χ : DirichletCharacter ℂ q, χ.IsPrimitive ∧ χ ≠ 1 := by
  obtain ⟨χ, hχ⟩ := nonprincipal_example
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  refine ⟨χ.conductor, χ.conductor_ne_zero, χ.primitiveCharacter,
    χ.primitiveCharacter_isPrimitive, ?_⟩
  intro he
  have hc := χ.primitiveCharacter_isPrimitive
  change χ.primitiveCharacter.conductor = χ.conductor at hc
  rw [he, DirichletCharacter.conductor_one] at hc
  exact hχ ((χ.eq_one_iff_conductor_eq_one).mpr hc.symm)

namespace FiniteOrder
abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ∞)
    (fun _ => ℕ∞ → Prop)
def actual : Realization signature :=
  realize signature (fun _ _ x => fun y => x ≠ y) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => fun _ => False) (fun e => nomatch e)
def arena : Arena where
  signature := signature
  Law M := ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hne : χ ≠ 1) (ρ : ℂ), M.readout () () (analyticOrderAt (completion χ) ρ) ⊤ ∧
      (completion χ ρ = 0 ↔ 0 < analyticOrderNatAt (completion χ) ρ)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨χ, hn⟩ := nonprincipal_example
  exact (h χ hn 2).1
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hh := congrFun h 0
  norm_num [actual, realize] at hh
def family : Registration arena (type_of% @completion_zero_order) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨by
    simpa only [arena, actual, realize, decide_eq_true_eq] using @completion_zero_order,
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@completion_zero_order) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.CharacterSums.DirichletCompletion.completion_zero_order
    "__information_unit"
  realizationName := `Reg.D5.S3.CharacterSums.DirichletCompletion.ZeroData.FiniteOrder.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => fun y => x ≠ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.CharacterSums.DirichletCompletion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end FiniteOrder

end Reg.D5.S3.CharacterSums.DirichletCompletion.ZeroData
