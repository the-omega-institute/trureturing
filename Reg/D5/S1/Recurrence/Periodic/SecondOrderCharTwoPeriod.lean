import D5.S1.Recurrence.Periodic.SecondOrderCharTwoPeriod
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.ZMod.Basic
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S1.Recurrence.Periodic.SecondOrderCharTwoPeriod

open _root_.D5.S1.Recurrence.Periodic.SecondOrderCharTwoPeriod
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

noncomputable section

universe u

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => k) (fun e => nomatch e)

private def constant (c : ℕ) : Realization signature :=
  realize signature (fun _ _ _ => c) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private instance liftedCharTwo (B : Type) [Ring B] [CharP B 2] : CharP (ULift.{u} B) 2 :=
  charP_of_injective_ringHom (f := (ULift.ringEquiv : ULift.{u} B ≃+* B).symm.toRingHom)
    (ULift.ringEquiv : ULift.{u} B ≃+* B).symm.injective 2

private abbrev Block := Matrix (Fin 2) (Fin 2) (ZMod 2)

private def block : Block := !![0, 1; 1, 1]

private theorem block_pow_four : block ^ 4 = block := by decide

private theorem block_isUnit : IsUnit block :=
  IsUnit.of_mul_eq_one (block ^ 2) (by decide)

private theorem block_transition (n : ℕ)
    (h : (!![0, 1; 1, ULift.up block] : Matrix (Fin 2) (Fin 2) (ULift.{u} Block)) ^ n = 1) :
    (!![0, 1; 1, block] : Matrix (Fin 2) (Fin 2) Block) ^ n = 1 := by
  have hmap := congrArg (ULift.ringEquiv : ULift.{u} Block ≃+* Block).toRingHom.mapMatrix h
  rw [map_pow, map_one] at hmap
  convert hmap using 2
  ext i j : 2
  fin_cases i <;> fin_cases j <;> rfl

private theorem lifted_pow :
    (ULift.up block : ULift.{u} Block) ^ 2 ^ (0 + 2) = ULift.up block ^ 2 ^ 0 :=
  ULift.down_injective (show block ^ 4 = block ^ 1 by rw [block_pow_four, pow_one])

private abbrev generalArena : Arena where
  signature := signature
  Law F := ∀ {R : Type u} [Ring R] [CharP R 2] (A : R) (s k : ℕ)
    (_ : A ^ 2 ^ (s + k) = A ^ 2 ^ s),
    (!![0, 1; 1, A] : Matrix (Fin 2) (Fin 2) R) ^
      (2 ^ (s + 1) * (4 ^ (F.readout () () k) - 1)) = 1

private theorem general_rejected : ¬ generalArena.{u}.Law (constant 1) := by
  intro h
  have hbad := block_transition _
    (h (R := ULift.{u} Block) (ULift.up block) 0 2 lifted_pow)
  change (!![0, 1; 1, block] : Matrix (Fin 2) (Fin 2) Block) ^ 6 = 1 at hbad
  revert hbad
  decide

def generalFamily : Registration generalArena.{u} (type_of% (@transition_pow_eq_one.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transition_pow_eq_one.{u}, constant 1, general_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ general_rejected
  dependence := depends

def generalRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transition_pow_eq_one.{u}) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.Recurrence.Periodic.SecondOrderCharTwoPeriod.transition_pow_eq_one.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.Periodic.SecondOrderCharTwoPeriod.generalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨generalArena.{u}⟩
  objectArena := .source ⟨generalArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source generalArena.{u} ⟨generalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Periodic.SecondOrderCharTwoPeriod
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev unitArena : Arena where
  signature := signature
  Law F := ∀ {R : Type u} [Ring R] [CharP R 2] (A : R) (_ : IsUnit A)
    (s k : ℕ) (_ : A ^ 2 ^ (s + k) = A ^ 2 ^ s),
    (!![0, 1; 1, A] : Matrix (Fin 2) (Fin 2) R) ^
      (2 ^ s * (4 ^ (F.readout () () k) - 1)) = 1

private theorem unit_rejected : ¬ unitArena.{u}.Law (constant 1) := by
  intro h
  have hlift : IsUnit (ULift.up block : ULift.{u} Block) :=
    block_isUnit.map (ULift.ringEquiv : ULift.{u} Block ≃+* Block).symm
  have hbad := block_transition _
    (h (R := ULift.{u} Block) (ULift.up block) hlift 0 2 lifted_pow)
  change (!![0, 1; 1, block] : Matrix (Fin 2) (Fin 2) Block) ^ 3 = 1 at hbad
  revert hbad
  decide

def unitFamily : Registration unitArena.{u} (type_of% (@transition_pow_eq_one_of_isUnit.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transition_pow_eq_one_of_isUnit.{u}, constant 1, unit_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ unit_rejected
  dependence := depends

def unitRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transition_pow_eq_one_of_isUnit.{u}) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.Recurrence.Periodic.SecondOrderCharTwoPeriod.transition_pow_eq_one_of_isUnit.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.Periodic.SecondOrderCharTwoPeriod.unitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨unitArena.{u}⟩
  objectArena := .source ⟨unitArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source unitArena.{u} ⟨unitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Periodic.SecondOrderCharTwoPeriod
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev orderArena : Arena where
  signature := signature
  Law F := ∀ {R : Type u} [Ring R] [CharP R 2] (A : R),
    (∃ n : ℕ, 0 < n ∧ (!![0, 1; 1, A] : Matrix (Fin 2) (Fin 2) R) ^ n = 1) ↔
      ∃ s k : ℕ, 1 ≤ F.readout () () k ∧ A ^ 2 ^ (s + k) = A ^ 2 ^ s

private theorem order_rejected : ¬ orderArena.{u}.Law (constant 0) := by
  intro h
  obtain ⟨_, _, hbad, _⟩ := (h (R := ULift.{u} (ZMod 2)) 0).mp
    ⟨6, by decide, transition_pow_eq_one 0 0 1 (by simp)⟩
  exact Nat.not_succ_le_zero 0 hbad

def orderFamily : Registration orderArena.{u}
    (type_of% (@exists_transition_pow_eq_one_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_transition_pow_eq_one_iff.{u}, constant 0, order_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ order_rejected
  dependence := depends

def orderRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_transition_pow_eq_one_iff.{u}) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.Recurrence.Periodic.SecondOrderCharTwoPeriod.exists_transition_pow_eq_one_iff.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.Periodic.SecondOrderCharTwoPeriod.orderFamily
  realizationSource := none
  generated := false
  arena := .source ⟨orderArena.{u}⟩
  objectArena := .source ⟨orderArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source orderArena.{u} ⟨orderFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Periodic.SecondOrderCharTwoPeriod
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body",
        "arg", "arg", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S1.Recurrence.Periodic.SecondOrderCharTwoPeriod
