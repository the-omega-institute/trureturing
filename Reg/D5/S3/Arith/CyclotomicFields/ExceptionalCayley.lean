import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Arith.CyclotomicFields.ExceptionalCayley

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Reg.D5.S3.Arith.CyclotomicFields.ExceptionalCayley

open _root_.D5.S3.Arith.CyclotomicFields.ExceptionalCayley
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature where
  Params := ℕ × ℕ
  State := fun _ => ℤ
  Role := Bool
  finiteRole := Bool.fintype
  nonemptyRole := inferInstance
  Output := fun _ _ => ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actual : Realization signature :=
  realize signature (fun b p a => Bool.rec (rawTower a p.1).2 (3+a) b)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (a : ℤ), 3 ∣ a → ∀ (k n : ℕ),
    (3 : ℤ)^(n+k) ∣ r.readout false (k,n) a ↔
      (3 : ℤ)^n ∣ r.readout true (k,n) a

abbrev scope := type_of% (@rawTower_threshold)

theorem bridge : scope ↔ arena.Law actual := Iff.rfl

def erased (role : Bool) : Realization signature :=
  realize signature (fun j p a => if j = role then 0 else actual.readout j p a)
    actual.anchor

theorem erased_fails (role : Bool) : ¬ arena.Law (erased role) := by
  intro h
  have hh := h 0 (dvd_zero _) 0 2
  cases role
  · exact (by decide : ¬ (3 : ℤ)^2 ∣ 3) (hh.mp (by decide))
  · exact (by decide : ¬ (3 : ℤ)^2 ∣ (rawTower 0 0).2) (hh.mpr (by decide))

def audit : Registration arena scope where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@rawTower_threshold), erased false, erased_fails false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased i, ?_, rfl, erased_fails i⟩
      intro j hj
      funext p a
      change actual.readout j p a = if j = i then 0 else actual.readout j p a
      rw [if_neg hj]
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(0,2), 0, -3, ?_⟩
    cases i <;> decide

noncomputable def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@rawTower_threshold) (Realization signature) Type Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.ExceptionalCayley.rawTower_threshold.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.ExceptionalCayley.audit
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨audit⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun b p a => Bool.rec (rawTower a p.1).2 (3+a) b)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.ExceptionalCayley
    definition := none
    coordinates := #[2,3]
    readouts := #[
      { path := #["body", "body", "body", "body", "arg", "arg"]
        stateBinder := 0, functionOperand := false, stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "fn", "arg", "arg"]
        stateBinder := 0, functionOperand := false, stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.CyclotomicFields.ExceptionalCayley
