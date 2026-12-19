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
  Params := Σ _ : ℕ, ℕ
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
    (3 : ℤ)^(n+k) ∣ r.readout false ⟨k,n⟩ a ↔
      (3 : ℤ)^n ∣ r.readout true ⟨k,n⟩ a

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
    refine ⟨⟨0,2⟩, 0, -3, ?_⟩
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
        stateBinder := 0, functionOperand := false, stateOperand := some #["arg"]
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "fn", "arg", "arg"]
        stateBinder := 0, functionOperand := false, stateOperand := some #["arg", "fn", "arg"]
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev orbitSignature : Signature where
  Params := Σ _ : ℕ, ℤ
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ p => QuadraticAlgebra (ZMod (3^p.1)) (p.2 : ZMod (3^p.1)) 0
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev orbitActual : Realization orbitSignature :=
  realize orbitSignature (fun _ p i =>
    (⟨1,1⟩ : QuadraticAlgebra (ZMod (3^p.1)) (p.2 : ZMod (3^p.1)) 0)^i)
    (fun e => nomatch e)

abbrev orbitArena : Arena where
  signature := orbitSignature
  Law obs := ∀ (s : ℕ) (a : ℤ), 2 ≤ s → (3 : ℤ) ∣ a → (¬ (9 : ℤ) ∣ a ∨ s = 2) →
    (fun (j : ℕ) =>
      (fun (L : ℕ)
          (raw : ℕ → QuadraticAlgebra (ZMod (3^s)) (a : ZMod (3^s)) 0)
          (red : ZMod (3^s) →+* ZMod (3^(s-1)))
          (gap : ZMod (3^s) → ZMod (3^s)) =>
        (fun (slope : ℕ → ZMod (3^s)) =>
          (∀ r : ℕ, IsUnit (raw r).re) ∧
          (∀ r : ℕ, red (slope r) = 0 ↔ L ∣ r) ∧
          (∀ x : ZMod (3^s), IsUnit (1-(a : ZMod (3^s))*x^2)) ∧
          (∀ x y : ZMod (3^s), red x = red y → gap x = gap y) ∧
          (∀ y : ZMod (3^s),
            ((Finset.range L).filter
              (fun r => ¬ 3 ∣ r ∧ gap (slope r) = y)).card =
            if 3^(min s (j+1)) ∣ (y - gap 1).val then 2 else 0))
        (fun r => (raw r).im * (raw r).re⁻¹))
      (3^(1+(s-1-j)))
      (obs.readout () ⟨s,a⟩)
      (ZMod.castHom (pow_dvd_pow (3 : ℕ) (Nat.sub_le s 1)) (ZMod (3^(s-1))))
      (fun x => 16*(a : ZMod (3^s))*x^2 * ((1-(a : ZMod (3^s))*x^2)^2)⁻¹))
    (((Finset.range (s+1)).filter (fun k => (3 : ℤ)^k ∣ 3+a)).sup id)

abbrev orbitScope := type_of% (@exceptional_orbit_fiber)

theorem orbitBridge : orbitScope ↔ orbitArena.Law orbitActual := Iff.rfl

def orbitErased : Realization orbitSignature :=
  realize orbitSignature (fun _ _ _ => 1) orbitActual.anchor

theorem orbitErased_fails : ¬ orbitArena.Law orbitErased := by
  intro h
  have hh := (h 4 6 (by decide) (by decide) (by decide)).2.1 1
  have hz : ZMod.castHom (pow_dvd_pow (3 : ℕ) (Nat.sub_le 4 1)) (ZMod (3^(4-1)))
      ((0 : ZMod (3^4))*1⁻¹) = 0 := by simp
  have hd := hh.mp hz
  exact (by decide : ¬ 9 ∣ (1:ℕ)) hd

def orbitAudit : Registration orbitArena orbitScope where
  actual := orbitActual
  bridge := orbitBridge
  variation := ⟨orbitBridge.mp (@exceptional_orbit_fiber), orbitErased, orbitErased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨orbitErased, ?_, rfl, orbitErased_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨4,6⟩, 0, 1, ?_⟩
    intro he
    have hh := congrArg QuadraticAlgebra.im he
    change (0 : ZMod (3^4)) = 1 at hh
    exact (by decide : (0 : ZMod (3^4)) ≠ 1) hh

noncomputable def orbitRegistration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@exceptional_orbit_fiber) (Realization orbitSignature) Type Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.ExceptionalCayley.exceptional_orbit_fiber.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.ExceptionalCayley.orbitAudit
  realizationSource := none
  generated := false
  arena := .source ⟨orbitArena⟩
  objectArena := .source ⟨orbitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source orbitArena ⟨orbitAudit⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize orbitSignature (fun _ p i =>
    (⟨1,1⟩ : QuadraticAlgebra (ZMod (3^p.1)) (p.2 : ZMod (3^p.1)) 0)^i)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.ExceptionalCayley
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "body", "fn", "fn", "arg", "body"]
      stateBinder := 0, functionOperand := false, stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.CyclotomicFields.ExceptionalCayley
