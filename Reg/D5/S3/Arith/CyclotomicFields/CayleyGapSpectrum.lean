import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Arith.CyclotomicFields.CayleyGapSpectrum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Reg.D5.S3.Arith.CyclotomicFields.CayleyGapSpectrum

open _root_.D5.S3.Arith.CyclotomicFields.CayleyGapSpectrum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature where
  Params := Σ _ : ℕ, ℤ
  State := fun _ => ℤ
  Role := Bool
  finiteRole := Bool.fintype
  nonemptyRole := inferInstance
  Output := fun _ _ => ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actual : Realization signature :=
  realize signature (fun odd p x => Bool.rec (evenPart p.1 p.2 x) (oddPart p.1 p.2 x) odd)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (p : ℕ) (α : ℤ), p.Prime → 3 ≤ p → (p : ℤ) ∣ α →
    ((∀ (x y : ℤ) (n : ℕ),
      y * r.readout false ⟨p, α⟩ x ≡ x * r.readout true ⟨p, α⟩ x [ZMOD (p : ℤ) ^ (n + 1)] →
      ((p : ℤ) ^ (n + 1) ∣ y ↔ (p : ℤ) ^ n ∣ x)) ↔
    (5 ≤ p ∨ (p = 3 ∧ ∃ η : ℤ, α = 3 * η ∧ ¬ η ≡ 2 [ZMOD 3])))

abbrev sourceScope := type_of% (@uniform_normalized_threshold)

theorem bridge : sourceScope ↔ arena.Law actual := Iff.rfl

/-- Replacing one coordinate by zero leaves the other observation fixed. -/
def erased (role : Bool) : Realization signature :=
  realize signature (fun j p x => if j = role then 0 else actual.readout j p x)
    actual.anchor

theorem erased_fails (role : Bool) : ¬ arena.Law (erased role) := by
  intro h
  have hall := (h 5 0 (by decide) (by decide) (dvd_zero _)).mpr (Or.inl (by decide))
  cases role
  · have hn : (1 : ℤ) * (erased false).readout false ⟨5, 0⟩ 0 ≡
        0 * (erased false).readout true ⟨5, 0⟩ 0 [ZMOD (5 : ℤ) ^ (0 + 1)] := by decide
    exact (by decide : ¬ (5 : ℤ) ^ (0 + 1) ∣ 1) ((hall 0 1 0 hn).mpr (by decide))
  · have hn : (0 : ℤ) * (erased true).readout false ⟨5, 0⟩ 1 ≡
        1 * (erased true).readout true ⟨5, 0⟩ 1 [ZMOD (5 : ℤ) ^ (1 + 1)] := by decide
    exact (by decide : ¬ (5 : ℤ) ^ 1 ∣ 1) ((hall 1 0 1 hn).mp (dvd_zero _))

def audit : Registration arena sourceScope where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@uniform_normalized_threshold), erased false, erased_fails false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased i, ?_, rfl, erased_fails i⟩
      intro j hj
      funext p x
      change actual.readout j p x = if j = i then 0 else actual.readout j p x
      rw [if_neg hj]
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨3, 3⟩, 0, 1, ?_⟩
    cases i <;> decide

noncomputable def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@uniform_normalized_threshold) (Realization signature) Type Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.CayleyGapSpectrum.uniform_normalized_threshold.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.CayleyGapSpectrum.audit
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
    (fun odd p x => Bool.rec (evenPart p.1 p.2 x) (oddPart p.1 p.2 x) odd)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.CayleyGapSpectrum
    definition := none
    coordinates := #[0, 1]
    -- Bool.fintype enumerates true before false.
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body",
          "domain", "arg", "arg"]
        stateBinder := 5, functionOperand := false, stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body",
          "domain", "fn", "arg", "arg"]
        stateBinder := 5, functionOperand := false, stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.CyclotomicFields.CayleyGapSpectrum
