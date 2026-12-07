import D5.S0.FiniteGeometry.JohnsonRaviSeventeenCertificate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! A source-bound audit of the strict deficit threshold at the total cyclic residue. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviSeventeenCertificate

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.SeventeenCertificate
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ZMod 27) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ r => seventeenDeficit r) (fun e => nomatch e)

def constantThreshold : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type u} (I : Finset ι) (a b c : ι → Fin 28) (s q h f : ℕ) (r : ZMod 27),
    (s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15) →
    (∑ i ∈ I, tripleResidue (a i) (b i) (c i)) = r →
    (∑ i ∈ I, tripleHorizontal s (a i) (b i) (c i)) ≤ h →
    (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤ f →
    (s = 9 → cyclicDistance r ≤ 6) →
    q ≤ min (cyclicDistance r) 9 - 2 →
    h ≤ (s - 1) * q → f ≤ q →
    h + (17 - s) * q < R.readout () () r →
    s = 7 ∧ cyclicDistance r = 6 ∧ q = 4 ∧ h = 24 ∧
      (∑ i ∈ I, spread (a i).val (b i).val (c i).val) = 3 ∧
      ∃ i ∈ I, Exceptional (a i) (b i) (c i)

private theorem constantThreshold_fails : ¬ arena.{u}.Law constantThreshold := by
  intro h
  have hseven := (h (ι := PUnit.{u + 1}) ∅ (fun _ => 0) (fun _ => 0) (fun _ => 0)
    11 0 0 0 0 (by decide) (by simp) (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) (by decide)).1
  omega

def family : Registration arena.{u} (type_of% (@strict_deficit_forces_exceptional.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@strict_deficit_forces_exceptional.{u}, constantThreshold, constantThreshold_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law actual constantThreshold
    constantThreshold_fails
  dependence := by
    intro _
    refine ⟨(), (0 : ZMod 27), (1 : ZMod 27), ?_⟩
    change seventeenDeficit 0 ≠ seventeenDeficit 1
    decide

def audit : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@strict_deficit_forces_exceptional.{u}) (Realization signature) Unit Unit where
  unitName :=
    `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.SeventeenCertificate.strict_deficit_forces_exceptional.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSeventeenCertificate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => seventeenDeficit r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviSeventeenCertificate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.JohnsonRaviSeventeenCertificate
