import D5.S0.FiniteGeometry.JohnsonRaviNineteenCertificate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! A source-bound audit of the strict deficit threshold at the total cyclic residue. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviNineteenCertificate

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.SeventeenCertificate (tripleResidue)
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.EighteenCertificate (tripleHorizontal)
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.NineteenCertificate
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ZMod 27) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ r => nineteenDeficit r) (fun e => nomatch e)

def constantThreshold : Realization signature :=
  realize signature (fun _ _ _ => 1000) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type u} (I : Finset ι) (a b c : ι → Fin 28) (s q h : ℕ) (r : ZMod 27),
    (s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17) →
    (∑ i ∈ I, tripleResidue (a i) (b i) (c i)) = r →
    (∑ i ∈ I, tripleHorizontal s q (a i) (b i) (c i)) ≤ h →
    (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤ q →
    q + 1 ≤ min (cyclicDistance r) 9 → h ≤ (s - 1) * q →
    h + (19 - s) * q < R.readout () () r → False

private theorem constantThreshold_fails : ¬ arena.{u}.Law constantThreshold := by
  intro h
  exact h (ι := PUnit.{u + 1}) {PUnit.unit} (fun _ => 3) (fun _ => 3) (fun _ => 3)
    7 8 36 9 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

def family : Registration arena.{u} (type_of% (@strict_nineteen_deficit_impossible.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@strict_nineteen_deficit_impossible.{u}, constantThreshold, constantThreshold_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law actual constantThreshold
    constantThreshold_fails
  dependence := by
    intro _
    refine ⟨(), (0 : ZMod 27), (1 : ZMod 27), ?_⟩
    change nineteenDeficit 0 ≠ nineteenDeficit 1
    decide

def audit : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@strict_nineteen_deficit_impossible.{u}) (Realization signature) Unit Unit where
  unitName :=
    `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.NineteenCertificate.strict_nineteen_deficit_impossible.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviNineteenCertificate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => nineteenDeficit r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviNineteenCertificate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.JohnsonRaviNineteenCertificate
