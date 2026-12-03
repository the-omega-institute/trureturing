import D5.S0.FiniteGeometry.JohnsonRaviTwentyOneCertificate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of three uses of the twenty-one-shift deficit. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyOneCertificate

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.SeventeenCertificate (tripleResidue)
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Twenty (twentyDeficit lastLocal)
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyOne
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ZMod 27) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ r => twentyOneDeficit r) (fun e => nomatch e)

def zeroDeficit : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def highDeficit : Realization signature :=
  realize signature (fun _ _ _ => 1000) (fun e => nomatch e)

def incrementArena : Arena where
  signature := signature
  Law R := ∀ r : ZMod 27, R.readout () () r = twentyDeficit r + min (cyclicDistance r) 9

private theorem incrementVariationFails : ¬ incrementArena.Law zeroDeficit := by
  intro h
  have impossible := h 1
  change 0 = 20 at impossible
  contradiction

def incrementFamily : Registration incrementArena (type_of% (@increment)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@increment, zeroDeficit, incrementVariationFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity incrementArena.Law actual zeroDeficit
    incrementVariationFails
  dependence := by
    intro _
    refine ⟨(), (0 : ZMod 27), (1 : ZMod 27), ?_⟩
    change twentyOneDeficit 0 ≠ twentyOneDeficit 1
    decide

def incrementAudit : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@increment) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyOne.increment.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyOneCertificate.incrementFamily
  realizationSource := none
  generated := false
  arena := .source ⟨incrementArena⟩
  objectArena := .source ⟨incrementArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source incrementArena ⟨incrementFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => twentyOneDeficit r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviTwentyOneCertificate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def subadditiveArena : Arena where
  signature := signature
  Law R := ∀ r t : ZMod 27, twentyOneDeficit (r + t) ≤ R.readout () () r + twentyOneDeficit t

private theorem subadditiveVariationFails : ¬ subadditiveArena.Law zeroDeficit := by
  intro h
  have impossible := h 1 0
  change 20 ≤ 0 at impossible
  omega

def subadditiveFamily : Registration subadditiveArena (type_of% (@subadditive)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@subadditive, zeroDeficit, subadditiveVariationFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity subadditiveArena.Law actual zeroDeficit
    subadditiveVariationFails
  dependence := by
    intro _
    refine ⟨(), (0 : ZMod 27), (1 : ZMod 27), ?_⟩
    change twentyOneDeficit 0 ≠ twentyOneDeficit 1
    decide

def subadditiveAudit : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@subadditive) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyOne.subadditive.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyOneCertificate.subadditiveFamily
  realizationSource := none
  generated := false
  arena := .source ⟨subadditiveArena⟩
  objectArena := .source ⟨subadditiveArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source subadditiveArena ⟨subadditiveFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => twentyOneDeficit r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviTwentyOneCertificate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def lastPrefixArena : Arena where
  signature := signature
  Law R := ∀ {ι : Type u} (I : Finset ι) (a b c : ι → Fin 28) (q h f : ℕ) (r : ZMod 27),
    (∑ i ∈ I, tripleResidue (a i) (b i) (c i)) = r →
    (∑ i ∈ I, lastLocal (a i) (b i) (c i)) ≤ h →
    (∑ i ∈ I, spread (a i).val (b i).val (c i).val) = f →
    f ≤ q → q + 2 ≤ min (cyclicDistance r) 9 → h ≤ 18 * q →
    h + 2 * q + 2 ≤ R.readout () () r → False

private theorem lastPrefixVariationFails : ¬ lastPrefixArena.{u}.Law highDeficit := by
  intro h
  exact h (ι := PUnit.{u + 1}) {PUnit.unit} (fun _ => 0) (fun _ => 2) (fun _ => 7)
    7 118 7 9 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

def lastPrefixFamily : Registration lastPrefixArena.{u} (type_of% (@last_prefix_impossible.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@last_prefix_impossible.{u}, highDeficit, lastPrefixVariationFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity lastPrefixArena.{u}.Law actual highDeficit
    lastPrefixVariationFails
  dependence := by
    intro _
    refine ⟨(), (0 : ZMod 27), (1 : ZMod 27), ?_⟩
    change twentyOneDeficit 0 ≠ twentyOneDeficit 1
    decide

def lastPrefixAudit : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@last_prefix_impossible.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyOne.last_prefix_impossible.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyOneCertificate.lastPrefixFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lastPrefixArena.{u}⟩
  objectArena := .source ⟨lastPrefixArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lastPrefixArena.{u} ⟨lastPrefixFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => twentyOneDeficit r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviTwentyOneCertificate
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

end Reg.D5.S0.FiniteGeometry.JohnsonRaviTwentyOneCertificate
