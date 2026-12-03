import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum
import Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

/-! Johnson–Ravi's ordered-triple maxima with their original source telescopes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum (signature actual emptyB dependence)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

def arenaNatural : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 28 ≤ s → s ≤ 81 → s < 3 ^ (n - 1) → 0 < t → t < 3 ^ n →
      2 ≤ min (t % 81) (81 - t % 81) → min (t % 81) (81 - t % 81) ≤ 6 →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - min (t % 81) (81 - t % 81) * (s - min (t % 81) (81 - t % 81)))

private theorem emptyB_fails_Natural : ¬ arenaNatural.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 5) (s := 28) (t := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 5 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card = 4 at hcount
  simp at hcount

def familyNatural : Registration arenaNatural (type_of% (@greatest_ordered_triple_count)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@greatest_ordered_triple_count, emptyB, emptyB_fails_Natural⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaNatural.Law actual emptyB
    emptyB_fails_Natural
  dependence := dependence

def auditNatural : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@greatest_ordered_triple_count) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.greatest_ordered_triple_count.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum.familyNatural
  realizationSource := none
  generated := false
  arena := .source ⟨arenaNatural⟩
  objectArena := .source ⟨arenaNatural⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaNatural ⟨familyNatural⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "arg",
        "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaPublished : Arena where
  signature := signature
  Law R := ∀ {n s t m r : ℕ}, 28 ≤ s → s ≤ 81 → s < 3 ^ n / 3 → 0 < t → t < 3 ^ n →
      t = m * 81 + r → r < 81 → 2 ≤ min r (81 - r) → min r (81 - r) ≤ 6 →
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81)))

private theorem emptyB_fails_Published : ¬ arenaPublished.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 5) (s := 28) (t := 2) (m := 0) (r := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change (((A ×ˢ ((∅ : Finset (Fin 5 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = 4 at hcount
  simp at hcount

def familyPublished : Registration arenaPublished (type_of% (@problem_7_1)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem_7_1, emptyB, emptyB_fails_Published⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaPublished.Law actual emptyB
    emptyB_fails_Published
  dependence := dependence

def auditPublished : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@problem_7_1) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.problem_7_1.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum.familyPublished
  realizationSource := none
  generated := false
  arena := .source ⟨arenaPublished⟩
  objectArena := .source ⟨arenaPublished⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaPublished ⟨familyPublished⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "arg", "body", "arg", "arg", "fn", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaNaturalSevenToTwelve : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 28 ≤ s → s ≤ 81 → s < 3 ^ (n - 1) → 0 < t → t < 3 ^ n →
      7 ≤ min (t % 81) (81 - t % 81) → min (t % 81) (81 - t % 81) ≤ 12 →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - min (t % 81) (81 - t % 81) * (s - min (t % 81) (81 - t % 81)))

private theorem emptyB_fails_NaturalSevenToTwelve : ¬ arenaNaturalSevenToTwelve.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 5) (s := 28) (t := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 5 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card = 49 at hcount
  simp at hcount

def familyNaturalSevenToTwelve : Registration arenaNaturalSevenToTwelve (type_of% (@greatest_ordered_triple_count_seven_to_twelve)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@greatest_ordered_triple_count_seven_to_twelve, emptyB, emptyB_fails_NaturalSevenToTwelve⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaNaturalSevenToTwelve.Law actual emptyB
    emptyB_fails_NaturalSevenToTwelve
  dependence := dependence

def auditNaturalSevenToTwelve : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@greatest_ordered_triple_count_seven_to_twelve) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.greatest_ordered_triple_count_seven_to_twelve.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum.familyNaturalSevenToTwelve
  realizationSource := none
  generated := false
  arena := .source ⟨arenaNaturalSevenToTwelve⟩
  objectArena := .source ⟨arenaNaturalSevenToTwelve⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaNaturalSevenToTwelve ⟨familyNaturalSevenToTwelve⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "arg",
        "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaPublishedSevenToTwelve : Arena where
  signature := signature
  Law R := ∀ {n s t m r : ℕ}, 28 ≤ s → s ≤ 81 → s < 3 ^ n / 3 → 0 < t → t < 3 ^ n →
      t = m * 81 + r → r < 81 → 7 ≤ min r (81 - r) → min r (81 - r) ≤ 12 →
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81)))

private theorem emptyB_fails_PublishedSevenToTwelve : ¬ arenaPublishedSevenToTwelve.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 5) (s := 28) (t := 7) (m := 0) (r := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change (((A ×ˢ ((∅ : Finset (Fin 5 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = 49 at hcount
  simp at hcount

def familyPublishedSevenToTwelve : Registration arenaPublishedSevenToTwelve (type_of% (@problem_7_1_seven_to_twelve)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem_7_1_seven_to_twelve, emptyB, emptyB_fails_PublishedSevenToTwelve⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaPublishedSevenToTwelve.Law actual emptyB
    emptyB_fails_PublishedSevenToTwelve
  dependence := dependence

def auditPublishedSevenToTwelve : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@problem_7_1_seven_to_twelve) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.problem_7_1_seven_to_twelve.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum.familyPublishedSevenToTwelve
  realizationSource := none
  generated := false
  arena := .source ⟨arenaPublishedSevenToTwelve⟩
  objectArena := .source ⟨arenaPublishedSevenToTwelve⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaPublishedSevenToTwelve ⟨familyPublishedSevenToTwelve⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "arg", "body", "arg", "arg", "fn", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaNaturalThirteenToFifteen : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 28 ≤ s → s ≤ 81 → s < 3 ^ (n - 1) → t < 3 ^ n →
      13 ≤ min (t % 81) (81 - t % 81) → min (t % 81) (81 - t % 81) ≤ 15 →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - min (t % 81) (81 - t % 81) * (s - min (t % 81) (81 - t % 81)))

private theorem emptyB_fails_NaturalThirteenToFifteen : ¬ arenaNaturalThirteenToFifteen.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 5) (s := 28) (t := 13)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 5 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card = 169 at hcount
  simp at hcount

def familyNaturalThirteenToFifteen : Registration arenaNaturalThirteenToFifteen (type_of% (@greatest_ordered_triple_count_thirteen_to_fifteen)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@greatest_ordered_triple_count_thirteen_to_fifteen, emptyB, emptyB_fails_NaturalThirteenToFifteen⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaNaturalThirteenToFifteen.Law actual emptyB
    emptyB_fails_NaturalThirteenToFifteen
  dependence := dependence

def auditNaturalThirteenToFifteen : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@greatest_ordered_triple_count_thirteen_to_fifteen) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.greatest_ordered_triple_count_thirteen_to_fifteen.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum.familyNaturalThirteenToFifteen
  realizationSource := none
  generated := false
  arena := .source ⟨arenaNaturalThirteenToFifteen⟩
  objectArena := .source ⟨arenaNaturalThirteenToFifteen⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaNaturalThirteenToFifteen ⟨familyNaturalThirteenToFifteen⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "arg",
        "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaPublishedThirteenToFifteen : Arena where
  signature := signature
  Law R := ∀ {n s t m r : ℕ}, 28 ≤ s → s ≤ 81 → s < 3 ^ n / 3 → t < 3 ^ n →
      t = m * 81 + r → 13 ≤ min r (81 - r) → min r (81 - r) ≤ 15 →
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81)))

private theorem emptyB_fails_PublishedThirteenToFifteen : ¬ arenaPublishedThirteenToFifteen.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 5) (s := 28) (t := 13) (m := 0) (r := 13)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change (((A ×ˢ ((∅ : Finset (Fin 5 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = 169 at hcount
  simp at hcount

def familyPublishedThirteenToFifteen : Registration arenaPublishedThirteenToFifteen (type_of% (@problem_7_1_thirteen_to_fifteen)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem_7_1_thirteen_to_fifteen, emptyB, emptyB_fails_PublishedThirteenToFifteen⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaPublishedThirteenToFifteen.Law actual emptyB
    emptyB_fails_PublishedThirteenToFifteen
  dependence := dependence

def auditPublishedThirteenToFifteen : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@problem_7_1_thirteen_to_fifteen) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.problem_7_1_thirteen_to_fifteen.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum.familyPublishedThirteenToFifteen
  realizationSource := none
  generated := false
  arena := .source ⟨arenaPublishedThirteenToFifteen⟩
  objectArena := .source ⟨arenaPublishedThirteenToFifteen⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaPublishedThirteenToFifteen ⟨familyPublishedThirteenToFifteen⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "arg", "body", "arg", "arg", "fn", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaNaturalSixteenToSeventeen : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 28 ≤ s → s ≤ 81 → s < 3 ^ (n - 1) → t < 3 ^ n →
      16 ≤ min (t % 81) (81 - t % 81) → min (t % 81) (81 - t % 81) ≤ 17 →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - min (t % 81) (81 - t % 81) * (s - min (t % 81) (81 - t % 81)))

private theorem emptyB_fails_NaturalSixteenToSeventeen : ¬ arenaNaturalSixteenToSeventeen.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 5) (s := 28) (t := 16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 5 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card = 256 at hcount
  simp at hcount

def familyNaturalSixteenToSeventeen : Registration arenaNaturalSixteenToSeventeen (type_of% (@greatest_ordered_triple_count_sixteen_to_seventeen)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@greatest_ordered_triple_count_sixteen_to_seventeen, emptyB, emptyB_fails_NaturalSixteenToSeventeen⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaNaturalSixteenToSeventeen.Law actual emptyB
    emptyB_fails_NaturalSixteenToSeventeen
  dependence := dependence

def auditNaturalSixteenToSeventeen : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@greatest_ordered_triple_count_sixteen_to_seventeen) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.greatest_ordered_triple_count_sixteen_to_seventeen.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum.familyNaturalSixteenToSeventeen
  realizationSource := none
  generated := false
  arena := .source ⟨arenaNaturalSixteenToSeventeen⟩
  objectArena := .source ⟨arenaNaturalSixteenToSeventeen⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaNaturalSixteenToSeventeen ⟨familyNaturalSixteenToSeventeen⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "arg",
        "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaPublishedSixteenToSeventeen : Arena where
  signature := signature
  Law R := ∀ {n s t m r : ℕ}, 28 ≤ s → s ≤ 81 → s < 3 ^ n / 3 → t < 3 ^ n →
      t = m * 81 + r → 16 ≤ min r (81 - r) → min r (81 - r) ≤ 17 →
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81)))

private theorem emptyB_fails_PublishedSixteenToSeventeen : ¬ arenaPublishedSixteenToSeventeen.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 5) (s := 28) (t := 16) (m := 0) (r := 16)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change (((A ×ˢ ((∅ : Finset (Fin 5 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = 256 at hcount
  simp at hcount

def familyPublishedSixteenToSeventeen : Registration arenaPublishedSixteenToSeventeen (type_of% (@problem_7_1_sixteen_to_seventeen)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem_7_1_sixteen_to_seventeen, emptyB, emptyB_fails_PublishedSixteenToSeventeen⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaPublishedSixteenToSeventeen.Law actual emptyB
    emptyB_fails_PublishedSixteenToSeventeen
  dependence := dependence

def auditPublishedSixteenToSeventeen : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@problem_7_1_sixteen_to_seventeen) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.problem_7_1_sixteen_to_seventeen.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum.familyPublishedSixteenToSeventeen
  realizationSource := none
  generated := false
  arena := .source ⟨arenaPublishedSixteenToSeventeen⟩
  objectArena := .source ⟨arenaPublishedSixteenToSeventeen⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaPublishedSixteenToSeventeen ⟨familyPublishedSixteenToSeventeen⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "arg", "body", "arg", "arg", "fn", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaNaturalEighteenToNineteen : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 28 ≤ s → s ≤ 81 → s < 3 ^ (n - 1) → t < 3 ^ n →
      18 ≤ min (t % 81) (81 - t % 81) → min (t % 81) (81 - t % 81) ≤ 19 →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - min (t % 81) (81 - t % 81) * (s - min (t % 81) (81 - t % 81)))

private theorem emptyB_fails_NaturalEighteenToNineteen : ¬ arenaNaturalEighteenToNineteen.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 5) (s := 28) (t := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 5 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card = 324 at hcount
  simp at hcount

def familyNaturalEighteenToNineteen : Registration arenaNaturalEighteenToNineteen (type_of% (@greatest_ordered_triple_count_eighteen_to_nineteen)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@greatest_ordered_triple_count_eighteen_to_nineteen, emptyB, emptyB_fails_NaturalEighteenToNineteen⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaNaturalEighteenToNineteen.Law actual emptyB
    emptyB_fails_NaturalEighteenToNineteen
  dependence := dependence

def auditNaturalEighteenToNineteen : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@greatest_ordered_triple_count_eighteen_to_nineteen) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.greatest_ordered_triple_count_eighteen_to_nineteen.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum.familyNaturalEighteenToNineteen
  realizationSource := none
  generated := false
  arena := .source ⟨arenaNaturalEighteenToNineteen⟩
  objectArena := .source ⟨arenaNaturalEighteenToNineteen⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaNaturalEighteenToNineteen ⟨familyNaturalEighteenToNineteen⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "arg",
        "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaPublishedEighteenToNineteen : Arena where
  signature := signature
  Law R := ∀ {n s t m r : ℕ}, 28 ≤ s → s ≤ 81 → s < 3 ^ n / 3 → t < 3 ^ n →
      t = m * 81 + r → 18 ≤ min r (81 - r) → min r (81 - r) ≤ 19 →
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81)))

private theorem emptyB_fails_PublishedEighteenToNineteen : ¬ arenaPublishedEighteenToNineteen.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ := (h (n := 5) (s := 28) (t := 18) (m := 0) (r := 18)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  change (((A ×ˢ ((∅ : Finset (Fin 5 → ZMod 3)) ×ˢ ∅)).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = 324 at hcount
  simp at hcount

def familyPublishedEighteenToNineteen : Registration arenaPublishedEighteenToNineteen (type_of% (@problem_7_1_eighteen_to_nineteen)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@problem_7_1_eighteen_to_nineteen, emptyB, emptyB_fails_PublishedEighteenToNineteen⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaPublishedEighteenToNineteen.Law actual emptyB
    emptyB_fails_PublishedEighteenToNineteen
  dependence := dependence

def auditPublishedEighteenToNineteen : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@problem_7_1_eighteen_to_nineteen) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.problem_7_1_eighteen_to_nineteen.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum.familyPublishedEighteenToNineteen
  realizationSource := none
  generated := false
  arena := .source ⟨arenaPublishedEighteenToNineteen⟩
  objectArena := .source ⟨arenaPublishedEighteenToNineteen⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaPublishedEighteenToNineteen ⟨familyPublishedEighteenToNineteen⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "arg", "body", "arg", "arg", "fn", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum
