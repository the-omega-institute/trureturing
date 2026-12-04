import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues (topSpread)
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance25.Wrapped (crossPairs outsidePerShift totalPairs)
open private affineCheck breakpointCheck scoreTarget from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore


namespace PartitionMassLeCost

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  ℕ (fun _ => List ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ c xs => partitionCost c xs) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {c : ℕ} (_hlo : 14 ≤ c) (_hhi : c ≤ 25) (xs : List ℕ)
    (_hx : ∀ z ∈ xs, z ≤ 40), xs.sum ≤ R.readout () c xs

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 14 (by decide) (by decide) [1] (by simp)
  exact (by decide : ¬ (1 ≤ 0)) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨14, [], [1], ?_⟩
  change partitionCost 14 [] ≠ partitionCost 14 [1]
  decide +kernel

def family : Registration arena (type_of% (@partition_mass_le_cost)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@partition_mass_le_cost, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@partition_mass_le_cost) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped.partition_mass_le_cost.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore.PartitionMassLeCost.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ c xs => partitionCost c xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PartitionMassLeCost

namespace WrappedCasesComplete

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  ℕ (fun _ => List ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ c xs => partitionCost c xs) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 97) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {c : ℕ} (_hlo : 14 ≤ c) (_hhi : c ≤ 25) (a b : List ℕ),
    (a, b) ∈ wrappedCases c ↔
      (∀ z ∈ a, 0 < z ∧ z ≤ 40) ∧ (∀ z ∈ b, 0 < z ∧ z ≤ 40) ∧
      a.Pairwise (fun x y => y ≤ x) ∧ b.Pairwise (fun x y => y ≤ x) ∧
      a.sum = 55 + b.sum ∧ R.readout () c a + partitionCost c b ≤ 4 * c ∧
      topSpread a + topSpread b ≤ 25

private abbrev sample : List ℕ := [20, 18, 17]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hmem : (sample, []) ∈ wrappedCases 24 :=
    (wrappedCases_complete (by decide) (by decide) sample []).2
      ⟨by simp [sample], by simp, by decide, by simp, by decide,
        by decide +kernel, by decide +kernel⟩
  have bad := ((@h 24 (by decide) (by decide) sample []).1 hmem).2.2.2.2.2.1
  exact (by decide : ¬ (97 ≤ 96)) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨24, [], [1], ?_⟩
  change partitionCost 24 [] ≠ partitionCost 24 [1]
  decide +kernel

def family : Registration arena (type_of% (@wrappedCases_complete)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@wrappedCases_complete, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wrappedCases_complete) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped.wrappedCases_complete.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore.WrappedCasesComplete.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ c xs => partitionCost c xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg",
        "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WrappedCasesComplete

namespace HorizontalCapBound

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  (Σ _c : ℕ, Σ _a : List ℕ, List ℕ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p h => horizontalCap h p.1 p.2.1 p.2.2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 3136) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (h c : ℕ) (a b : List ℕ),
    R.readout () ⟨c, a, b⟩ h + crossPairs a b ≤ totalPairs a b

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h 0 14 [] []
  exact (by decide : ¬ (3136 ≤ 0)) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨24, [20, 18, 17], []⟩, 4, 5, ?_⟩
  change horizontalCap 4 24 [20, 18, 17] [] ≠ horizontalCap 5 24 [20, 18, 17] []
  decide +kernel

def family : Registration arena (type_of% (@horizontalCap_add_crossPairs_le_totalPairs)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@horizontalCap_add_crossPairs_le_totalPairs, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@horizontalCap_add_crossPairs_le_totalPairs) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped.horizontalCap_add_crossPairs_le_totalPairs.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore.HorizontalCapBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p h => horizontalCap h p.1 p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore
    definition := none
    coordinates := #[1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HorizontalCapBound

namespace BreakpointCheckSound

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  (Σ _c : ℕ, Σ _a : List ℕ, List ℕ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p h => horizontalCap h p.1 p.2.1 p.2.2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 3136) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {c h k : ℕ} {a b : List ℕ} (_hx : breakpointCheck c a b h k = true),
    R.readout () ⟨c, a, b⟩ h + min (k * outsidePerShift c a b) (crossPairs a b) ≤
      scoreTarget a b h k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 14 0 0 [] [] (by decide +kernel)
  exact (by decide : ¬ (3136 ≤ 676)) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨24, [20, 18, 17], []⟩, 4, 5, ?_⟩
  change horizontalCap 4 24 [20, 18, 17] [] ≠ horizontalCap 5 24 [20, 18, 17] []
  decide +kernel

def family : Registration arena (type_of% (@breakpointCheck_sound)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@breakpointCheck_sound, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@breakpointCheck_sound) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped.breakpointCheck_sound.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore.BreakpointCheckSound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p h => horizontalCap h p.1 p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BreakpointCheckSound

namespace AffineCheckSound

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  (Σ _c : ℕ, Σ _a : List ℕ, List ℕ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p h => horizontalCap h p.1 p.2.1 p.2.2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 3136) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {c h k : ℕ} {a b : List ℕ}
    (_hu : 0 < outsidePerShift c a b)
    (_hdu : a.sum + b.sum - 26 ≤ outsidePerShift c a b) (_hh : 1 ≤ h)
    (_hcheck : affineCheck c a b = true),
    R.readout () ⟨c, a, b⟩ h + min (k * outsidePerShift c a b) (crossPairs a b) ≤
      scoreTarget a b h k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 0 1 1 [3, 3, 3] [] (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel)
  exact (by decide : ¬ (3145 ≤ 676)) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨24, [20, 18, 17], []⟩, 4, 5, ?_⟩
  change horizontalCap 4 24 [20, 18, 17] [] ≠ horizontalCap 5 24 [20, 18, 17] []
  decide +kernel

def family : Registration arena (type_of% (@affineCheck_sound)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affineCheck_sound, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affineCheck_sound) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped.affineCheck_sound.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore.AffineCheckSound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p h => horizontalCap h p.1 p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AffineCheckSound

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore
