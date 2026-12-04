import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveMixedCertificate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveMixedCertificate

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.MixedMass
open private ValidRow from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveMixedCertificate

noncomputable section

namespace SectionsComplete

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  (Σ _a : ℕ, Σ _b : ℕ, ℕ) (fun _ => ℕ) (fun _ => List (Triple × ℕ))

def actual : Realization signature :=
  realize signature (fun _ p T => sections (p.1 + p.2.1 + p.2.2) T) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {a b c T : ℕ}
      (_hab : a ≤ b) (_hbc : b ≤ c) (_hc : c ≤ 27)
      (_hd : c-a ≤ 24) (_hP : sectionsCost (a,b,c) (c-a) ≤ T),
      ((a,b,c),c-a) ∈ R.readout () ⟨a,b,c⟩ T

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 0 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact List.not_mem_nil bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨0,0,1⟩, 0, 4, ?_⟩
  change sections 1 0 ≠ sections 1 4
  decide +kernel

def family : Registration arena (type_of% (@sections_complete)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sections_complete, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sections_complete) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.MixedMass.sections_complete.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveMixedCertificate.SectionsComplete.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p T => sections (p.1 + p.2.1 + p.2.2) T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveMixedCertificate
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms SectionsComplete.family
#print axioms SectionsComplete.registration

end SectionsComplete

namespace OnlyPattern

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => Triple × Triple × Triple × Triple) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ ds => isExceptional ds) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {m u v : ℕ} {a b c d : Triple}
      (_hm : m ≤ 40) (_huv : u ≤ v) (_hv : v ≤ 40) (_hspread : 81-m-u ≤ 24)
      (_hlo : le (lower (81-m,u,v)) (FourSum a b c d) = true)
      (_hbudget : sum (FourSum a b c d) ≤ 96)
      (_ha : AdmitsDirection (81-m,u,v) (FourSum a b c d) a)
      (_hb : AdmitsDirection (81-m,u,v) (FourSum a b c d) b)
      (_hc : AdmitsDirection (81-m,u,v) (FourSum a b c d) c)
      (_hd : AdmitsDirection (81-m,u,v) (FourSum a b c d) d),
      (81-m,u,v) = (42,18,18) ∧ FourSum a b c d = (39,27,27) ∧
        R.readout () () (a,b,c,d) = true

private theorem admits_hi : AdmitsDirection (42,18,18) (39,27,27) (21,0,0) := by
  refine ⟨(6,9,27), (6,6,6), (6,6,6), ?_⟩
  unfold ValidRow
  decide +kernel

private theorem admits_lo : AdmitsDirection (42,18,18) (39,27,27) (6,9,9) := by
  refine ⟨(12,12,18), (0,9,9), (0,9,9), ?_⟩
  unfold ValidRow
  decide +kernel

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 39 18 18 (21,0,0) (6,9,9) (6,9,9) (6,9,9)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    admits_hi admits_lo admits_lo admits_lo
  exact Bool.noConfusion bad.2.2

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), ((21,0,0),(6,9,9),(6,9,9),(6,9,9)), ((0,0,0),(0,0,0),(0,0,0),(0,0,0)), ?_⟩
  change isExceptional ((21,0,0),(6,9,9),(6,9,9),(6,9,9)) ≠
    isExceptional ((0,0,0),(0,0,0),(0,0,0),(0,0,0))
  decide +kernel

def family : Registration arena (type_of% (@only_pattern)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@only_pattern, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@only_pattern) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.MixedMass.only_pattern.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveMixedCertificate.OnlyPattern.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ds => isExceptional ds) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveMixedCertificate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms OnlyPattern.family
#print axioms OnlyPattern.registration

end OnlyPattern

namespace RankTwoSmall

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  (Σ _a : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p c => p2row p.1 p.2 c) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {a b c : ℕ} (_hab : a ≤ b) (_hbc : b ≤ c) (_hc : c ≤ 3),
      (a+b+c = 1 → 2 ≤ R.readout () ⟨a,b⟩ c) ∧
      (a+b+c = 4 → 4 ≤ p2row a b c)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := (@h 0 0 1 (by decide) (by decide) (by decide)).1 (by decide)
  exact (by decide : ¬ 2 ≤ 0) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨0,0⟩, 0, 1, ?_⟩
  change p2row 0 0 0 ≠ p2row 0 0 1
  decide +kernel

def family : Registration arena (type_of% (@rank_two_small)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_two_small, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_two_small) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.MixedMass.rank_two_small.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveMixedCertificate.RankTwoSmall.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p c => p2row p.1 p.2 c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveMixedCertificate
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms RankTwoSmall.family
#print axioms RankTwoSmall.registration

end RankTwoSmall

namespace SixPointSlice

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ a c => c-a) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {a b c : ℕ}
      (_hab : a ≤ b) (_hbc : b ≤ c) (_hsum : a+b+c = 6)
      (_hloss : R.readout () a c = 3),
      (a,b,c) = (0,3,3) ∨ (a,b,c) = (1,1,4)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 2 2 2 (by decide) (by decide) (by decide) rfl
  exact (by decide : ¬ (((2,2,2) : Triple) = (0,3,3) ∨ ((2,2,2) : Triple) = (1,1,4))) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨0, 0, 3, ?_⟩
  change (0 : ℕ) - 0 ≠ 3 - 0
  decide +kernel

def family : Registration arena (type_of% (@six_point_slice)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@six_point_slice, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@six_point_slice) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.MixedMass.six_point_slice.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveMixedCertificate.SixPointSlice.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a c => c-a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveMixedCertificate
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms SixPointSlice.family
#print axioms SixPointSlice.registration

end SixPointSlice

end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveMixedCertificate
