import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRows
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedCertificate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRows

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

namespace rankThree_complete

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => Slice) (fun _ => Nat)

def actual : Realization signature :=
  realize signature (fun _ _ a => a.mass) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 28) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {a b c : Slice}
    (_ha : a ∈ rankTwo) (_hb : b ∈ rankTwo) (_hc : c ∈ rankTwo)
    (_hba : below b a = true) (_hcb : below c b = true),
    ⟨a.bits ||| (b.bits <<< 9) ||| (c.bits <<< 18),
      R.readout () () a+b.mass+c.mass,
      a.dx+b.dx+c.dx, a.dy+b.dy+c.dy, a.mass-c.mass⟩ ∈ rankThree

private abbrev zeroSlice : Slice := ⟨0, 0, 0, 0, 0⟩

private theorem zero_mem : zeroSlice ∈ rankTwo :=
  rankTwo_complete (a := 0) (b := 0) (c := 0) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem mass_bound : rankThree.all (fun s => decide (s.mass ≤ 27)) = true := by
  decide +kernel

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hm := @h zeroSlice zeroSlice zeroSlice zero_mem zero_mem zero_mem rfl rfl
  have hbound := List.all_eq_true.mp mass_bound _ hm
  have : (28 : Nat) ≤ 27 := of_decide_eq_true hbound
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), zeroSlice, ⟨1, 1, 1, 1, 0⟩, by decide +kernel +revert⟩

def family : Registration arena (type_of% (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.rankThree_complete)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rankThree_complete, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.rankThree_complete) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.rankThree_complete.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRows.rankThree_complete.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a => a.mass) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRows
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "fn", "fn", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end rankThree_complete

namespace sections_complete

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Nat) (fun _ => Nat) (fun _ => List (Triple × Nat))

def actual : Realization signature :=
  realize signature (fun _ T n => sections n T) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {a b c T : Nat}
    (_hab : a ≤ b) (_hbc : b ≤ c) (_hc : c ≤ 27)
    (_hd : c-a ≤ 25) (_hP : sectionsCost (a,b,c) (c-a) ≤ T),
    ((a,b,c),c-a) ∈ R.readout () T (a+b+c)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hm := @h 0 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact List.not_mem_nil hm

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨0, 0, 1, by decide +kernel +revert⟩

def family : Registration arena (type_of% (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.sections_complete)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sections_complete, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.sections_complete) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.sections_complete.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRows.sections_complete.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ T n => sections n T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRows
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end sections_complete

namespace sortFour_of_ordered

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : Nat, Σ _ : Nat, Nat) (fun _ => Nat) (fun _ => Nat × Nat × Nat × Nat)

def actual : Realization signature :=
  realize signature (fun _ p d => sortFour p.1 p.2.1 p.2.2 d) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => (1, 1, 1, 1)) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {a b c d : Nat} (_hab : a ≤ b) (_hbc : b ≤ c) (_hcd : c ≤ d),
    R.readout () ⟨a, b, c⟩ d = (a,b,c,d)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := @h 0 0 0 0 (by decide) (by decide) (by decide)
  exact (by decide : (1 : Nat) ≠ 0) (congrArg Prod.fst hzero)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨⟨0, 0, 0⟩, 0, 1, by decide +kernel +revert⟩

def family : Registration arena (type_of% (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.sortFour_of_ordered)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sortFour_of_ordered, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.sortFour_of_ordered) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.sortFour_of_ordered.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRows.sortFour_of_ordered.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p d => sortFour p.1 p.2.1 p.2.2 d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRows
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end sortFour_of_ordered

namespace not_nested_of_minority_profile


abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => Profile) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ p => id (decide (p ∈ minorityProfiles))) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {p : Profile} (_h : R.readout () () p = true), ¬ NestedProfile p

private theorem zero_nested : NestedProfile (0, 0, 0, 0, 0) := by
  let z : Slice := ⟨0, 0, 0, 0, 0⟩
  have hz : z ∈ rankTwo :=
    rankTwo_complete (a := 0) (b := 0) (c := 0) (by decide) (by decide) (by decide)
  have hbelow : below z z = true := by decide +kernel
  have hz' : z ∈ rankThree := by
    simpa [z] using rankThree_complete hz hz hz hbelow hbelow
  exact ⟨z, z, z, hz', hz', hz', by decide, by decide, by decide, hbelow, hbelow, rfl⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (@h (0, 0, 0, 0, 0) rfl) zero_nested

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), (16, 1, 9, 9, 9), (0, 0, 0, 0, 0), by decide +kernel +revert⟩

def family : Registration arena (type_of% (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.not_nested_of_minority_profile)) where
  actual := actual
  bridge := by simp only [arena, actual, realize, id_eq, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, id_eq, decide_eq_true_eq]
    using @D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.not_nested_of_minority_profile, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.not_nested_of_minority_profile) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.not_nested_of_minority_profile.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRows.not_nested_of_minority_profile.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => id (decide (p ∈ minorityProfiles))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRows
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end not_nested_of_minority_profile

namespace minority_profile_from_certificate

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => Profile) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ p => id (decide (p ∈ minorityProfiles))) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (_checked : ∀ m < 41, (occupancies m).all checkSize = true)
    {m u v : Nat} {a b c d : Triple}
    (_hm : m ≤ 40) (_huv : u ≤ v) (_hv : v ≤ 40) (_hspread : 81-m-u ≤ 25)
    (_hlo : le (lower (81-m,u,v)) (FourSum a b c d) = true)
    (_hbudget : sum (FourSum a b c d) ≤ 100)
    (_ha : AdmitsDirection (81-m,u,v) (FourSum a b c d) a)
    (_hb : AdmitsDirection (81-m,u,v) (FourSum a b c d) b)
    (_hc : AdmitsDirection (81-m,u,v) (FourSum a b c d) c)
    (_hd : AdmitsDirection (81-m,u,v) (FourSum a b c d) d),
    R.readout () () (minorityProfile u a b c d) = true

private theorem checked (m : Nat) (hm : m < 41) :
    (occupancies m).all checkSize = true :=
  List.all_eq_true.mp checked_rows m (List.mem_range.mpr hm)

private theorem first_direction : AdmitsDirection (41, 16, 16) (40, 28, 28) (22, 1, 1) := by
  refine ⟨(5, 9, 27), (5, 5, 6), (5, 5, 6), ?_⟩
  unfold ValidRow
  decide +kernel

private theorem middle_direction : AdmitsDirection (41, 16, 16) (40, 28, 28) (7, 9, 9) := by
  refine ⟨(9, 16, 16), (0, 7, 9), (0, 7, 9), ?_⟩
  unfold ValidRow
  decide +kernel

private theorem last_direction : AdmitsDirection (41, 16, 16) (40, 28, 28) (4, 9, 9) := by
  refine ⟨(11, 15, 15), (0, 7, 9), (0, 7, 9), ?_⟩
  unfold ValidRow
  decide +kernel

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.noConfusion (@h checked 40 16 16 (22, 1, 1) (7, 9, 9) (7, 9, 9) (4, 9, 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    first_direction middle_direction middle_direction last_direction)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), (16, 1, 9, 9, 9), (0, 0, 0, 0, 0), by decide +kernel +revert⟩

def family : Registration arena (type_of% (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.minority_profile_from_certificate)) where
  actual := actual
  bridge := by simp only [arena, actual, realize, id_eq, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, id_eq, decide_eq_true_eq]
    using @D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.minority_profile_from_certificate, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.minority_profile_from_certificate) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed.minority_profile_from_certificate.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRows.minority_profile_from_certificate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => id (decide (p ∈ minorityProfiles))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRows
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end minority_profile_from_certificate

end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRows
