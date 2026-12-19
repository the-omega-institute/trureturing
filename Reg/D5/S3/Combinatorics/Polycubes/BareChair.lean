import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Polycubes.BareChair

namespace Reg.D5.S3.Combinatorics.Polycubes.BareChair

open _root_.BareChair
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev Point := ℤ × ℤ × ℤ

namespace Subdivision

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature ℤ
  (fun _ => Fin 8 × Point) (fun _ => Point)

def actual : Realization signature :=
  realize signature (fun _ s a => place s a.1 a.2) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => (-1, 0, 0)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (s : ℤ) (p : Point), cell (2 * s) p ↔
    ∃! a : Fin 8 × Point, cell s a.2 ∧ R.readout () s a = p

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hzero : cell (2 * (1 : ℤ)) (0 : Point) := by unfold cell; decide
  obtain ⟨_, ⟨_, he⟩, _⟩ := (h 1 0).mp hzero
  have hx : (-1 : ℤ) = 0 := congrArg Prod.fst he
  omega

def family : Registration arena (type_of% subdivision) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨subdivision, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro _
    have hzero : cell (2 * (1 : ℤ)) (0 : Point) := by unfold cell; decide
    have hone : cell (2 * (1 : ℤ)) ((1, 0, 0) : Point) := by unfold cell; decide
    obtain ⟨a, ⟨_, ha⟩, _⟩ := (subdivision 1 0).mp hzero
    obtain ⟨b, ⟨_, hb⟩, _⟩ := (subdivision 1 (1, 0, 0)).mp hone
    refine ⟨1, a, b, ?_⟩
    change place 1 a.1 a.2 ≠ place 1 b.1 b.2
    rw [ha, hb]
    intro h
    have hx : (0 : ℤ) = 1 := congrArg Prod.fst h
    omega

noncomputable def audit :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      subdivision (Realization signature) Unit Unit where
  unitName := `BareChair.subdivision.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.BareChair.Subdivision.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ s a => place s a.1 a.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.BareChair
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev containmentArena : Arena where
  signature := signature
  Law R := ∀ (s : ℤ) (a : Fin 8 × Point),
    cell s a.2 → cell (2 * s) (R.readout () s a)

private theorem erased_leaves_parent : ¬ containmentArena.Law erased := by
  intro h
  have hc : cell 1 (0 : Point) := by unfold cell; decide
  have hp := h 1 (0, 0) hc
  have hx : 0 ≤ (-1 : ℤ) := hp.1.1
  omega

def containmentFamily : Registration containmentArena (type_of% child_contained) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨child_contained, erased, erased_leaves_parent⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_leaves_parent
  dependence := family.dependence

noncomputable def containmentAudit :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      child_contained (Realization signature) Unit Unit where
  unitName := `BareChair.child_contained.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.BareChair.Subdivision.containmentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨containmentArena⟩
  objectArena := .source ⟨containmentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source containmentArena ⟨containmentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ s a => place s a.1 a.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.BareChair
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Subdivision

namespace LatticeTiling

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Point × Point) (fun _ => Point)

def actual : Realization signature :=
  realize signature (fun _ _ a => a.1 + a.2) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ p : Point, ∃! a : Point × Point,
    a.1 ∈ shifts ∧ cell 1 a.2 ∧ R.readout () () a = p

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨_, ⟨_, _, he⟩, _⟩ := h (1, 0, 0)
  have hx : (0 : ℤ) = 1 := congrArg Prod.fst he
  omega

def family : Registration arena (type_of% lattice_tiling) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨lattice_tiling, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), (0, 0), (0, (1, 0, 0)), ?_⟩
    intro h
    have hx : (0 : ℤ) = 1 := congrArg Prod.fst h
    omega

noncomputable def audit :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      lattice_tiling (Realization signature) Unit Unit where
  unitName := `BareChair.lattice_tiling.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.BareChair.LatticeTiling.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a => a.1 + a.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.BareChair
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LatticeTiling

namespace Period

abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature Point
  (fun _ => Point) (fun _ => Point)

def actual : Realization signature :=
  realize signature (fun _ v t => t + v) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    let translate := fun v t : Point => R.readout () v t
    let covers := fun (p : Point) (a : Point × Point) =>
      a.1 ∈ shifts ∧ cell 1 a.2 ∧ a.1 + a.2 = p
    let preservesTiling := fun v : Point =>
      ∀ p a, covers p a →
        ∀ b, covers (p + v) b ↔ b = (translate v a.1, a.2)
    let preservesShifts := fun v : Point =>
      ∀ t, translate v t ∈ shifts ↔ t ∈ shifts
    (∀ v, preservesTiling v ↔ v ∈ shifts) ∧
      (∀ v, preservesShifts v ↔ v ∈ shifts) ∧
      (((7, 0, 0) : Point) ≠ 0 ∧
        preservesTiling (7, 0, 0) ∧ preservesShifts (7, 0, 0))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have origin : (0 : Point) ∈ shifts ∧ cell 1 (0 : Point) ∧ (0 : Point) + 0 = 0 :=
    ⟨shifts.zero_mem, by unfold cell; decide, rfl⟩
  have axial : ((7, 0, 0) : Point) ∈ shifts := rfl
  have he := (((h.1 (7, 0, 0)).mpr axial 0 (0, 0) origin (0, 0)).mpr rfl).2.2
  have hx := congrArg Prod.fst he
  change (0 : ℤ) = 7 at hx
  omega

def family : Registration arena (type_of% periods) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨periods, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro _
    refine ⟨0, 0, (1, 0, 0), ?_⟩
    intro h
    have hx : (0 : ℤ) = 1 := congrArg Prod.fst h
    omega

noncomputable def audit :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      periods (Realization signature) Unit Unit where
  unitName := `BareChair.periods.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.BareChair.Period.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ v t => t + v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.BareChair
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["value", "body", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Period
end Reg.D5.S3.Combinatorics.Polycubes.BareChair
