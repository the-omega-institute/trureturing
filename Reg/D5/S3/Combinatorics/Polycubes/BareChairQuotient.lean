import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Polycubes.BareChairQuotient

/-! Source-bound audits for the bare chair block quotient and its fiber cardinality. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.BareChairQuotient

open _root_.BareChair
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev Point := ℤ × ℤ × ℤ
private abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature ℕ
  (fun _ => Point) (fun _ => Point)

private def actual : Realization signature :=
  realize signature (fun _ => blockQuotient) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => (-1, 0, 0)) (fun e => nomatch e)

private theorem quotient_separates (r : Unit) :
    ∃ (h : ℕ) (p q : Point), actual.readout r h p ≠ actual.readout r h q := by
  cases r
  refine ⟨1, (0, 0, 0), (1, 0, 0), ?_⟩
  decide

namespace Membership

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (h : ℕ), 0 < h → ∀ (p : Point), cell h p ↔ cell 1 (R.readout () h p)

private theorem erased_fails : ¬ arena.Law erased := by
  intro valid
  have inside : cell 1 ((0, 0, 0) : Point) := by unfold cell; decide
  have outside : ¬ cell 1 ((-1, 0, 0) : Point) := by unfold cell; decide
  exact outside ((valid 1 (by decide) (0, 0, 0)).mp inside)

def family : Registration arena (type_of% blockQuotient_mem) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨blockQuotient_mem, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := quotient_separates

noncomputable def audit :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      blockQuotient_mem (Realization signature) Unit Unit where
  unitName := `BareChair.blockQuotient_mem.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.BareChairQuotient.Membership.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => blockQuotient) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.BareChairQuotient
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Membership

namespace Fiber

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (h : ℕ), 0 < h → ∀ (q : Point), cell 1 q →
    Nat.card {p // cell h p ∧ R.readout () h p = q} = h ^ 3

private theorem erased_fails : ¬ arena.Law erased := by
  intro valid
  have inside : cell 1 ((0, 0, 0) : Point) := by unfold cell; decide
  have cardinal := valid 1 (by decide) (0, 0, 0) inside
  let : IsEmpty {p : Point // cell 1 p ∧ erased.readout () 1 p = (0, 0, 0)} :=
    ⟨fun p => (by decide : ¬ ((-1, 0, 0) : Point) = (0, 0, 0)) p.property.2⟩
  rw [Nat.card_of_isEmpty] at cardinal
  exact Nat.zero_ne_one cardinal

def family : Registration arena (type_of% blockQuotient_fiber_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨blockQuotient_fiber_card, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := quotient_separates

noncomputable def audit :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      blockQuotient_fiber_card (Realization signature) Unit Unit where
  unitName := `BareChair.blockQuotient_fiber_card.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.BareChairQuotient.Fiber.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => blockQuotient) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.BareChairQuotient
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Fiber

namespace Recovery

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (h : ℕ), 0 < h →
    (Nat.card {p : Point // cell h p} = 7 * h ^ 3) ∧
      ∀ q : Point, cell 1 q ↔ ∃ p, cell h p ∧ R.readout () h p = q

private theorem erased_fails : ¬ arena.Law erased := by
  intro valid
  have inside : cell 1 ((0, 0, 0) : Point) := by unfold cell; decide
  obtain ⟨p, _, he⟩ := ((valid 1 (by decide)).2 (0, 0, 0)).mp inside
  exact (by decide : ¬ ((-1, 0, 0) : Point) = (0, 0, 0)) he

def family : Registration arena (type_of% blockQuotient_recovery) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨blockQuotient_recovery, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := quotient_separates

noncomputable def audit :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      blockQuotient_recovery (Realization signature) Unit Unit where
  unitName := `BareChair.blockQuotient_recovery.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.BareChairQuotient.Recovery.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => blockQuotient) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.BareChairQuotient
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Recovery

end Reg.D5.S3.Combinatorics.Polycubes.BareChairQuotient
