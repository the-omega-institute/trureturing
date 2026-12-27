import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionGap
import D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRefutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The row threshold readout of a half-grid certificate with forced midpoint counts. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionGap

open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionGap
open _root_.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRefutation
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open LeanInformationAudit
open private axisBit cover order complete asGroup axisGroups grouped_change_count
  paired_star_grouped_best paired_star_real_score_of_groups
  from D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRefutation

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (_ : Function.Surjective rows)
    (a b : ↥(groups M)) (_ : a ≠ b)
    (_ : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (_ : r % 2 = 0) (p : ℤ) (_ : groupedBest M r rows = some p)
    (s : ℝ) (_ : s ∈ realScores M r rows) (_ : (p : ℝ) + 2 ≤ s),
    (∀ (x : ↥(groups M) → ℝ),
      (∀ g, 0 ≤ x g ∧ x g ≤ (groupCapacity r g : ℝ)) →
      (∀ i, s ≤ originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val)) x i) →
      (∃ u : ℤ, 2 * x a = 2 * (u : ℝ) + 1) ∧
      (∃ v : ℤ, 2 * x b = 2 * (v : ℝ) + 1)) ∧
    (∃ z : ↥(groups M) → ℤ,
      (∀ g, 0 ≤ z g ∧ z g ≤ 2 * groupCapacity r g) ∧
      ∀ i, T.readout () () s
        (originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val))
          (fun g => (z g : ℝ) / 2) i))

private theorem paired_star_regular_changes :
    ∀ g, g ≠ asGroup 1 → g ≠ asGroup 5 → (changes (groupMember order) g).card ≤ 2 := by
  have measured : ∀ i : Fin 8, i ≠ 1 → i ≠ 5 → (changes axisBit i).card ≤ 2 := by
    decide +kernel
  intro g ha hb
  obtain ⟨i, rfl⟩ := axisGroups.surjective g
  change (changes (groupMember order) (asGroup i)).card ≤ 2
  rw [grouped_change_count]
  exact measured i (fun h => ha (congrArg asGroup h)) (fun h => hb (congrArg asGroup h))

private theorem paired_star_distinct : asGroup 1 ≠ asGroup 5 := by
  intro h
  exact (by decide : (1 : Fin 8) ≠ 5) (axisGroups.injective h)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, _, impossible⟩ := law (r := 2) cover order complete (asGroup 1) (asGroup 5) paired_star_distinct
    paired_star_regular_changes (by decide) 0 paired_star_grouped_best 2 paired_star_real_score_of_groups.1 (by norm_num)
  exact impossible 0

def family : Registration arena (type_of% @midpoints_and_half_grid_of_two_point_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@midpoints_and_half_grid_of_two_point_gap, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro h
    have bad : (1 : ℝ) ≤ 0 := (congrFun h 0).mp le_rfl
    exact (not_le.mpr zero_lt_one) bad

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@midpoints_and_half_grid_of_two_point_gap) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionGap.midpoints_and_half_grid_of_two_point_gap
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionGap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def tightActual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private abbrev tightArena : Arena where
  signature := signature
  Law T := ∀ {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (_ : Function.Surjective rows)
    (a b : ↥(groups M)) (_ : a ≠ b)
    (_ : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (_ : r % 2 = 0) (p : ℤ) (_ : groupedBest M r rows = some p)
    (s : ℝ) (_ : (p : ℝ) + 2 ≤ s)
    (x : ↥(groups M) → ℝ) (_ : ∀ g, 0 ≤ x g ∧ x g ≤ (groupCapacity r g : ℝ))
    (_ : ∀ i, s ≤ originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val)) x i)
    (ea eb : Bool), ∃ i,
      groupMember rows i a = ea ∧ groupMember rows i b = eb ∧
        T.readout () ()
          (originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val)) x i) s

private theorem tight_rejected_law : ¬ tightArena.Law rejected := by
  intro law
  obtain ⟨x, hx, hrows⟩ := paired_star_real_score_of_groups.1
  obtain ⟨_, _, _, impossible⟩ := law (r := 2) cover order complete (asGroup 1) (asGroup 5)
    paired_star_distinct paired_star_regular_changes (by decide) 0 paired_star_grouped_best 2
    (by norm_num) x hx hrows false false
  exact impossible

def tightFamily : Registration tightArena (type_of% @tight_exception_rows) where
  actual := tightActual
  bridge := Iff.rfl
  variation := ⟨@tight_exception_rows, rejected, tight_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ tight_rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro equal
    have bad : (1 : ℝ) = 0 := Eq.mp (congrFun equal 0) rfl
    exact one_ne_zero bad

def tightAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tight_exception_rows) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionGap.tight_exception_rows "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionGap.tightFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tightArena⟩
  objectArena := .source ⟨tightArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source tightArena ⟨tightFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "arg", "arg",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionGap
