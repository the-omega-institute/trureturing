import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusMultiples
import D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRefutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The exact integer score at a positive radius multiple. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusMultiples

open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusMultiples
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open LeanInformationAudit
open private axisBit cover order complete asGroup axisGroups grouped_change_count
  paired_star_grouped_best paired_star_real_score_of_groups
  from D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRefutation

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Option ℤ) (fun _ => Option ℤ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {k m h : ℕ} (M : Finset (Finset (Fin k))) (rows : Fin (m+1) → ↥M)
    (_ : Function.Surjective rows) (a b : ↥(groups M)) (_ : a ≠ b)
    (_ : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (p : ℤ) (_ : groupedBest M (2*h) rows = some p)
    (_ : IsGreatest (realScores M (2*h) rows) ((p : ℝ) + 2))
    (n : ℕ) (_ : 0 < n),
    T.readout () () (groupedBest M (2*(n*h)) rows) (some ((n : ℤ)*(p+2)-2*(n%2 : ℕ))) ∧
    IsGreatest (realScores M (2*(n*h)) rows) ((n : ℝ)*((p : ℝ)+2))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have measured : ∀ i : Fin 8, i ≠ 1 → i ≠ 5 → (changes axisBit i).card ≤ 2 := by
    decide +kernel
  have bound (g : ↥(groups cover)) (ha : g ≠ asGroup 1) (hb : g ≠ asGroup 5) :
      (changes (groupMember order) g).card ≤ 2 := by
    obtain ⟨i, rfl⟩ := axisGroups.surjective g
    change (changes (groupMember order) (asGroup i)).card ≤ 2
    rw [grouped_change_count]
    exact measured i (fun h => ha (congrArg asGroup h)) (fun h => hb (congrArg asGroup h))
  have ne : asGroup 1 ≠ asGroup 5 := by
    intro h
    exact (by decide : (1 : Fin 8) ≠ 5) (axisGroups.injective h)
  have optimal : IsGreatest (realScores cover (2*1) order) (((0 : ℤ) : ℝ) + 2) := by
    simpa using paired_star_real_score_of_groups
  exact (law (h := 1) cover order complete (asGroup 1) (asGroup 5) ne
    bound 0 paired_star_grouped_best optimal 1 (by decide)).1

def family : Registration arena (type_of% @grouped_gap_at_radius_multiples) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@grouped_gap_at_radius_multiples, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro _
    refine ⟨(), none, some 0, ?_⟩
    intro h
    have bad : some (0 : ℤ) = none := Eq.mp (congrFun h none) rfl
    exact Option.some_ne_none _ bad

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@grouped_gap_at_radius_multiples) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusMultiples.grouped_gap_at_radius_multiples
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusMultiples.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusMultiples
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusMultiples
