import D5.S3.Combinatorics.Polycubes.IntervalGroupedScore
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Exact comparison between the grouped evaluator and the two residue optima. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.IntervalGroupedScore

open _root_.D5.S3.Combinatorics.Polycubes.GroupedFillTick
open _root_.D5.S3.Combinatorics.Polycubes.IntervalGroupedScore
open _root_.D5.S3.Combinatorics.Polycubes.IntervalRowFiber
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Option ℤ) (fun _ => Option ℤ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ a b => a = b) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k m : ℕ} (cover : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m + 1) → ↥cover) (_ : Function.Surjective rows)
    (_ : ∀ g, (changes (groupMember rows) g).card ≤ 2),
    ∃ s₀ s₁ : ℤ, IsGreatest (residueValues cover r rows 0) (s₀ : ℝ) ∧
      IsGreatest (residueValues cover r rows 1) (s₁ : ℝ) ∧
      R.readout () () (groupedBest cover r rows) (some (max s₀ s₁)) ∧
      ((∀ i, (rowOffset cover r (fun j => (rows j).val) i -
          rowOffset cover r (fun j => (rows j).val) 0) % 4 = 0) →
        (if rootResidue cover r rows = 0 then s₁ + 2 = s₀ else s₀ + 2 = s₁) ∧
        IsGreatest (realScores cover r rows) (↑(max s₀ s₁) : ℝ))

private theorem reject_false : ¬ arena.Law rejected := by
  intro law
  let cover : Finset (Finset (Fin 0)) := {∅}
  let rows : Fin 1 → ↥cover := fun _ => ⟨∅, by simp [cover]⟩
  have complete : Function.Surjective rows := by
    intro row
    exact ⟨0, Subtype.ext (Finset.mem_singleton.mp row.property).symm⟩
  have bound (g : ↥(groups cover)) : (changes (groupMember rows) g).card ≤ 2 := by
    exact (Finset.card_le_univ _).trans (by simp)
  obtain ⟨_, _, _, _, impossible, _⟩ := law cover 0 rows complete bound
  exact impossible

def family : Registration arena (type_of% @grouped_best_eq_residue_max) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@grouped_best_eq_residue_max, rejected, reject_false⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_false
  dependence := by
    intro _
    refine ⟨(), none, some 0, ?_⟩
    intro same
    have impossible : some (0 : ℤ) = none := Eq.mp (congrFun same none) rfl
    exact Option.some_ne_none _ impossible

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@grouped_best_eq_residue_max) (Realization signature) Unit Unit where
  unitName :=
    Lean.Name.str `D5.S3.Combinatorics.Polycubes.IntervalGroupedScore.grouped_best_eq_residue_max
      "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.IntervalGroupedScore.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a b => a = b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.IntervalGroupedScore
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Polycubes.IntervalGroupedScore
