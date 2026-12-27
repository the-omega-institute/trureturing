import D5.S3.Combinatorics.Polycubes.ThresholdTwelveTick
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The exact grouped floor readout through radius plus twelve axes. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdTwelveTick

open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open GroupedFillTick IntervalGroupedScore IntervalRowFiber IntervalThresholdObstruction
open MembershipParityFill
open _root_.D5.S3.Combinatorics.Polycubes.ThresholdTwelveTick
open LeanInformationAudit

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Option ℕ) (fun _ => Option ℕ → Prop)

private def equalityReadout : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def emptyReadout : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {k m r : ℕ} (w : Fin k → ℕ) (q D : ℕ)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M)
    (_ : Function.Surjective rows) (_ : ∀ S, S ∈ M ↔ minimalWinner w q S)
    (_ : ∀ g, (changes (groupMember rows) g).card ≤ 2)
    (_ : 3 ≤ r) (_ : r % 2 = 1) (_ : k ≤ r + 12),
    ∃ s : ℝ, IsGreatest (realScores M r rows) s ∧
      T.readout () () (rectangleTick D r M rows)
        (some (⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + s) / 2⌋.toNat))

private theorem rejects_empty_readout : ¬ arena.Law emptyReadout := by
  classical
  intro law
  let weights : Fin 0 → ℕ := Fin.elim0
  let cover : Finset (Finset (Fin 0)) := {∅}
  let rows : Fin 1 → ↥cover := fun _ => ⟨∅, by simp [cover]⟩
  have complete : Function.Surjective rows := by
    intro S
    exact ⟨0, Subtype.ext (Finset.mem_singleton.mp S.property).symm⟩
  have minimal (S : Finset (Fin 0)) : S ∈ cover ↔ minimalWinner weights 0 S := by
    have empty : S = ∅ := by
      ext axis
      exact Fin.elim0 axis
    rw [empty]
    simp [cover, minimalWinner, winning]
  have bound (g : ↥(groups cover)) : (changes (groupMember rows) g).card ≤ 2 :=
    (Finset.card_le_univ _).trans (by simp)
  obtain ⟨_, _, impossible⟩ := law (r := 3) weights 0 0 rows complete minimal bound
    (by decide) (by decide) (by decide)
  exact impossible

def groupedFloorFamily : Registration arena (type_of% @threshold_equal_floored_tick_through_twelve) where
  actual := equalityReadout
  bridge := Iff.rfl
  variation := ⟨@threshold_equal_floored_tick_through_twelve, emptyReadout, rejects_empty_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_empty_readout
  dependence := by
    intro _
    refine ⟨(), none, some 0, ?_⟩
    intro eq
    have impossible : some (0 : ℕ) = none := Eq.mp (congrFun eq none) rfl
    exact Option.some_ne_none _ impossible

def groupedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@threshold_equal_floored_tick_through_twelve) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdTwelveTick.threshold_equal_floored_tick_through_twelve
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdTwelveTick.groupedFloorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨groupedFloorFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdTwelveTick
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdTwelveTick
