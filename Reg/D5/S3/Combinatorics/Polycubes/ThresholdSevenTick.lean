import D5.S3.Combinatorics.Polycubes.ThresholdSevenTick
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.Polycubes.ThresholdSevenCommonAxes
import Reg.Support.SingleDependentReadout

/-! The exact grouped floor readout through radius plus seven axes. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdSevenTick

open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open GroupedFillTick IntervalGroupedScore IntervalRowFiber IntervalThresholdObstruction
open MembershipParityFill
open _root_.D5.S3.Combinatorics.Polycubes.ThresholdSevenTick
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
    (_ : 3 ≤ r) (_ : r % 2 = 1) (_ : k ≤ r + 7),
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

def groupedFloorFamily : Registration arena (type_of% @threshold_equal_floored_tick_through_seven) where
  actual := equalityReadout
  bridge := Iff.rfl
  variation := ⟨@threshold_equal_floored_tick_through_seven, emptyReadout, rejects_empty_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_empty_readout
  dependence := by
    intro _
    refine ⟨(), none, some 0, ?_⟩
    intro eq
    have impossible : some (0 : ℕ) = none := Eq.mp (congrFun eq none) rfl
    exact Option.some_ne_none _ impossible

def groupedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@threshold_equal_floored_tick_through_seven) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdSevenTick.threshold_equal_floored_tick_through_seven
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdSevenTick.groupedFloorFamily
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
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdSevenTick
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

namespace Exclusion

open Finset IntervalThresholdObstruction ThresholdPairCarriers ThresholdPairOptima

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Finset (Fin n)) (fun _ => ℕ)

private def actualReadout : Realization signature :=
  realize signature (fun _ _ indices => indices.card) (fun e => nomatch e)

private def relaxedReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {k n r : ℕ} (w : Fin k → ℕ) (q target : ℕ)
    (rows : Fin (n + 1) → Finset (Fin k))
    (_ : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    (_ : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T)
    (_ : k ≤ r + 7) (_ : 3 ≤ r) (_ : r % 2 = 1)
    (_ : ∃ A B C D, oppositeParityPairsAtCost (r := r) w q target A B C D), False

private theorem observation_matches_source
    (T : Realization signature)
    (observe : ∀ (n : ℕ) (indices : Finset (Fin n)), T.readout () n indices = indices.card) :
    arena.Law T ↔ (type_of% @seven_axis_exclusion) := by
  simp only [observe]

private theorem rejects_relaxed_readout : ¬ arena.Law relaxedReadout := by
  intro law
  obtain ⟨w,q,target,n,rows,complete,minimum,optima⟩ :=
    ThresholdSevenCommonAxes.relaxed_seven_axis_optima
  exact law (r := 3) w q target rows complete (fun _ => Nat.zero_le _) minimum
    (by decide) (by decide) (by decide) optima

def columnChanges : Registration arena (type_of% @seven_axis_exclusion) where
  actual := actualReadout
  bridge := (observation_matches_source actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(observation_matches_source actualReadout (fun _ _ => rfl)).mpr
    (@seven_axis_exclusion), relaxedReadout, rejects_relaxed_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_relaxed_readout
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def changeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@seven_axis_exclusion) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdSevenTick.seven_axis_exclusion
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdSevenTick.Exclusion.columnChanges
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨columnChanges⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ indices => indices.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdSevenTick
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "domain",
        "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Exclusion

end
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdSevenTick
