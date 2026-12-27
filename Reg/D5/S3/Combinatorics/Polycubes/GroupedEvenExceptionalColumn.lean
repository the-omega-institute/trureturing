import D5.S3.Combinatorics.Polycubes.GroupedEvenExceptionalColumn
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The grouped floor readout when at most one occupied group violates the two-change bound at even radius. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedEvenExceptionalColumn

open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open GroupedFillTick IntervalGroupedScore IntervalRowFiber
open MembershipParityFill
open _root_.D5.S3.Combinatorics.Polycubes.GroupedEvenExceptionalColumn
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
  Law T := ∀ {k m r : ℕ} (D : ℕ)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (_ : Function.Surjective rows)
    (_ : ∀ g h, 2 < (changes (groupMember rows) g).card →
      2 < (changes (groupMember rows) h).card → g = h)
    (_ : r % 2 = 0),
    ∃ s : ℝ, IsGreatest (realScores M r rows) s ∧
      T.readout () () (rectangleTick D r M rows)
        (some (⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + s) / 2⌋.toNat))

private theorem rejects_empty_readout : ¬ arena.Law emptyReadout := by
  classical
  intro law
  let cover : Finset (Finset (Fin 0)) := {∅}
  let rows : Fin 1 → ↥cover := fun _ => ⟨∅, by simp [cover]⟩
  have complete : Function.Surjective rows := by
    intro S
    exact ⟨0, Subtype.ext (Finset.mem_singleton.mp S.property).symm⟩
  have bound (g : ↥(groups cover)) : (changes (groupMember rows) g).card ≤ 2 :=
    (Finset.card_le_univ _).trans (by simp)
  have exceptional (g h : ↥(groups cover))
      (bad : 2 < (changes (groupMember rows) g).card) :
      2 < (changes (groupMember rows) h).card → g = h :=
    (not_lt_of_ge (bound g) bad).elim
  obtain ⟨_, _, impossible⟩ := law (r := 2) 0 cover rows complete exceptional (by decide)
  exact impossible

def groupedFloorFamily : Registration arena (type_of% @grouped_even_tick_with_at_most_one_exception) where
  actual := equalityReadout
  bridge := Iff.rfl
  variation := ⟨@grouped_even_tick_with_at_most_one_exception, emptyReadout, rejects_empty_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_empty_readout
  dependence := by
    intro _
    refine ⟨(), none, some 0, ?_⟩
    intro eq
    have impossible : some (0 : ℕ) = none := Eq.mp (congrFun eq none) rfl
    exact Option.some_ne_none _ impossible

def groupedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@grouped_even_tick_with_at_most_one_exception) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedEvenExceptionalColumn.grouped_even_tick_with_at_most_one_exception
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedEvenExceptionalColumn.groupedFloorFamily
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
    owner := `D5.S3.Combinatorics.Polycubes.GroupedEvenExceptionalColumn
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.GroupedEvenExceptionalColumn
