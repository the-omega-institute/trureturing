import D5.S3.Combinatorics.Polycubes.GroupedFivePatternRounding
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The real score threshold relative to the grid optimum on at most five patterns. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedFivePatternRounding

open Finset
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedFivePatternRounding
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open LeanInformationAudit

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x < y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law V := ∀ {k m r : ℕ} (M : Finset (Finset (Fin k)))
    (_ : ∀ S ∈ M, ∀ T ∈ M, S ⊆ T → S = T)
    (rows : Fin (m + 1) → ↥M) (_ : Function.Surjective rows)
    (_ : (groups M).card ≤ 5)
    (a b : ↥(groups M)) (_ : a ≠ b)
    (_ : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (_ : r % 2 = 0) (p : ℤ) (_ : groupedBest M r rows = some p)
    (s : ℝ) (_ : s ∈ realScores M r rows), V.readout () () s ((p : ℝ) + 2)

private def winningRow : Finset (Fin 2) := {0}
private def cover : Finset (Finset (Fin 2)) := {winningRow}
private def order (_ : Fin 1) : ↥cover := ⟨winningRow, by decide⟩

private def memberGroup (i : Fin 2) : ↥(groups cover) :=
  ⟨mask cover i, mem_image_of_mem _ (mem_univ i)⟩

private theorem rejects_empty_readout : ¬ arena.Law rejected := by
  intro law
  have antichain (S : Finset (Fin 2)) (hS : S ∈ cover)
      (T : Finset (Fin 2)) (hT : T ∈ cover) : S ⊆ T → S = T :=
    fun _ => (mem_singleton.mp hS).trans (mem_singleton.mp hT).symm
  have complete : Function.Surjective order := by
    intro S
    exact ⟨0, Subtype.ext (mem_singleton.mp S.property).symm⟩
  have bound (g : ↥(groups cover)) : (changes (groupMember order) g).card ≤ 2 :=
    (card_le_univ _).trans (by simp)
  have reachable : (0 : ℝ) ∈ realScores cover 0 order := by
    refine ⟨fun _ => 0, fun g => ⟨le_rfl, ?_⟩, fun i => ?_⟩
    · unfold groupCapacity
      positivity
    · simp [originalRows, rowOffset, low]
  exact law (r := 0) cover antichain order complete (by decide +kernel)
    (memberGroup 0) (memberGroup 1) (by decide +kernel) (fun g _ _ => bound g)
    (by decide) 0 (by decide +kernel) 0 reachable

def scoreBoundFamily : Registration arena (type_of% @real_lt_grid_add_two_of_at_most_five_patterns) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@real_lt_grid_add_two_of_at_most_five_patterns, rejected, rejects_empty_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_empty_readout
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro equal
    have h : (1 : ℝ) < 1 := Eq.mp (congrFun equal 1) (by norm_num : (0 : ℝ) < 1)
    exact (lt_irrefl _ h)

def scoreBoundAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@real_lt_grid_add_two_of_at_most_five_patterns) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedFivePatternRounding.real_lt_grid_add_two_of_at_most_five_patterns
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedFivePatternRounding.scoreBoundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨scoreBoundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x < y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedFivePatternRounding
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[ "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn" ]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.GroupedFivePatternRounding
