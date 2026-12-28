import D5.S3.Combinatorics.Polycubes.GroupedRounding.RealGeneratingSubcover
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.RealGeneratingSubcover

open _root_.D5.S3.Combinatorics.Polycubes.IntervalGroupedScore
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.RealGeneratingSubcover
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ r => r) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k m n : ℕ} (M N : Finset (Finset (Fin k))) (r : ℕ)
    (rowsM : Fin (m + 1) → ↥M) (rowsN : Fin (n + 1) → ↥N)
    (_ : Function.Surjective rowsM) (_ : Function.Surjective rowsN)
    (_ : N ⊆ M) (_ : ∀ S ∈ M, ∃ T ∈ N, T ⊆ S),
    realScores M r rowsM = realScores N (R.readout () () r) rowsN

private theorem reject_constant : ¬ arena.Law constantZero := by
  intro law
  let M : Finset (Finset (Fin 1)) := {Finset.univ}
  let rows : Fin 1 → ↥M := fun _ => ⟨Finset.univ, by simp [M]⟩
  have complete : Function.Surjective rows := by
    intro S
    exact ⟨0, Subtype.ext (Finset.mem_singleton.mp S.property).symm⟩
  have feasible : (1 : ℝ) ∈ realScores M 1 rows := by
    apply (real_score_iff_axis_labels M 1 rows complete 1).mpr
    refine ⟨fun _ => 1, fun _ => by norm_num, fun S member => ?_⟩
    have eq : S = Finset.univ := Finset.mem_singleton.mp member
    simp [eq, signedAxisScore]
  have falselyEqual : realScores M 1 rows = realScores M 0 rows :=
    law M M 1 rows rows complete complete (fun _ h => h) fun S member =>
      ⟨S, member, fun _ h => h⟩
  obtain ⟨x, bounds, scores⟩ := (real_score_iff_axis_labels M 0 rows complete 1).mp
    (falselyEqual ▸ feasible)
  have zero (i : Fin 1) : x i = 0 := by
    simpa using le_antisymm (bounds i).2 (by simpa using (bounds i).1)
  have impossible := scores Finset.univ (Finset.mem_singleton_self Finset.univ)
  norm_num [signedAxisScore, zero] at impossible

def radiusFamily : Registration arena (type_of% @real_scores_generating_subcover) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@real_scores_generating_subcover, constantZero, reject_constant⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_constant
  dependence := fun _ => ⟨(), 0, 1, by change (0 : ℕ) ≠ 1; decide⟩

def radiusAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@real_scores_generating_subcover) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedRounding.RealGeneratingSubcover.real_scores_generating_subcover
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.RealGeneratingSubcover.radiusFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨radiusFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.RealGeneratingSubcover
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.RealGeneratingSubcover
