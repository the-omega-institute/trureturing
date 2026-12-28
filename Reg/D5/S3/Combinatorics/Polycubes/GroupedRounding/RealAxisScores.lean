import D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores

open _root_.D5.S3.Combinatorics.Polycubes.IntervalGroupedScore
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ s => s) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k m : ℕ} (M : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m + 1) → ↥M) (_ : Function.Surjective rows) (s : ℝ),
    s ∈ realScores M r rows ↔
      ∃ x : Fin k → ℝ, (∀ i, (↑(r % 2) : ℝ) ≤ x i ∧ x i ≤ (r : ℝ)) ∧
        ∀ S ∈ M, R.readout () () s ≤ signedAxisScore S x

private theorem reject_constant : ¬ arena.Law constantZero := by
  intro law
  let M : Finset (Finset (Fin 0)) := {∅}
  let rows : Fin 1 → ↥M := fun _ => ⟨∅, by simp [M]⟩
  have complete : Function.Surjective rows := by
    intro S
    exact ⟨0, Subtype.ext (Finset.mem_singleton.mp S.property).symm⟩
  have feasible := (law M 0 rows complete 1).mpr
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun S _ => by
      change (0 : ℝ) ≤ signedAxisScore S _
      simp [signedAxisScore]⟩
  obtain ⟨x, _, scores⟩ := (real_score_iff_axis_labels M 0 rows complete 1).mp feasible
  have impossible := scores ∅ (Finset.mem_singleton_self ∅)
  norm_num [signedAxisScore] at impossible

def thresholdFamily : Registration arena (type_of% @real_score_iff_axis_labels) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@real_score_iff_axis_labels, constantZero, reject_constant⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_constant
  dependence := fun _ => ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; norm_num⟩

def thresholdAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@real_score_iff_axis_labels) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores.real_score_iff_axis_labels
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores.thresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨thresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores
