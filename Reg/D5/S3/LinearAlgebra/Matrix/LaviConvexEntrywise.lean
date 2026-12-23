import D5.S3.LinearAlgebra.Matrix.LaviConvexEntrywise
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

/-! Source-bound readouts for the Lavi §6.4 entrywise objectives. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace Reg.D5.S3.LinearAlgebra.Matrix.LaviConvexEntrywise

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LaviBlocks (blockMatrix fiberSize)
open _root_.LaviResult (exists_convex_entrywise_maximizer exists_power_sum_eq fiberObjective
  power_sum_le)
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

private abbrev powerSignature := signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def powerActual : Realization powerSignature :=
  realize powerSignature (fun _ p x => x ^ p) (fun e => nomatch e)

private def powerRejected : Realization powerSignature :=
  realize powerSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem powerDependence : ObservationalDependence powerSignature powerActual := by
  intro _
  refine ⟨2, 0, 1, ?_⟩
  change (0 : ℝ) ^ (2 : ℝ) ≠ (1 : ℝ) ^ (2 : ℝ)
  simpa only [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), Real.one_rpow]
    using (zero_ne_one : (0 : ℝ) ≠ 1)

namespace PowerBound

private def arena : Arena where
  signature := powerSignature
  Law R := ∀ {n r : ℕ} {p : ℝ} (_hrn : r ≤ n) (_hp : 2 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℝ) (_hA : A ∈ doublyStochastic ℝ (Fin n))
    (_hrank : A.rank ≤ r),
    (∑ i, ∑ j, R.readout () p (A i j)) ≤
      (r : ℝ) - 1 + ((n : ℝ) - (r : ℝ) + 1) ^ (2 - p)

private theorem rejected_law : ¬ arena.Law powerRejected := by
  intro law
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hA : A ∈ doublyStochastic ℝ (Fin 1) := (doublyStochastic ℝ (Fin 1)).one_mem
  have bad := law (n := 1) (r := 1) (p := 2) le_rfl le_rfl A hA (Matrix.rank_le_width A)
  norm_num [powerRejected, realize, Fin.sum_univ_one, Real.one_rpow, Real.rpow_zero] at bad

def family : Registration arena (type_of% (@power_sum_le)) where
  actual := powerActual
  bridge := Iff.rfl
  variation := ⟨@power_sum_le, powerRejected, rejected_law⟩
  sensitivity := sensitivity arena.Law powerActual powerRejected rejected_law
  dependence := powerDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@power_sum_le) (Realization powerSignature) Unit Unit where
  unitName := `LaviResult.power_sum_le.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.LaviConvexEntrywise.PowerBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize powerSignature (fun _ p x => x ^ p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.LaviConvexEntrywise
    definition := none
    coordinates := #[2]
    readouts := #[{
      -- Left operand of ≤, then both sum bodies. The base is the first power argument.
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PowerBound

namespace ConvexOptimum

private abbrev objectiveSignature := signature (ℝ → ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization objectiveSignature :=
  realize objectiveSignature (fun _ f x => f x) (fun e => nomatch e)

private def rejected : Realization objectiveSignature :=
  realize objectiveSignature (fun _ _ _ => 1) (fun e => nomatch e)

private def arena : Arena where
  signature := objectiveSignature
  Law R := ∀ {n r : ℕ} (_hr : 1 ≤ r) {f : ℝ → ℝ}
    (_hf : ConvexOn ℝ (Set.Icc 0 1) f),
    ∃ c : Fin n → Fin r,
      (∀ d : Fin n → Fin r, fiberObjective f d ≤ fiberObjective f c) ∧
      blockMatrix c ∈ doublyStochastic ℝ (Fin n) ∧
      (blockMatrix c).rank ≤ r ∧
      (∑ i, ∑ j, R.readout () f (blockMatrix c i j)) = fiberObjective f c ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, A ∈ doublyStochastic ℝ (Fin n) → A.rank ≤ r →
        (∑ i, ∑ j, f (A i j)) ≤ fiberObjective f c

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hf : ConvexOn ℝ (Set.Icc 0 1) (fun _ : ℝ => (0 : ℝ)) :=
    convexOn_const 0 (convex_Icc (0 : ℝ) 1)
  obtain ⟨_, _, _, _, bad, _⟩ := law (n := 1) (r := 1) le_rfl hf
  norm_num [rejected, realize, Fin.sum_univ_one, fiberObjective] at bad

private theorem dependence : ObservationalDependence objectiveSignature actual := by
  intro _
  refine ⟨id, 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  exact zero_ne_one

def family : Registration arena (type_of% (@exists_convex_entrywise_maximizer)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_convex_entrywise_maximizer, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_convex_entrywise_maximizer) (Realization objectiveSignature) Unit Unit where
  unitName := `LaviResult.exists_convex_entrywise_maximizer.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.LaviConvexEntrywise.ConvexOptimum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize objectiveSignature (fun _ f x => f x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.LaviConvexEntrywise
    definition := none
    coordinates := #[3]
    readouts := #[{
      -- Under the labeling witness, select f in the block objective equality.
      path := #["body", "body", "body", "body", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg", "fn", "arg", "arg", "body", "arg", "body", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ConvexOptimum

namespace PowerAttainment

private def arena : Arena where
  signature := powerSignature
  Law R := ∀ {n r : ℕ} {p : ℝ} (_hr : 1 ≤ r) (_hrn : r ≤ n) (_hp : p ≠ 0 ∨ r = 1),
    ∃ (c : Fin n → Fin r) (large : Fin r),
      fiberSize c large = n - r + 1 ∧
      (∀ b : Fin r, b ≠ large → fiberSize c b = 1) ∧
      blockMatrix c ∈ doublyStochastic ℝ (Fin n) ∧
      (blockMatrix c).rank ≤ r ∧
      (∑ i, ∑ j, R.readout () p (blockMatrix c i j)) =
        (r : ℝ) - 1 + ((n : ℝ) - (r : ℝ) + 1) ^ (2 - p)

private theorem rejected_law : ¬ arena.Law powerRejected := by
  intro law
  obtain ⟨_, _, _, _, _, _, bad⟩ :=
    law (n := 1) (r := 1) (p := 2) le_rfl le_rfl (Or.inl (by norm_num))
  norm_num [powerRejected, realize, Fin.sum_univ_one, Real.one_rpow, Real.rpow_zero] at bad

def family : Registration arena (type_of% (@exists_power_sum_eq)) where
  actual := powerActual
  bridge := Iff.rfl
  variation := ⟨@exists_power_sum_eq, powerRejected, rejected_law⟩
  sensitivity := sensitivity arena.Law powerActual powerRejected rejected_law
  dependence := powerDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_power_sum_eq) (Realization powerSignature) Unit Unit where
  unitName := `LaviResult.exists_power_sum_eq.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.LaviConvexEntrywise.PowerAttainment.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize powerSignature (fun _ p x => x ^ p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.LaviConvexEntrywise
    definition := none
    coordinates := #[2]
    readouts := #[{
      -- Under both witnesses, select the power inside the final objective equality.
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "fn", "arg", "arg", "body", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PowerAttainment

end

end Reg.D5.S3.LinearAlgebra.Matrix.LaviConvexEntrywise
