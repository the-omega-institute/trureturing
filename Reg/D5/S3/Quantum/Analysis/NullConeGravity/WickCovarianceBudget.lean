import D5.S3.Quantum.Analysis.NullConeGravity.WickCovarianceBudget
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Registration for the actual finite covariance constraint and its erasure. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.WickCovarianceBudget
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.WickCovarianceBudget

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Finset ℕ)
    (fun _ => (ℕ → ℝ) → Covariance → Covariance → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ S => compatible S) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let law : Finset ℕ → (ℕ → ℝ) → Covariance → Covariance → Prop := R.readout () ()
    ∀ (S : Finset ℕ) (c : ℕ → ℝ), (∀ i ∈ S, 0 < c i) →
      (∀ (A V : Covariance) (m n : ℕ → ℝ), law S c A V →
        ((∑ i ∈ S, c i^2) ≤ cost S A V m n) ∧
        (cost S A V m n = (∑ i ∈ S, c i^2) ↔ optimal S c A V m n)) ∧
      law S c (balanced c) (balanced c) ∧
      cost S (balanced c) (balanced c) (fun _ => 0) (fun _ => 0) = ∑ i ∈ S, c i^2

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hbound := (h {0} (fun _ => 1) (by simp)).1
    (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) trivial
  norm_num [cost, quadratic] at hbound

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ∅, {0}, ?_⟩
  intro heq
  have hlaw : compatible ∅ (fun _ => 1) (fun _ _ => 0) (fun _ _ => 0) =
      compatible {0} (fun _ => 1) (fun _ _ => 0) (fun _ _ => 0) :=
    congrFun (congrFun (congrFun heq (fun _ => 1)) (fun _ _ => 0)) (fun _ _ => 0)
  have hempty : compatible ∅ (fun _ => 1) (fun _ _ => 0) (fun _ _ => 0) := by
    simp [compatible, quadratic]
  have hbad := (hlaw.mp hempty).2.2 0 (by simp)
  norm_num at hbad

def source : Registration arena (type_of% @wick_budget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@wick_budget, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wick_budget) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``wick_budget "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => compatible S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.WickCovarianceBudget
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.WickCovarianceBudget
