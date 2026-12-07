import D5.S3.Quantum.Analysis.NullConeGravity.TwoQuadraticWickCost
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Registration for the uncertainty law in the two-quadratic Wick cost. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.TwoQuadraticWickCost
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.TwoQuadraticWickCost

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x => TwoClockWickCost.compatible 2 x) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let law : ℝ → ℝ → ℝ → Prop := R.readout () ()
    ∀ (c g u v : ℝ), 0 < c → 0 < g → 0 < u → 0 < v →
      (∀ (x y z : ℝ), law x y z →
        minimum c g u v ≤ cost c g u v x y z ∧
        (cost c g u v x y z = minimum c g u v ↔ optimal g u v x y z)) ∧
      (∃ x y z : ℝ, law x y z ∧ cost c g u v x y z = minimum c g u v) ∧
      (minimum c g u v = 0 ↔ u = v)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hbound := ((h 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    0 0 0 trivial).1
  norm_num [minimum, cost] at hbound
  have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hsqrt] at hbound

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 0, ?_⟩
  intro heq
  have hlaw : TwoClockWickCost.compatible 2 1 1 0 = TwoClockWickCost.compatible 2 0 1 0 :=
    congrFun (congrFun heq 1) 0
  have hone : TwoClockWickCost.compatible 2 1 1 0 := by
    norm_num [TwoClockWickCost.compatible]
  have hbad := (hlaw.mp hone).2.2
  norm_num at hbad

def source : Registration arena (type_of% @two_quadratic_cost) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_quadratic_cost, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_quadratic_cost) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``two_quadratic_cost "__information_unit"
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
  readout := some (realize signature (fun _ _ x => TwoClockWickCost.compatible 2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.TwoQuadraticWickCost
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

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.TwoQuadraticWickCost
