import D5.S3.Quantum.Analysis.NullConeGravity.MarkedAcousticCurvature
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.MarkedAcousticCurvature
open Filter LeanInformationAudit
open scoped Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.MarkedAcousticCurvature

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ → ℝ → ℝ → ℝ × ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ nu => curvatureChart nu) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ _ _ => (0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let readout : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ := R.readout () ()
    ∀ nu sound : ℝ, 1 / 2 < nu → 0 < sound →
      ∀ (expansion v p : ℝ → ℝ) (t : ℝ),
        HasDerivAt expansion (-nu * expansion t ^ 2) t →
        HasDerivAt v (p t) t →
        HasDerivAt p (-(markedFrequency nu sound (expansion t)) * v t) t →
        let chart := readout nu sound (expansion t)
        let x := fun time => (readout nu sound (expansion time) (v time) (p time)).1
        let q := fun time => (readout nu sound (expansion time) (v time) (p time)).2
        (∀ v₀ p₀ v₁ p₁ : ℝ, (chart v₀ p₀).1 * (chart v₁ p₁).2 -
          (chart v₁ p₁).1 * (chart v₀ p₀).2 = v₀ * p₁ - v₁ * p₀) ∧
        HasDerivAt x (q t) t ∧
        HasDerivAt q (-(curvatureFrequency nu sound (expansion t)) * x t) t

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let expansion : ℝ → ℝ := fun τ => 2 + (-4) * τ
  have hExpansion : HasDerivAt expansion (-(1 : ℝ) * expansion 0 ^ 2) 0 := by
    convert HasDerivAt.const_add 2
      (HasDerivAt.const_mul (-4) (hasDerivAt_id (0 : ℝ))) using 1 <;>
      first | rfl | norm_num [expansion]
  have hPosition : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const _ _
  have hMomentum : HasDerivAt (fun _ : ℝ => (0 : ℝ))
      (-(markedFrequency 1 1 (expansion 0)) * 0) 0 := by
    simpa only [mul_zero] using hPosition
  have hdet := (law 1 1 (by norm_num) (by norm_num) expansion
    (fun _ => 0) (fun _ => 0) 0 hExpansion hPosition hMomentum).1 1 0 0 1
  change (0 : ℝ) * 0 - 0 * 0 = 1 * 1 - 0 * 0 at hdet
  norm_num at hdet

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, (3 / 2), ?_⟩
  intro hs
  have h := congrArg (fun f : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ => (f 1 2 0 1).1) hs
  change (curvatureChart 1 1 2 0 1).1 = (curvatureChart (3 / 2) 1 2 0 1).1 at h
  norm_num only [curvatureChart, mul_zero, zero_add, mul_one] at h
  have h' : -(Real.sqrt 9)⁻¹ = -(Real.sqrt 21)⁻¹ := by
    convert h using 2
  have hRoot : Real.sqrt 9 = Real.sqrt 21 := inv_injective (neg_injective h')
  have hSq := congrArg (fun x : ℝ => x ^ 2) hRoot
  change (Real.sqrt 9) ^ 2 = (Real.sqrt 21) ^ 2 at hSq
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hSq
  norm_num at hSq

def source : Registration arena (type_of% @marked_acoustic_curvature) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@marked_acoustic_curvature, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@marked_acoustic_curvature) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.NullConeGravity.MarkedAcousticCurvature.marked_acoustic_curvature.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.MarkedAcousticCurvature.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ nu => curvatureChart nu) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.MarkedAcousticCurvature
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

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.MarkedAcousticCurvature
