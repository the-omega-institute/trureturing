import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.Rotations.TwoAxisTrotterResonance

/-! Source-bound observation of the cross-product norm in the resonant coefficient. -/

noncomputable section

open Filter LeanInformationAudit NormedSpace
open scoped Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Rotations.QuaternionOperatorNorm
open _root_.D5.S3.Geometry.Rotations.TwoAxisTrotterResonance

namespace Reg.D5.S3.Geometry.Rotations.TwoAxisTrotterResonance

abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Space) (fun _ => ℝ)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ (a b : Space) (m : ℕ), 0 < m → ‖a + b‖ = 2 * Real.pi * m →
    generator a b ≠ 0 →
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 *
      ‖(exp ((n : ℝ)⁻¹ • generator a) * exp ((n : ℝ)⁻¹ • generator b)) ^ n -
        exp (generator (a + b))‖) atTop
      (𝓝 (O.readout () () (generator a b) ^ 2 / (24 * ‖a + b‖)))

def actual : Realization signature :=
  realize signature (fun _ _ x => ‖x‖) (fun e => nomatch e)

def bad : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def a : Space := WithLp.toLp 2 ![2 * Real.pi, 1, 0]
private def b : Space := WithLp.toLp 2 ![0, -1, 0]

private theorem bad_fails : ¬ arena.Law bad := by
  intro h
  have hr : ‖a + b‖ = 2 * Real.pi * (1 : ℕ) := by
    have hs := EuclideanSpace.real_norm_sq_eq (a + b)
    rw [Fin.sum_univ_three] at hs
    norm_num [a, b] at hs ⊢
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hs
  have hc' : generator a b = WithLp.toLp 2 ![0, 0, -(2 * Real.pi)] := by
    change WithLp.toLp 2 (crossProduct a.ofLp b.ofLp) = _
    rw [cross_apply]
    norm_num [a, b]
  have hc : generator a b ≠ 0 := by
    intro he
    rw [hc'] at he
    have hh := congrArg (fun x : Space => x 2) he
    change -(2 * Real.pi) = 0 at hh
    linarith [Real.pi_pos]
  have hbad := h a b 1 (by decide) hr hc
  change Tendsto _ atTop (𝓝 ((0 : ℝ) ^ 2 / (24 * ‖a + b‖))) at hbad
  have he := tendsto_nhds_unique
    (tendsto_resonant_trotter_error a b 1 (by decide) hr hc) hbad
  rw [show (0 : ℝ) ^ 2 / (24 * ‖a + b‖) = 0 by simp] at he
  have hpos : 0 < ‖generator a b‖ ^ 2 / (24 * ‖a + b‖) := by
    refine div_pos (pow_pos (norm_pos_iff.mpr hc) _) (mul_pos (by norm_num) ?_)
    rw [hr]
    positivity
  exact hpos.ne' he

def family : Registration arena (type_of% (@tendsto_resonant_trotter_error)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨tendsto_resonant_trotter_error, bad, bad_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ bad_fails
  dependence := by
    intro _
    refine ⟨(), WithLp.toLp 2 ![1, 0, 0], 0, ?_⟩
    change ‖(WithLp.toLp 2 ![1, 0, 0] : Space)‖ ≠ ‖(0 : Space)‖
    norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_three]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tendsto_resonant_trotter_error) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Rotations.TwoAxisTrotterResonance.tendsto_resonant_trotter_error.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Rotations.TwoAxisTrotterResonance.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => ‖x‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.TwoAxisTrotterResonance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Rotations.TwoAxisTrotterResonance
