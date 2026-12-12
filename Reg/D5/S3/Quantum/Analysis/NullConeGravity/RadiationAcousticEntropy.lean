import D5.S3.Quantum.Analysis.NullConeGravity.RadiationAcousticEntropy
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Source-bound registration for the acoustic entropy differential. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.RadiationAcousticEntropy

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.RadiationAcousticEntropy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature PrimitivePath (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p x => dualMomentum p x) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ p : PrimitivePath,
      let observe := R.readout () p
      ∀ x r u : ℝ,
        0 < p.density x →
        |p.velocity x| < 1 →
        HasDerivAt p.density (p.density x * r) x →
        HasDerivAt p.velocity ((1 - p.velocity x ^ 2) * u) x →
        let A := factor p x
        let v := p.velocity x
        let E' := deriv (energy p) x
        let J' := deriv (momentum p) x
        HasDerivAt (entropy p) (-A * (E' - v * J')) x ∧
        HasDerivAt (dualEnergy p) (A * (r / 4 - v * u)) x ∧
        HasDerivAt observe (A * (u - v * r / 4)) x ∧
        deriv (dualEnergy p) x * E' + deriv observe x * J' =
          A * p.density x * normalizedHessian v r u ∧
        ((r ≠ 0 ∨ u ≠ 0) → 0 < A * p.density x * normalizedHessian v r u) ∧
        (∀ sign : ℝ, (sign = 1 ∨ sign = -1) → 0 ≤ u →
          r = sign * (4 / Real.sqrt 3) * u →
          deriv observe x = A * (1 - sign * v / Real.sqrt 3) * u ∧
          0 ≤ deriv observe x)

private abbrev sample : PrimitivePath where
  density := fun _ => (1 : ℝ)
  velocity := id

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hρ : HasDerivAt sample.density (sample.density 0 * 0) 0 := by
    simpa [sample] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have hv : HasDerivAt sample.velocity ((1 - sample.velocity 0 ^ 2) * 1) 0 := by
    simpa [sample] using hasDerivAt_id (0 : ℝ)
  have hBad := (h sample 0 0 1 (by norm_num [sample]) (by norm_num [sample]) hρ hv).2.2.1
  change HasDerivAt (fun _ : ℝ => (0 : ℝ))
    (factor sample 0 * (1 - sample.velocity 0 * 0 / 4)) 0 at hBad
  have hZero := hBad.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  norm_num [factor, sample] at hZero

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨sample, 0, 1/2, ?_⟩
  change dualMomentum sample 0 ≠ dualMomentum sample (1/2)
  have hZero : dualMomentum sample 0 = 0 := by simp [dualMomentum, sample]
  rw [hZero]
  have hPos : 0 < dualMomentum sample (1/2) := by
    unfold dualMomentum factor
    exact mul_pos (mul_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (by norm_num [sample]) _))
      (Real.rpow_pos_of_pos (by norm_num [sample]) _)) (by norm_num [sample])
  exact hPos.ne

def source : Registration arena (type_of% @acoustic_entropy_differential) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨acoustic_entropy_differential, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@acoustic_entropy_differential) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.NullConeGravity.RadiationAcousticEntropy.acoustic_entropy_differential.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Analysis.NullConeGravity.RadiationAcousticEntropy.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => dualMomentum p x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.RadiationAcousticEntropy
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.NullConeGravity.RadiationAcousticEntropy
