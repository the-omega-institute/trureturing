import D5.S3.Quantum.Analysis.NullConeGravity.PulseStieltjes
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Source-equivalent registration for the conformal pulse potential. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.PulseStieltjes

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.PulseStieltjes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set MeasureTheory
open scoped Topology

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Pulse
    (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p s => potential p s) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ p : Pulse,
      let observe := R.readout () p
      ∀ a b : ℝ, 0 < a → a < b →
        (∀ s ∈ Icc a b, HasDerivAt p.profile (p.velocity s) s) →
        (∀ s ∈ Icc a b, HasDerivAt p.velocity (p.acceleration s) s) →
        ContinuousOn p.acceleration (Icc a b) →
        p.profile a = 0 → p.profile b = 0 → p.velocity a = 0 → p.velocity b = 0 →
        (∀ η : ℝ, b < η → ∀ m : ℤ, 1 ≤ m →
          (∫ s in a..b, observe s * (η - s) ^ (-m)) =
            (∫ s in a..b, p.profile s * stieltjesKernel η m s) ∧
          ((∀ s ∈ Icc a b, 0 ≤ p.profile s) →
            (∃ s ∈ Icc a b, 0 < p.profile s) →
            0 < ∫ s in a..b, observe s * (η - s) ^ (-m))) ∧
        (∀ n : ℤ, (∫ s in a..b, observe s * s ^ n) =
          ((n : ℝ) - 1) * ((n : ℝ) - 2) * ∫ s in a..b, p.profile s * s ^ (n - 2))

private abbrev sample : Pulse :=
  ⟨fun s => (s - 1) ^ 2 * (s - 2) ^ 2,
    fun s => 2 * (s - 1) * (s - 2) * (2 * s - 3),
    fun s => 12 * s ^ 2 - 36 * s + 26⟩

private theorem sample_velocity (s : ℝ) :
    HasDerivAt sample.profile (sample.velocity s) s := by
  have h₁ := ((hasDerivAt_id s).sub_const 1).pow 2
  have h₂ := ((hasDerivAt_id s).sub_const 2).pow 2
  convert h₁.mul h₂ using 1
  · rfl
  · simp [sample]
    ring

private theorem sample_acceleration (s : ℝ) :
    HasDerivAt sample.velocity (sample.acceleration s) s := by
  have h₁ := (((hasDerivAt_id s).sub_const 1).const_mul 2)
  have h₂ := (hasDerivAt_id s).sub_const 2
  have h₃ := ((hasDerivAt_id s).const_mul 2).sub_const 3
  convert (h₁.mul h₂).mul h₃ using 1
  · rfl
  · simp [sample]
    ring

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hacc : ContinuousOn sample.acceleration (Icc (1 : ℝ) 2) := by
    change ContinuousOn (fun s : ℝ => 12 * s ^ 2 - 36 * s + 26) _
    fun_prop
  have htest := (h sample 1 2 (by norm_num) (by norm_num)
    (fun s _ => sample_velocity s) (fun s _ => sample_acceleration s) hacc
    (by norm_num [sample]) (by norm_num [sample])
    (by norm_num [sample]) (by norm_num [sample])).1 3 (by norm_num) 1 (by norm_num)
  have hpos := htest.2 (fun s _ => mul_nonneg (sq_nonneg (s - 1)) (sq_nonneg (s - 2)))
    ⟨3 / 2, by norm_num, by norm_num [sample]⟩
  change 0 < ∫ s in (1 : ℝ)..2, (0 : ℝ) * (3 - s) ^ (-(1 : ℤ)) at hpos
  simp at hpos

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨sample, 1, 3 / 2, ?_⟩
  change potential sample 1 ≠ potential sample (3 / 2)
  norm_num [sample, potential]

def source : Registration arena (type_of% @pulse_stieltjes) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pulse_stieltjes, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pulse_stieltjes) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.PulseStieltjes.pulse_stieltjes.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.PulseStieltjes.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d t => potential d t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.PulseStieltjes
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
end Reg.D5.S3.Quantum.Analysis.NullConeGravity.PulseStieltjes
