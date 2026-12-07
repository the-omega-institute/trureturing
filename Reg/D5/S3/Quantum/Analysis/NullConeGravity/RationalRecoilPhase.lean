import D5.S3.Quantum.Analysis.NullConeGravity.RationalRecoilPhase
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.RationalRecoilPhase
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.RationalRecoilPhase

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℤ) (fun _ => ℤ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ m => phaseDistance m) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ p q : ℤ, 0 < q → IsCoprime p q →
    let sample : ℤ → ℤ → ℝ := R.readout () ()
    let maximum := if p % 2 = q % 2 then 2 else 2 * Real.cos (Real.pi / (2 * (q : ℝ)))
    (∀ n : ℤ, sample (p * (2 * n + 1)) q ≤ maximum) ∧
      ∃ n : ℤ, sample (p * (2 * n + 1)) q = maximum

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hcop : IsCoprime (1 : ℤ) 1 := ⟨1, 0, by norm_num⟩
  obtain ⟨n, hn⟩ := (law 1 1 (by norm_num) hcop).2
  change (0 : ℝ) = 2 at hn
  norm_num at hn

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro same
  have h : phaseDistance 0 1 = phaseDistance 1 1 := congrFun same 1
  have h0 : phaseDistance 0 1 = 0 := by norm_num [phaseDistance]
  have h1 : phaseDistance 1 1 = 2 := by
    unfold phaseDistance
    push_cast
    simp only [Int.cast_one, mul_one, div_one, mul_comm Complex.I, Complex.exp_pi_mul_I]
    norm_num
  rw [h0, h1] at h
  norm_num at h

def source : Registration arena (type_of% @phase_distance_max) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@phase_distance_max, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@phase_distance_max) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.NullConeGravity.RationalRecoilPhase.phase_distance_max.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.RationalRecoilPhase.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => phaseDistance m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.RationalRecoilPhase
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.RationalRecoilPhase
