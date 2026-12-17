import D5.S3.Analytic.Fourier.PhaseSampling
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology

namespace Reg.D5.S3.Analytic.Fourier.PhaseSampling

open _root_.D5.S3.Analytic.Fourier.PhaseSampling
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (ℕ → ℝ) (fun _ => ℝ) (fun _ => ℕ → ℂ)

private def actual : Realization signature :=
  realize signature (fun _ time frequency => phaseSamples time frequency) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {time : ℕ → ℝ}, ¬ BddAbove (range fun n => |time n|) →
    volume {x : ℝ | ∃ c : ℂ, Tendsto (R.readout () time x) atTop (𝓝 c)} = 0

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hlarge : ¬ BddAbove (range fun n : ℕ => |(n : ℝ)|) := by
    intro hb
    obtain ⟨bound, hb⟩ := hb
    obtain ⟨n, hn⟩ := exists_nat_gt bound
    have hb' := hb (show |(n : ℝ)| ∈ range (fun n : ℕ => |(n : ℝ)|) from ⟨n, rfl⟩)
    exact (not_le_of_gt hn) (by simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hb')
  have h := law hlarge
  have hsub : Icc (0 : ℝ) 1 ⊆ {x : ℝ | ∃ c : ℂ, Tendsto (erased.readout () (fun n => (n : ℝ)) x)
      atTop (𝓝 c)} :=
    fun _ _ => ⟨1, tendsto_const_nhds⟩
  have hle := measure_mono (μ := volume) hsub
  rw [h] at hle
  norm_num [Real.volume_Icc] at hle

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(fun _ => 1), 0, 1 / 2, ?_⟩
  change phaseSamples (fun _ => 1) 0 ≠ phaseSamples (fun _ => 1) (1 / 2)
  intro h
  have hzero : phaseSamples (fun _ => 1) 0 0 = 1 := by simp [phaseSamples]
  have hhalf : phaseSamples (fun _ => 1) (1 / 2) 0 = (Circle.exp Real.pi : ℂ) := by
    unfold phaseSamples
    have harg : (1 / 2 : ℝ) * 1 = 1 / 2 := by ring
    rw [harg, Real.fourierChar_apply']
    congr 2
    ring
  exact Circle.exp_pi_ne_one (Circle.coe_inj.mp (hhalf.symm.trans ((congrFun h 0).symm.trans hzero)))

def source : Registration arena (type_of% @volume_phase_convergence_eq_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@volume_phase_convergence_eq_zero, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@volume_phase_convergence_eq_zero) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Fourier.PhaseSampling.convergenceUnit
  realizationName := `Reg.D5.S3.Analytic.Fourier.PhaseSampling.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ time x => phaseSamples time x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.PhaseSampling
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "arg", "body", "arg", "body", "fn", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Fourier.PhaseSampling
