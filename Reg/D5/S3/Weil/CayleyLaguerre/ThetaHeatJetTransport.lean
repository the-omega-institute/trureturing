import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.CayleyLaguerre.ThetaHeatJetTransport
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Weil.CayleyLaguerre.ThetaHeatJetTransport

open MeasureTheory Complex
open scoped Topology
open _root_.D5.S3.Weil.CayleyLaguerre.ThetaHeatJetTransport
open _root_.D5.S3.Zeros.Jensen.NormalizedJensenDegreeLowering
open _root_.D5.S3.Zeros.Jensen.SourceThetaMomentBounds
open _root_.D5.S3.Analytic.Fourier.XiThetaTransform
open _root_.D5.S3.Zeros.CompletedZeta
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open private heatIntegrand from D5.S3.Weil.CayleyLaguerre.ThetaHeatJetTransport

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ × ℂ × ℂ) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ _ p => thetaHeatMoment p.1 p.2.1 p.2.2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ (k : ℕ) (τ z : ℂ), Integrable (heatIntegrand k τ z) ∧
      HasDerivAt (fun w => R.readout () () (k, w, z))
        (R.readout () () (k + 2, τ, z)) τ ∧
      HasDerivAt (fun w => R.readout () () (k, τ, w))
        (Complex.I * R.readout () () (k + 1, τ, z)) z) ∧
    (∀ z : ℂ, R.readout () () (0, 0, z) = xiReading ((1 / 2 : ℂ) + Complex.I * z)) ∧
    (∀ τ z : ℂ, deriv (fun w => R.readout () () (0, w, z)) τ =
      -deriv (deriv (fun w => R.readout () () (0, τ, w))) z)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h.2.1 0
  change (0 : ℂ) = xiReading ((1 / 2 : ℂ) + Complex.I * 0) at hz
  simp only [mul_zero, add_zero] at hz
  have hr := congrArg Complex.re hz
  have hp := source_theta_normalized.2.1
  simp only [Complex.zero_re] at hr
  linarith

private theorem second_moment_nonzero : thetaHeatMoment 2 0 0 ≠ 0 := by
  have he : heatIntegrand 2 0 0 = fun x : ℝ => ((x ^ 2 * sourceThetaKernel x : ℝ) : ℂ) := by
    funext x
    simp only [heatIntegrand, zero_mul, mul_zero, add_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_mul, Complex.ofReal_pow]
  rw [thetaHeatMoment, he, integral_complex_ofReal]
  exact_mod_cast (source_theta_raw_moments 1).2.ne'

def family : Registration arena (type_of% actual_theta_heat_jet_transport) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_theta_heat_jet_transport, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    have hn : ∃ w : ℂ, thetaHeatMoment 0 w 0 ≠ thetaHeatMoment 0 0 0 := by
      by_contra h
      have he : (fun w : ℂ => thetaHeatMoment 0 w 0) = fun _ => thetaHeatMoment 0 0 0 := by
        funext w
        exact not_ne_iff.mp (not_exists.mp h w)
      have hd := (actual_theta_heat_jet_transport.1 0 0 0).2.1
      rw [he] at hd
      exact second_moment_nonzero (hd.unique (hasDerivAt_const (0 : ℂ) (thetaHeatMoment 0 0 0)))
    obtain ⟨w, hw⟩ := hn
    exact ⟨(), (0, w, 0), (0, 0, 0), hw⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_theta_heat_jet_transport) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.CayleyLaguerre.ThetaHeatJetTransport.actual_theta_heat_jet_transport.__information_unit
  realizationName := `Reg.D5.S3.Weil.CayleyLaguerre.ThetaHeatJetTransport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end
end Reg.D5.S3.Weil.CayleyLaguerre.ThetaHeatJetTransport
