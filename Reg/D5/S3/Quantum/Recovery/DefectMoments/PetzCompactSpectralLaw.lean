import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Recovery.DefectMoments.PetzCompactSpectralLaw

/-! Source-bound escape audits for PetzCompactSpectralLaw. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u v

open Matrix MeasureTheory RHLinalg Set
open scoped ComplexOrder ENNReal MatrixOrder Matrix.Norms.L2Operator CompactlySupported Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

namespace Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactSpectralLaw

open _root_.PetzCompactSpectralLaw


namespace SpectralMass

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ≥0∞) (fun _ => ℝ≥0∞ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (U : ℝ → Matrix n n ℂ) (z : ℝ → EuclideanSpace ℂ n)
    (hU : ContinuousOn U (Ioi 0)) (hz : ContinuousOn z (Ioi 0))
    (hpos : ∀ v ∈ Ioi (0 : ℝ), (U v).PosSemidef)
    (hle : ∀ v ∈ Ioi (0 : ℝ), U v ≤ 1)
    (hmass : IntegrableOn (fun v => ‖z v‖ ^ 2) (Ioi 0)),
    ∃ μ : Measure unitInterval, IsFiniteMeasure μ ∧ μ.Regular ∧
      (∀ f : C(unitInterval, ℝ), IntegrableOn (moment U z f) (Ioi 0) ∧
        (∫ x, f x ∂μ) = ∫ v in Ioi (0 : ℝ), moment U z f v) ∧
      L.readout () () (μ univ) (ENNReal.ofReal (∫ v in Ioi (0 : ℝ), ‖z v‖ ^ 2)) ∧
      (∀ t : ℝ, 0 ≤ t →
        IntegrableOn (fun v => quadratic ((1 : Matrix n n ℂ) + t • U v)⁻¹ (z v)) (Ioi 0) ∧
        (∫ x : unitInterval, (1 + t * (x : ℝ))⁻¹ ∂μ) =
          ∫ v in Ioi (0 : ℝ), quadratic ((1 : Matrix n n ℂ) + t • U v)⁻¹ (z v))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  let U : ℝ → Matrix n n ℂ := fun _ => 0
  let z : ℝ → EuclideanSpace ℂ n := fun _ => 0
  have hmass : IntegrableOn (fun w => ‖z w‖ ^ 2) (Ioi (0 : ℝ)) := by simp [z]
  obtain ⟨_, _, _, _, hbad, _⟩ := h U z continuousOn_const continuousOn_const
    (fun _ _ => Matrix.PosSemidef.zero) (fun _ _ => zero_le_one) hmass
  exact hbad

def sourceRegistration : Registration arena.{u} (type_of% @_root_.PetzCompactSpectralLaw.exists_compact_spectral_law.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.PetzCompactSpectralLaw.exists_compact_spectral_law.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ≥0∞), 1, ?_⟩
    intro h
    exact one_ne_zero (Eq.mp (congrFun h 0) rfl)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.PetzCompactSpectralLaw.exists_compact_spectral_law.{u}) (Realization signature) Unit Unit where
  unitName := `PetzCompactSpectralLaw.exists_compact_spectral_law.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactSpectralLaw.SpectralMass.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.DefectMoments.PetzCompactSpectralLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "arg", "arg", "arg", "fn", "arg", "fn",
        "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SpectralMass

end Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactSpectralLaw
