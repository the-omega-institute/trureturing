import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.Hankel.CarlemanSpectrumVariation
import Reg.Support.SingleDependentReadout

/-! The total variation of the squared Carleman multiplier on a set of frequencies. -/

namespace Reg.D5.S3.Quantum.Analysis.Hankel.CarlemanSpectrumVariation

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.Hankel
open LeanInformationAudit MeasureTheory Real Set
open scoped ENNReal

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Set ℝ) (fun _ => ℝ≥0∞)

def actual : Realization signature :=
  realize signature (fun _ _ s => eVariationOn carlemanSpectrum s) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ s : Set ℝ,
    R.readout () () s ≤ ENNReal.ofReal (1 / 2) ∧
      (s = univ → R.readout () () s =
        ENNReal.ofReal (∫ x : ℝ, |deriv carlemanSpectrum x|)) ∧
      (∫ x : ℝ, |deriv carlemanSpectrum x|) = 1 / 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := (h ∅).1
  change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1/2) at hb
  have he : ENNReal.ofReal (1/2) < (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  exact he.not_ge hb

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), {(0 : ℝ)}, {(0 : ℝ), 1}, ?_⟩
  intro h
  change eVariationOn carlemanSpectrum ({0} : Set ℝ) =
    eVariationOn carlemanSpectrum ({0,1} : Set ℝ) at h
  rw [eVariationOn.subsingleton _ (Set.subsingleton_singleton), eVariationOn.pair,
    eq_comm, edist_eq_zero] at h
  have hc : 1 < cosh π := one_lt_cosh.mpr pi_ne_zero
  have hs : carlemanSpectrum 1 < carlemanSpectrum 0 := by
    unfold carlemanSpectrum
    simp only [mul_one, mul_zero, cosh_zero, one_pow]
    exact one_div_lt_one_div_of_lt (by norm_num)
      (by nlinarith [mul_pos (sub_pos.mpr hc) (by linarith : 0 < cosh π + 1)])
  exact hs.ne h.symm

def family : Registration arena (type_of% @carlemanSpectrum_variation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨carlemanSpectrum_variation, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@carlemanSpectrum_variation) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.carlemanSpectrum_variation.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CarlemanSpectrumVariation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => eVariationOn carlemanSpectrum s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CarlemanSpectrumVariation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.Hankel.CarlemanSpectrumVariation
