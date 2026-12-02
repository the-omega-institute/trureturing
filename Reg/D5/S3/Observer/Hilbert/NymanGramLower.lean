import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanGramLower

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanGramLower
open _root_.D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective (synthesis_injective)
open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open LeanInformationAudit

namespace Reg.D5.S3.Observer.Hilbert.NymanGramLower

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun N => EuclideanSpace ℂ (Fin N)) (fun _ => Carrier)

def actual : Realization signature :=
  realize signature (fun _ N c => synthesis N c) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) (c : EuclideanSpace ℂ (Fin N)),
    (∑ i : Fin N, ‖c i / ((i.val + 1 : ℕ) : ℂ)‖ ^ 2) ≤
      (3 + Real.sqrt 2) ^ 2 * (harmonic N : ℝ) ^ 2 * ‖R.readout () N c‖ ^ 2

private def oneCoefficient : EuclideanSpace ℂ (Fin 1) :=
  WithLp.toLp 2 fun _ => 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := h 1 oneCoefficient
  change (∑ i : Fin 1, ‖oneCoefficient i / ((i.val + 1 : ℕ) : ℂ)‖ ^ 2) ≤
    (3 + Real.sqrt 2) ^ 2 * (harmonic 1 : ℝ) ^ 2 * ‖(0 : Carrier)‖ ^ 2 at h1
  norm_num [Fin.sum_univ_one, oneCoefficient] at h1

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, oneCoefficient, ?_⟩
  change synthesis 1 0 ≠ synthesis 1 oneCoefficient
  intro he
  have h := congrArg (fun c : EuclideanSpace ℂ (Fin 1) => c 0)
    (synthesis_injective 1 he)
  norm_num [oneCoefficient] at h

def family : Registration arena (type_of% @synthesis_weighted_gram_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨synthesis_weighted_gram_lower, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@synthesis_weighted_gram_lower) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanGramLower.synthesis_weighted_gram_lower.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanGramLower.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N c => synthesis N c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanGramLower
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

open Set MeasureTheory

private def reciprocalEnergy (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) (t : ℝ) : ℝ :=
  ‖(∑ i : Fin N, c i * ((Int.fract (1 / (((i.val + 1 : ℕ) : ℝ) * t⁻¹)) : ℝ) : ℂ)) /
    (t : ℂ)‖ ^ 2

def reciprocalArena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) (c : EuclideanSpace ℂ (Fin N)),
    IntegrableOn (reciprocalEnergy N c) (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), reciprocalEnergy N c t) = ‖R.readout () N c‖ ^ 2

private theorem reciprocal_rejected_law : ¬ reciprocalArena.Law rejected := by
  intro h
  have hzero := (h 1 oneCoefficient).2
  change (∫ t in Ioi (0 : ℝ), reciprocalEnergy 1 oneCoefficient t) = ‖(0 : Carrier)‖ ^ 2 at hzero
  have hactual := (reciprocal_energy 1 oneCoefficient).2
  change (∫ t in Ioi (0 : ℝ), reciprocalEnergy 1 oneCoefficient t) =
    ‖synthesis 1 oneCoefficient‖ ^ 2 at hactual
  have hz : ‖synthesis 1 oneCoefficient‖ ^ 2 = 0 := by
    simpa using hactual.symm.trans hzero
  have hs : synthesis 1 oneCoefficient = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (synthesis 1 oneCoefficient)])
  have he : oneCoefficient = 0 := synthesis_injective 1 (by simpa using hs)
  have hone := congrArg (fun c : EuclideanSpace ℂ (Fin 1) => c 0) he
  norm_num [oneCoefficient] at hone

def reciprocalFamily : Registration reciprocalArena (type_of% @reciprocal_energy) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨reciprocal_energy, rejected, reciprocal_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    reciprocalArena.Law actual rejected reciprocal_rejected_law
  dependence := dependence

def reciprocalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reciprocal_energy) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanGramLower.reciprocal_energy.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanGramLower.reciprocalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨reciprocalArena⟩
  objectArena := .source ⟨reciprocalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source reciprocalArena ⟨reciprocalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N c => synthesis N c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanGramLower
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Hilbert.NymanGramLower
