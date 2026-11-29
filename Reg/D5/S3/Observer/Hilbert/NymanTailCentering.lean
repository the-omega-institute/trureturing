import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanTailCentering
import D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective

/-! Source registrations for half-line synthesis representations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanTailCentering
open _root_.D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective (synthesis_injective)
open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open _root_.D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct (positiveMeasure)
open LeanInformationAudit MeasureTheory
open scoped ENNReal

namespace Reg.D5.S3.Observer.Hilbert.NymanTailCentering

private theorem target_ne_zero : target ≠ 0 := by
  intro h
  have htarget := target_norm_sq
  rw [h] at htarget
  norm_num at htarget

namespace SquaredNorm

abbrev signature := Reg.Support.SingleDependentReadout.signature (Measure ℝ)
  (fun μ => Lp ℂ 2 μ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ f => ‖f‖) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {μ : Measure ℝ} (f : Lp ℂ 2 μ),
    (R.readout () μ f) ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hf := h (μ := positiveMeasure) 0
  change (1 : ℝ) ^ 2 = ∫ x, ‖(0 : Carrier) x‖ ^ 2 ∂positiveMeasure at hf
  rw [← squared_norm_integral] at hf
  norm_num at hf

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨positiveMeasure, 0, target, ?_⟩
  change ‖(0 : Carrier)‖ ≠ ‖target‖
  simpa using (ne_of_gt (norm_pos_iff.mpr target_ne_zero)).symm

def family : Registration arena (type_of% @squared_norm_integral) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@squared_norm_integral, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@squared_norm_integral) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanTailCentering.squared_norm_integral.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanTailCentering.SquaredNorm.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => ‖f‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanTailCentering
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SquaredNorm

namespace Representative

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun N => EuclideanSpace ℂ (Fin N)) (fun _ => ℝ → ℂ)

def actual : Realization signature :=
  realize signature (fun _ N c => (synthesis N c : ℝ → ℂ)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => (target : ℝ → ℂ)) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) (c : EuclideanSpace ℂ (Fin N)),
    R.readout () N c =ᵐ[positiveMeasure]
      fun x => ∑ i : Fin N, c i *
        ((Int.fract (1 / (((i.val + 1 : ℕ) : ℝ) * x)) : ℝ) : ℂ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h 0 0
  have hzero : (target : ℝ → ℂ) =ᵐ[positiveMeasure] (fun _ => 0) := by
    simpa [rejected, realize] using hz
  exact target_ne_zero (Lp.ext (hzero.trans (Lp.coeFn_zero ℂ 2 positiveMeasure).symm))

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let c : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ => 1
  refine ⟨1, 0, c, ?_⟩
  intro h
  have hs : synthesis 1 0 = synthesis 1 c := Lp.ext (Filter.EventuallyEq.of_eq h)
  have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 1) => v 0) (synthesis_injective 1 hs)
  norm_num [c] at hc

def family : Registration arena (type_of% @synthesis_representative) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨synthesis_representative, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@synthesis_representative) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanTailCentering.synthesis_representative.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanTailCentering.Representative.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N c => (synthesis N c : ℝ → ℂ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanTailCentering
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Representative

end Reg.D5.S3.Observer.Hilbert.NymanTailCentering
