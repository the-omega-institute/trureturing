import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyCompound.FiniteLegendrePairing
import Reg.Support.SingleDependentReadout

/-! Source-bound observation of the scaled kernel in the finite pairing. -/

noncomputable section

open LeanInformationAudit MeasureTheory Polynomial
open _root_.D5.S3.Analytic.Fourier.CauchyCompound.ScaledLegendre
open _root_.D5.S3.Analytic.Fourier.CauchyCompound.FiniteLegendrePairing
open _root_.D5.S3.Analytic.PolynomialL2Derivative (weight)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.Fourier.CauchyCompound.FiniteLegendrePairing

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ _ : ℕ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p y => scaledKernel p.1 p.2 y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p y => scaledKernel p.1 p.2 y + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ), 0 < n → ∀ x y : ℝ,
    R.readout () ⟨n, x⟩ y =
      ∫ t in (0 : ℝ)..1, (phi n).eval (t * x) * (phi n).eval (t * y)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hr := h 1 (by decide) 0 0
  change scaledKernel 1 0 0 + 1 = _ at hr
  rw [← scaledKernel_eq_integral 1 (by decide) 0 0] at hr
  linarith

private theorem kernel_at_rank_two (y : ℝ) :
    scaledKernel 2 0 y = 1 - 3 * y / 8 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold scaledKernel
  rw [Fin.sum_univ_two]
  norm_num [scaledColumn, unitColumn, weight, shiftedLegendre, Finset.sum_range_succ]
  rw [show (aeval (y / 4) (2 : ℤ[X]) : ℝ) = 2 by
    change (aeval (y / 4) (C (2 : ℤ)) : ℝ) = 2
    rw [aeval_C]
    norm_num]
  linear_combination (1 / 4 - y / 8) * hs

def family : Registration arena (type_of% @scaledKernel_eq_integral) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scaledKernel_eq_integral, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := fun _ => by
    refine ⟨⟨2, 0⟩, 0, 1, ?_⟩
    change scaledKernel 2 0 0 ≠ scaledKernel 2 0 1
    rw [kernel_at_rank_two, kernel_at_rank_two]
    norm_num

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@scaledKernel_eq_integral) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Fourier.CauchyCompound.FiniteLegendrePairing.unit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCompound.FiniteLegendrePairing.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p y => scaledKernel p.1 p.2 y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCompound.FiniteLegendrePairing
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCompound.FiniteLegendrePairing
