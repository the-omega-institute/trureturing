import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.DualThetaRemainder
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the decay factor in the below-cutoff theta–Mellin bound. -/

namespace Reg.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.DualThetaRemainder

open Finset MeasureTheory Real LeanInformationAudit
open Set hiding Ioc
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ a X => (X : ℝ) ^ (-3 * a / 4)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (_hψ : ψ.IsPrimitive)
      (j : Fin 2) (_hpar : ψ (-1) = -(-1) ^ j.1) {a : ℝ} (_ha : 0 < a) (b : ℝ),
      ∃ C > 0, ∀ {X : ℕ}, 0 < X → ∀ {s : ℂ}, 1 / 2 + a ≤ s.re → s.re ≤ b →
        (∑ d ∈ (thetaTwistPrimeBlock f X).attach,
          ‖∫ t in Ioo 0 (√(2 * (f : ℝ) * (X : ℝ)))⁻¹,
            (t : ℂ) ^ (s - 1) •
              gaussianTheta j
                (@quadTwist f ψ d.1 ⟨(Finset.mem_filter.mp d.2).2.1⟩ ·) t‖ ^ 2)
            / (X : ℝ) ≤ C * R.readout () a X

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) = -(-1) ^ (1 : Fin 2).1 := by
    rw [MulChar.one_apply (isUnit_one.neg : IsUnit (-1 : ZMod 1))]
    norm_num
  obtain ⟨C, hC, bound⟩ :=
    h (f := 1) 1 DirichletCharacter.isPrimitive_one_level_one 1 hpar
      (a := 1 / 4) (by norm_num) 1
  have bad := bound (X := 1) (by decide) (s := 1) (by norm_num) (by norm_num)
  exact (not_lt_of_ge (le_trans (by positivity) bad))
    (mul_neg_of_pos_of_neg hC (by norm_num [rejected, realize]))

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨1 / 4, 1, 2, ?_⟩
  change ((1 : ℕ) : ℝ) ^ (-3 * (1 / 4 : ℝ) / 4) ≠
    ((2 : ℕ) : ℝ) ^ (-3 * (1 / 4 : ℝ) / 4)
  exact ne_of_gt (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num))

def source_registration :
    Registration arena (type_of% @_root_.sum_sq_quadTwist_gaussianTheta_below_div_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.sum_sq_quadTwist_gaussianTheta_below_div_le, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.sum_sq_quadTwist_gaussianTheta_below_div_le) (Realization signature) Unit Unit where
  unitName := `sum_sq_quadTwist_gaussianTheta_below_div_le.__information_unit
  realizationName :=
    `Reg.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.DualThetaRemainder.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a X => (X : ℝ) ^ (-3 * a / 4)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.DualThetaRemainder
    definition := none
    coordinates := #[6]
    readouts := #[{
      -- Pass f, its instance, ψ, hψ, j, hpar, a, ha, and b.
      -- Enter the existential over C, then the right conjunct and the RHS factor.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms _root_.sum_sq_quadTwist_gaussianTheta_below_div_le
#print axioms source_registration
#print axioms registration

end
end Reg.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.DualThetaRemainder
