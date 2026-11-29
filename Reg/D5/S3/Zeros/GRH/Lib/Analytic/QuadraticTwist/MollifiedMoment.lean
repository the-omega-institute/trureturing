import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.MollifiedMoment
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the power decay in the normalized mollified second moment. -/

namespace Reg.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.MollifiedMoment

open Finset Set LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open private blockCharacter blockLevelNeZero mollifier from
  D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.MollifiedMoment

attribute [local instance] blockLevelNeZero

set_option autoImplicit false

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ a X => (X : ℝ) ^ (-(a ^ 2 / 2))) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (_hψ : ψ.IsPrimitive)
      (j : Fin 2) (_hpar : ψ (-1) = -(-1) ^ j.1)
      {a : ℝ} (_ha : 0 < a) (_ha' : a ≤ 1 / 8)
      {K : Set ℂ} (_hK : IsCompact K) (_hstrip : ∀ s ∈ K, 1 / 2 + a ≤ s.re),
      ∃ C > (0 : ℝ), ∀ X : ℕ, 2 ≤ X → ∀ s ∈ K,
        let U := ⌊(X : ℝ) ^ (a / 3)⌋₊
        (∑ d ∈ (thetaTwistPrimeBlock f X).attach,
          ‖(blockCharacter ψ d).LFunction s * mollifier (blockCharacter ψ d) s U - 1‖ ^ 2) /
            (X : ℝ) ≤ C * R.readout () a X

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) = -(-1) ^ (1 : Fin 2).1 := by
    rw [MulChar.one_apply (isUnit_one.neg : IsUnit (-1 : ZMod 1))]
    norm_num
  obtain ⟨C, hC, bound⟩ :=
    h (f := 1) 1 DirichletCharacter.isPrimitive_one_level_one 1 hpar
      (a := 1 / 8) (by norm_num) (by norm_num) (K := {1}) isCompact_singleton
      (by intro s hs; rw [Set.mem_singleton_iff.mp hs]; norm_num)
  have bad := bound 2 (by decide) 1 (Set.mem_singleton 1)
  exact (not_lt_of_ge (le_trans (by positivity) bad))
    (mul_neg_of_pos_of_neg hC (by norm_num [rejected, realize]))

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨1 / 8, 2, 3, ?_⟩
  change ((2 : ℕ) : ℝ) ^ (-((1 / 8 : ℝ) ^ 2 / 2)) ≠
    ((3 : ℕ) : ℝ) ^ (-((1 / 8 : ℝ) ^ 2 / 2))
  exact ne_of_gt (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num))

def source_registration :
    Registration arena (type_of% @_root_.QuadraticTwist.sum_sq_mollified_quadTwist_div_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.QuadraticTwist.sum_sq_mollified_quadTwist_div_le, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.QuadraticTwist.sum_sq_mollified_quadTwist_div_le) (Realization signature)
      Unit Unit where
  unitName := `QuadraticTwist.sum_sq_mollified_quadTwist_div_le.__information_unit
  realizationName :=
    `Reg.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.MollifiedMoment.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a X => (X : ℝ) ^ (-(a ^ 2 / 2))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.MollifiedMoment
    definition := none
    coordinates := #[6]
    readouts := #[{
      -- Pass the twelve outer binders, then enter the existential and its right conjunct.
      -- Pass X, its lower bound, s, its membership proof, and the let U.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "arg", "body", "body", "body", "body", "body",
        "arg", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms _root_.QuadraticTwist.sum_sq_mollified_quadTwist_div_le
#print axioms source_registration
#print axioms registration

end
end Reg.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.MollifiedMoment
