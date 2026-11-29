import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.BadPrimeCount
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the power bound for the bad-prime count. -/

namespace Reg.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.BadPrimeCount

open Finset LeanInformationAudit Metric Set
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open private blockLevelNeZero from D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.MollifiedMoment

attribute [local instance] blockLevelNeZero

set_option autoImplicit false

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ a X => (X : ℝ) ^ (1 - a ^ 2 / 2)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law F :=
    ∀ {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (_hψ : ψ.IsPrimitive)
      (j : Fin 2) (_hpar : ψ (-1) = -(-1) ^ j.1)
      {a : ℝ} (_ha : 0 < a) (_ha' : a ≤ 1 / 8)
      {W : Set ℂ} {c : ℂ} {R δ : ℝ}
      (_hR : 0 < R) (_hδ : 0 < δ) (_hW : ∀ w ∈ W, dist w c ≤ R - δ)
      (_hsphere : ∀ z ∈ sphere c R, 1 / 2 + a ≤ z.re),
      ∃ C > (0 : ℝ), ∀ X : ℕ, 2 ≤ X →
        let D := thetaTwistPrimeBlock f X
        let B : Finset D := by
          classical
          exact D.attach.filter (fun d ↦ ∃ w ∈ W,
            (@quadTwist f ψ d.1 ⟨(Finset.mem_filter.mp d.2).2.1⟩).LFunction w = 0)
        (B.card : ℝ) ≤ C * F.readout () a X

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) = -(-1) ^ (1 : Fin 2).1 := by
    rw [MulChar.one_apply (isUnit_one.neg : IsUnit (-1 : ZMod 1))]
    norm_num
  have hsphere (z : ℂ) (hz : z ∈ sphere (1 : ℂ) (1 / 4)) :
      1 / 2 + (1 / 8 : ℝ) ≤ z.re := by
    rw [mem_sphere, dist_eq_norm] at hz
    have h := neg_abs_le (z - 1).re
    have hre := Complex.abs_re_le_norm (z - 1)
    rw [hz, Complex.sub_re, Complex.one_re] at hre
    rw [Complex.sub_re, Complex.one_re] at h
    linarith
  obtain ⟨C, hC, bound⟩ :=
    h (f := 1) 1 DirichletCharacter.isPrimitive_one_level_one 1 hpar
      (a := 1 / 8) (by norm_num) (by norm_num) (W := ∅) (δ := 1 / 8)
      (by norm_num) (by norm_num) (by simp) hsphere
  have bad := bound 2 (by decide)
  exact (not_lt_of_ge (le_trans (by positivity) bad))
    (mul_neg_of_pos_of_neg hC (by norm_num [rejected, realize]))

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨1 / 8, 2, 3, ?_⟩
  change ((2 : ℕ) : ℝ) ^ (1 - (1 / 8 : ℝ) ^ 2 / 2) ≠
    ((3 : ℕ) : ℝ) ^ (1 - (1 / 8 : ℝ) ^ 2 / 2)
  exact ne_of_lt (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num))

def source_registration :
    Registration arena (type_of% @_root_.QuadraticTwist.card_bad_quadTwist_primes_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.QuadraticTwist.card_bad_quadTwist_primes_le, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.QuadraticTwist.card_bad_quadTwist_primes_le) (Realization signature)
      Unit Unit where
  unitName := `QuadraticTwist.card_bad_quadTwist_primes_le.__information_unit
  realizationName :=
    `Reg.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.BadPrimeCount.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a X => (X : ℝ) ^ (1 - a ^ 2 / 2))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.BadPrimeCount
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 18
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.BadPrimeCount
