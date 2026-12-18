import D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.NormNum

/-! Source-realized audit of the odd-ratio module. The registration reads the right side
`2 * P(lam⁻¹)` of the odd-ratio relation as a function of the polynomial `P`; replacing the factor
`2` by `1` is refuted at `lam = 1 / 2` with the start `2`, which reaches `2` after zero steps, is
no `h^[k] 1 = 3 * 2 ^ k - 2`, and has `2 * Q(2)` even against `P(2)` odd. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

/-! ### The multiplier `1 / 2` and the start `2` -/

private theorem inv_half : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num

/-- Evaluation at `2` of an integer polynomial, read in the reals. -/
private theorem aeval_two_eq (Q : ℤ[X]) : aeval (2 : ℝ) Q = ((Q.eval 2 : ℤ) : ℝ) := by
  have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) (2 : ℤ) Q
  rw [map_ofNat] at this
  rw [this, eq_intCast]

/-- An integer polynomial with odd constant term is odd at `2`. -/
private theorem odd_eval_two {Q : ℤ[X]} (hQ : Odd (Q.coeff 0)) : Odd (Q.eval 2) := by
  obtain ⟨d, hd⟩ := sub_dvd_eval_sub (2 : ℤ) 0 Q
  rw [← coeff_zero_eq_eval_zero, sub_zero] at hd
  have : Q.eval 2 = Q.coeff 0 + 2 * d := by linarith
  rw [this]; exact hQ.add_even (even_two_mul d)

/-- For `lam = 1 / 2`: `h^[k] 1 + 2 = 3 * 2 ^ k`. -/
private theorem iter_two_closed (k : ℕ) :
    (fun s : ℝ => (1 / 2 : ℝ)⁻¹ * s + 2)^[k] 1 + 2 = 3 * 2 ^ k := by
  rw [inv_half]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    linear_combination 2 * ih

/-! ### The factor `2` of the right side -/

/-- Parameter: the multiplier `lam`. State: the polynomial `P`. Observation: the right side
`2 * P(lam⁻¹)` of the odd-ratio relation. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℤ[X]) (fun _ => ℝ)

/-- The right side `2 * P(lam⁻¹)`. -/
def actual : Realization family :=
  realize family (fun _ lam P => 2 * aeval lam⁻¹ P) (fun e => nomatch e)

/-- The right side with the factor `2` replaced by `1`. -/
private def rejected : Realization family :=
  realize family (fun _ lam P => 1 * aeval lam⁻¹ P) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (lam t : ℝ),
    (∃ n : ℕ, (mirrorStep lam)^[n] t = 1 ∨ (mirrorStep lam)^[n] t = 2) →
    (∃ k : ℕ, t = (fun s : ℝ => lam⁻¹ * s + 2)^[k] 1) ∨
      ∃ P Q : ℤ[X], Odd (P.coeff 0) ∧ Odd (Q.coeff 0) ∧
        t * aeval lam⁻¹ Q = R.readout () lam P

/-- With the factor `1`, the start `2` at `lam = 1 / 2` reaches `2` after zero steps; `2` is no
`h^[k] 1 = 3 * 2 ^ k - 2`, and `2 * Q(2) = P(2)` is even against odd. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  rcases h (1 / 2) 2 ⟨0, Or.inr rfl⟩ with ⟨k, hk⟩ | ⟨P, Q, hP, _, hPQ⟩
  · have h3 := iter_two_closed k
    rw [← hk] at h3
    have h4 : (3 * 2 ^ k : ℕ) = 4 := by exact_mod_cast (by linarith : (3 * 2 ^ k : ℝ) = 4)
    omega
  · simp only [rejected, realize] at hPQ
    rw [inv_half, aeval_two_eq, aeval_two_eq] at hPQ
    have hz : 2 * Q.eval 2 = 1 * P.eval 2 := by exact_mod_cast hPQ
    obtain ⟨p, hp⟩ := odd_eval_two hP
    omega

/-- The zero polynomial and the polynomial `1` give the right sides `0` and `2`. -/
private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change 2 * aeval (0 : ℝ)⁻¹ (0 : ℤ[X]) ≠ 2 * aeval (0 : ℝ)⁻¹ (1 : ℤ[X])
  simp

def source : Registration arena (type_of% @mirrorStep_hits_imp_iterate_or_odd_ratio) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
      @mirrorStep_hits_imp_iterate_or_odd_ratio,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_imp_iterate_or_odd_ratio) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio.mirrorStep_hits_imp_iterate_or_odd_ratio.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorOddRatio

end
