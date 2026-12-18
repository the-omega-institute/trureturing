import D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.ComputeDegree

/-! Source-realized audit of the two-adic module. The criterion under an even linear coefficient
reads the number `lam` in the hypothesis `0 < lam`. It is witnessed by `lam = (1 - √3)/2` with the
start `4`: the hypothesis on linear coefficients holds there, `4` is the second iterate of
`s ↦ lam⁻¹ s + 2` at `1` with `2` the degree of `lam`, and `4` never reaches `1` or `2`. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial
open scoped Real

/-- No parameter. State: the number `lam`. Observation: the number itself. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

/-- The number `lam`. -/
def actual : Realization family :=
  realize family (fun _ _ lam => lam) (fun e => nomatch e)

/-- The constant `1`. It makes the positivity hypothesis hold at every `lam`, so it drops that
hypothesis and keeps the other two; a failure of the law at it is due to positivity alone. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => (1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, 0 < R.readout () () lam →
    (∀ T : ℤ[X], aeval lam⁻¹ T = 0 → Even (T.coeff 1)) → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      (q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2) ∨
      ∃ j k : ℕ, (k = (minpoly ℚ lam).natDegree ∨ k = (minpoly ℚ lam).natDegree + 1) ∧
        (q : ℝ) = (fun s : ℝ => 2 / (s + 1))^[j] ((fun s : ℝ => lam⁻¹ * s + 2)^[k] 1)

private theorem sqrt3_sq : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)

/-- `(1 - √3)/2` is not positive. -/
private theorem lamW_nonpos : (1 - √3) / 2 ≤ (0 : ℝ) := by
  have : (1 : ℝ) < √3 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private theorem lamW_inv : ((1 - √3) / 2 : ℝ)⁻¹ = -(1 + √3) := by
  apply inv_eq_of_mul_eq_one_right
  linear_combination sqrt3_sq / 2

/-- Every integer polynomial vanishing at `-(1 + √3)` is a multiple of `X ^ 2 + 2 X - 2`, so its
linear coefficient is even. -/
private theorem H_lamW : ∀ T : ℤ[X], aeval ((1 - √3) / 2 : ℝ)⁻¹ T = 0 → Even (T.coeff 1) := by
  intro T hT
  rw [lamW_inv] at hT
  set μ : ℝ := -(1 + √3) with hμ
  set p : ℤ[X] := X ^ 2 + 2 * X - 2 with hp
  have hpdeg : p.natDegree = 2 := by rw [hp]; compute_degree!
  have hmon : p.Monic := by rw [hp]; monicity!
  have hpμ : aeval μ p = 0 := by
    rw [hp]; simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
    rw [hμ]; linear_combination sqrt3_sq
  have hdecomp := modByMonic_add_div T p
  set R := T %ₘ p with hR
  set S := T /ₘ p with hS
  have hp1 : p ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hpdeg
    exact absurd hpdeg (by norm_num)
  have hRdeg : R.natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt T hmon hp1
    rw [hpdeg] at this
    exact Nat.lt_succ_iff.mp this
  have hRform := eq_X_add_C_of_natDegree_le_one hRdeg
  have hRμ : aeval μ R = 0 := by
    have := congrArg (aeval μ) hdecomp
    rw [map_add, map_mul, hpμ, zero_mul, add_zero, hT] at this
    exact this
  rw [hRform] at hRμ
  simp only [map_add, map_mul, aeval_X, map_intCast, eq_intCast] at hRμ
  have ha : R.coeff 1 = 0 := by
    by_contra ha
    have haR : ((R.coeff 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ha
    apply (Nat.prime_three.irrational_sqrt).ne_rat
      (((R.coeff 0 : ℚ) - (R.coeff 1 : ℚ)) / (R.coeff 1 : ℚ))
    push_cast
    field_simp
    rw [hμ] at hRμ
    linear_combination -hRμ
  have hc : T.coeff 1 = (p * S).coeff 1 := by
    conv_lhs => rw [← hdecomp]
    rw [coeff_add, ha, zero_add]
  rw [hc, hp]
  refine ⟨S.coeff 0 - S.coeff 1, ?_⟩
  simp only [sub_mul, add_mul, coeff_sub, coeff_add, coeff_X_pow_mul', mul_assoc]
  simp [coeff_X_mul]
  ring

/-- The monic quadratic `X ^ 2 - X - 1/2` over `ℚ`, which vanishes at `(1 - √3)/2`. -/
private noncomputable def quadP : ℚ[X] := X ^ 2 - X - C (1 / 2)

/-- The minimal polynomial of `(1 - √3)/2` over `ℚ` has degree `2`: it divides `quadP`, and it
is not linear because `√3` is irrational. -/
private theorem natDegree_minpoly_lamW : (minpoly ℚ ((1 - √3) / 2 : ℝ)).natDegree = 2 := by
  have hmon : quadP.Monic := by unfold quadP; monicity!
  have hdeg : quadP.natDegree = 2 := by unfold quadP; compute_degree!
  have hroot : aeval ((1 - √3) / 2 : ℝ) quadP = 0 := by
    unfold quadP
    simp only [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast]
    push_cast
    linear_combination sqrt3_sq / 4
  have hint : IsIntegral ℚ ((1 - √3) / 2 : ℝ) := ⟨quadP, hmon, hroot⟩
  apply le_antisymm
  · exact (natDegree_le_of_dvd (minpoly.dvd ℚ _ hroot) hmon.ne_zero).trans hdeg.le
  · refine (minpoly.two_le_natDegree_iff hint).mpr ?_
    rintro ⟨q, hq⟩
    apply (Nat.prime_three.irrational_sqrt).ne_rat (1 - 2 * q)
    simp only [eq_ratCast] at hq
    push_cast; rw [hq]; ring

/-- `4` is the second iterate of `s ↦ lam⁻¹ s + 2` at `1` for `lam = (1 - √3)/2`. -/
private theorem rhs_four : ((4 : ℚ) : ℝ) =
    (fun s : ℝ => 2 / (s + 1))^[0] ((fun s : ℝ => ((1 - √3) / 2)⁻¹ * s + 2)^[2] 1) := by
  simp only [Function.iterate_zero, id, Function.iterate_succ, Function.comp_apply, lamW_inv]
  push_cast
  linear_combination -sqrt3_sq

/-- At the non-positive multiplier `(1 - √3)/2` the start `4` never reaches `1` or `2`: it is not
on the trivial list. -/
private theorem four_not_hit : ¬ ∃ n : ℕ, (mirrorStep ((1 - √3) / 2))^[n] ((4 : ℚ) : ℝ) = 1 ∨
    (mirrorStep ((1 - √3) / 2))^[n] ((4 : ℚ) : ℝ) = 2 := by
  rw [mirrorStep_hits_iff (Or.inl lamW_nonpos) 4]
  rintro (h | ⟨k, hk⟩)
  · norm_num at h
  · have habs := congrArg abs hk
    rw [abs_mul, abs_mul, abs_pow] at habs
    have hk1 : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    norm_num at habs
    nlinarith

/-- With the constant `1`, the multiplier `(1 - √3)/2 ≤ 0` passes the positivity hypothesis and
satisfies the hypothesis on linear coefficients. The start `4` lies on the right-hand side with
`j = 0` and `k = 2`, the degree of the multiplier, but it never reaches `1` or `2`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact four_not_hit ((h (lam := (1 - √3) / 2) (by simp only [rejected, realize]; norm_num)
    H_lamW 4).2 (Or.inr ⟨0, 2, Or.inl natDegree_minpoly_lamW.symm, rhs_four⟩))

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  norm_num

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_linear_coeff_even) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
      @mirrorStep_hits_iff_of_linear_coeff_even,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_linear_coeff_even) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic.mirrorStep_hits_iff_of_linear_coeff_even.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic

end
