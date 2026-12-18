import D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.ComputeDegree

/-! Source-realized audits of the two-adic module. The three registrations read the number `lam`
in one place and reject the constant `1` there; all three are witnessed by `lam = (1 - √3)/2`, where
the hypothesis on linear coefficients holds and `4` is the second iterate of `s ↦ lam⁻¹ s + 2` at
`1`. The flow-back theorem reads `lam` in its hypothesis `0 < lam`: at `x = 1`, `j = 0`, `k = 2`
the point `4` would return to `1` in two steps, but it never reaches `1` or `2`. The classification
reads `lam` in the positivity `0 < lam` of its third alternative: `4` never reaches `1` or `2`. The
shape theorem reads `lam` in its bound `2 ≤ (minpoly ℚ lam⁻¹).natDegree`: the constant `1` has
degree `1`. -/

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

/-- The constant `1`. In the hypothesis of the flow-back theorem and in the positivity of the
classification it makes that condition hold at every `lam`; in the degree bound of the shape
theorem it makes the bound read `2 ≤ 1`. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => (1 : ℝ)) (fun e => nomatch e)

abbrev flowArena : Arena where
  signature := family
  Law R := ∀ {lam x : ℝ}, 0 < R.readout () () lam → 0 ≤ x → ∀ (j k : ℕ),
    (mirrorStep lam)^[k + j]
      ((fun s : ℝ => 2 / (s + 1))^[j] ((fun s : ℝ => lam⁻¹ * s + 2)^[k] x)) = x

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ}, (0 < lam → ∀ T : ℤ[X], aeval lam⁻¹ T = 0 → Even (T.coeff 1)) → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      (q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2) ∨
      0 < R.readout () () lam ∧ ∃ j k : ℕ, (q : ℝ) =
        (fun s : ℝ => 2 / (s + 1))^[j] ((fun s : ℝ => lam⁻¹ * s + 2)^[k] 1)

abbrev shapeArena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ} {k : ℕ},
    (((k = (minpoly ℚ lam⁻¹).natDegree ∧
          ∀ i, 1 ≤ i → i < k → (minpoly ℚ lam⁻¹).coeff i = 2) ∨
        (k = (minpoly ℚ lam⁻¹).natDegree + 1 ∧ ∃ a : ℚ, ∀ i < k,
          (minpoly ℚ lam⁻¹).coeff i = (fun s : ℚ => a * s + 2)^[k - 1 - i] 1)) →
      ∃ r : ℚ, (fun s : ℝ => lam⁻¹ * s + 2)^[k] 1 = (r : ℝ)) ∧
    ((∀ T : ℤ[X], aeval lam⁻¹ T = 0 → Even (T.coeff 1)) → 1 ≤ k →
      (∃ (j : ℕ) (q : ℚ), (q : ℝ) =
        (fun s : ℝ => 2 / (s + 1))^[j] ((fun s : ℝ => lam⁻¹ * s + 2)^[k] 1)) →
      2 ≤ (minpoly ℚ (R.readout () () lam)⁻¹).natDegree ∧
        ((k = (minpoly ℚ lam⁻¹).natDegree ∧
            ∀ i, 1 ≤ i → i < k → (minpoly ℚ lam⁻¹).coeff i = 2) ∨
          (k = (minpoly ℚ lam⁻¹).natDegree + 1 ∧ ∃ a : ℚ, ∀ i < k,
            (minpoly ℚ lam⁻¹).coeff i = (fun s : ℚ => a * s + 2)^[k - 1 - i] 1)))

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

/-- An integer polynomial of degree at most one vanishing at `-(1 + √3)` has linear coefficient `0`,
since `√3` is irrational. -/
private theorem coeff_one_of_linear_root {R : ℤ[X]} (hR : R.natDegree ≤ 1)
    (hRμ : aeval (-(1 + √3) : ℝ) R = 0) : R.coeff 1 = 0 := by
  rw [eq_X_add_C_of_natDegree_le_one hR] at hRμ
  simp only [map_add, map_mul, aeval_X, map_intCast, eq_intCast] at hRμ
  by_contra ha
  have haR : ((R.coeff 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ha
  apply (Nat.prime_three.irrational_sqrt).ne_rat
    (((R.coeff 0 : ℚ) - (R.coeff 1 : ℚ)) / (R.coeff 1 : ℚ))
  push_cast
  field_simp
  linear_combination -hRμ

/-- Every integer polynomial `T` vanishing at `((1 - √3)/2)⁻¹ = -(1 + √3)` has an even linear
coefficient: the remainder of `T` modulo the monic `X ^ 2 + 2 X - 2` vanishes there and has degree
at most one, so its linear coefficient is `0`, and the linear coefficient `2 S₀ - 2 S₁` of the
multiple `(X ^ 2 + 2 X - 2) S` is even. -/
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
  have hRμ : aeval μ R = 0 := by
    have := congrArg (aeval μ) hdecomp
    rw [map_add, map_mul, hpμ, zero_mul, add_zero, hT] at this
    exact this
  have ha : R.coeff 1 = 0 := coeff_one_of_linear_root hRdeg hRμ
  have hc : T.coeff 1 = (p * S).coeff 1 := by
    conv_lhs => rw [← hdecomp]
    rw [coeff_add, ha, zero_add]
  rw [hc, hp]
  refine ⟨S.coeff 0 - S.coeff 1, ?_⟩
  simp only [sub_mul, add_mul, coeff_sub, coeff_add, coeff_X_pow_mul', mul_assoc]
  simp [coeff_X_mul]
  ring

/-- The constant `1` has degree `1` over `ℚ`. -/
private theorem natDegree_minpoly_one : (minpoly ℚ (1 : ℝ)).natDegree = 1 := by
  rw [show (1 : ℝ) = algebraMap ℚ ℝ 1 from (map_one _).symm, minpoly.eq_X_sub_C]
  exact natDegree_X_sub_C _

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

/-- With the constant `1`, the hypothesis `0 < lam` of the flow-back theorem holds at the
multiplier `(1 - √3)/2 ≤ 0`. At `x = 1`, `j = 0` and `k = 2` the point `4` would reach `1` in two
steps, but it never reaches `1` or `2`. -/
theorem flowRejected_law : ¬ flowArena.Law rejected := by
  intro h
  have hit := h (lam := (1 - √3) / 2) (x := 1) (by simp only [rejected, realize]; norm_num)
    zero_le_one 0 2
  rw [← rhs_four] at hit
  exact four_not_hit ⟨2 + 0, Or.inl hit⟩

/-- With the constant `1`, the multiplier `(1 - √3)/2 ≤ 0` passes the positivity condition of the
third alternative, and the hypothesis on linear coefficients holds there. The start `4` lies on the
right-hand side with `j = 0` and `k = 2`, but it never reaches `1` or `2`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact four_not_hit ((h (lam := (1 - √3) / 2) (fun _ => H_lamW) 4).2
    (Or.inr ⟨by simp only [rejected, realize]; norm_num, 0, 2, rhs_four⟩))

/-- With the constant `1`, the shape theorem at `lam = (1 - √3)/2`, `k = 2`, `j = 0` and `q = 4`
demands `2 ≤ (minpoly ℚ 1⁻¹).natDegree = 1`. -/
theorem shapeRejected_law : ¬ shapeArena.Law rejected := by
  intro h
  have hd := ((h (lam := (1 - √3) / 2) (k := 2)).2 H_lamW (by norm_num) ⟨0, 4, rhs_four⟩).1
  simp only [rejected, realize, inv_one] at hd
  rw [natDegree_minpoly_one] at hd
  omega

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  norm_num

def flowSource : Registration flowArena
    (type_of% @mirrorStep_iterate_central_iterate_corner) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [flowArena, actual, realize] using
      @mirrorStep_iterate_central_iterate_corner,
    rejected, flowRejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity flowArena.Law actual rejected
    flowRejected_law
  dependence := dependence

def flowRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_iterate_central_iterate_corner) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic.mirrorStep_iterate_central_iterate_corner.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic.flowSource
  realizationSource := none
  generated := false
  arena := .source ⟨flowArena⟩
  objectArena := .source ⟨flowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source flowArena ⟨flowSource⟩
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
      path := #["body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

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
      path := #["body", "body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def shapeSource : Registration shapeArena (type_of% @iterate_rational_iff_shape) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [shapeArena, actual, realize] using
      @iterate_rational_iff_shape,
    rejected, shapeRejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity shapeArena.Law actual rejected
    shapeRejected_law
  dependence := dependence

def shapeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@iterate_rational_iff_shape) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic.iterate_rational_iff_shape.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic.shapeSource
  realizationSource := none
  generated := false
  arena := .source ⟨shapeArena⟩
  objectArena := .source ⟨shapeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source shapeArena ⟨shapeSource⟩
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
      path := #["body", "body", "arg", "body", "body", "body", "fn", "arg", "arg", "arg", "arg",
        "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorTwoAdic

end
