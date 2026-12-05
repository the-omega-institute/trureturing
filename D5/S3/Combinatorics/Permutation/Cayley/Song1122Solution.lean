/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1122Solution
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1122Solution
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rational exponential generating function for 1122 avoidance. -/

module

import all D5.S3.Combinatorics.Permutation.Cayley.MaximumAvoidanceRefutation
public import D5.S3.Combinatorics.Permutation.Cayley.Song1122Integral
import all D5.S3.Combinatorics.Permutation.Cayley.Song1122Integral
public import Mathlib.RingTheory.PowerSeries.WellKnown
import all D5.S3.Combinatorics.Permutation.Cayley.Song1122Transfer
import Mathlib.RingTheory.PowerSeries.Derivative

namespace D5.S3.Combinatorics.Permutation.Cayley.Song1122

open scoped Polynomial PowerSeries BigOperators
open PowerSeries Song1122.Threshold Finset

private abbrev S := P⟦X⟧
private abbrev T := ℚ⟦X⟧
local notation "x" => PowerSeries.X

private noncomputable def evalAt (a : ℚ) : S →+* T :=
  PowerSeries.map (Polynomial.evalRingHom a)

private noncomputable def Jfrom : P →+ P :=
  (Polynomial.C.toAddMonoidHom.comp (Polynomial.evalRingHom 1).toAddMonoidHom -
    AddMonoidHom.id P).comp (primitive ℚ)

private theorem Jfrom_apply (p : P) :
    Jfrom p = Polynomial.C ((primitive ℚ p).eval 1) - primitive ℚ p := rfl

private noncomputable def I : S → S := coeffwise Jfrom
private noncomputable def du : S → S := coeffwise (Polynomial.derivative (R := ℚ)).toAddMonoidHom

private theorem eval_primitive_lift (p : P) (a : ℚ) :
    Polynomial.eval (Polynomial.C a) (primitive P (liftVariable p)) =
        Polynomial.C ((primitive ℚ p).eval a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n c =>
    simp only [liftVariable, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
      primitive_monomial, Polynomial.eval_monomial, map_mul, map_pow]
    rfl

private theorem eval_primitive_lift_X (p : P) :
    Polynomial.eval u (primitive P (liftVariable p)) = primitive ℚ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n c =>
    simp only [liftVariable, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
      primitive_monomial, Polynomial.eval_monomial, u]
    rw [show (algebraMap ℚ P) ((n + 1 : ℚ)⁻¹) =
      Polynomial.C ((n + 1 : ℚ)⁻¹) by rfl, ← map_mul]
    exact Polynomial.C_mul_X_pow_eq_monomial

private theorem Jfrom_lift (p : P) : fromThreshold (liftVariable p) = Jfrom p := by
  unfold fromThreshold
  rw [integrate_apply, ← Polynomial.C_1, eval_primitive_lift, eval_primitive_lift_X, Jfrom_apply]

private theorem derivative_Jfrom (p : P) : (Jfrom p).derivative = -p := by
  simp [Jfrom_apply, Polynomial.derivative_sub, derivative_primitive]

private theorem Jfrom_atOne (p : P) : (Jfrom p).eval 1 = 0 := by
  simp [Jfrom_apply]

private theorem coeffwise_add {R U : Type*} [Semiring R] [Semiring U]
    (L : R →+ U) (f g : R⟦X⟧) :
    coeffwise L (f+g) = coeffwise L f + coeffwise L g := by
  apply PowerSeries.ext
  intro n
  simp only [coeffwise, coeff_mk, map_add]

private theorem coeffwise_neg {R U : Type*} [Ring R] [Ring U]
    (L : R →+ U) (f : R⟦X⟧) :
    coeffwise L (-f) = -coeffwise L f := by
  apply PowerSeries.ext
  intro n
  simp only [coeffwise, coeff_mk, map_neg]

private theorem derivative_toAdd (p : P) :
    (Polynomial.derivative (R := ℚ)).toAddMonoidHom p = p.derivative := rfl

private theorem dx_mul (f g : S) :
    d⁄dX (f * g) = d⁄dX f * g + f * d⁄dX g := by
  -- The derivative uses the algebra of constant series.
  let : Algebra P S := MvPowerSeries.instAlgebra
  exact ((PowerSeries.derivative (R := P)).leibniz f g).trans (by
    change f * d⁄dX g + g * d⁄dX f = _
    ring)

private theorem du_mul (f g : S) : du (f*g) = du f*g + f*du g := by
  apply PowerSeries.ext
  intro n
  simp only [du, map_add, coeffwise, coeff_mk, coeff_mul_range, map_sum,
    derivative_toAdd, Polynomial.derivative_mul, sum_add_distrib]

private theorem du_X : du (x : S) = 0 := by
  apply PowerSeries.ext
  intro n
  simp only [du, coeffwise, coeff_mk, coeff_X, map_zero]
  split <;> simp

private theorem du_C (p : P) : du (C p) = C (p.derivative) := by
  apply PowerSeries.ext
  intro n
  simp only [du, coeffwise, coeff_mk, coeff_C]
  split <;> simp

private theorem du_constCoeff (f : S) :
    constantCoeff (du f) = (constantCoeff f).derivative := by
  simp only [← coeff_zero_eq_constantCoeff_apply, du, coeffwise, coeff_mk, derivative_toAdd]

private theorem du_diff (f : S) : du (d⁄dX f) = d⁄dX (du f) := by
  apply PowerSeries.ext
  intro n
  simp only [du, coeffwise, coeff_mk, coeff_derivative, derivative_toAdd, Polynomial.derivative_mul,
    Polynomial.derivative_add, Polynomial.derivative_natCast, Polynomial.derivative_one, add_zero, mul_zero]

private theorem geom_mul : (1 - x) * geom = 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp only [sub_mul, map_sub, one_mul, coeff_zero_X_mul, sub_zero, coeff_geom, coeff_one, ite_true]
  | succ n => simp [sub_mul, coeff_succ_X_mul, coeff_geom]

private theorem du_geom : du geom = 0 := by
  apply PowerSeries.ext
  intro n
  simp [du, coeffwise, coeff_mk, coeff_geom]

private theorem du_I (f : S) : du (I f) = -f := by
  apply PowerSeries.ext
  intro n
  simp [du, I, coeffwise, coeff_mk, derivative_Jfrom]

private theorem I_atOne (f : S) : evalAt 1 (I f) = 0 := by
  apply PowerSeries.ext
  intro n
  simp [I, evalAt, coeffwise, coeff_mk, coeff_map, Jfrom_atOne]

private theorem lift_I (f : S) :
    coeffwise fromThreshold (PowerSeries.map liftVariable f) = I f := by
  apply PowerSeries.ext
  intro n
  simp [I, coeffwise, coeff_mk, coeff_map, Jfrom_lift]

private theorem du_exp (A : S) (hA : constantCoeff A = 0) :
    du ((exp P).subst A) = (exp P).subst A * du A := by
  let R := (exp P).subst A
  have hR : d⁄dX R = R * d⁄dX A := by
    exact (derivative_subst (HasSubst.of_constantCoeff_zero hA)).trans (by rw [derivative_exp])
  let W := du R - R * du A
  have hW : d⁄dX W = W * d⁄dX A := by
    dsimp [W]
    rw [map_sub, dx_mul, ← du_diff, hR, du_mul, ← du_diff]
    ring
  have hz : constantCoeff W = 0 := by
    have hr : constantCoeff R = 1 := by
      change MvPowerSeries.constantCoeff ((exp P).subst A) = 1
      rw [constantCoeff_subst_of_constantCoeff_zero hA, constantCoeff_exp]
      rfl
    simp [W, du_constCoeff, hr, hA]
  have hw (n : ℕ) : coeff n W = 0 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using hz
      | succ n =>
        have hh := congrArg (coeff n) hW
        rw [coeff_derivative, coeff_mul_range] at hh
        have ht : (∑ i ∈ Finset.range (n+1), coeff i W * coeff (n-i) (d⁄dX A)) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [ih i (Finset.mem_range.mp hi), zero_mul]
        rw [ht, mul_eq_zero] at hh
        exact hh.resolve_right (by exact_mod_cast n.succ_ne_zero)
  have hzero : W = 0 := PowerSeries.ext fun n => by simpa only [map_zero] using hw n
  exact sub_eq_zero.mp hzero


private theorem du_coeff (f : S) (n : ℕ) :
    coeff n (du f) = (coeff n f).derivative := by
  rw [du, coeffwise, coeff_mk, derivative_toAdd]

private theorem du_add (f g : S) : du (f + g) = du f + du g :=
  coeffwise_add _ _ _

private theorem du_neg (f : S) : du (-f) = -du f :=
  coeffwise_neg _ _

private theorem du_sub (f g : S) : du (f - g) = du f - du g := by
  simp only [sub_eq_add_neg, du_add, du_neg]

private theorem du_one : du (1 : S) = 0 := by
  simpa only [map_one, Polynomial.derivative_one, map_zero] using du_C (1 : P)

private theorem du_E (p : P) : du (E p) = x * C p.derivative * E p := by
  apply PowerSeries.ext
  intro n
  rw [du_coeff, coeff_E, show x * C p.derivative * E p = x * (C p.derivative * E p) by ring]
  cases n with
  | zero => simp [dividedPower_zero, coeff_zero_X_mul]
  | succ n => rw [coeff_succ_X_mul, coeff_C_mul, coeff_E, derivative_dividedPower]

private theorem evalAt_E (a : ℚ) (p : P) : evalAt a (E p) = E (p.eval a) := by
  apply PowerSeries.ext
  intro n
  simp only [evalAt, coeff_map, coeff_E, dividedPower, map_mul, map_pow,
    Polynomial.coe_evalRingHom]
  rw [show ∀ q : ℚ, algebraMap ℚ P q = Polynomial.C q from fun _ => rfl,
    Polynomial.eval_C, Algebra.algebraMap_self_apply]

private theorem evalAt_geom (a : ℚ) : evalAt a geom = (invOneSubPow ℚ 1).val := by
  apply PowerSeries.ext
  intro n
  simp only [evalAt, coeff_map, coeff_geom, map_one]
  rw [show (1 : ℕ) = 0 + 1 by rfl, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]
  simp

private theorem lift_u : liftVariable u = v := Polynomial.map_X _

private theorem lift_E : PowerSeries.map liftVariable (E u) = E v := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_map, coeff_E, dividedPower, map_mul, map_pow, lift_u]
  rw [show ∀ q : ℚ, algebraMap ℚ P q = Polynomial.C q from fun _ => rfl]
  simp only [liftVariable, Polynomial.coe_mapRingHom, Polynomial.map_C]
  rfl

private theorem lift_w : liftVariable w = wv := by
  rw [w, map_sub, map_one, wv, lift_u]

private noncomputable def K : S := 1 + x * C w

private noncomputable def R : S :=
  E (-u) * (E (1 : P) * geom + x * I (E u * K * density))

private theorem density_eq_R : denominator * density = x * C u * R := by
  have h := density_volterra
  have hk : PowerSeries.map liftVariable K = 1 + x * C wv := by
    rw [K, map_add, map_one, map_mul, map_X, map_C, lift_w]
  rw [← lift_E, ← hk, ← map_mul, ← map_mul, lift_I] at h
  unfold R
  simpa only [mul_assoc] using h

private theorem du_R : du R = -x * R - x * K * density := by
  have hminus : du (E (-u)) = -x * E (-u) := by
    rw [du_E, u, Polynomial.derivative_neg, Polynomial.derivative_X, map_neg, map_one, mul_neg,
      mul_one]
  have hplus : du (E (1 : P)) = 0 := by simp [du_E]
  rw [R, du_mul, hminus, du_add, du_mul (E (1 : P)), hplus, du_geom,
    zero_mul, mul_zero, add_zero, zero_add, du_mul, du_X, zero_mul, zero_add, du_I]
  have he : E (-u) * E u = 1 := by rw [← E_add, neg_add_cancel]; simp [E]
  linear_combination (-x * K * density) * he

private theorem R_atOne : evalAt 1 R = (invOneSubPow ℚ 1).val := by
  unfold R
  simp only [map_mul, map_add, I_atOne, mul_zero, add_zero, evalAt_E, evalAt_geom,
    Polynomial.eval_neg, u, Polynomial.eval_X, Polynomial.eval_one]
  rw [← mul_assoc, ← E_add, neg_add_cancel]
  simp [E]

private theorem denominator_constant : constantCoeff denominator = 1 := by
  simp [denominator]

private noncomputable def reciprocal : S := invOfUnit denominator 1

private theorem reciprocal_mul : reciprocal * denominator = 1 := by
  exact invOfUnit_mul _ _ (by simpa using denominator_constant)

private noncomputable def rate : S := x * (1 - x + x * C u) * reciprocal

private theorem du_R_rate : du R = -rate * R := by
  have hf := congrArg (reciprocal * ·) density_eq_R
  rw [← mul_assoc, reciprocal_mul, one_mul] at hf
  rw [du_R, hf, rate]
  have hD : (1 - x + x * C u) = denominator + x * K * C u := by
    unfold denominator K
    rw [map_mul, show (C w : S) = 1 - C u by change C (1 - u) = _; rw [map_sub, map_one]]
    ring
  rw [hD]
  linear_combination (x * R) * reciprocal_mul

private noncomputable def thresholdExponent : S := I rate

private theorem rate_constant : constantCoeff rate = 0 := by simp [rate]

private theorem thresholdExponent_constant : constantCoeff thresholdExponent = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, thresholdExponent, I, coeffwise, coeff_mk,
    coeff_zero_eq_constantCoeff_apply, rate_constant, map_zero]

private theorem zero_of_du_mul {B F : S} (hB : constantCoeff B = 0)
    (hF : du F = B * F) (h1 : evalAt 1 F = 0) : F = 0 := by
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h := congrArg (coeff n) hF
    rw [du_coeff, coeff_mul_range] at h
    have hsum : (∑ i ∈ range (n + 1), coeff i B * coeff (n-i) F) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hz : i = 0
      · simp [hz, coeff_zero_eq_constantCoeff_apply, hB]
      have hi' : n-i < n := by have := Finset.mem_range.mp hi; omega
      rw [ih _ hi', mul_zero]
    rw [hsum] at h
    have hc := Polynomial.eq_C_of_derivative_eq_zero h
    have hv := congrArg (coeff n) h1
    have he : (coeff n F).eval 1 = 0 := by
      simpa only [evalAt, coeff_map, Polynomial.coe_evalRingHom, map_zero] using hv
    have he0 : (coeff n F).coeff 0 = 0 := by
      simpa only [Polynomial.eval_C, he] using (congrArg (Polynomial.eval 1) hc).symm
    rw [hc, he0, map_zero]

private theorem evalAt_I (a : ℚ) (F : S) :
    evalAt a (I F) = coeffwise (integrate ℚ a 1) F := by
  apply PowerSeries.ext
  intro n
  simp only [evalAt, I, coeffwise, coeff_mk, coeff_map, Polynomial.coe_evalRingHom,
    Jfrom_apply, Polynomial.eval_sub, Polynomial.eval_C, integrate_apply]

private theorem evalAt_exp_subst (a : ℚ) (A : S) (hA : constantCoeff A = 0) :
    evalAt a ((exp P).subst A) = (exp ℚ).subst (evalAt a A) := by
  change (((exp P).subst A).map (Polynomial.evalRingHom a)) = _
  rw [map_subst (HasSubst.of_constantCoeff_zero hA), map_exp]
  rfl

private theorem R_eq_exp : R = geom * (exp P).subst thresholdExponent := by
  let G := geom * (exp P).subst thresholdExponent
  have hG : du G = -rate * G := by
    dsimp [G]
    rw [du_mul, du_geom, zero_mul, zero_add, du_exp _ thresholdExponent_constant,
      thresholdExponent, du_I]
    ring
  have hb : evalAt 1 (R - G) = 0 := by
    dsimp [G]
    rw [map_sub, map_mul, R_atOne, evalAt_geom, evalAt_exp_subst _ _ thresholdExponent_constant,
      thresholdExponent, I_atOne, subst_zero_eq_C_constantCoeff, constantCoeff_exp]
    simp
  have h := zero_of_du_mul (B := -rate) (F := R - G)
    (by rw [map_neg, rate_constant, neg_zero])
    (by rw [du_sub, du_R_rate, hG, mul_sub]) hb
  exact sub_eq_zero.mp h

private noncomputable def integrateSeries (F : S) : T :=
  coeffwise (integrate ℚ 0 1) F

private theorem integrateSeries_add (F G : S) :
    integrateSeries (F + G) = integrateSeries F + integrateSeries G :=
  coeffwise_add _ _ _

private theorem integrateSeries_X (F : S) :
    integrateSeries (x * F) = x * integrateSeries F :=
  coeffwise_X _ _

private theorem integrateSeries_du (F : S) :
    integrateSeries (du F) = evalAt 1 F - evalAt 0 F := by
  apply PowerSeries.ext
  intro n
  simp only [integrateSeries, coeffwise, coeff_mk, du_coeff, integrate_derivative, evalAt,
    map_sub, coeff_map, Polynomial.coe_evalRingHom]

private theorem integrateSeries_reflect (F : S) :
    integrateSeries (PowerSeries.map (Polynomial.compRingHom w) F) = integrateSeries F := by
  apply PowerSeries.ext
  intro n
  simp only [integrateSeries, coeffwise, coeff_mk, coeff_map, Polynomial.coe_compRingHom_apply]
  let p := coeff n F
  have h := integrate_derivative ℚ 0 1 ((primitive ℚ p).comp w)
  change integrate ℚ 0 1 (p.comp w) = integrate ℚ 0 1 p
  rw [w, u, Polynomial.derivative_comp_one_sub_X, derivative_primitive, map_neg,
    Polynomial.eval_comp, Polynomial.eval_comp] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self, sub_zero] at h
  rw [integrate_apply ℚ 0 1 p]
  change integrate ℚ 0 1 (p.comp (1 - Polynomial.X)) = _
  linear_combination -h

private theorem reflect_denominator :
    PowerSeries.map (Polynomial.compRingHom w) denominator = denominator := by
  have hw : Polynomial.compRingHom w w = u := by
    simp [w, u, Polynomial.sub_comp]
  have hu : Polynomial.compRingHom w u = w := Polynomial.X_comp
  unfold denominator
  rw [map_sub, map_sub, map_one, map_X, map_mul, map_pow, map_X, map_C, map_mul, hu, hw,
    mul_comm w u]

private theorem reflect_reciprocal :
    PowerSeries.map (Polynomial.compRingHom w) reciprocal = reciprocal := by
  let M := PowerSeries.map (Polynomial.compRingHom w)
  have h : M reciprocal * denominator = 1 := by
    simpa only [map_mul, map_one, M, reflect_denominator] using congrArg M reciprocal_mul
  calc
    M reciprocal = (M reciprocal * denominator) * reciprocal := by
      rw [mul_assoc, mul_comm denominator reciprocal, reciprocal_mul, mul_one]
    _ = reciprocal := by rw [h, one_mul]

private theorem rate_reflect_add :
    rate + PowerSeries.map (Polynomial.compRingHom w) rate =
      ((x * reciprocal - x * (x * reciprocal)) + x * reciprocal) := by
  have hu : Polynomial.compRingHom w u = w := Polynomial.X_comp
  have hw : (C w : S) = 1 - C u := by rw [w, map_sub, map_one]
  conv_lhs => enter [2]; rw [rate, map_mul, map_mul, map_X, map_add, map_sub, map_one,
    map_X, map_mul, map_X, map_C, hu, reflect_reciprocal, hw]
  unfold rate
  ring

/-- The integral of the reciprocal denominator in the scaled threshold variable. -/
private noncomputable def paperIntegral : T := integrateSeries (x * reciprocal)

private noncomputable def paperExponent : T :=
  (1 - x * C (1 / 2 : ℚ)) * paperIntegral

private theorem thresholdExponent_atZero : evalAt 0 thresholdExponent = paperExponent := by
  have h := congrArg integrateSeries rate_reflect_add
  rw [integrateSeries_add, integrateSeries_reflect, integrateSeries_add] at h
  have hs (F G : S) : integrateSeries (F - G) = integrateSeries F - integrateSeries G := by
    apply PowerSeries.ext
    intro n
    simp only [integrateSeries, coeffwise, coeff_mk, map_sub]
  rw [hs, integrateSeries_X (x * reciprocal)] at h
  change integrateSeries rate + integrateSeries rate =
    paperIntegral - x * paperIntegral + paperIntegral at h
  have hhalf : (C (1 / 2 : ℚ) : T) + C (1 / 2 : ℚ) = 1 := by
    rw [← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one]
  rw [thresholdExponent, evalAt_I, paperExponent]
  change integrateSeries rate = _
  linear_combination C (1 / 2 : ℚ) * h - integrateSeries rate * hhalf
    + paperIntegral * hhalf

private noncomputable def boundary : S := (1 + x * C u) * R

private theorem du_boundary : du boundary = -(x * (density + density)) := by
  have hw : (C w : S) = 1 - C u := by rw [w, map_sub, map_one]
  have hu : ((u : P).derivative) = 1 := Polynomial.derivative_X
  rw [boundary, du_mul, du_add, du_one, du_mul x, du_X, du_C, hu, map_one, zero_mul,
    mul_one, zero_add, zero_add, du_R]
  have h := density_eq_R
  unfold denominator at h
  unfold K
  rw [map_mul, hw] at h
  rw [hw]
  linear_combination x * h

private theorem boundary_integral :
    x * (integrateSeries density + integrateSeries density) =
      evalAt 0 R - (1 + x) * (invOneSubPow ℚ 1).val := by
  have h := integrateSeries_du boundary
  have hi (F : S) : integrateSeries (-F) = -integrateSeries F := coeffwise_neg _ _
  have hb (a : ℚ) : evalAt a boundary = (1 + x * C a) * evalAt a R := by
    simp only [boundary, map_mul, map_add, map_one, evalAt, map_X, map_C,
      Polynomial.coe_evalRingHom, u, Polynomial.eval_X]
  rw [du_boundary, hi, integrateSeries_X, integrateSeries_add, hb 0, hb 1,
    map_zero, mul_zero, add_zero, one_mul, map_one, mul_one, R_atOne] at h
  linear_combination -h

private theorem integrate_weight (n : ℕ) (e : Fin n) :
    integrate ℚ 0 1 (thresholdWeight n e) = 1 / (n.factorial : ℚ) := by
  have h := _root_.Song1122.Threshold.integrate_dividedPowers (R := ℚ) 0 1 (e : ℕ) (n - 1 - e)
  have hn : (e : ℕ) + (n - 1 - e) + 1 = n := by have := e.isLt; omega
  simpa only [thresholdWeight, w, u, map_zero, sub_zero, map_one, hn,
    dividedPower, one_pow, one_mul, Algebra.algebraMap_self_apply, one_div] using h

open D5.S3.Combinatorics.Permutation.Cayley.MaximumAvoidanceRefutation in
/-- The exponential generating series of the original 1122-avoiding Cayley words. -/
public noncomputable def avoidanceEGF : PowerSeries ℚ :=
  PowerSeries.mk fun n => (avoiderCount n p1122 : ℚ) / n.factorial

private theorem coeff_integrated_density (n : ℕ) :
    coeff n (x * integrateSeries density) =
      ∑ e : Fin n, (count n e : ℚ) / n.factorial := by
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ n =>
    rw [coeff_succ_X_mul, integrateSeries, coeffwise, coeff_mk, density, coeff_mk, densityCoeff, map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Polynomial.C_eq_natCast, integrate_C_mul, integrate_weight]
    simp only [div_eq_mul_inv, one_mul]

private theorem avoidanceEGF_density :
    avoidanceEGF = (invOneSubPow ℚ 1).val + x * integrateSeries density := by
  apply PowerSeries.ext
  intro n
  rw [avoidanceEGF, coeff_mk, avoiderCount_eq_sum_count, Fin.sum_univ_castSucc,
    Nat.cast_add, Nat.cast_sum, add_div, map_add, coeff_integrated_density]
  simp only [Fin.val_last, Fin.val_castSucc, all_distinct_count]
  rw [div_self (by positivity), ← evalAt_geom 0]
  simp only [evalAt, coeff_map, coeff_geom, map_one, div_eq_mul_inv, Finset.sum_mul, add_comm]

/-- The paper's exponential generating function, expressed over rational formal power series. -/
@[expose] public noncomputable def paperEGF : PowerSeries ℚ :=
  C (1 / 2 : ℚ) *
    (1 + (invOneSubPow ℚ 1).val *
      (exp ℚ).subst ((1 - x * C (1 / 2 : ℚ)) *
        PowerSeries.mk fun n =>
          integrate ℚ 0 1 (coeff n (x * invOfUnit
            (1 - x - x ^ 2 * C (Polynomial.X * (1 - Polynomial.X) : ℚ[X])) 1))))

/-- At every length, the original 1122-avoider counts have the stated EGF. -/
public theorem avoidanceEGF_eq_paperEGF : avoidanceEGF = paperEGF := by
  have hR : evalAt 0 R = (invOneSubPow ℚ 1).val * (exp ℚ).subst paperExponent := by
    rw [R_eq_exp, map_mul, evalAt_geom, evalAt_exp_subst _ _ thresholdExponent_constant,
      thresholdExponent_atZero]
  have hgeom : (1 - x) * (invOneSubPow ℚ 1).val = 1 := by
    have h := congrArg (evalAt 0) geom_mul
    rw [map_mul, map_sub, map_one, evalAt_geom] at h
    simpa only [evalAt, map_X, map_one] using h
  have hpaper : paperEGF =
      C (1 / 2 : ℚ) * (1 + (invOneSubPow ℚ 1).val * (exp ℚ).subst paperExponent) := by
    unfold paperEGF paperExponent paperIntegral integrateSeries coeffwise reciprocal denominator
    unfold u w
    rfl
  rw [avoidanceEGF_density, hpaper, ← hR]
  have hhalf : (C (1 / 2 : ℚ) : T) + C (1 / 2 : ℚ) = 1 := by
    rw [← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one]
  linear_combination C (1 / 2 : ℚ) * (boundary_integral + hgeom) -
    ((invOneSubPow ℚ 1).val + x * integrateSeries density) * hhalf


end D5.S3.Combinatorics.Permutation.Cayley.Song1122
