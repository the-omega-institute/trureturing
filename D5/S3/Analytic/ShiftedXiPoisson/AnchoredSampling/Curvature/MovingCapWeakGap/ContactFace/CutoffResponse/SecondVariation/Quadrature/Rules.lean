/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Quadrature/Rules
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Exact quadrature for the reflected angle and two unit-interval polynomial factors. -/

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Basic.Real.Basic

/-! Exact quadrature for the reflected angle and two unit-interval polynomial factors. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature

noncomputable section

open Polynomial Real Set MeasureTheory
open scoped Interval

def reflectedAngularPolynomial (P : MvPolynomial (Fin 2) ℝ) : ℝ[X] :=
  ∑ e ∈ P.support,
    if Even (e 1) then 0 else C (2*P.coeff e) * X^(e 0) * (1-X^2)^(e 1/2)

private theorem reflectedAngularPolynomial_natDegree_le
    {P : MvPolynomial (Fin 2) ℝ} {n : ℕ} (hP : P.totalDegree ≤ n+1) :
    (reflectedAngularPolynomial P).natDegree ≤ n := by
  classical
  unfold reflectedAngularPolynomial
  apply natDegree_sum_le_of_forall_le
  intro e he
  split_ifs with hEven
  · simpa
  have hExp := (MvPolynomial.le_totalDegree he).trans hP
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hExp
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hEven
  have hQuadratic : (1-X^2 : ℝ[X]).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (by simp)
  have hMonomial : (C (2*P.coeff e) * X^(e 0) : ℝ[X]).natDegree ≤ e 0 :=
    natDegree_C_mul_X_pow_le _ _
  have hPower : ((1-X^2 : ℝ[X])^(e 1/2)).natDegree ≤ (e 1/2)*2 :=
    natDegree_pow_le_of_le _ hQuadratic
  exact (natDegree_mul_le_of_le hMonomial hPower).trans (by omega)


open Real Set

private theorem angular_odd_sine_substitution (j k : ℕ) :
    (∫ θ in (0:ℝ)..π, cos θ ^ j * sin θ ^ (2*k+1)) =
      ∫ x in (-1:ℝ)..1, x^j*(1-x^2)^k := by
  let q (x : ℝ) := x^j*(1-x^2)^k
  have hq : Continuous q := by unfold q; fun_prop
  have h := intervalIntegral.integral_comp_mul_deriv
      (a := 0) (b := π) (f := cos) (f' := fun t => -sin t) (g := q)
      (fun θ _ => hasDerivAt_cos θ) continuous_sin.neg.continuousOn hq
  rw [cos_zero,cos_pi,intervalIntegral.integral_symm (a := -1) (b := 1)] at h
  have hNeg : (fun θ => (q ∘ cos) θ * (-sin θ)) =
      fun θ => -(cos θ^j*sin θ^(2*k+1)) := by
    funext θ
    simp only [q,Function.comp_apply,pow_succ (sin θ) (2*k),pow_mul (sin θ) 2 k,
      ← sin_sq]
    ring
  rw [hNeg,intervalIntegral.integral_neg] at h
  exact neg_injective h

private theorem reflected_angular_monomial_difference (j m : ℕ) :
    (∫ θ in (0:ℝ)..π, cos θ^j*sin θ^m) -
      (∫ θ in -π..0, cos θ^j*sin θ^m) =
    if Even m then 0 else 2 * ∫ x in (-1:ℝ)..1, x^j*(1-x^2)^(m/2) := by
  let F (θ : ℝ) := cos θ^j*sin θ^m
  have hReflect : (∫ θ in -π..0, F θ) = ∫ θ in (0:ℝ)..π, F (-θ) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  change (∫ θ in (0:ℝ)..π, F θ) - (∫ θ in -π..0, F θ) = _
  rw [hReflect]
  split_ifs with hm
  · simp only [F,cos_neg,sin_neg,hm.neg_pow,sub_self]
  · obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hm
    have hOdd : Odd m := ⟨k,hk⟩
    have hF : (fun θ => F (-θ)) = fun θ => -F θ := by
      funext θ
      simp [F,hOdd.neg_pow]
    rw [hF,intervalIntegral.integral_neg,sub_neg_eq_add,← two_mul]
    have hHalf : m/2 = k := by omega
    dsimp only [F]
    rw [hHalf,hk]
    exact congrArg (fun r : ℝ => 2*r) (angular_odd_sine_substitution j k)



private theorem integral_reflected_angular_polynomial (P : MvPolynomial (Fin 2) ℝ) :
    let f (θ : ℝ) := MvPolynomial.eval ![cos θ, sin θ] P
    (∫ θ in (0:ℝ)..π, f θ) - (∫ θ in -π..0, f θ) =
      ∫ x in (-1:ℝ)..1, (reflectedAngularPolynomial P).eval x := by
  classical
  intro f
  let term (e : Fin 2 →₀ ℕ) (θ : ℝ) :=
    P.coeff e * (cos θ^(e 0)*sin θ^(e 1))
  have hEval (θ : ℝ) : f θ = ∑ e ∈ P.support, term e θ := by
    rw [show f θ = MvPolynomial.eval ![cos θ, sin θ] P from rfl,
      MvPolynomial.eval_eq', Finset.sum_congr rfl]
    intro e he
    simp [Fin.prod_univ_two, term]
  have hStep (a b : ℝ) : (∫ θ in a..b, f θ) =
      ∑ e ∈ P.support, ∫ θ in a..b, term e θ := by
    simp only [hEval]
    apply intervalIntegral.integral_finsetSum
    intro e he
    exact (show Continuous (term e) by unfold term; fun_prop).intervalIntegrable _ _
  let univTerm (e : Fin 2 →₀ ℕ) : ℝ[X] :=
    if Even (e 1) then 0 else C (2*P.coeff e) * X^(e 0) * (1-X^2)^(e 1/2)
  have hOther : (∫ x in (-1:ℝ)..1, (reflectedAngularPolynomial P).eval x) =
      ∑ e ∈ P.support, ∫ x in (-1:ℝ)..1, (univTerm e).eval x := by
    simp only [reflectedAngularPolynomial, ← show
      (∑ e ∈ P.support, univTerm e) = reflectedAngularPolynomial P from rfl]
    change (∫ x in (-1:ℝ)..1, (∑ e ∈ P.support, univTerm e).eval x) = _
    simp only [Polynomial.eval_finsetSum]
    apply intervalIntegral.integral_finsetSum
    intro e he
    exact (univTerm e).continuous.intervalIntegrable _ _
  rw [hStep,hStep,hOther,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e he
  simp only [term, intervalIntegral.integral_const_mul, ← mul_sub]
  rw [reflected_angular_monomial_difference]
  by_cases hEven : Even (e 1)
  · simp [univTerm,hEven]
  · simp only [univTerm,hEven,if_false,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_one]
    have hFun : (fun x : ℝ => 2 * P.coeff e * x^(e 0) * (1-x^2)^(e 1/2)) =
        fun x => (2 * P.coeff e) * (x^(e 0) * (1-x^2)^(e 1/2)) := by
      funext x
      ring
    rw [hFun, intervalIntegral.integral_const_mul]
    ring



def smallNodeSquared : ℝ := (3-2*√(6/5:ℝ))/7
def largeNodeSquared : ℝ := (3+2*√(6/5:ℝ))/7
def smallWeight : ℝ := (18+√(30:ℝ))/36
def largeWeight : ℝ := (18-√(30:ℝ))/36

private theorem node_squared_pos : 0 < smallNodeSquared ∧ 0 < largeNodeSquared := by
  have hu := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6/5)
  have hp := Real.sqrt_nonneg (6/5:ℝ)
  have hu' : √(6/5:ℝ) < 3/2 := by
    by_contra! h
    nlinarith [sq_nonneg (√(6/5:ℝ)-3/2)]
  dsimp [smallNodeSquared,largeNodeSquared]
  constructor <;> linarith

private theorem weighted_squared_moments (i : ℕ) (hi : i ≤ 3) :
    2*(smallWeight*smallNodeSquared^i+largeWeight*largeNodeSquared^i) =
      2/(2*(i:ℝ)+1) := by
  have hu := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6/5)
  have hv : √(30:ℝ) = 5*√(6/5:ℝ) := by
    rw [show (30:ℝ) = 5^2*(6/5) by norm_num, Real.sqrt_mul (by positivity)]
    norm_num
  dsimp only [smallWeight,largeWeight,smallNodeSquared,largeNodeSquared]
  rw [hv]
  generalize √(6/5:ℝ) = u at *
  interval_cases i <;> norm_num
  all_goals nlinarith only [hu, congrArg (fun x : ℝ => x*u) hu,
    congrArg (fun x : ℝ => x*u^2) hu]

private theorem four_node_evaluates_monomial (n : ℕ) (hn : n ≤ 7) :
    let x := √smallNodeSquared
    let y := √largeNodeSquared
    smallWeight *((-x)^n+x^n) + largeWeight*((-y)^n+y^n) =
      ∫ z in (-1:ℝ)..1, z^n := by
  intro x y
  have h₁ : x*x = smallNodeSquared := by simpa [x,pow_two] using sq_sqrt node_squared_pos.1.le
  have h₂ : y*y = largeNodeSquared := by simpa [y,pow_two] using sq_sqrt node_squared_pos.2.le
  rw [integral_pow]
  by_cases h : Even n
  · obtain ⟨i, rfl⟩ := h
    have hi : i ≤ 3 := by omega
    rw [← two_mul i]
    have hPow (v : ℝ) : v^(2*i) = (v*v)^i := by rw [pow_mul,pow_two]
    rw [hPow (-x),hPow x,hPow (-y),hPow y]
    simp only [neg_mul_neg,h₁,h₂,one_pow]
    have hm := weighted_squared_moments i hi
    have he : (-1:ℝ)^(2*i+1) = -1 := by
      rw [pow_succ,pow_mul]
      norm_num
    rw [he]
    push_cast
    convert hm using 1 <;> ring
  · have hn' : Odd n := Nat.not_even_iff_odd.mp h
    obtain ⟨i,rfl⟩ := hn'
    have ho : Odd (2*i+1) := ⟨i,rfl⟩
    have he := ho.neg_pow x
    have hf := ho.neg_pow y
    have hg : (-1:ℝ)^(2*i+1+1) = 1 := by
      rw [show 2*i+1+1=2*(i+1) by omega,pow_mul]
      norm_num
    rw [he,hf,hg]
    simp


private theorem four_node_evaluates_polynomial (coefficient : Fin 8 → ℝ) :
    let P (x : ℝ) := ∑ i : Fin 8, coefficient i * x^i.val
    let x := √smallNodeSquared
    let y := √largeNodeSquared
    smallWeight*(P (-x)+P x)+largeWeight*(P (-y)+P y) =
      ∫ z in (-1:ℝ)..1, P z := by
  intro P x y
  have hInt (i : Fin 8) :
      IntervalIntegrable (fun z : ℝ => coefficient i * z^i.val) MeasureTheory.volume (-1) 1 :=
    (by fun_prop : Continuous (fun z : ℝ => coefficient i * z^i.val)).intervalIntegrable ..
  dsimp only [P]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hInt i)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul,
    ← four_node_evaluates_monomial i.val (by omega)]
  dsimp [x,y]
  ring



private theorem four_node_integrates_reflected_angular_polynomial
    (P : MvPolynomial (Fin 2) ℝ) (hDegree : P.totalDegree ≤ 7) :
    let f (θ : ℝ) := MvPolynomial.eval ![cos θ, sin θ] P
    let Q := reflectedAngularPolynomial P
    let x := √smallNodeSquared
    let y := √largeNodeSquared
    (∫ θ in (0:ℝ)..π, f θ) - (∫ θ in -π..0, f θ) =
      smallWeight*(Q.eval (-x)+Q.eval x)+largeWeight*(Q.eval (-y)+Q.eval y) := by
  intro f Q x y
  rw [integral_reflected_angular_polynomial P]
  have hDegreeQ : Q.natDegree < 8 :=
    (reflectedAngularPolynomial_natDegree_le (n := 6) hDegree).trans_lt (by decide)
  have hEval (z : ℝ) : Q.eval z = ∑ i : Fin 8, Q.coeff i.val * z^i.val := by
    rw [Polynomial.eval_eq_sum_range' hDegreeQ]
    exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => Q.coeff i * z^i) 8).symm
  change (∫ z in (-1:ℝ)..1, Q.eval z) = _
  simpa only [hEval] using (four_node_evaluates_polynomial (fun i => Q.coeff i.val)).symm



private theorem integral_contact_angular_sign {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ θ in Ioo (-π) π, (if 0 < sin θ then (1:ℝ) else -1) * f θ) =
      (∫ θ in (0:ℝ)..π, f θ) - (∫ θ in -π..0, f θ) := by
  let g (θ : ℝ) := (if 0 < sin θ then (1:ℝ) else -1) * f θ
  have hNeg : (∫ θ in -π..0, g θ) = -(∫ θ in -π..0, f θ) := by
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le (show -π ≤ 0 by linarith [pi_pos]),
      intervalIntegral.integral_of_le (show -π ≤ 0 by linarith [pi_pos]), ← restrict_Ioo_eq_restrict_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    have hSin : sin θ < 0 := by
      have h := sin_pos_of_pos_of_lt_pi (x := -θ) (by linarith [hθ.2]) (by linarith [hθ.1])
      rw [sin_neg] at h
      linarith
    simp [g, hSin.not_gt]
  have hPos : (∫ θ in (0:ℝ)..π, g θ) = ∫ θ in (0:ℝ)..π, f θ := by
    rw [intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le pi_pos.le,
      ← restrict_Ioo_eq_restrict_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    simp [g, sin_pos_of_pos_of_lt_pi hθ.1 hθ.2]
  have hgI (a b : ℝ) : IntervalIntegrable g volume a b := by
    refine IntervalIntegrable.mono_fun (hf.intervalIntegrable a b) ?_ ?_
    · exact (((continuous_const.measurable.ite (measurableSet_lt measurable_const continuous_sin.measurable)
        continuous_const.measurable).mul hf.measurable).aestronglyMeasurable)
    · filter_upwards with θ
      simp only [g, norm_mul]
      split_ifs <;> simp
  change (∫ θ in Ioo (-π) π, g θ) = _
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    ← intervalIntegral.integral_add_adjacent_intervals (hgI (-π) 0) (hgI 0 π),
    hNeg,hPos]
  ring

theorem quadrature_contact_angular_sign (P : MvPolynomial (Fin 2) ℝ) (hDegree : P.totalDegree ≤ 7) :
    let Q := reflectedAngularPolynomial P
    let x := √smallNodeSquared
    let y := √largeNodeSquared
    (∫ θ in Ioo (-π) π,
      (if 0 < sin θ then (1:ℝ) else -1) * MvPolynomial.eval ![cos θ, sin θ] P) =
      smallWeight*(Q.eval (-x)+Q.eval x)+largeWeight*(Q.eval (-y)+Q.eval y) := by
  intro Q x y
  have hCont : Continuous (fun θ => MvPolynomial.eval ![cos θ, sin θ] P) := by
    simp only [MvPolynomial.eval_eq',Fin.prod_univ_two]
    exact continuous_finsetSum _ fun i _ => by
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
      fun_prop
  rw [integral_contact_angular_sign hCont]
  exact four_node_integrates_reflected_angular_polynomial P hDegree


private theorem reflected_angular_polynomial_eval_of_sq (P : MvPolynomial (Fin 2) ℝ) {x s : ℝ}
    (hs : s ≠ 0) (hsq : s^2 = 1-x^2) :
    s * (reflectedAngularPolynomial P).eval x =
      MvPolynomial.eval ![x,s] P - MvPolynomial.eval ![x,-s] P := by
  classical
  simp only [reflectedAngularPolynomial, Polynomial.eval_finsetSum,
    MvPolynomial.eval_eq', Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hEven : Even (e 1)
  · simp [hEven, hEven.neg_pow]
  · obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hEven
    have hOdd : Odd (e 1) := ⟨k,hk⟩
    have hHalf : e 1/2 = k := by omega
    have hPower : s^(e 1) = (1-x^2)^k*s := by
      rw [hk,pow_succ,pow_mul,hsq]
    simp only [hEven, ite_false, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
      hOdd.neg_pow,hHalf,hPower]
    ring

theorem reflected_angular_polynomial_eval (P : MvPolynomial (Fin 2) ℝ) {x : ℝ}
    (hx : |x| < 1) :
    let s := √(1-x^2)
    (reflectedAngularPolynomial P).eval x =
      (MvPolynomial.eval ![x,s] P - MvPolynomial.eval ![x,-s] P)/s := by
  intro s
  have h : 0 < 1-x^2 := by
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hx
    nlinarith only [mul_pos (show 0 < 1-x by linarith) (show 0 < 1+x by linarith)]
  have hpos : 0 < s := Real.sqrt_pos.mpr h
  exact (eq_div_iff hpos.ne').2 (by
    rw [mul_comm]
    exact reflected_angular_polynomial_eval_of_sq P hpos.ne' (Real.sq_sqrt h.le))


private theorem interval_monomial_average (c : ℝ) (n : ℕ) :
    (∫ z in (0:ℝ)..1, c*z^n) = c/(n+1) := by
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp [div_eq_mul_inv]

private theorem polar_coefficient_inner_moments (a b c d : ℝ) :
    (∫ β in (0:ℝ)..1, ∫ z in (0:ℝ)..1, (a+d*β^2)*z^2+b*z^3+c*z^4) =
      a/3+b/4+c/5+d/9 := by
  have hint (c' : ℝ) (n : ℕ) :
      IntervalIntegrable (fun z => c' * z^n) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 1
  have hInner (β : ℝ) :
      (∫ z in (0:ℝ)..1, (a+d*β^2)*z^2+b*z^3+c*z^4) =
        (a+d*β^2)/3+b/4+c/5 := by
    have h₂ := hint (a+d*β^2) 2
    have h₃ := hint b 3
    have h₄ := hint c 4
    rw [intervalIntegral.integral_add (h₂.add h₃) h₄, intervalIntegral.integral_add h₂ h₃,
      interval_monomial_average,interval_monomial_average,interval_monomial_average]
    norm_num
  simp_rw [hInner]
  have hSum (β : ℝ) : (a+d*β^2)/3+b/4+c/5 = (a/3+b/4+c/5)+(d/3)*β^2 := by ring
  simp_rw [hSum]
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1) (hint (d/3) 2),
    intervalIntegral.integral_const,interval_monomial_average]
  norm_num [smul_eq_mul]
  ring


theorem polar_coefficient_inner_quadrature (f : ℝ → ℝ → ℝ) (a b c d : ℝ)
    (h : ∀ β z : ℝ, f β z = (a+d*β^2)*z^2+b*z^3+c*z^4) :
    let Q (β : ℝ) := (9/40)*f β (1/3)+(9/20)*f β (2/3)+(13/120)*f β 1
    (∫ β in (0:ℝ)..1, ∫ z in (0:ℝ)..1, f β z) = (2*Q 0+Q 1)/3 := by
  intro Q
  simp_rw [h]
  rw [polar_coefficient_inner_moments]
  dsimp only [Q]
  rw [h,h,h,h,h,h]
  ring

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature
