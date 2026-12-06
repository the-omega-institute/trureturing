/- GID: D5/S3/Quantum/QuantumChannels/PrescribedClockFifthRevival
   generality: I
   mirror-B: D5/B/S3/Quantum/QuantumChannels/PrescribedClockFifthRevival
   mirror-E: none(waiver:boundary-clock-rigidity)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/QuantumChannels/PrescribedClockFifthRevival.claim; result=D5/S3/Quantum/QuantumChannels/PrescribedClockFifthRevival.result; claim=D5/S3/Quantum/QuantumChannels/PrescribedClockFifthRevival.claim
   digest: Three observed stationary clock coherences at the prescribed-time pinching threshold force full visibility at the fifth step. -/

import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
open ComplexConjugate
namespace D5.S3.Quantum.QuantumChannels.PrescribedClockFifthRevival

/-- The kth coherence of a stationary clock, sampled at multiples of one proper-time increment. -/
def moment (w : Fin 3 → ℝ) (u : Fin 3 → Circle) (k : ℤ) : ℂ :=
  ∑ a, (w a : ℂ) * (u a : ℂ)^k

private theorem moment_neg (w : Fin 3 → ℝ) (u : Fin 3 → Circle) (k : ℤ) :
    moment w u (-k) = conj (moment w u k) := by
  simp only [moment, map_sum, map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  simpa only [Circle.coe_inv, Circle.coe_zpow, zpow_neg] using
    Circle.coe_inv_eq_conj (u a ^ k)

private def T (a b d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, conj a, conj b, conj d; a, 1, conj a, conj b; b, a, 1, conj a; d, b, a, 1]

private theorem toeplitz (w : Fin 3 → ℝ) (u : Fin 3 → Circle) (hw : ∑ a, w a=1) :
    T (moment w u 1) (moment w u 2) (moment w u 3) =
    (fun i j : Fin 4 => moment w u ((i.val : ℤ) - j.val)) := by
  have h0 : moment w u 0 = 1 := by simpa [moment, ← Complex.ofReal_sum] using congrArg Complex.ofReal hw
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [T, moment_neg, h0]

private theorem singular (w : Fin 3 → ℝ) (u : Fin 3 → Circle) (hw : ∑ a, w a=1) :
    (T (moment w u 1) (moment w u 2) (moment w u 3)).det=0 := by
  let A : Matrix (Fin 4) (Fin 3) ℂ := fun i e => (w e : ℂ) * (u e : ℂ) ^ (i.val : ℤ)
  let B : Matrix (Fin 3) (Fin 4) ℂ := fun e j => (u e : ℂ) ^ (-(j.val : ℤ))
  rw [toeplitz w u hw]
  have hg : (fun i j : Fin 4 => moment w u ((i.val : ℤ) - j.val)) = A * B := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [moment, A, B]
    apply Finset.sum_congr rfl
    intro e _
    rw [mul_assoc, ← zpow_add₀ (Circle.coe_ne_zero _), sub_eq_add_neg]
  rw [hg]
  by_contra hn
  have hunit := (Matrix.isUnit_iff_isUnit_det (A*B)).mpr (isUnit_iff_ne_zero.mpr hn)
  have hfull := (A*B).rank_of_isUnit hunit
  have hle := (Matrix.rank_mul_le_left A B).trans A.rank_le_width
  simp only [Fintype.card_fin] at hfull
  omega

private theorem det_expr (a b d : ℂ) :
    (T a b d).det =
    (1 * (1 * (1 - conj a*a) - conj a*(a-conj a*b) + conj b*(a*a-b)) -
     conj a * (a*(1-conj a*a) - conj a*(b-conj a*d) + conj b*(b*a-d)) +
     conj b * (a*(a-conj a*b) - (b-conj a*d) + conj b*(b*b-a*d)) -
     conj d * (a*(a*a-b) - (b*a-d) + conj a*(b*b-a*d))) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, T, Fin.succAbove]
  ring


/-- The unmeasured fourth-time extension is singular, forcing the normalized second moment. -/
private theorem forced_phase (w : Fin 3 → ℝ) (u : Fin 3 → Circle) (hw : ∑ a, w a = 1)
    (c : ℝ) (hc : 0<c) (ht : 5*c^2=1) (q : ℂ) (hq : ‖q‖=c)
    (h1 : moment w u 1 = c) (h2 : moment w u 2 = q) (h3 : moment w u 3 = q) :
    q = -(c : ℂ) := by
  have hD := singular w u hw
  rw [h1, h2, h3, det_expr, Complex.conj_ofReal] at hD
  have hN : q * conj q = (c : ℂ)^2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hq, Complex.ofReal_pow]
  have hS := Complex.add_conj q
  push_cast at hS
  have hform : (1 - (c:ℂ)^2)*(1-5*(c:ℂ)^2) +
      4*(c:ℂ)^2*(1-c)*((q.re:ℂ)+c)=0 := by
    linear_combination hD - (-3+4*(c:ℂ)+q*conj q-c*conj q-c*q)*hN -
      (2*(c:ℂ)^2*(1-c))*hS
  have ht' : 5 * (c:ℂ)^2=1 := by exact_mod_cast ht
  rw [ht', sub_self, mul_zero, zero_add] at hform
  have ha : (4*(c:ℂ)^2*(1-c)) ≠ 0 := by
    exact_mod_cast (show 4*c^2*(1-c) ≠ 0 by
      have : c < 1 := by nlinarith [sq_nonneg (c-1)]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc.ne')) (by linarith))
  have hre : q.re = -c := by
    have h := (mul_eq_zero.mp hform).resolve_left ha
    exact_mod_cast (eq_neg_of_add_eq_zero_left h)
  have hn : q.re*q.re+q.im*q.im=c^2 := by
    simpa [Complex.normSq_apply, ← hq] using Complex.normSq_eq_norm_sq q
  apply Complex.ext
  · simpa using hre
  · simp
    rw [hre] at hn
    nlinarith [sq_nonneg q.im]


private def cubic (b : ℝ) (z : ℂ) : ℂ := z^3 - b*z^2 + b*z - 1

private theorem cubic_square (b : ℝ) (u : Circle) :
    cubic b u * conj (cubic b u) =
    (2+2*(b:ℂ)^2) - (2*b+(b:ℂ)^2)*((u:ℂ)^(1:ℤ)+(u:ℂ)^(-1:ℤ)) +
    2*b*((u:ℂ)^(2:ℤ)+(u:ℂ)^(-2:ℤ)) - ((u:ℂ)^(3:ℤ)+(u:ℂ)^(-3:ℤ)) := by
  have hu : conj (u:ℂ) = (u:ℂ)⁻¹ := (Circle.coe_inv_eq_conj u).symm
  simp [cubic, hu, zpow_neg]
  field_simp
  ring

/-- The cubic contact polynomial vanishes at every positively populated phase. -/
private theorem support (w : Fin 3 → ℝ) (u : Fin 3 → Circle) (hw : ∑ a, w a = 1)
    (hp : ∀ j, 0 < w j) (c : ℝ) (ht : 5*c^2=1)
    (h1 : moment w u 1 = c) (h2 : moment w u 2 = -(c : ℂ))
    (h3 : moment w u 3 = -(c : ℂ)) (e : Fin 3) : (u e : ℂ)^5=1 := by
  let b := (1+5*c)/2
  have hb : b^2=b+1 := by dsimp [b]; nlinarith
  have h0 : moment w u 0 = 1 := by simpa [moment, ← Complex.ofReal_sum] using congrArg Complex.ofReal hw
  have hs : ∑ a, (w a:ℂ) * (cubic b (u a)*conj (cubic b (u a))) =
      (2+2*(b:ℂ)^2)* moment w u 0 -
      (2*b+(b:ℂ)^2)*(moment w u 1+moment w u (-1)) +
      2*b*(moment w u 2+moment w u (-2)) - (moment w u 3+moment w u (-3)) := by
    simp only [cubic_square, moment, zpow_zero, mul_one, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [Fin.sum_univ_succ]
    ring
  have hzero : ∑ a, (w a:ℂ) * (cubic b (u a)*conj (cubic b (u a))) = 0 := by
    rw [hs, moment_neg, moment_neg, moment_neg, h0, h1, h2, h3]
    simp only [Complex.conj_ofReal, map_neg, mul_one]
    have h' : (2+2*b^2) - (2*b+b^2)*(c+c) + 2*b*(-c+-c) - (-c+-c) = 0 := by
      dsimp [b]
      linear_combination (-(5/2) - 5*c/2) * ht
    exact_mod_cast h'
  have hz : ∑ a, w a * Complex.normSq (cubic b (u a)) = 0 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero, ← Complex.mul_conj] using hzero
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_nonneg (hp a).le (Complex.normSq_nonneg _))).mp hz e (Finset.mem_univ _)
  have hroot := Complex.normSq_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hp e).ne')
  have hb' : (b : ℂ)^2=b+1 := by exact_mod_cast hb
  unfold cubic at hroot
  linear_combination (((u e:ℂ)^2+b*(u e:ℂ)+1)*hroot) +
    (((u e:ℂ)^3-(u e:ℂ)^2)*hb')


private theorem shift (w : Fin 3 → ℝ) (u : Fin 3 → Circle) (r : Circle) (k : ℤ) :
    moment w (fun e => u e / r) k = moment w u k / (r : ℂ)^k := by
  simp only [moment, Circle.coe_div, div_zpow]
  simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]

/-- A three-energy clock matches the three-arm pinching data at the threshold but has imperfect fifth-step visibility. -/
def claim : Prop := ∃ (w : Fin 3 → ℝ) (u : Fin 3 → Circle) (c : ℝ),
    (∀ e, 0 < w e) ∧ ∑ e, w e = 1 ∧ 0 < c ∧ 5*c^2 = 1 ∧
    ‖moment w u 1‖ = c ∧ ‖moment w u 2‖ = c ∧
    moment w u 1 * moment w u 2 = (c:ℂ) * moment w u 3 ∧ ‖moment w u 5‖ ≠ 1

/-- Every matched three-energy clock fully revives at the fifth elapsed-time step. -/
theorem result : ¬ claim := by
  rintro ⟨w,u,c,hp,hw,hc,ht,h1,h2,htr,hbad⟩
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let r : Circle := ⟨moment w u 1 / (c:ℂ), by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, div_self hc.ne']⟩
  let v := fun e => u e / r
  have hr : moment w u 1 = (c:ℂ)*(r:ℂ) := by
    change moment w u 1 = (c:ℂ)*(moment w u 1 / (c:ℂ))
    field_simp
  have hr0 := Circle.coe_ne_zero r
  have hv1 : moment w v 1 = c := by
    rw [show moment w v 1 = _ from shift w u r 1, zpow_one, hr, mul_div_cancel_right₀ _ hr0]
  have hv2 : ‖moment w v 2‖ = c := by
    rw [show moment w v 2 = _ from shift w u r 2, norm_div, norm_zpow, Circle.norm_coe, one_zpow, div_one, h2]
  have hm3 : moment w u 3 = (r:ℂ)*moment w u 2 := by
    apply mul_left_cancel₀ hc'
    rw [← htr, hr, mul_assoc]
  have hv3 : moment w v 3 = moment w v 2 := by
    simp only [v, shift, hm3, zpow_ofNat]
    field_simp
  have hq := forced_phase w v hw c hc ht _ hv2 hv1 rfl hv3
  have he (i) := support w v hw hp c ht hv1 hq (hv3.trans hq) i
  have hv5 : moment w v 5 = 1 := by
    simpa [moment, zpow_ofNat, he, ← Complex.ofReal_sum] using congrArg Complex.ofReal hw
  rw [show moment w v 5 = _ from shift w u r 5] at hv5
  have hh := congrArg norm ((div_eq_one_iff_eq (zpow_ne_zero _ hr0)).mp hv5)
  apply hbad
  simpa using hh

end D5.S3.Quantum.QuantumChannels.PrescribedClockFifthRevival
