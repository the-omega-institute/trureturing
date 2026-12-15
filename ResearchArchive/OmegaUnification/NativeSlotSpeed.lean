import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import NativeSlotFirst
namespace NativeSlotSpeed
open Real Filter Finset NativeSlotFirst
open scoped Topology
noncomputable section

def speed (x : ℝ) := 2*(-cos x + cos (2*x) - cos (3*x) +
  cos (4*x) - cos (5*x)) + cos (6*x)

theorem derivative (x : ℝ) : HasDerivAt signal (speed x) x := by
  have t (a : ℝ) := ((hasDerivAt_id' x).const_mul a).sin
  unfold signal speed
  convert (((((((hasDerivAt_id' x).sin.neg.add ((t 2).div_const 2)).sub
    ((t 3).div_const 3)).add ((t 4).div_const 4)).sub ((t 5).div_const 5)).const_mul 2).add
    ((t 6).div_const 6)) using 1
  ring

theorem localBound {N : ℕ} (a : Fin N → ℝ) (K : ℝ)
    (g : ∀ x y : ℝ, (sin (6*x)-sin (6*y))^2+(cos (6*x)-cos (6*y))^2 ≤
      K * ∑ i, (signal (x+a i)-signal (y+a i))^2) (x : ℝ) :
    36 ≤ K * ∑ i, speed (x+a i)^2 := by
  have t := (hasDerivAt_id' x).const_mul 6
  have u := (t.sin.tendsto_slope_zero_right.pow 2).add (t.cos.tendsto_slope_zero_right.pow 2)
  have v := (tendsto_finsetSum (univ : Finset (Fin N)) fun i _ =>
    (((derivative (x+a i)).comp x ((hasDerivAt_id' x).add_const (a i))).tendsto_slope_zero_right.pow 2)).const_mul K
  simp only [smul_eq_mul,Function.comp_apply,mul_one] at u v
  have h : (cos (6*x)*6)^2+(-sin (6*x)*6)^2 = 36 := by
    nlinarith [sin_sq_add_cos_sq (6*x)]
  rw [h] at u
  apply le_of_tendsto_of_tendsto u v
  filter_upwards with y
  simp only [mul_pow,← mul_add,← mul_sum]
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (g (x+y) x) (sq_nonneg _)

theorem vanish (a : ℝ) (m : ℕ) (p : 0 < m) (q : m < 18) :
    ∑ k ∈ range 18, cos (m*(θ k+a)) = 0 := by
  have h := NativeSlotFirst.cancel (m*a+π/2) m p q
  simp_rw [show ∀ k, m*a+π/2+m*θ k = m*(θ k+a)+π/2 by intro k; ring,
    sin_add_pi_div_two] at h
  exact h

theorem pair (a : ℝ) (i j : ℕ) (p : 1 ≤ i) (q : i ≤ j) (r : j ≤ 6) :
    ∑ k ∈ range 18, cos (i*(θ k+a))*cos (j*(θ k+a)) = if i=j then 9 else 0 := by
  have e (x : ℝ) : cos (i*x)*cos (j*x) =
      (cos ((↑(j+i):ℝ)*x)+cos ((↑(j-i):ℝ)*x))/2 := by
    rw [Nat.cast_add,Nat.cast_sub q,add_mul,sub_mul,cos_add,cos_sub]
    ring
  simp_rw [e]
  rw [← sum_div,sum_add_distrib,vanish _ _ (by omega) (by omega)]
  split
  · subst j; norm_num
  · rw [vanish _ _ (by omega) (by omega)]
    norm_num

theorem energy (a : ℝ) :
    ∑ k ∈ range 18, speed (θ k+a)^2 = 189 := by
  have expansion (x : ℝ) : speed x ^ 2 =
      (4:ℝ)*(cos (1*x)*cos (1*x)) +
      (-8:ℝ)*(cos (1*x)*cos (2*x)) +
      (8:ℝ)*(cos (1*x)*cos (3*x)) +
      (-8:ℝ)*(cos (1*x)*cos (4*x)) +
      (8:ℝ)*(cos (1*x)*cos (5*x)) +
      (-4:ℝ)*(cos (1*x)*cos (6*x)) +
      (4:ℝ)*(cos (2*x)*cos (2*x)) +
      (-8:ℝ)*(cos (2*x)*cos (3*x)) +
      (8:ℝ)*(cos (2*x)*cos (4*x)) +
      (-8:ℝ)*(cos (2*x)*cos (5*x)) +
      (4:ℝ)*(cos (2*x)*cos (6*x)) +
      (4:ℝ)*(cos (3*x)*cos (3*x)) +
      (-8:ℝ)*(cos (3*x)*cos (4*x)) +
      (8:ℝ)*(cos (3*x)*cos (5*x)) +
      (-4:ℝ)*(cos (3*x)*cos (6*x)) +
      (4:ℝ)*(cos (4*x)*cos (4*x)) +
      (-8:ℝ)*(cos (4*x)*cos (5*x)) +
      (4:ℝ)*(cos (4*x)*cos (6*x)) +
      (4:ℝ)*(cos (5*x)*cos (5*x)) +
      (-4:ℝ)*(cos (5*x)*cos (6*x)) +
      (1:ℝ)*(cos (6*x)*cos (6*x)) := by
    unfold speed
    rw [one_mul]
    ring
  have h11 := pair a 1 1 (by decide) (by decide) (by decide)
  have h12 := pair a 1 2 (by decide) (by decide) (by decide)
  have h13 := pair a 1 3 (by decide) (by decide) (by decide)
  have h14 := pair a 1 4 (by decide) (by decide) (by decide)
  have h15 := pair a 1 5 (by decide) (by decide) (by decide)
  have h16 := pair a 1 6 (by decide) (by decide) (by decide)
  have h22 := pair a 2 2 (by decide) (by decide) (by decide)
  have h23 := pair a 2 3 (by decide) (by decide) (by decide)
  have h24 := pair a 2 4 (by decide) (by decide) (by decide)
  have h25 := pair a 2 5 (by decide) (by decide) (by decide)
  have h26 := pair a 2 6 (by decide) (by decide) (by decide)
  have h33 := pair a 3 3 (by decide) (by decide) (by decide)
  have h34 := pair a 3 4 (by decide) (by decide) (by decide)
  have h35 := pair a 3 5 (by decide) (by decide) (by decide)
  have h36 := pair a 3 6 (by decide) (by decide) (by decide)
  have h44 := pair a 4 4 (by decide) (by decide) (by decide)
  have h45 := pair a 4 5 (by decide) (by decide) (by decide)
  have h46 := pair a 4 6 (by decide) (by decide) (by decide)
  have h55 := pair a 5 5 (by decide) (by decide) (by decide)
  have h56 := pair a 5 6 (by decide) (by decide) (by decide)
  have h66 := pair a 6 6 (by decide) (by decide) (by decide)
  norm_num at h11 h12 h13 h14 h15 h16 h22 h23 h24 h25 h26 h33 h34 h35 h36 h44 h45 h46 h55 h56 h66
  simp only [expansion,one_mul,sum_add_distrib,← mul_sum]
  rw [h11,h12,h13,h14,h15,h16,h22,h23,h24,h25,h26,h33,h34,h35,h36,h44,h45,h46,h55,h56,h66]
  norm_num

theorem necessary {N : ℕ} (a : Fin N → ℝ) (K : ℝ)
    (g : ∀ x y : ℝ, (sin (6*x)-sin (6*y))^2+(cos (6*x)-cos (6*y))^2 ≤
      K * ∑ i, (signal (x+a i)-signal (y+a i))^2) : 24 ≤ 7*K*N := by
  have h := Finset.sum_le_sum (s := range 18) (fun k _ => localBound a K g (θ k))
  rw [← mul_sum,sum_comm (s := range 18) (t := univ)] at h
  simp only [energy,sum_const,card_range,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  linarith

theorem eighteen (a : Fin 18 → ℝ) (P Q : (Fin 18 → ℝ) → ℝ) (K : ℝ)
    (h : ∀ x, P (fun i => signal (x+a i)) = sin (6*x) ∧
      Q (fun i => signal (x+a i)) = cos (6*x))
    (g : ∀ u v, (P u-P v)^2+(Q u-Q v)^2 ≤ K * ∑ i, (u i-v i)^2) :
    4/21 ≤ K := by
  have b := necessary a K (by
    intro x y
    simpa only [(h x).1,(h x).2,(h y).1,(h y).2] using
      g (fun i => signal (x+a i)) (fun i => signal (y+a i)))
  norm_num at b
  linarith

#print axioms eighteen
#print axioms necessary
#print axioms energy
#print axioms vanish
#print axioms pair
#print axioms localBound
#print axioms derivative
end
end NativeSlotSpeed
