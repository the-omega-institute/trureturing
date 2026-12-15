import NativePrimeLimit
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
namespace NativeExpandingRH
open NativeWords Real Filter
open scoped Topology
noncomputable section

theorem decreasing : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, n ≤ j → windowRate j ≤ windowRate n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp 2))] with n hn
  intro j hj
  have h : (n:ℝ) ≤ j := by exact_mod_cast hj
  have p : 1 ≤ (n:ℝ) := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 2)).trans hn
  have u := log_div_sqrt_antitoneOn hn (le_trans hn h) h
  have v := pow_le_pow_left₀ (div_nonneg (log_nonneg (p.trans h)) (sqrt_nonneg _)) u 2
  rw [div_pow,div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)] at v
  exact v

variable (F : ℕ → ℕ) (hfwd : ∀ᶠ n in atTop, 2*n ≤ F n)
include hfwd

theorem contract : ∀ᶠ n in atTop, 4*windowRate (F n) ≤ 3*windowRate n := by
  filter_upwards [hfwd,rate_contract,twice_top.eventually decreasing] with n h a b
  linarith [b (F n) h]

theorem recoverAlong (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0))
    (hd : controlled (fun n => f n - f (F n))) : controlled f := by
  obtain ⟨C,hC,h⟩ := hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (contract F hfwd) |>.and hfwd)
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  by_contra! hbad
  let excess (m : ℕ) := |f m| - 4*C*windowRate m
  have pos : 0 < excess n := sub_pos.mpr hbad
  have step (m : ℕ) (hm : N ≤ m) : excess m ≤ excess (F m) := by
    obtain ⟨⟨h1,h2⟩,_⟩ := hN m hm
    dsimp only at h1
    unfold excess
    linarith [abs_sub_abs_le_abs_sub (f m) (f (F m)),mul_le_mul_of_nonneg_left h2 hC]
  have reach (k : ℕ) : ∃ m, n+k ≤ m ∧ excess n ≤ excess m := by
    induction k with
    | zero => exact ⟨n,le_rfl,le_rfl⟩
    | succ k ih =>
      obtain ⟨m,hm,he⟩ := ih
      have := (hN m (by omega)).2
      exact ⟨F m,by omega,he.trans (step m (by omega))⟩
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hf.abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < excess n by simpa using pos)))
  obtain ⟨m,hm,he⟩ := reach K
  have hu : |f m| < excess n := hK m (by omega)
  have hr : 0 ≤ 4*C*windowRate m := by unfold windowRate; positivity
  exact (hu.trans_le he).not_ge (sub_le_self _ hr)

theorem fromSquares (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ᶠ n in atTop, |squareError n ^ 2 - squareError (F n) ^ 2| ≤ (C*windowRate n)^2) : RiemannHypothesis := by
  have t : Tendsto squareError atTop (𝓝 0) := by
    apply (square_converges ∅).congr'
    filter_upwards with n
    rw [square_identity ∅ n (by simp),sub_neg_eq_add]
    rfl
  have d : controlled (fun n => |squareError n| - |squareError (F n)|) := by
    refine ⟨C,hc,?_⟩
    filter_upwards [h] with n u
    apply le_of_sq_le_sq _ (by unfold windowRate; positivity)
    rw [sq_abs]
    apply le_trans _ u
    generalize squareError n = x
    generalize squareError (F n) = y
    have a := abs_nonneg x
    have b := abs_nonneg y
    rcases le_total |x| |y| with e|e
    · nlinarith [neg_le_abs (x^2-y^2),sq_abs x,sq_abs y,mul_le_mul_of_nonneg_left e a]
    · nlinarith [le_abs_self (x^2-y^2),sq_abs x,sq_abs y,mul_le_mul_of_nonneg_left e b]
  have z : controlled squareError := by
    simpa [controlled] using recoverAlong F hfwd _ (by simpa using t.abs) d
  apply (readout_iff_rh ∅ (fun _ => 0)).mp
  exact (dyadic_criterion _ _).mpr (window_rate_of_square z)

theorem criterion :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |squareError n ^ 2 - squareError (F n) ^ 2| ≤ (C*windowRate n)^2) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,h⟩
    exact fromSquares F hfwd C hC h
  · intro rh
    obtain ⟨C,hC,h⟩ := square_rate rh
    obtain ⟨N,u⟩ := eventually_atTop.mp h
    refine ⟨C,hC,?_⟩
    filter_upwards [hfwd,decreasing,eventually_ge_atTop N] with n l m a
    have b := (u (F n) (by omega)).trans (mul_le_mul_of_nonneg_left (m (F n) (by omega)) hC)
    have v := pow_le_pow_left₀ (abs_nonneg _) b 2
    have w := pow_le_pow_left₀ (abs_nonneg _) (u n a) 2
    rw [sq_abs] at v w
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (squareError n),sq_nonneg (squareError (F n))]

#print axioms criterion
end
end NativeExpandingRH
