import NativeHopfGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
namespace NativeHopfTransfer
open NativeWords NativeHopfScalar NativeHopfNormal NativeHopfCanonical Filter Real
open scoped Topology
noncomputable section

def bound (f : ℕ → ℝ) (C : ℝ) := ∀ᶠ n in atTop, |f n| ≤ C*windowRate n

theorem estimate (f : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : bound f C) :
    ∀ᶠ n in atTop, |tail f n| ≤ 4*C*windowRate n ∧ Summable (fun j : ℕ => f (2^j*n)) := by
  unfold bound at h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and rate_contract)
  have a (n : ℕ) (hn : N ≤ n) :
      |tail f n| ≤ 4*C*windowRate n ∧ Summable (fun j : ℕ => f (2^j*n)) := by
    have large (j : ℕ) : N ≤ 2^j*n := hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have step (j : ℕ) : windowRate (2^j*n) ≤ windowRate n*(3/4:ℝ)^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        have e := (hN _ (large j)).2
        rw [pow_succ' (2:ℕ),mul_assoc,pow_succ]
        linarith
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num : (3/4:ℝ) < 1)).mul_left (C*windowRate n)
    have ub (j : ℕ) : ‖f (2^j*n)‖ ≤ C*windowRate n*(3/4:ℝ)^j := by
      rw [Real.norm_eq_abs,mul_assoc]
      exact (hN _ (large j)).1.trans (mul_le_mul_of_nonneg_left (step j) hC)
    have hs : Summable (fun j : ℕ => f (2^j*n)) := .of_norm_bounded hg.summable ub
    constructor
    · rw [tail,← Real.norm_eq_abs]
      have hnrm := Summable.of_nonneg_of_le (fun j => norm_nonneg _) ub hg.summable
      apply (norm_tsum_le_tsum_norm hnrm).trans
      apply (hnrm.tsum_le_tsum ub hg.summable).trans
      rw [hg.tsum_eq]
      exact le_of_eq (by ring)
    · exact hs
  exact eventually_atTop.2 ⟨N,a⟩

theorem transfer (f e : ℕ → ℝ) (hf : controlled f) (C : ℝ) (hc : 0 ≤ C)
    (he : bound e C) :
    bound (fun n => tail (fun i => f i + e i) n - tail f n) (4*C) := by
  obtain ⟨D,hd,h⟩ := hf
  unfold bound
  filter_upwards [estimate f D hd h,estimate e C hc he] with n a b
  rw [tail,a.2.tsum_add b.2,← tail,add_sub_cancel_left]
  exact b.1

theorem twice (f y : ℕ → ℝ) (hf : controlled f) (C : ℝ) (hc : 0 ≤ C)
    (he : bound (fun n => y n - f n) C) :
    bound (fun n => tail (tail y) n - tail (tail f) n) (16*C) := by
  have a := transfer f (fun n => y n - f n) hf C hc he
  simp only [show ∀ a b : ℝ, a + (b - a) = b by intros; ring] at a
  have b := transfer (tail f) (fun n => tail y n - tail f n) (invert f hf).1
    (4*C) (by positivity) a
  simpa only [show ∀ a b : ℝ, a + (b - a) = b by intros; ring,show 4*(4*C) = 16*C by ring] using b

open NativeHopfGap NativeHopfUnique

def curve (u : ℝ) := arcsin ((u+1)^2-1)

theorem localCurve : ∃ s ∈ 𝓝 (0:ℝ), LipschitzOnWith 3 curve s := by
  have h : HasStrictDerivAt curve 2 0 := by
    have a := (((hasStrictDerivAt_id (0:ℝ)).add_const 1).pow 2).sub_const 1
    have b := (Real.deriv_arcsin_aux (x := (id (0:ℝ)+1)^2-1) (by norm_num) (by norm_num)).1
    have t := b.comp 0 a
    norm_num [Function.comp_def] at t
    unfold curve
    exact t
  apply h.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt
  norm_num

theorem diff (b : Bool) (y z : ℝ) :
    |readScalar b y - readScalar b z| = 64/π * |curve (gap y) - curve (gap z)| := by
  simp only [curve,gap,sub_add_cancel,sq_abs,readScalar]
  cases b <;> simp only [NativeHopfBit.sign, Bool.false_eq_true, ↓reduceIte,
    one_mul,neg_one_mul,Real.arcsin_neg]
  all_goals
    rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<64)]
    try rw [neg_sub_neg,abs_sub_comm]
    ring

def decoded (g : ℕ → Fin 64) (y : ℕ → ℝ) (n : ℕ) :=
  readScalar (NativeHopfBit.bit (g n)) (y n)

theorem recover (S : Finset ℕ) (g : ℕ → Fin 64) (k : ℕ → ℤ)
    (rh : RiemannHypothesis) (y : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (err : bound (fun n => y n - sensor S g k n) C) :
    bound (fun n => tail (tail (decoded g y)) n - remainder S n) (16*(64/π*3*C)) := by
  obtain ⟨s,hs,l⟩ := localCurve
  have a := vanishes _ ((exactGap S g k).mpr rh)
  have b := vanishes _ ((noisy S g k y ⟨C,hc,err⟩).mpr rh)
  have hf : controlled (oneArc S g k) := by
    have h := (readout_iff_rh S (fun _ => 0)).mpr rh
    have t : controlled (signedArc S) := by simpa [controlled,signedArc,nearest] using h
    obtain ⟨D,hd,d⟩ := t
    refine ⟨D,hd,?_⟩
    filter_upwards [oneEventual S g k,d] with n e hn
    rwa [e]
  have he : bound (fun n => decoded g y n - oneArc S g k n) (64/π*3*C) := by
    unfold bound at *
    filter_upwards [a hs,b hs,err] with n hz hy hn
    have t := l.dist_le_mul _ hy _ hz
    simp only [Real.dist_eq,NNReal.coe_ofNat] at t
    rw [decoded,oneArc,diff]
    have u := (stable _ _).trans hn
    calc
      _ ≤ 64/π*(3*(C*windowRate n)) := mul_le_mul_of_nonneg_left
        (t.trans (mul_le_mul_of_nonneg_left u (by norm_num))) (by positivity)
      _ = _ := by ring
  have res := twice _ _ hf _ (by positivity) he
  unfold bound at *
  filter_upwards [res,recover_prime_one S g k rh] with n hn e
  rwa [← e]

#print axioms recover
#print axioms twice
end
end NativeHopfTransfer
