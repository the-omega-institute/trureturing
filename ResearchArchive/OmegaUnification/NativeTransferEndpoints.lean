import NativeTransferGradient
import NativeTransferRayleigh
import Mathlib.Tactic.FinCases
namespace NativeTransferEndpoints
open NativeTransferBudget NativeTransferGradient NativeTransferRayleigh
noncomputable section

def box (x : ℝ) (n : ℕ) := n/1000000 ≤ x ∧ x ≤ ((n:ℝ)+1)/1000000

theorem ratio (t u v d l r : ℝ) (p q k : ℕ)
    (hu : box u p) (hv : box v q) (hd : l ≤ d ∧ d ≤ r)
    (m M : ℝ) (ht : m ≤ t ∧ t ≤ M) (hm : 0 ≤ m) (hl : 0 < l)
    (lo : (k:ℝ)*r^2 ≤ 10*(m*(p/1000000 + 2*(q/1000000))^2))
    (hi : 10*(M*(((p:ℝ)+1)/1000000 + 2*(((q:ℝ)+1)/1000000))^2) ≤ (k+1:ℝ)*l^2) :
    (k:ℝ) ≤ 10*(t*(u+2*v)^2/d^2) ∧ 10*(t*(u+2*v)^2/d^2) ≤ (k:ℝ)+1 := by
  obtain ⟨u1,u2⟩ := hu
  obtain ⟨v1,v2⟩ := hv
  have dp := hl.trans_le hd.1
  have up : 0 ≤ u := le_trans (by positivity) u1
  have vp : 0 ≤ v := le_trans (by positivity) v1
  have tp := hm.trans ht.1
  have mp := tp.trans ht.2
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < d^2),div_le_iff₀ (by positivity : 0 < d^2)]
  constructor
  · apply le_trans _ (lo.trans _)
    · gcongr; exact hd.2
    · gcongr; exact ht.1
  · apply le_trans _ (hi.trans _)
    · gcongr; exact ht.2
    · gcongr; exact hd.1

set_option maxHeartbeats 3000000 in
theorem endpoints (a b t : ℝ) (v w : ℕ → ℝ)
    (ht : box t 603785)
    (v0 : box (v 0) 460515)
    (v1 : box (v 1) 561486)
    (v2 : box (v 2) 719168)
    (v3 : box (v 3) 1000000)
    (w0 : box (w 0) 543536)
    (w1 : box (w 1) 632599)
    (w2 : box (w 2) 756568)
    (w3 : box (w 3) 940968)
    (w4 : box (w 4) 1000000)
    (h4 : 0.802661 ≤ 1+a-Real.sqrt 3*b ∧ 1+a-Real.sqrt 3*b ≤ 0.802665)
    (h5 : 1.052540 ≤ 1-Real.sqrt 3*a+b ∧ 1-Real.sqrt 3*a+b ≤ 1.052544)
    (h6 : 1.197792 ≤ 1+a+b ∧ 1+a+b ≤ 1.197794)
    (j : Fin 4) : 0 < grad (Real.sqrt 3) (coeff t v w) (budget (Real.sqrt 3) 0 a b) j.val := by
  apply NativeTransferGradient.positive
  intro i
  fin_cases i <;> norm_num [base,coeff,edge,triple,budget,slope,sub_eq_add_neg]
  · have u := ratio _ _ _ _ _ _ _ _ 23 v0 v1 h4 _ _ ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u
  · have u := ratio _ _ _ _ _ _ _ _ 33 v0 v2 h4 _ _ ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u
  · have u := ratio _ _ _ _ _ _ _ _ 56 v0 v3 h4 _ _ ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u
  · have u := ratio _ _ _ _ _ _ _ _ 37 v1 v2 h4 _ _ ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u
  · have u := ratio _ _ _ _ _ _ _ _ 61 v1 v3 h4 _ _ ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u
  · have u := ratio _ _ _ _ _ _ _ _ 69 v2 v3 h4 _ _ ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u
  · have u := ratio _ _ _ _ _ _ _ _ 29 w0 w1 h5 1 1 (show (1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u
  · have u := ratio _ _ _ _ _ _ _ _ 38 w0 w2 h5 1 1 (show (1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u
  · have u := ratio _ _ _ _ _ _ _ _ 53 w0 w3 h5 1 1 (show (1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u
  · have u := ratio _ _ _ _ _ _ _ _ 45 w0 w4 h6 1 1 (show (1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u
  · have u := ratio _ _ _ _ _ _ _ _ 41 w1 w2 h5 1 1 (show (1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u
  · have u := ratio _ _ _ _ _ _ _ _ 57 w1 w3 h5 1 1 (show (1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u
  · have u := ratio _ _ _ _ _ _ _ _ 48 w1 w4 h6 1 1 (show (1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u
  · have u := ratio _ _ _ _ _ _ _ _ 62 w2 w3 h5 1 1 (show (1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u
  · have u := ratio _ _ _ _ _ _ _ _ 52 w2 w4 h6 1 1 (show (1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u
  · have u := ratio _ _ _ _ _ _ _ _ 60 w3 w4 h6 1 1 (show (1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [sub_eq_add_neg] at u
    exact u

theorem certified (a b t : ℝ) (v w : ℕ → ℝ)
    (ha : box a 53165) (hb : box b 144627)
    (ht : box t 603785)
    (v0 : box (v 0) 460515)
    (v1 : box (v 1) 561486)
    (v2 : box (v 2) 719168)
    (v3 : box (v 3) 1000000)
    (w0 : box (w 0) 543536)
    (w1 : box (w 1) 632599)
    (w2 : box (w 2) 756568)
    (w3 : box (w 3) 940968)
    (w4 : box (w 4) 1000000)
    (j : Fin 4) : 0 < grad (Real.sqrt 3) (coeff t v w) (budget (Real.sqrt 3) 0 a b) j.val := by
  have hs : 1.732050 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.732051 := by
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  norm_num [box] at ha hb
  have pa : 0 ≤ a := by linarith
  have pb : 0 ≤ b := by linarith
  apply endpoints a b t v w ht v0 v1 v2 v3 w0 w1 w2 w3 w4 _ _ _ j
  all_goals constructor <;> linarith [mul_le_mul_of_nonneg_right hs.1 pa,
    mul_le_mul_of_nonneg_right hs.2 pa,mul_le_mul_of_nonneg_right hs.1 pb,
    mul_le_mul_of_nonneg_right hs.2 pb]

#print axioms certified
#print axioms endpoints
end
end NativeTransferEndpoints
