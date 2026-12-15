import NativePrimeLimit
namespace NativePrimeSparse
open NativeWords Real Filter
noncomputable section

theorem drift (a b : ℕ) (p : 0 < a) (h : a ≤ b) :
    squareError a ≤ squareError b + 2*((b:ℝ)-a)/a := by
  have m := weighted_mono (show (a:ℝ)^2 ≤ (b:ℝ)^2 from
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _)
  have q : 0 < b := p.trans_le h
  have l := log_le_sub_one_of_pos (show (0:ℝ) < b/a by positivity)
  rw [log_div (by positivity) (by positivity)] at l
  have e (n : ℕ) : squareError n =
      weightedSum ((n:ℝ)^2) - 2*log n + eulerMascheroniConstant := by
    unfold squareError Mertens.E₁Λ weightedSum
    rw [log_pow]
    norm_num
  rw [e,e,show 2*((b:ℝ)-a)/a = 2*((b:ℝ)/a-1) by field_simp]
  linarith

theorem comparable (n j : ℕ) (p : 2 ≤ n) (l : n ≤ 2*j) (u : j ≤ 2*n) :
    windowRate j ≤ 8*windowRate n := by
  have q : 1 ≤ j := by omega
  have a : (2:ℝ) ≤ n := by exact_mod_cast p
  have b : (1:ℝ) ≤ j := by exact_mod_cast q
  have c : (n:ℝ) ≤ 2*j := by exact_mod_cast l
  have d : (j:ℝ) ≤ (n:ℝ)^2 := by
    nlinarith [show (j:ℝ) ≤ 2*n by exact_mod_cast u]
  have t := log_le_log (by linarith : (0:ℝ)<j) d
  rw [log_pow] at t
  norm_num at t
  have z := pow_le_pow_left₀ (log_nonneg b) t 2
  unfold windowRate
  rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith [mul_le_mul z c (by linarith) (sq_nonneg _)]

def mesh (P : ℕ → Prop) (K : ℝ) :=
  ∀ᶠ n in atTop, ∃ a b : ℕ, P a ∧ P b ∧ n ≤ 2*a ∧ a ≤ n ∧ n ≤ b ∧ b ≤ 2*n ∧
    (b:ℝ)-a ≤ K*log n^2

theorem sparse (P : ℕ → Prop) (K : ℝ) (k : 0 ≤ K) (h : mesh P K) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n → |squareError n| ≤ C*windowRate n)
      ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,t⟩
    obtain ⟨N,v⟩ := eventually_atTop.mp t
    apply (readout_iff_rh ∅ (fun _ => 0)).mp
    apply (dyadic_criterion ∅ (fun _ => 0)).mpr
    apply window_rate_of_square
    refine ⟨8*C+4*K,by positivity,?_⟩
    filter_upwards [h,eventually_ge_atTop (2*N+2)] with n r g
    obtain ⟨a,b,A,B,l,m,u,w,z⟩ := r
    have p : 2 ≤ n := by omega
    have q : 0 < a := by omega
    have d (i j : ℕ) (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ b) :
        2*((j:ℝ)-i)/i ≤ 4*K*windowRate n := by
      have L : (n:ℝ) ≤ 2*i := by exact_mod_cast (show n ≤ 2*i by omega)
      have U : (j:ℝ)-i ≤ K*log n^2 := by
        linarith [show (a:ℝ) ≤ i by exact_mod_cast hi,show (j:ℝ) ≤ b by exact_mod_cast hj]
      have pi : 0 < i := by omega
      have pn : 0 < n := by omega
      unfold windowRate
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul U L (by positivity) (by positivity)]
    have x := (v a (by omega) A).trans (mul_le_mul_of_nonneg_left
      (comparable n a p l (by omega)) hC)
    have y := (v b (by omega) B).trans (mul_le_mul_of_nonneg_left
      (comparable n b p (by omega) w) hC)
    apply abs_le.mpr
    constructor
    · linarith [(abs_le.mp x).1,drift a n q m,d a n le_rfl m u]
    · linarith [(abs_le.mp y).2,drift n b (by omega) u,d n b m u le_rfl]
  · intro rh
    obtain ⟨C,hC,t⟩ := square_rate rh
    refine ⟨C,hC,?_⟩
    filter_upwards [t] with n v
    exact fun _ => v

#print axioms drift
#print axioms sparse
end
end NativePrimeSparse
