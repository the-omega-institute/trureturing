import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace NativeDrive
open Real Finset Filter
open scoped Topology
noncomputable section

def term (x : ℝ) (n : ℕ) := 2 * (1/(2*(n:ℝ)+1)) * x^(2*n+1)

theorem majorant {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/3) (n i : ℕ) :
    term x (i+n) ≤ term x n * (1/9)^i := by
  have hpow := pow_le_pow_left₀ (sq_nonneg x) (show x^2 ≤ 1/9 by nlinarith) i
  have hd : 1/(2*((i+n:ℕ):ℝ)+1) ≤ 1/(2*(n:ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) i)]
  unfold term
  rw [show 2*(i+n)+1 = (2*n+1)+2*i by omega,pow_add,pow_mul,← mul_assoc]
  gcongr

theorem tail_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/3) (n : ℕ) :
    let rem := log ((1+x)/(1-x)) - ∑ i ∈ range n, term x i
    0 ≤ rem ∧ rem ≤ 9/8 * term x n := by
  have h : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have hs : HasSum (term x) (log ((1+x)/(1-x))) := by
    rw [log_div (by linarith : 1+x ≠ 0) (by linarith : 1-x ≠ 0)]
    exact hasSum_log_sub_log_of_abs_lt_one h
  have ht := (hasSum_nat_add_iff' n).mpr hs
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/9)
    (by norm_num : (1:ℝ)/9 < 1)).mul_left (term x n)
  constructor
  · exact hasSum_le (fun i => by unfold term; positivity) hasSum_zero ht
  · have hm := hasSum_le (majorant hx hu n) ht hg
    norm_num at hm
    linarith

theorem ratio_bound (a b : ℝ) (hb : 0 < b) (hl : b ≤ a) (hu : a ≤ 2*b) (n : ℕ) :
    let x := (a-b)/(a+b)
    let rem := log (a/b) - ∑ i ∈ range n, term x i
    0 ≤ rem ∧ rem ≤ 9/8 * term x n := by
  have ha := hb.trans_le hl
  let x := (a-b)/(a+b)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) (by positivity)
  have hm : x ≤ 1/3 := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he : (1+x)/(1-x) = a/b := by
    rw [div_eq_iff (by linarith : 1-x ≠ 0)]
    unfold x
    field_simp
    ring
  have h := tail_bound hx hm n
  rw [he] at h
  exact h

theorem stop_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/3) (p : ℕ) :
    9/8 * term x (p+1) * (2:ℝ)^p ≤ 1 := by
  have h := majorant hx hu 0 (p+1)
  rw [Nat.add_zero, pow_succ] at h
  have ht : term x 0 ≤ 2/3 := by norm_num [term]; linarith
  have h1 := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ (1/9:ℝ)^p * (1/9) by positivity)
  have h2 : (1/9:ℝ)^p * 2^p ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  linarith [mul_le_mul_of_nonneg_right (h.trans h1) (show 0 ≤ (2:ℝ)^p by positivity)]

#print axioms stop_bound
def lo (x : ℝ) (p n : ℕ) : ℤ :=
  ∑ i ∈ range n, ⌊2^p * term x i⌋

def hi (x : ℝ) (p n : ℕ) : ℤ :=
  (∑ i ∈ range n, ⌈2^p * term x i⌉) + ⌈9/8 * term x n * 2^p⌉

theorem rounded (a b : ℝ) (hb : 0 < b) (hl : b ≤ a) (hu : a ≤ 2*b)
    (p n : ℕ) :
    let x := (a-b)/(a+b)
    (lo x p n : ℝ)/2^p ≤ log (a/b) ∧ log (a/b) ≤ (hi x p n : ℝ)/2^p := by
  let x := (a-b)/(a+b)
  obtain ⟨h1,h2⟩ := ratio_bound a b hb hl hu n
  have h3 : (lo x p n : ℝ) ≤ ∑ i ∈ range n, 2^p * term x i := by
    rw [lo,Int.cast_sum]
    exact sum_le_sum fun i _ => Int.floor_le _
  have h4 : (∑ i ∈ range n, 2^p * term x i) + 9/8 * term x n * 2^p ≤ (hi x p n : ℝ) := by
    rw [hi,Int.cast_add,Int.cast_sum]
    exact add_le_add (sum_le_sum fun i _ => Int.le_ceil _) (Int.le_ceil _)
  rw [← mul_sum] at h3 h4
  have hp : 0 < (2:ℝ)^p := by positivity
  change (lo x p n : ℝ)/2^p ≤ _ ∧ _ ≤ (hi x p n : ℝ)/2^p
  rw [div_le_iff₀ hp,le_div_iff₀ hp]
  unfold x at *
  constructor
  · linarith [mul_nonneg hp.le h1]
  · linarith [mul_le_mul_of_nonneg_left h2 hp.le]

theorem width (x : ℝ) (p n : ℕ) (hn : n ≤ p+1)
    (hs : 9/8 * term x n * 2^p ≤ 1) :
    (hi x p n : ℝ)/2^p - (lo x p n : ℝ)/2^p ≤ (p+2:ℝ)/2^p := by
  have h (y : ℝ) : ⌈y⌉ - ⌊y⌋ ≤ 1 := by
    have he : ⌈y⌉ ≤ ⌊y⌋ + 1 := Int.ceil_le.mpr (by simpa using (Int.lt_floor_add_one y).le)
    omega
  have he := sum_le_sum (s := range n) (fun i _ => h (2^p * term x i))
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at he
  have ht : ⌈9/8 * term x n * 2^p⌉ ≤ 1 := by rw [Int.ceil_le]; simpa using hs
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hi' : hi x p n - lo x p n ≤ (p:ℤ)+2 := by
    unfold hi lo
    omega
  exact_mod_cast hi'

#print axioms rounded
#print axioms width
theorem width_zero : Tendsto (fun p : ℕ => (p+2:ℝ)/2^p) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
    (show |(2:ℝ)⁻¹| < 1 by norm_num)
  have h' := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  simpa [div_eq_mul_inv,inv_pow,add_mul] using h.add (h'.const_mul 2)

theorem ratio_limit (a b : ℝ) (hb : 0 < b) (hl : b ≤ a) (hu : a ≤ 2*b)
    (n : ℕ → ℕ) (hn : ∀ p, n p ≤ p+1)
    (hs : ∀ p, 9/8 * term ((a-b)/(a+b)) (n p) * 2^p ≤ 1) :
    let x := (a-b)/(a+b)
    Tendsto (fun p => (lo x p (n p) : ℝ)/2^p) atTop (𝓝 (log (a/b))) ∧
    Tendsto (fun p => (hi x p (n p) : ℝ)/2^p) atTop (𝓝 (log (a/b))) := by
  have hc : Tendsto (fun _ : ℕ => log (a/b)) atTop (𝓝 (log (a/b))) := tendsto_const_nhds
  have hm := hc.sub width_zero
  have hp := hc.add width_zero
  rw [sub_zero] at hm
  rw [add_zero] at hp
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le hm hc
    · intro p
      linarith [(rounded a b hb hl hu (n := n p) (p := p)).2,width _ p _ (hn p) (hs p)]
    · exact fun p => (rounded a b hb hl hu p (n p)).1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le hc hp
    · exact fun p => (rounded a b hb hl hu p (n p)).2
    · intro p
      linarith [(rounded a b hb hl hu p (n p)).1,width _ p _ (hn p) (hs p)]

#print axioms ratio_limit
#print axioms ratio_bound
#print axioms tail_bound
end
end NativeDrive
