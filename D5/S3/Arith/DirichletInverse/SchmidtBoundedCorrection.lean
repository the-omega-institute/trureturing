/- GID: D5/S3/Arith/DirichletInverse/SchmidtBoundedCorrection
   generality: I
   mirror-B: D5/B/S3/Arith/DirichletInverse/SchmidtBoundedCorrection
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.NumberTheory.ArithmeticFunction.Moebius]
   utility: none
   digest: For the input with values 2 and 10, c₁[g](n) and (−1)ⁿ c₂[g](n) each take both strict signs beyond every cutoff. -/

import D5.S3.Arith.DirichletInverse.SchmidtPartitionKernels
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp

open ArithmeticFunction Finset Filter PowerSeries
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Topology

namespace D5.S3.Arith.DirichletInverse.SchmidtBoundedCorrection

open D5.S3.Arith.DirichletInverse.SchmidtPartitionKernels

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! ### The Dirichlet inverse and the odd-divisor sum -/

private abbrev AF := ArithmeticFunction ℝ

private def deltaTwo : AF := ⟨fun n => if n = 2 then 1 else 0, by simp⟩

private theorem deltaTwo_mul (a : AF) (n : ℕ) :
    (deltaTwo * a) n = if 2 ∣ n then a (n / 2) else 0 := by
  rw [ArithmeticFunction.mul_apply]
  by_cases hn : n = 0
  · simp [hn]
  by_cases hd : 2 ∣ n
  · rw [ite_eq_left hd, Finset.sum_eq_single (2,n/2)]
    · simp [deltaTwo]
    · intro p hp hne
      have hm := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hp2 : p.1 ≠ 2 := by
        intro he
        apply hne
        apply Prod.ext he
        rw [he] at hm
        omega
      simp [deltaTwo, hp2]
    · intro h
      exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨by omega, hn⟩)).elim
  · rw [ite_eq_right hd]
    apply Finset.sum_eq_zero
    intro p hp
    have hne : p.1 ≠ 2 := by
      intro he
      exact hd ⟨p.2, ((Nat.mem_divisorsAntidiagonal.mp hp).1).symm.trans
        (by rw [he])⟩
    simp [deltaTwo, hne]

noncomputable def f : AF := (2 * (1 + 4 * deltaTwo)) * ζ
private noncomputable def oddOnes : AF := (1 - deltaTwo) * ζ

private theorem scalar_mul_apply (x : ℕ) (a : AF) (n : ℕ) :
    ((x : AF) * a) n = (x : ℝ) * a n := by
  induction x with
  | zero => simp
  | succ x ih => simp [Nat.cast_succ, add_mul, ih]

private theorem f_apply {n : ℕ} (hn : n ≠ 0) :
    f n = 2 * (1 + 4 * (if 2 ∣ n then 1 else 0)) := by
  have hn2 : 2 ∣ n → n / 2 ≠ 0 := by
    intro h
    omega
  unfold f
  rw [mul_assoc]
  change (((2 : ℕ) : AF) * ((1 + ((4 : ℕ) : AF) * deltaTwo) * ζ)) n = _
  rw [scalar_mul_apply, add_mul, one_mul, mul_assoc, ArithmeticFunction.add_apply, scalar_mul_apply, deltaTwo_mul]
  by_cases hd : 2 ∣ n <;> simp [hd, hn, hn2]

private theorem f_range (n : ℕ) (hn : n ≠ 0) : f n = 2 ∨ f n = 10 := by
  rw [f_apply hn]
  split <;> norm_num

private theorem f_hits : f 1 = 2 ∧ f 2 = 10 := by
  constructor <;> (rw [f_apply (by decide)]; norm_num)

private theorem oddOnes_apply (n : ℕ) :
    oddOnes n = if 2 ∣ n then 0 else 1 := by
  by_cases hn : n = 0
  · simp [hn]
  have hn2 : 2 ∣ n → n / 2 ≠ 0 := by
    intro h
    omega
  unfold oddOnes
  rw [sub_mul, one_mul, sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, deltaTwo_mul]
  by_cases hd : 2 ∣ n <;> simp [hd, hn, hn2]

noncomputable def g : AF :=
  dirichletInverse f (f_hits.1 ▸ invertibleOfNonzero (by norm_num : (2 : ℝ) ≠ 0))

private theorem f_mul_g : f * g = 1 := self_mul_dirichletInverse ..

private noncomputable def twist (a : AF) : AF :=
  ⟨fun n => (-1 : ℝ)^n * a n, by simp⟩

private theorem parity_power (n : ℕ) : (-1 : ℝ)^n = (-1 : ℝ)^(n % 2) := by
  conv_lhs => rw [← Nat.mod_add_div n 2]
  rw [pow_add, pow_mul]
  norm_num

private theorem oddOnes_twist (a : AF) : oddOnes * twist a = twist (oddOnes * a) := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  change (∑ p ∈ n.divisorsAntidiagonal, oddOnes p.1 * ((-1 : ℝ)^p.2 * a p.2)) =
    (-1 : ℝ)^n * (oddOnes * a) n
  rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [oddOnes_apply]
  split
  · simp
  · rename_i hodd
    simp only [one_mul]
    have hn := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have he : p.2 % 2 = n % 2 := by
      rw [← hn, Nat.mul_mod, Nat.two_dvd_ne_zero.mp hodd, one_mul, Nat.mod_mod]
    rw [parity_power p.2, parity_power n, he]

private noncomputable def d : AF := oddOnes * g

private theorem d_equation : 2 * ((1 + 4 * deltaTwo) * d) = 1 - deltaTwo := by
  calc
    _ = (1 - deltaTwo) * (f * g) := by unfold d oddOnes f; ring
    _ = 1 - deltaTwo := by rw [f_mul_g, mul_one]

private theorem d_recurrence (n : ℕ) :
    2 * (d n + 4 * (if 2 ∣ n then d (n/2) else 0)) =
      (if n = 1 then 1 else 0) - (if n = 2 then 1 else 0) := by
  have h := congrArg (fun a : AF => a n) d_equation
  change (((2 : ℕ) : AF) * ((1 + ((4 : ℕ) : AF) * deltaTwo) * d)) n =
    (1 - deltaTwo) n at h
  rw [scalar_mul_apply, add_mul, one_mul, mul_assoc, ArithmeticFunction.add_apply, scalar_mul_apply,
    deltaTwo_mul, sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply] at h
  simpa [deltaTwo, ArithmeticFunction.one_apply, sub_eq_add_neg] using h

private noncomputable def weight (k : ℕ) : ℝ :=
  if k = 0 then 1/2 else (5/8) * (-4)^k

/-- Every off-dyadic coefficient vanishes after odd dilation. -/
private theorem d_apply (k m : ℕ) (hm : ¬ 2 ∣ m) :
    d (2^k*m) = if m = 1 then weight k else 0 := by
  have hm0 : m ≠ 0 := by omega
  induction k with
  | zero =>
    have h := d_recurrence m
    have hm2 : m ≠ 2 := by omega
    by_cases h1 : m = 1 <;> simp [hm, hm2, h1, weight] at * <;> linarith
  | succ k ih =>
    have heq : 2^(k+1)*m = 2 * (2^k*m) := by rw [pow_succ']; ring
    have h := d_recurrence (2^(k+1)*m)
    rw [heq, ite_eq_left (dvd_mul_right 2 _), Nat.mul_div_cancel_left _ (by decide)] at h
    have hpos : 0 < 2^k*m := Nat.mul_pos (by positivity) (by omega)
    have hn1 : 2 * (2^k*m) ≠ 1 := by omega
    rw [ite_eq_right hn1, ih] at h
    cases k with
    | zero =>
      simp only [pow_zero, one_mul] at h
      rw [heq]
      simp only [pow_zero, one_mul]
      by_cases h1 : m = 1
      · subst m
        norm_num [weight] at *
        linarith
      · have hn2 : 2*m ≠ 2 := by omega
        rw [ite_eq_right hn2, ite_eq_right h1] at h
        rw [ite_eq_right h1]
        linarith
    | succ k =>
      have hp : 2 ≤ 2^(k+1)*m := by
        have he : 2^(k+1)*m = 2 * (2^k*m) := by rw [pow_succ']; ring
        have : 0 < 2^k*m := Nat.mul_pos (by positivity) (by omega)
        omega
      have hn2 : 2 * (2^(k+1)*m) ≠ 2 := by omega
      rw [ite_eq_right hn2] at h
      rw [heq]
      by_cases h1 : m = 1
      · rw [ite_eq_left h1] at h ⊢
        simp only [weight, Nat.succ_ne_zero, ite_false, pow_succ (-4 : ℝ) (k+1)] at h ⊢
        linarith
      · rw [ite_eq_right h1] at h ⊢
        linarith

private theorem twisted_d_apply (k m : ℕ) (hm : ¬ 2 ∣ m) :
    (oddOnes * twist g) (2^k*m) =
      if m = 1 then (if k = 0 then -1/2 else weight k) else 0 := by
  rw [oddOnes_twist]
  change (-1 : ℝ)^(2^k*m) * d (2^k*m) = _
  rw [d_apply k m hm]
  by_cases h : m = 1
  · subst m
    simp only [mul_one]
    cases k with
    | zero => norm_num [weight]
    | succ k =>
      have he : (-1 : ℝ)^(2^(k+1) : ℕ) = 1 := by
        rw [pow_succ', pow_mul]
        norm_num
      rw [he]
      simp
  · simp [h]

/-! ### Alternating dyadic samples -/

private theorem alternating_prefix_bounds (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (N : ℕ) (hmono : ∀ k < N, a k ≤ a (k+1)) :
    -a N ≤ (-1 : ℝ)^(N+1) * (∑ k ∈ range (N+1), (-1 : ℝ)^k * a k) ∧
    (-1 : ℝ)^(N+1) * (∑ k ∈ range (N+1), (-1 : ℝ)^k * a k) ≤ 0 := by
  induction N with
  | zero => simp [ha]
  | succ N ih =>
    obtain ⟨hl, hu⟩ := ih (fun k hk => hmono k (by omega))
    rw [sum_range_succ, mul_add]
    have hsign : (-1 : ℝ)^(N+1+1) * (-1 : ℝ)^(N+1) = -1 := by
      rw [pow_succ, mul_comm ((-1 : ℝ)^(N+1)) (-1), mul_assoc, ← pow_add]
      simp [show N+1+(N+1) = 2*(N+1) by omega, pow_mul]
    rw [← mul_assoc, hsign, pow_succ (-1 : ℝ) (N+1)]
    constructor <;> nlinarith [hmono N (by omega)]

private def mag (r : ℝ) (k : ℕ) : ℝ := 4^k * r^(2^k)
private noncomputable def tail (k : ℕ) : ℝ := (-4)^k * (1/2 : ℝ)^(2^k)

private theorem mag_succ (r : ℝ) (k : ℕ) :
    mag r (k+1) = mag r k * (4 * r^(2^k)) := by
  simp [mag, pow_succ 2 k, pow_mul]
  ring

private theorem mag_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ mag r k := by
  unfold mag
  positivity

private theorem tail_norm (k : ℕ) : ‖tail k‖ = mag (1/2) k := by
  simp [tail, mag, norm_mul, norm_pow]

private theorem mag_tail_step {k : ℕ} (hk : 4 ≤ k) :
    mag (1/2) (k+1) ≤ mag (1/2) k * (1/2) := by
  rw [mag_succ]
  have hp : (2 : ℕ)^4 ≤ 2^k := pow_le_pow_right₀ (by decide) hk
  have h : (1/2 : ℝ)^(2^k) ≤ (1/2 : ℝ)^((2:ℕ)^4) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
  apply mul_le_mul_of_nonneg_left _ (mag_nonneg (by norm_num) _)
  norm_num at h
  linarith

private theorem mag_tail_bound (k : ℕ) :
    mag (1/2) (k+4) ≤ (1/256) * (1/2)^k := by
  induction k with
  | zero => norm_num [mag]
  | succ k ih =>
    rw [show k+1+4 = k+4+1 by omega, pow_succ]
    apply (mag_tail_step (by omega)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (by norm_num)

private theorem summable_tail : Summable tail := by
  rw [← summable_nat_add_iff 4]
  exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2 : ℝ) < 1)).mul_left
    (1/256 : ℝ)).of_norm_bounded fun k => tail_norm _ ▸ mag_tail_bound k

private theorem tail_sum_bound : 31/128 ≤ ∑' k, tail k := by
  have hs := (summable_nat_add_iff 4).2 summable_tail
  have hb : ∀ k : ℕ, -(1/256 * (1/2 : ℝ)^k) ≤ tail (k+4) := by
    intro k
    have h := le_abs_self (-tail (k+4))
    have hm := mag_tail_bound k
    rw [abs_neg, ← Real.norm_eq_abs, tail_norm] at h
    linarith
  have hg := summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2 : ℝ) < 1)
  have htail := Summable.tsum_le_tsum hb ((hg.mul_left (1/256 : ℝ)).neg) hs
  rw [tsum_neg, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htail
  rw [← summable_tail.sum_add_tsum_nat_add 4]
  norm_num [sum_range_succ, tail] at *
  linarith

/-- A dyadic sample bound with no asymptotic premise. The sample radius is the
positive (2^N)-th root of (1/2). -/
private theorem dyadic_sample {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (N : ℕ) (hN : 1 ≤ N)
    (hroot : r^(2^N) = 1/2) :
    (7/128) * 4^N ≤ (-1 : ℝ)^N * ∑' k : ℕ, (-4 : ℝ)^k * r^((2:ℕ)^k) := by
  let v : ℕ → ℝ := fun k => (-4 : ℝ)^k * r^((2:ℕ)^k)
  have hshift (k : ℕ) : v (k+N) = (-4 : ℝ)^N * tail k := by
    dsimp [v, tail]
    rw [pow_add (-4 : ℝ), pow_add (2 : ℕ), mul_comm ((2 : ℕ)^k), pow_mul, hroot]
    ring
  have hv : Summable v := by
    rw [← summable_nat_add_iff N]
    exact (summable_tail.mul_left _).congr (fun k => (hshift k).symm)
  have hvsign (k : ℕ) : v k = (-1 : ℝ)^k * mag r k := by
    dsimp [v, mag]
    rw [show (-4 : ℝ) = -1 * 4 by norm_num, mul_pow, mul_assoc]
  obtain ⟨n, rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
  have hm : ∀ k < n, mag r k ≤ mag r (k+1) := by
    intro k hk
    rw [mag_succ]
    have h : (1/2 : ℝ) ≤ r^((2:ℕ)^k) := by
      rw [← hroot]
      exact pow_le_pow_of_le_one hr hr1 (pow_le_pow_right₀ (by decide) (by omega))
    exact le_mul_of_one_le_right (mag_nonneg hr _) (by linarith)
  have hp := (alternating_prefix_bounds (mag r) (mag_nonneg hr) n hm).1
  have hroot' : (r^((2:ℕ)^n))^2 = 1/2 := by
    rw [← pow_mul, ← pow_succ, hroot]
  have hx : r^((2:ℕ)^n) ≤ 3/4 := by
    have h0 : 0 ≤ r^((2:ℕ)^n) := pow_nonneg hr _
    by_contra! h
    nlinarith
  have ham : mag r n ≤ (3/16) * 4^(n+1) := by
    dsimp [mag]
    rw [pow_succ]
    have h4 := mul_le_mul_of_nonneg_left hx (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n)
    linarith
  change _ ≤ (-1 : ℝ)^(n+1) * ∑' k, v k
  rw [← hv.sum_add_tsum_nat_add (n+1), mul_add]
  simp only [hshift, tsum_mul_left, ← mul_assoc]
  have hs : (-1 : ℝ)^(n+1) * (-4 : ℝ)^(n+1) = 4^(n+1) := by
    rw [← mul_pow]
    norm_num
  rw [hs]
  have ht := mul_le_mul_of_nonneg_left tail_sum_bound
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) (n+1))
  simp only [hvsign] at *
  linarith

/-! ### Abel summation and convolution -/

private noncomputable def abel (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑' n, a n * r^n

private def AbelSummable (a : ℕ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → Summable (fun n => a n * r^n)

private noncomputable def convolution (a p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ Finset.antidiagonal n, a x.1 * p x.2

private theorem abel_convolution {a p : ℕ → ℝ} (ha : AbelSummable a) (hp : AbelSummable p)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    AbelSummable (convolution a p) ∧
    abel (convolution a p) r = abel a r * abel p r := by
  have he (r : ℝ) (n : ℕ) :
      (∑ i ∈ antidiagonal n, (a i.1 * r^i.1) * (p i.2 * r^i.2)) =
        convolution a p n * r^n := by
    rw [convolution, sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [← Finset.mem_antidiagonal.mp hi, pow_add]
    ring
  refine ⟨fun x h0 h1 => ?_, ?_⟩
  · have ha' : Summable (fun n => a n * x^n) := ha x h0 h1
    have hp' : Summable (fun n => p n * x^n) := hp x h0 h1
    have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm ha'.norm hp'.norm).of_norm
    exact h.congr (he x)
  · have ha' : Summable (fun n => a n * r^n) := ha r hr0 hr1
    have hp' : Summable (fun n => p n * r^n) := hp r hr0 hr1
    unfold abel
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha'.norm hp'.norm]
    exact tsum_congr (fun n => (he r n).symm)

private theorem eventual_coefficients_bound {c : ℕ → ℝ} (hc : AbelSummable c)
    (eps : ℝ) (N : ℕ) (hs : ∀ n ≥ N, eps * c n ≤ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r, 0 < r → r < 1 → eps * abel c r ≤ M := by
  refine ⟨∑ n ∈ range N, |eps * c n|, sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro r hr0 hr1
  have ht := ((summable_nat_add_iff N).2 ((hc r hr0 hr1).mul_left eps))
  have ht0 : (∑' n : ℕ, eps * (c (n+N) * r^(n+N))) ≤ 0 := by
    apply tsum_nonpos
    intro n
    rw [← mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (hs _ (by omega)) (pow_nonneg hr0.le _)
  unfold abel
  rw [← (hc r hr0 hr1).tsum_mul_left, ← ((hc r hr0 hr1).mul_left eps).sum_add_tsum_nat_add N]
  refine add_le_of_le_of_nonpos (sum_le_sum fun n _ => ?_) ht0
  rw [← mul_assoc]
  calc
    _ ≤ |eps * c n| * r^n := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hr0.le _)
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr0.le hr1.le)

private theorem kernel_lower_bound {p : ℕ → ℝ} (hp : AbelSummable p) (hp0 : p 0 = 1)
    (h : ∀ n, 0 ≤ p n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    1 ≤ abel p r := by
  simpa [abel, hp0] using (hp r hr0 hr1).le_tsum 0
    (fun n _ => mul_nonneg (h n) (pow_nonneg hr0.le _))

private theorem abel_bound_linear {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha : AbelSummable a)
    {eps M : ℝ} (hM : 0 ≤ M) (hep : |eps| = 1)
    (h : ∀ r, 0 < r → r < 1 → eps * abel a r ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → r < 1 → eps * abel a r ≤ C * r := by
  let T := ∑' n : ℕ, |a (n+1) * (1/2 : ℝ)^n|
  have hT : 0 ≤ T := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨max (2*M) T, le_max_of_le_right hT, ?_⟩
  intro r hr0 hr1
  by_cases hr : (1/2 : ℝ) ≤ r
  · calc
      _ ≤ M := h r hr0 hr1
      _ ≤ (2*M)*r := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) hr0.le
  · apply le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hr0.le)
    have hshift (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
        Summable (fun n : ℕ => a (n+1) * x^n) := by
      have hs := (summable_nat_add_iff 1).2 (ha x hx0 hx1)
      convert hs.mul_right x⁻¹ using 1
      ext n
      rw [pow_succ]
      field_simp
    have hsum (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
        abel a x = (∑' n : ℕ, a (n+1) * x^n) * x := by
      rw [abel, (ha x hx0 hx1).tsum_eq_zero_add, ha0, zero_mul, zero_add, ← (hshift x hx0 hx1).tsum_mul_right]
      congr 1
      ext n
      rw [pow_succ, mul_assoc]
    rw [hsum r hr0 hr1, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hr0.le
    rw [← (hshift r hr0 hr1).tsum_mul_left]
    apply Summable.tsum_le_tsum _ ((hshift r hr0 hr1).mul_left eps)
      ((hshift (1/2) (by norm_num) (by norm_num)).abs)
    intro n
    calc
      _ ≤ |eps * (a (n+1) * r^n)| := le_abs_self _
      _ = |a (n+1)| * r^n := by rw [abs_mul, hep, one_mul, abs_mul, abs_of_nonneg (pow_nonneg hr0.le _)]
      _ ≤ |a (n+1)| * (1/2 : ℝ)^n := by gcongr; exact le_of_not_ge hr
      _ = _ := by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1/2)^n)]

private noncomputable def sampleRadius : ℕ → ℝ
  | 0 => 1/2
  | n+1 => Real.sqrt (sampleRadius n)

private theorem sampleRadius_pos (n : ℕ) : 0 < sampleRadius n := by
  induction n with
  | zero => norm_num [sampleRadius]
  | succ n ih => exact Real.sqrt_pos.2 ih

private theorem sampleRadius_lt_one (n : ℕ) : sampleRadius n < 1 := by
  induction n with
  | zero => norm_num [sampleRadius]
  | succ n ih => simpa [sampleRadius] using Real.sqrt_lt_sqrt (sampleRadius_pos n).le ih

private theorem sampleRadius_pow (n : ℕ) : sampleRadius n^(2^n) = 1/2 := by
  induction n with
  | zero => norm_num [sampleRadius]
  | succ n ih =>
    rw [pow_succ', pow_mul]
    simpa [sampleRadius, Real.sq_sqrt (sampleRadius_pos n).le] using ih

private theorem one_sub_pow_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    1 - r^k ≤ k * (1-r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1 (n := k)) (sub_nonneg.mpr hr1)
    linarith

private theorem sampleRadius_inv_bound (n : ℕ) :
    (1 - sampleRadius n)⁻¹ ≤ 2 * (2:ℝ)^n := by
  apply (inv_le_iff_one_le_mul₀' (sub_pos.mpr (sampleRadius_lt_one n))).2
  have h := one_sub_pow_bound (sampleRadius_pos n).le (sampleRadius_lt_one n).le (2^n)
  rw [sampleRadius_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  linarith

/-! ### Absolute regrouping over odd dilations -/

private theorem oddOnes_bounds (m : ℕ) : 0 ≤ oddOnes m ∧ oddOnes m ≤ 1 := by
  rw [oddOnes_apply]
  split <;> norm_num

private theorem abel_odd_dilation {a : AF} (ha : AbelSummable a) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun m : ℕ => oddOnes m * abel a (r^m)) (abel (⇑(oddOnes*a)) r) ∧
    Summable (fun n => (oddOnes*a) n * r^n) := by
  let term : ℕ × ℕ → ℝ := fun p => oddOnes p.1 * a p.2 * r^(p.1*p.2)
  have hs1 := summable_geometric_of_lt_one hr0.le hr1
  have hs2 : Summable (fun n : ℕ => ‖a n * r^n‖ / r) :=
    (Summable.norm (ha r hr0 hr1)).div_const _
  have hs : Summable term := by
    apply (summable_mul_of_summable_norm (Summable.norm hs1) (Summable.norm hs2)).of_norm_bounded
    rintro ⟨m,n⟩
    simp only [term, norm_mul, Real.norm_eq_abs, abs_of_nonneg (oddOnes_bounds m).1,
      abs_of_nonneg (pow_nonneg hr0.le _)]
    by_cases hm : m = 0
    · subst m
      simp
      positivity
    by_cases hn : n = 0
    · subst n
      simp
    have hpow : r^(m*n) ≤ r^(m+n-1) :=
      pow_le_pow_of_le_one hr0.le hr1.le (by
        have h : (m-1)*(n-1) + (m+n-1) = m*n := by
          obtain ⟨i, rfl⟩ : ∃ i, m = i+1 := ⟨m-1, by omega⟩
          obtain ⟨j, rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
          simp only [Nat.add_sub_cancel]
          rw [show i+1+(j+1)-1 = i+j+1 by omega]
          ring
        omega)
    have he : r^(m+n-1) * r = r^m * r^n := by
      rw [← pow_succ, ← pow_add, show m+n-1+1 = m+n by omega]
    have hdiv : r^(m*n) ≤ (r^m * r^n) / r := (le_div_iff₀ hr0).2
      (he ▸ mul_le_mul_of_nonneg_right hpow hr0.le)
    calc
      _ ≤ (1 * |a n|) * r^(m*n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (oddOnes_bounds m).2 (abs_nonneg _)) (pow_nonneg hr0.le _)
      _ ≤ (1 * |a n|) * ((r^m * r^n) / r) := by
        exact mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = _ := by ring
  have hm (m : ℕ) : (∑' n : ℕ, term (m,n)) = oddOnes m * abel a (r^m) := by
    rw [abel, ← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [term, ← pow_mul]
    ring
  have hp := hs.tsum_prod
  have houter : HasSum (fun m : ℕ => oddOnes m * abel a (r^m)) (∑' p, term p) :=
    hp ▸ hs.prod.hasSum.congr_fun (fun m => (hm m).symm)
  have hfiber := hs.hasSum.tsum_fiberwise (fun p => p.1*p.2)
  have hcoeff (n : ℕ) :
      (∑' p : (fun p : ℕ × ℕ => p.1*p.2) ⁻¹' {n}, term p) =
        (oddOnes*a) n * r^n := by
    by_cases hn : n=0
    · subst n
      simp only [ArithmeticFunction.map_zero, zero_mul]
      calc
        _ = ∑' _ : (fun p : ℕ × ℕ => p.1*p.2) ⁻¹' {0}, (0:ℝ) := by
          apply tsum_congr
          intro p
          have h : p.val.1 * p.val.2 = 0 := p.property
          rcases mul_eq_zero.mp h with h | h <;> simp [term,h]
        _ = 0 := by simp
    have he : (fun p : ℕ × ℕ => p.1*p.2) ⁻¹' {n} = (n.divisorsAntidiagonal : Set _) := by
      ext p
      simp [Nat.mem_divisorsAntidiagonal, hn]
    rw [he, Finset.tsum_subtype' n.divisorsAntidiagonal term, ArithmeticFunction.mul_apply, sum_mul]
    exact sum_congr rfl fun p hp => by dsimp [term]; rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
  have hcoeffsum := hfiber.congr_fun (fun n => (hcoeff n).symm)
  have ht : abel (⇑(oddOnes*a)) r = ∑' p, term p := hcoeffsum.tsum_eq
  exact ⟨ht.symm ▸ houter, hcoeffsum.summable⟩

private noncomputable def sparse (c : ℝ) (r : ℝ) : ℝ :=
  (5/8) * (∑' k : ℕ, (-4 : ℝ)^k * r^((2:ℕ)^k)) + (c - 5/8)*r

private theorem sparse_sample (c : ℝ) (hc : |c - 5/8| ≤ 9/8)
    (n : ℕ) (hn : 1 ≤ n) :
    (35/1024) * 4^n - 9/8 ≤ (-1 : ℝ)^n * sparse c (sampleRadius n) := by
  have hs := dyadic_sample (sampleRadius_pos n).le (sampleRadius_lt_one n).le n hn
    (sampleRadius_pow n)
  let r := sampleRadius n
  have hr0 : 0 ≤ r := (sampleRadius_pos n).le
  have hr1 : r ≤ 1 := (sampleRadius_lt_one n).le
  have habs : |(-1 : ℝ)^n * ((c - 5/8)*r)| ≤ 9/8 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_nonneg hr0]
    exact (mul_le_of_le_one_right (abs_nonneg _) hr1).trans hc
  have hneg := neg_abs_le ((-1 : ℝ)^n * ((c - 5/8)*r))
  change _ ≤ (-1 : ℝ)^n * sparse c r
  rw [sparse, mul_add]
  change _ ≤ (-1 : ℝ)^n * _ at hs
  linarith

private theorem sparse_abel_oscillates {a : AF} (ha : AbelSummable a) (c : ℝ)
    (hc : |c - 5/8| ≤ 9/8)
    (hd : ∀ n : ℕ, 1 ≤ n → abel (⇑(oddOnes*a)) (sampleRadius n) = sparse c (sampleRadius n))
    {eps M : ℝ} (heps : eps = 1 ∨ eps = -1) (hM : 0 ≤ M)
    (h : ∀ r, 0 < r → r < 1 → eps * abel a r ≤ M) : False := by
  obtain ⟨C, hC, hlinear⟩ := abel_bound_linear (ArithmeticFunction.map_zero (f := a)) ha hM
    (by rcases heps with rfl | rfl <;> norm_num) h
  have hup {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
      eps * abel (⇑(oddOnes*a)) r ≤ C * (1-r)⁻¹ := by
    have H := (abel_odd_dilation ha hr0 hr1).1.mul_left eps
    have hsgeom := summable_geometric_of_lt_one hr0.le hr1
    have Hc := hsgeom.mul_left C
    have hle : ∀ m : ℕ, eps * (oddOnes m * abel a (r^m)) ≤ C * r^m := by
      intro m
      by_cases hm : m=0
      · subst m
        simpa using hC
      rw [mul_left_comm]
      have h := hlinear (r^m) (pow_pos hr0 _) (pow_lt_one₀ hr0.le hr1 hm)
      have h₁ := mul_le_mul_of_nonneg_left h (oddOnes_bounds m).1
      have h₂ := mul_le_mul_of_nonneg_right (oddOnes_bounds m).2
        (mul_nonneg hC (pow_nonneg hr0.le m))
      simpa only [one_mul] using h₁.trans h₂
    have hu := Summable.tsum_le_tsum hle H.summable Hc
    rw [H.tsum_eq, hsgeom.tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1] at hu
    exact hu
  have H (n : ℕ) (hn : 1 ≤ n) (hsgn : (-1 : ℝ)^n = eps) :
      (35/1024) * ((2:ℝ)^n)^2 - 9/8 ≤ 2 * C * (2:ℝ)^n := by
    have hl := sparse_sample c hc n hn
    rw [hsgn, ← hd n hn] at hl
    have hu := hup (sampleRadius_pos n) (sampleRadius_lt_one n)
    have hdiv := mul_le_mul_of_nonneg_left (sampleRadius_inv_bound n) hC
    have hpow : (4 : ℝ)^n = ((2:ℝ)^n)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow] at hl
    linarith
  obtain ⟨k, hk⟩ := (eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_gt_atTop ((2*C + 9/8) / (35/1024 : ℝ)))))
  obtain ⟨n, hn, hnk, hnsgn⟩ : ∃ n : ℕ, 1 ≤ n ∧ k ≤ n ∧ (-1 : ℝ)^n = eps := by
    rcases heps with rfl | rfl
    · refine ⟨2 * (k+1), by omega, by omega, ?_⟩
      rw [pow_mul]
      norm_num
    · refine ⟨2 * (k+1)+1, by omega, by omega, ?_⟩
      rw [pow_succ, pow_mul]
      norm_num
  have hgt := hk n hnk
  have hu := H n hn hnsgn
  have hx : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hgt' : (2*C+9/8) < (35/1024) * (2:ℝ)^n := by linarith
  have hmul := mul_lt_mul_of_pos_right hgt' (pow_pos (by norm_num : (0:ℝ) < 2) n)
  nlinarith

/-! ### Oscillation for the two inverse sequences -/

private theorem g_recurrence (n : ℕ) :
    2 * (g n + 4 * (if 2 ∣ n then g (n/2) else 0)) = (μ : AF) n := by
  have h : 2 * ((1 + 4 * deltaTwo) * g) = (μ : AF) := calc
    _ = (2 * ((1 + 4 * deltaTwo) * g)) * ((ζ : AF) * μ) := by simp
    _ = (f * g) * μ := by unfold f; ring
    _ = _ := by rw [f_mul_g, one_mul]
  have hp := congrArg (fun a : AF => a n) h
  change (((2 : ℕ) : AF) * ((1 + ((4 : ℕ) : AF) * deltaTwo) * g)) n = (μ : AF) n at hp
  rw [scalar_mul_apply, add_mul, one_mul, mul_assoc, ArithmeticFunction.add_apply,
    scalar_mul_apply, deltaTwo_mul] at hp
  simpa using hp

private theorem inverse_bound_aux (n : ℕ) (hn : n ≠ 0) :
    |g n| ≤ (2/3 : ℝ)*(n:ℝ)^2 - 1/6 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := g_recurrence n
    have hm : |(μ : AF) n| ≤ 1 := by
      rw [ArithmeticFunction.intCoe_apply]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    by_cases hd : 2 ∣ n
    · have hhalf : n/2 ≠ 0 := by omega
      have hnlt : n/2 < n := by omega
      have he : (n : ℝ) = 2 * (↑(n/2) : ℝ) := by exact_mod_cast (show n = 2*(n/2) by omega)
      have hdec : g n = (μ : AF) n / 2 - 4 * g (n/2) := by
        rw [ite_eq_left hd] at h
        linarith
      rw [hdec]
      have ha := abs_sub ((μ : AF) n / 2) (4 * g (n/2))
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_pos (by norm_num : (0:ℝ) < 4)] at ha
      have hb := ih (n/2) hnlt hhalf
      rw [he]
      nlinarith
    · have hdec : g n = (μ : AF) n / 2 := by rw [ite_eq_right hd] at h; linarith
      rw [hdec, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      nlinarith

private theorem inverse_bound (n : ℕ) : |g n| ≤ (n:ℝ)^2 := by
  by_cases hn : n = 0
  · simp [hn]
  have h := inverse_bound_aux n hn
  nlinarith [sq_nonneg (n : ℝ)]

private theorem abelSummable_of_bound {a : ℕ → ℝ} (h : ∀ n, |a n| ≤ (n:ℝ)^2) :
    AbelSummable a := by
  intro r hr0 hr1
  have hs := summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_pos hr0] using hr1)
  refine hs.of_norm_bounded fun n => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0.le _)]
  simpa using mul_le_mul_of_nonneg_right (h n) (pow_nonneg hr0.le n)

private theorem g_summable : AbelSummable g := abelSummable_of_bound inverse_bound

private theorem twist_summable : AbelSummable (twist g) := by
  apply abelSummable_of_bound
  intro n
  change |(-1:ℝ)^n * g n| ≤ (n:ℝ)^2
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact inverse_bound n

private theorem off_powers_zero (a : AF) (c : ℝ)
    (ha : ∀ k m : ℕ, ¬2 ∣ m → (oddOnes*a) (2^k*m) =
      if m = 1 then (if k = 0 then c else (5/8)*(-4)^k) else 0)
    (n : ℕ) (hnondyadic : ¬∃ k : ℕ, (2:ℕ)^k=n) : (oddOnes*a) n = 0 := by
  by_cases hn : n=0
  · simp [hn]
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hm1 : m ≠ 1 := by
    intro he
    exact hnondyadic ⟨k, by simp [he]⟩
  rw [ha k m (fun hd => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hd)),
    ite_eq_right hm1]

private theorem sparse_eq {a : AF} (hasum : AbelSummable a) (c : ℝ)
    (ha : ∀ k m : ℕ, ¬2 ∣ m → (oddOnes*a) (2^k*m) =
      if m = 1 then (if k = 0 then c else (5/8)*(-4)^k) else 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    abel (⇑(oddOnes*a)) r = sparse c r := by
  let inj : ℕ ↪ ℕ := ⟨fun k => (2:ℕ)^k, pow_right_injective₀ (by decide) (by decide)⟩
  let w : ℕ → ℝ := fun k => (if k=0 then c else (5/8)*(-4)^k) * r^((2:ℕ)^k)
  have hs : (Function.support (fun n => (oddOnes*a) n * r^n)) ⊆ Set.range inj := by
    intro n hn
    by_contra! h
    have h' : ¬∃ k : ℕ, (2:ℕ)^k = n := h
    apply hn
    change (oddOnes*a) n * r^n = 0
    rw [off_powers_zero a c ha n h', zero_mul]
  have tsum_dyadic := inj.injective.tsum_eq (f := fun n => (oddOnes*a) n * r^n) hs
  have hw (k : ℕ) : (oddOnes*a) (inj k) * r^(inj k) = w k := by
    simpa [inj, w] using congrArg (fun x : ℝ => x * r^((2:ℕ)^k))
      (show (oddOnes*a) (2^k) = if k=0 then c else (5/8)*(-4)^k by
        simpa using ha k 1 (by decide))
  have hsumW : Summable w := by
    have hs := (abel_odd_dilation hasum hr0 hr1).2
    exact (hs.comp_injective inj.injective).congr hw
  have hx : abel (⇑(oddOnes*a)) r = ∑' k, w k :=
    tsum_dyadic.symm.trans (tsum_congr hw)
  rw [hx, sparse, hsumW.tsum_eq_zero_add]
  have hv : Summable (fun k : ℕ => (-4 : ℝ)^k * r^((2:ℕ)^k)) := by
    rw [← summable_nat_add_iff 1]
    refine ((((summable_nat_add_iff 1).2 hsumW).mul_left (8/5 : ℝ))).congr ?_
    intro k
    simp only [w, Nat.succ_ne_zero, ite_false]
    ring
  rw [hv.tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  have he : (∑' k : ℕ, w (k+1)) =
      ∑' k : ℕ, (5/8 : ℝ) * ((-4 : ℝ)^(k+1) * r^((2:ℕ)^(k+1))) := by
    apply tsum_congr
    intro k
    simp [w, mul_assoc]
  rw [he]
  simp [w]
  ring

private theorem g_dyadic (k m : ℕ) (hm : ¬2 ∣ m) :
    (oddOnes*g) (2^k*m) =
      if m = 1 then (if k = 0 then 1/2 else (5/8)*(-4)^k) else 0 :=
  d_apply k m hm

private theorem twist_dyadic (k m : ℕ) (hm : ¬2 ∣ m) :
    (oddOnes*twist g) (2^k*m) =
      if m = 1 then (if k = 0 then -1/2 else (5/8)*(-4)^k) else 0 := by
  rw [twisted_d_apply k m hm]
  by_cases h : k = 0 <;> simp [h, weight]

def BothSigns (c : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, (∃ n ≥ N, 0 < c n) ∧ (∃ n ≥ N, c n < 0)

private theorem convolved_both_signs {a : AF} (ha : AbelSummable a)
    (c : ℝ) (hc : |c-5/8| ≤ 9/8)
    (hd : ∀ n : ℕ, 1 ≤ n → abel (⇑(oddOnes*a)) (sampleRadius n) = sparse c (sampleRadius n))
    {p : ℕ → ℝ} (hp : AbelSummable p) (hp0 : p 0 = 1) (hnonneg : ∀ n, 0 ≤ p n) :
    BothSigns (convolution a p) := by
  have hs := (abel_convolution ha hp (by norm_num : 0 < (1/2 : ℝ)) (by norm_num)).1
  have no_side (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (N : ℕ) :
      ¬ ∀ n ≥ N, eps * convolution a p n ≤ 0 := by
    intro h
    obtain ⟨M,hM,hb⟩ := eventual_coefficients_bound hs eps N h
    apply sparse_abel_oscillates ha c hc hd heps hM
    intro r hr0 hr1
    have hk := kernel_lower_bound hp hp0 hnonneg hr0 hr1
    have hprod := hb r hr0 hr1
    rw [(abel_convolution ha hp hr0 hr1).2, ← mul_assoc] at hprod
    by_contra! hlt
    have hp := mul_le_mul_of_nonneg_left hk (hM.trans hlt.le)
    linarith
  intro N
  constructor
  · by_contra! h
    exact no_side 1 (Or.inl rfl) N (by simpa using h)
  · by_contra! h
    exact no_side (-1) (Or.inr rfl) N (by simpa using h)

private theorem unsigned_both_signs {p : ℕ → ℝ} (hp : AbelSummable p) (hp0 : p 0 = 1)
    (hnonneg : ∀ n, 0 ≤ p n) : BothSigns (convolution g p) :=
  convolved_both_signs g_summable (1/2) (by norm_num)
    (fun n _ => sparse_eq g_summable _ g_dyadic (sampleRadius_pos n) (sampleRadius_lt_one n))
    hp hp0 hnonneg

private theorem signed_both_signs {p : ℕ → ℝ} (hp : AbelSummable p) (hp0 : p 0 = 1)
    (hnonneg : ∀ n, 0 ≤ p n) : BothSigns (convolution (twist g) p) :=
  convolved_both_signs twist_summable (-1/2) (by norm_num)
    (fun n _ => sparse_eq twist_summable _ twist_dyadic (sampleRadius_pos n) (sampleRadius_lt_one n))
    hp hp0 hnonneg

/-! ### The literal source convolutions and sign conclusions -/

noncomputable def c1 (a : ArithmeticFunction ℝ) := convolution a q
noncomputable def c2 (a : ArithmeticFunction ℝ) := convolution a qStar

private theorem bounded_input_growth (n : ℕ) (hn : 3 ≤ n) : f n ≤ 10 * |qStar n| := by
  have h := kernel_properties.2.1 n hn
  have hle : (-1 : ℝ)^n * qStar n ≤ |qStar n| := by
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
      (le_abs_self ((-1 : ℝ)^n * qStar n))
  rcases f_range n (by omega) with hf | hf <;> rw [hf] <;> linarith

private theorem convolution_twist (n : ℕ) :
    (-1 : ℝ)^n * c2 g n = convolution (twist g) (fun n => coeff n oddQ) n := by
  unfold c2 convolution
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  change (-1 : ℝ)^n * (g x.1 * qStar x.2) =
    ((-1 : ℝ)^x.1 * g x.1) * coeff x.2 oddQ
  rw [← kernel_properties.2.2.1, ← Finset.mem_antidiagonal.mp hx, pow_add]
  ring

private theorem source_both_signs :
    BothSigns (c1 g) ∧ BothSigns (fun n => (-1 : ℝ)^n * c2 g n) := by
  obtain ⟨_, _, _, hq0, ho0, hq, ho, hqs, hos⟩ := kernel_properties
  refine ⟨unsigned_both_signs (fun r hr0 hr1 => hqs r hr0 hr1) hq0 hq, ?_⟩
  simp_rw [convolution_twist]
  exact signed_both_signs (fun r hr0 hr1 => hos r hr0 hr1) ho0 ho


private theorem source_sum (a : ArithmeticFunction ℝ) (p : ℕ → ℝ) (n : ℕ) :
    convolution a p n = ∑ j ∈ Icc 1 n, a j * p (n-j) := by
  unfold convolution
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * p j)]
  have h : range (n+1) = insert 0 (Icc 1 n) := by ext j; simp; omega
  rw [h, sum_insert (by simp)]
  simp

private theorem c1_eq_source (n : ℕ) : c1 g n = ∑ j ∈ Icc 1 n, g j * q (n-j) :=
  source_sum g q n

private theorem c2_eq_source (n : ℕ) : c2 g n = ∑ j ∈ Icc 1 n, g j * qStar (n-j) :=
  source_sum g qStar n

/-- Sign as defined in Theorem 1.4 of Schmidt's preprint. -/
noncomputable def paperSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private theorem paperSign_eq (x : ℝ) :
    paperSign x = if x = 0 then 1 else |x|/x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [paperSign, not_le.mpr h, abs_of_neg h, h.ne]
  · norm_num [paperSign]
  · simp [paperSign, h.ne', h.le, abs_of_pos h]

private theorem not_eventually_constant :
    ¬ ∃ N : ℕ, ∃ s : ℝ, ∀ n ≥ N, paperSign (c1 g n) = s := by
  rintro ⟨N,s,h⟩
  obtain ⟨⟨n,hn,hpos⟩,⟨j,hj,hneg⟩⟩ := source_both_signs.1 N
  have hp := h n hn
  have hm := h j hj
  simp [paperSign, hpos.le] at hp
  simp [paperSign, not_le.mpr hneg] at hm
  linarith

private theorem parity_sign_agrees {x : ℝ} {n : ℕ} (hx : x ≠ 0) :
    (-1 : ℝ)^n * paperSign x = paperSign ((-1 : ℝ)^n * x) := by
  have he : Even n ∨ Odd n := (Nat.even_or_odd n)
  rcases he with he | he
  · simp [he.neg_one_pow]
  rw [he.neg_one_pow]
  rcases lt_or_gt_of_ne hx with h | h
  · have hn : 0 ≤ -x := by linarith
    simp [paperSign, not_le.mpr h, hn]
  · have hn : -x < 0 := by linarith
    simp [paperSign, h.le, not_le.mpr hn]

private theorem not_eventually_alternating :
    ¬ ∃ N : ℕ, ∀ n ≥ N, paperSign (c2 g (n+1)) = -paperSign (c2 g n) := by
  rintro ⟨N,h⟩
  let S := fun n : ℕ => (-1 : ℝ)^n * paperSign (c2 g n)
  have step (n : ℕ) (hn : N ≤ n) : S (n+1) = S n := by
    dsimp [S]
    rw [h n hn, pow_succ]
    ring
  have hc (n : ℕ) (hn : N ≤ n) : S n = S N := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = N+k := ⟨n-N, by omega⟩
    induction k with
    | zero => simp
    | succ k ih => exact (step (N+k) (by omega)).trans (ih (by omega))
  obtain ⟨⟨n, hn, hp⟩,⟨m, hm, hneg⟩⟩ := source_both_signs.2 N
  have hn0 : c2 g n ≠ 0 := fun he => by simp [he] at hp
  have hm0 : c2 g m ≠ 0 := fun he => by simp [he] at hneg
  have hnc := hc n hn
  have hmc := hc m hm
  dsimp [S] at hnc hmc
  rw [parity_sign_agrees hn0] at hnc
  rw [parity_sign_agrees hm0] at hmc
  simp [paperSign, hp.le] at hnc
  simp [paperSign, not_le.mpr hneg] at hmc
  linarith

/-- The bounded input with values two and ten contradicts both conclusions of
Schmidt's Theorem 1.4 with the source sign convention and the magnitude growth bound. -/
theorem theorem_1_4_A_and_B_fail :
    ∃ input inverse : ArithmeticFunction ℝ,
      input 1 = 2 ∧ input 2 = 10 ∧
      (∀ n > 0, input n = 2 * (1 + 4 * (if 2 ∣ n then 1 else 0))) ∧
      (∀ n > 0, 1 ≤ input n ∧ (input n = 2 ∨ input n = 10)) ∧
      (∀ n ≥ 3, input n ≤ 10 * |qStar n|) ∧
      input * inverse = 1 ∧ inverse * input = 1 ∧
      (∀ n, |inverse n| ≤ (n : ℝ)^2) ∧
      (∀ n, c1 inverse n = ∑ j ∈ Icc 1 n, inverse j * q (n-j)) ∧
      (∀ n, c2 inverse n = ∑ j ∈ Icc 1 n, inverse j * qStar (n-j)) ∧
      (∀ x, paperSign x = if x = 0 then 1 else |x|/x) ∧
      BothSigns (c1 inverse) ∧ BothSigns (fun n => (-1 : ℝ)^n * c2 inverse n) ∧
      (¬ ∃ N : ℕ, ∀ n ≥ N, paperSign (c2 inverse (n+1)) = -paperSign (c2 inverse n)) ∧
      (¬ ∃ N : ℕ, ∃ s : ℝ, ∀ n ≥ N, paperSign (c1 inverse n) = s) := by
  refine ⟨f, g, f_hits.1, f_hits.2, fun _ hn => f_apply (Nat.ne_of_gt hn), ?_,
    bounded_input_growth, f_mul_g, mul_comm f g ▸ f_mul_g, inverse_bound,
    c1_eq_source, c2_eq_source, paperSign_eq, source_both_signs.1, source_both_signs.2,
    not_eventually_alternating, not_eventually_constant⟩
  intro n hn
  have hr := f_range n (Nat.ne_of_gt hn)
  refine ⟨?_, hr⟩
  rcases hr with h | h <;> rw [h] <;> norm_num

end D5.S3.Arith.DirichletInverse.SchmidtBoundedCorrection
