/- GID: D5/S3/Analytic/SpectralSignTail
   generality: G
   mirror-B: D5/B/S3/Analytic/SpectralSignTail
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: certify signed character blind-pulse limits and spectral truncation -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.SpectralSignTail

open Real Filter
open scoped Topology BigOperators

/-- Normalized SU(2) character on a one-parameter subgroup, written as its real torus trace. -/
noncomputable def character (n : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (n+1), cos (((n:ℝ)-2*k)*x))/((n:ℝ)+1)

theorem character_bound (n : ℕ) (x : ℝ) : |character n x| ≤ 1 := by
  rw [character, abs_div,abs_of_pos (show 0 < (n:ℝ)+1 by positivity)]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), |cos (((n:ℝ)-2*k)*x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (n+1), (1:ℝ) := Finset.sum_le_sum fun _ _ => abs_cos_le_one _
    _ = _ := by simp

theorem character_central_shift (n : ℕ) (x : ℝ) :
    character n (x+π) = (-1)^n*character n x := by
  unfold character
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [show ((n:ℝ)-2*k)*(x+π) = (((n:ℝ)-2*k)*x+n*π)-(k:ℝ)*(2*π) by ring,
    cos_sub_nat_mul_two_pi,cos_add_nat_mul_pi]

/-- A probability mixture of torus traces, including mixtures on the negative central sector. -/
theorem mixture_bound {I : Type*} [Fintype I] (n : I → ℕ) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1) (x : ℝ) :
    |∑ i, p i*character (n i) x| ≤ 1 := by
  calc
    _ ≤ ∑ i, |p i*character (n i) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p i := Finset.sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (hp i)]
      exact mul_le_of_le_one_right (hp i) (character_bound _ _)
    _ = 1 := norm

/-- The signed difference of two lifts is a mixture supported on the odd degrees. -/
theorem signed_difference {I : Type*} [Fintype I] (n : I → ℕ) (p : I → ℝ) (x : ℝ) :
    (∑ i, p i*(character (n i) x-character (n i) (x+π))) =
      ∑ i, (p i*(1-(-1)^(n i)))*character (n i) x := by
  apply Finset.sum_congr rfl
  intro i _
  rw [character_central_shift]
  ring

theorem normalized_signed_bound {I : Type*} [Fintype I] (n : I → ℕ) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (x : ℝ) :
    |(∑ i, p i*(character (n i) x-character (n i) (x+π))) /
      (∑ i, p i*(1-(-1)^(n i)))| ≤ 1 := by
  have weights (i : I) : 0 ≤ p i*(1-(-1)^(n i)) := by
    apply mul_nonneg (hp i)
    rcases Nat.even_or_odd (n i) with he | ho
    · rw [he.neg_one_pow]; norm_num
    · rw [ho.neg_one_pow]; norm_num
  have mass := Finset.sum_nonneg (s := Finset.univ) fun i _ => weights i
  rw [signed_difference,abs_div,abs_of_nonneg mass]
  rcases mass.eq_or_lt with he | hm
  · rw [← he]; simp
  apply (div_le_iff₀ hm).mpr
  rw [one_mul]
  calc
    _ ≤ ∑ i, |(p i*(1-(-1)^(n i)))*character (n i) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (weights i)]
      exact mul_le_of_le_one_right (weights i) (character_bound _ _)

/-- A pointwise limit of globally bounded readings can be averaged across a summable spectrum. -/
theorem spectral_limit {I : Type*} {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    {f : ℕ → I → ℝ} {g : I → ℝ} (hlim : ∀ i, Tendsto (fun m => f m i) atTop (𝓝 (g i)))
    (hb : ∀ m i, |f m i| ≤ 1) :
    Tendsto (fun m => ∑' i, p i*f m i) atTop (𝓝 (∑' i, p i*g i)) := by
  apply tendsto_tsum_of_dominated_convergence hs
  · exact fun i => tendsto_const_nhds.mul (hlim i)
  · exact Filter.Eventually.of_forall fun m i => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp i)]
      exact mul_le_of_le_one_right (hp i) (hb m i)

/-- A blind pulse chosen using one reference frequency cancels the profile scale v. -/
theorem blind_pulse_limit {I : Type*} {p γ : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    {F : ℕ → ℝ → ℝ} {b : ℕ → ℝ} {v ref : ℝ} (hv : 0 < v) (href : 0 < ref)
    (hb : Tendsto b atTop (𝓝 (π / v)))
    (profile : ∀ (y : ℝ) (u : ℕ → ℝ), Tendsto u atTop (𝓝 y) →
      Tendsto (fun m => F m (u m)) atTop (𝓝 (sinc (v * y))))
    (bounded : ∀ m y, |F m y| ≤ 1) :
    Tendsto (fun m => ∑' i, p i*F m (b m*(γ i/ref))) atTop
      (𝓝 (∑' i, p i*sinc (π*γ i/ref))) := by
  apply spectral_limit hp hs _ (fun m i => bounded m _)
  intro i
  have hu := hb.mul (tendsto_const_nhds (x := γ i/ref))
  have hl := profile ((π / v)*(γ i/ref)) (fun m => b m*(γ i/ref)) hu
  have cancel : v*((π / v)*(γ i/ref)) = π*γ i/ref := by
    field_simp
  rw [cancel] at hl
  exact hl

private theorem weighted_summable {p f : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (hs : Summable p)
    (hb : ∀ j, |f j| ≤ 1) : Summable fun j => p j*f j := by
  apply Summable.of_norm_bounded hs
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp j)]
  exact mul_le_of_le_one_right (hp j) (hb j)

/-- The full mean lies within B times the omitted probability mass of the unrenormalized prefix. -/
theorem prefix_error {p f : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (hs : HasSum p 1)
    (hb : ∀ j, |f j| ≤ 1) (N : ℕ) {B : ℝ} (hB : ∀ j, N ≤ j → |f j| ≤ B) :
    |(∑' j, p j*f j)-(∑ j ∈ Finset.range N, p j*f j)| ≤
      B*(1-∑ j ∈ Finset.range N, p j) := by
  have hf := weighted_summable hp hs.summable hb
  have mass := hs.summable.sum_add_tsum_nat_add N
  rw [hs.tsum_eq] at mass
  have htail := hf.sum_add_tsum_nat_add N
  have ht := (summable_nat_add_iff N).mpr hf
  have ht' := (summable_nat_add_iff N).mpr hs.summable
  rw [← htail,add_sub_cancel_left, ← eq_sub_of_add_eq' mass]
  have hbn : 0 ≤ B := (abs_nonneg _).trans (hB N le_rfl)
  calc
    _ ≤ ∑' j, |p (j+N)*f (j+N)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := fun j : ℕ => p (j+N)*f (j+N)) (by simpa only [Real.norm_eq_abs] using ht.abs)
    _ ≤ ∑' j, B*p (j+N) := by
      apply Summable.tsum_le_tsum _ ht.abs (ht'.mul_left B)
      intro j
      rw [abs_mul,abs_of_nonneg (hp _),mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB _ (Nat.le_add_left N j)) (hp _)
    _ = B*∑' j, p (j+N) := tsum_mul_left

/-- A sinc response above a positive frequency cutoff yields the sharp elementary tail envelope. -/
theorem sinc_prefix_error {p γ : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (hs : HasSum p 1)
    {s r : ℝ} (hs' : 0 < s) (hr : 0 < r) (N : ℕ) (cutoff : ∀ j, N ≤ j → r ≤ γ j) :
    |(∑' j, p j*sinc (s*γ j))-(∑ j ∈ Finset.range N, p j*sinc (s*γ j))| ≤
      (1/(s*r))*(1-∑ j ∈ Finset.range N, p j) := by
  apply prefix_error hp hs (fun _ => abs_sinc_le_one _) N
  intro j hj
  have hx := mul_pos hs' (hr.trans_le (cutoff j hj))
  rw [sinc_of_ne_zero hx.ne',abs_div,abs_of_pos hx]
  exact div_le_div₀ (by norm_num) (abs_sin_le_one _) (mul_pos hs' hr)
    (mul_le_mul_of_nonneg_left (cutoff j hj) hs'.le)

end D5.S3.Analytic.SpectralSignTail
