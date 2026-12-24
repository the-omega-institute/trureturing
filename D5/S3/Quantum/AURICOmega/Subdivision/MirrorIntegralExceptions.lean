/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorIntegralExceptions
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorIntegralExceptions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For real gamma, rho >= 0 and N, every positive root lam of the monic polynomial M gamma rho N sends 2 + 2 gamma / (mu_N - 1), a point of (2, 3), to rho in N + 3 mirror-line steps; for rational gamma and rho and a positive real root lam of M gamma rho N, if rho reaches 1 or 2 then the classification of rational starts fails for lam; such roots exist in (0, 1) and are algebraic integers when gamma > 0, rho >= 0, gamma (rho + 2N + 3) < mu_N - 1 and mu_j is an integer for j < N; this holds for M (q r) (p / q) N for all integers q, r >= 1 and p with p / q on the trivial list and every even N >= 2, outside N = 2, r = 1, p = 1, q <= 2. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Ring.Parity
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` sends `t > 2` to `lam * (t - 2)`
(corner step) and `t ≤ 2` to `2 / t - 1` (central step). For `lam > 0` the corner step is undone
by `h u = u / lam + 2`, and `lam ^ k * h^[k] e = e + 2 * ∑ i < k, lam ^ (i + 1)`. Hence a point
`2 + x` whose first step is a corner step, whose second step is a central step and whose last
`j + 1` steps are corner steps reaches `e ≥ 0` exactly along the relation
`x * (e + 2 * ∑ i < j, lam ^ (i + 1) + 3 * lam ^ (j + 1)) = 2 * lam ^ j`; for `e = 0` the last
step starts from `2`, where both branches give `0`.

For `γ ρ` in a field put `mu 0 = ρ * γ`, `mu (j + 1) = γ * (2 - 3 * mu j)` and
`M γ ρ N y = y ^ N + ∑ j < N, mu j * y ^ j`. Telescoping gives
`(3 γ y + 1) M = γ (ρ + 2 ∑ i < N, y ^ (i + 1) + 3 y ^ (N + 1)) - (mu N - 1) y ^ N`, so at a
positive real root `lam` the relation above holds with `j = N`, `e = ρ` and
`x = 2 γ / (mu N - 1)`. The existence of the root gives `N ≥ 1`, `γ ≠ 0` and `mu N ≠ 1`, and
`x = 2 lam ^ N / (ρ + 2 ∑ i < N, lam ^ (i + 1) + 3 lam ^ (N + 1))` lies in `(0, 1)` when
`ρ ≥ 0`. When the first `N` values of `mu` are integers, the root is an algebraic integer. When
`γ > 0`, `ρ ≥ 0` and `γ (ρ + 2N + 3) < mu N - 1`, the polynomial is positive at
`γ / (mu N - 1)` and negative at `1`, so it has a root in `(0, 1)`.

A start that reaches `1` or `2` is positive, and a rational on the trivial list
`q = 1 ∨ 4 (-2) ^ k (q - 1) = q + 2` is at most `2` and reaches `1` or `2` for every multiplier.
So for rational `γ ρ`, a positive root `lam` and `ρ` reaching `1` or `2`, the rational start
`2 + 2 γ / (mu N - 1)` is above `2`, hence off the list, and reaches `1` or `2`: the
classification of rational starts fails for `lam`.

For `N = 2` with `γ = T / (3n - 2)` and `ρ = n (3n - 2) / T` the polynomial is `y² - T y + n`.
For `γ = q r` and `ρ = p / q` with integers `p q r` one has `mu j = r * b j` with `b 0 = p`,
`b (j + 1) = -3 q r b j + 2 q`, and for positive `p q r` and even `N ≥ 2` the growth
`p + (2N + 3) q + 2 ≤ b N` holds outside `N = 2, r = 1, p = 1, q ≤ 2`; this gives the
inequality above for every even `N ≥ 2`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions

open Finset
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress

/-! ### The reading backwards along corner steps -/

private theorem mirrorStep_of_gt {lam t : ℝ} (h : 2 < t) : mirrorStep lam t = lam * (t - 2) := by
  unfold mirrorStep
  simp [h]

private theorem mirrorStep_of_le {lam t : ℝ} (h : t ≤ 2) : mirrorStep lam t = 2 / t - 1 := by
  unfold mirrorStep
  simp [not_lt.mpr h]

/-- The backward corner map `u ↦ u / lam + 2`. -/
private noncomputable def hBack (lam u : ℝ) : ℝ := u / lam + 2

private theorem corner_back {lam u : ℝ} (hlam : 0 < lam) (hu : 0 ≤ u) :
    mirrorStep lam (hBack lam u) = u := by
  unfold hBack
  rcases hu.lt_or_eq with h | h
  · have h1 : 0 < u / lam := div_pos h hlam
    rw [mirrorStep_of_gt (by linarith)]
    have : u / lam + 2 - 2 = u / lam := by ring
    rw [this]
    field_simp
  · subst h
    rw [zero_div, zero_add, mirrorStep_of_le le_rfl]
    norm_num

private theorem iterate_corner_back {lam : ℝ} (hlam : 0 < lam) :
    ∀ (k : ℕ) {u : ℝ}, 0 ≤ u → (mirrorStep lam)^[k] ((hBack lam)^[k] u) = u := by
  intro k
  induction k with
  | zero => intro u _; rfl
  | succ k ih =>
    intro u hu
    have hpos : 0 ≤ hBack lam u := by
      have := div_nonneg hu hlam.le
      unfold hBack; linarith
    rw [Function.iterate_succ_apply (hBack lam), Function.iterate_succ_apply' (mirrorStep lam),
      ih hpos]
    exact corner_back hlam hu

private theorem pow_mul_hBack_iterate {lam : ℝ} (hlam : 0 < lam) (e : ℝ) :
    ∀ k : ℕ, lam ^ k * (hBack lam)^[k] e = e + 2 * ∑ i ∈ range k, lam ^ (i + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', sum_range_succ]
    show lam ^ (k + 1) * ((hBack lam)^[k] e / lam + 2) = _
    have hl : lam ≠ 0 := hlam.ne'
    have : lam ^ (k + 1) * ((hBack lam)^[k] e / lam + 2)
        = lam ^ k * (hBack lam)^[k] e + 2 * lam ^ (k + 1) := by
      field_simp
      ring
    rw [this, ih]
    ring

/-- Let `lam > 0`, `e ≥ 0` and `j : ℕ`. If
`x * (e + 2 * ∑ i < j, lam ^ (i + 1) + 3 * lam ^ (j + 1)) = 2 * lam ^ j`, then the point `2 + x`
reaches `e` after `j + 3` steps of `mirrorStep lam`: one corner step, one central step and
`j + 1` corner steps. -/
theorem address_of_key {lam x e : ℝ} (j : ℕ) (hlam : 0 < lam) (he : 0 ≤ e)
    (hkey : x * (e + 2 * ∑ i ∈ range j, lam ^ (i + 1) + 3 * lam ^ (j + 1)) = 2 * lam ^ j) :
    (mirrorStep lam)^[j + 3] (2 + x) = e := by
  have hl0 : lam ≠ 0 := hlam.ne'
  have hS0 : 0 ≤ ∑ i ∈ range j, lam ^ (i + 1) := sum_nonneg (fun i _ => by positivity)
  have hP : 0 < lam ^ (j + 1) := pow_pos hlam _
  have hPj : 0 < lam ^ j := pow_pos hlam _
  have hA : 0 < e + 2 * ∑ i ∈ range j, lam ^ (i + 1) + 3 * lam ^ (j + 1) := by linarith
  have hx : 0 < x := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hlx : 0 < lam * x := mul_pos hlam hx
  have h1 : lam * x * (e + 2 * ∑ i ∈ range j, lam ^ (i + 1) + 3 * lam ^ (j + 1))
      = 2 * lam ^ (j + 1) := by
    linear_combination lam * hkey
  have h2 : lam * x * (3 * lam ^ (j + 1))
      ≤ lam * x * (e + 2 * ∑ i ∈ range j, lam ^ (i + 1) + 3 * lam ^ (j + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hlx.le
  have h3 : lam * x ≤ 2 := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_right h hP]
  have hH := pow_mul_hBack_iterate hlam e (j + 1)
  rw [sum_range_succ] at hH
  have hcentral : 2 / (lam * x) - 1 = (hBack lam)^[j + 1] e := by
    rw [div_sub_one hlx.ne', div_eq_iff hlx.ne']
    apply mul_left_cancel₀ (pow_ne_zero j hl0)
    linear_combination (-x) * hH - hkey
  have step1 : mirrorStep lam (2 + x) = lam * x := by
    rw [mirrorStep_of_gt (by linarith)]
    ring
  have step2 : mirrorStep lam (lam * x) = 2 / (lam * x) - 1 := by
    rw [mirrorStep_of_le h3]
  rw [show j + 3 = (j + 1) + 2 by ring, Function.iterate_add_apply,
    show (mirrorStep lam)^[2] (2 + x) = mirrorStep lam (mirrorStep lam (2 + x)) from rfl,
    step1, step2, hcentral]
  exact iterate_corner_back hlam (j + 1) he

/-! ### The polynomials `M γ ρ N` -/

/-- The sequence `mu γ ρ 0 = ρ * γ`, `mu γ ρ (j + 1) = γ * (2 - 3 * mu γ ρ j)` in a field. -/
def mu {K : Type*} [Field K] (γ ρ : K) : ℕ → K
  | 0 => ρ * γ
  | j + 1 => γ * (2 - 3 * mu γ ρ j)

private theorem mu_zero {K : Type*} [Field K] (γ ρ : K) : mu γ ρ 0 = ρ * γ := rfl

private theorem mu_succ {K : Type*} [Field K] (γ ρ : K) (j : ℕ) :
    mu γ ρ (j + 1) = γ * (2 - 3 * mu γ ρ j) := rfl

/-- The monic polynomial function `M γ ρ N y = y ^ N + ∑ j < N, mu γ ρ j * y ^ j`. -/
def M {K : Type*} [Field K] (γ ρ : K) (N : ℕ) (y : K) : K :=
  y ^ N + ∑ j ∈ range N, mu γ ρ j * y ^ j

/-- The sequence `mu` commutes with the cast `ℚ → ℝ`. -/
theorem mu_ratCast (γ ρ : ℚ) (j : ℕ) : ((mu γ ρ j : ℚ) : ℝ) = mu (γ : ℝ) (ρ : ℝ) j := by
  induction j with
  | zero => simp [mu_zero]
  | succ j ih =>
    simp only [mu_succ]
    push_cast
    rw [ih]

/-- The telescoping identity
`(3 γ y + 1) M γ ρ N y = γ (ρ + 2 ∑ i < N, y ^ (i + 1) + 3 y ^ (N + 1)) - (mu γ ρ N - 1) y ^ N`
for real `γ ρ y`. -/
theorem M_identity (γ ρ : ℝ) (N : ℕ) (y : ℝ) :
    (3 * γ * y + 1) * M γ ρ N y
      = γ * (ρ + 2 * ∑ i ∈ range N, y ^ (i + 1) + 3 * y ^ (N + 1)) - (mu γ ρ N - 1) * y ^ N := by
  induction N with
  | zero =>
    simp only [M, mu_zero, range_zero, sum_empty, pow_zero]
    ring
  | succ N ih =>
    unfold M at ih ⊢
    rw [sum_range_succ, sum_range_succ, mu_succ]
    linear_combination ih

/-- Let `γ ρ lam` be real with `0 ≤ ρ` and `0 < lam`, and let `lam` be a root of `M γ ρ N`. Then
`0 < 2 * γ / (mu γ ρ N - 1) < 1`, and `2 + 2 * γ / (mu γ ρ N - 1)` reaches `ρ` after `N + 3` steps
of `mirrorStep lam`. -/
theorem address_of_root {γ ρ lam : ℝ} {N : ℕ} (hρ : 0 ≤ ρ) (hlam : 0 < lam)
    (hM : M γ ρ N lam = 0) :
    (0 < 2 * γ / (mu γ ρ N - 1) ∧ 2 * γ / (mu γ ρ N - 1) < 1) ∧
      (mirrorStep lam)^[N + 3] (2 + 2 * γ / (mu γ ρ N - 1)) = ρ := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := by
    rcases N with _ | K
    · simp [M] at hM
    · exact ⟨K, rfl⟩
  have hid := M_identity γ ρ (K + 1) lam
  rw [hM, mul_zero] at hid
  have hSge : lam ^ (K + 1) ≤ ∑ i ∈ range (K + 1), lam ^ (i + 1) := by
    have := single_le_sum (f := fun i => lam ^ (i + 1)) (s := range (K + 1))
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_self K))
    simpa using this
  have hP : 0 < lam ^ (K + 1 + 1) := pow_pos hlam _
  have hlN : 0 < lam ^ (K + 1) := pow_pos hlam _
  have hA : 2 * lam ^ (K + 1) <
      ρ + 2 * ∑ i ∈ range (K + 1), lam ^ (i + 1) + 3 * lam ^ (K + 1 + 1) := by linarith
  have hγ : γ ≠ 0 := by
    rintro rfl
    have hmu : ∀ j, mu (0 : ℝ) ρ j = 0 := by
      intro j
      cases j <;> simp [mu]
    rw [hmu] at hid
    linarith
  have hD : mu γ ρ (K + 1) - 1 ≠ 0 := by
    intro h
    rw [h, zero_mul, sub_zero] at hid
    exact hγ ((mul_eq_zero.mp hid.symm).resolve_right (by linarith))
  have hx : 2 * γ / (mu γ ρ (K + 1) - 1) = 2 * lam ^ (K + 1) /
      (ρ + 2 * ∑ i ∈ range (K + 1), lam ^ (i + 1) + 3 * lam ^ (K + 1 + 1)) := by
    rw [div_eq_div_iff hD (by linarith)]
    linear_combination (-2 : ℝ) * hid
  refine ⟨?_, ?_⟩
  · rw [hx]
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr hA⟩
  · apply address_of_key (K + 1) hlam hρ
    rw [div_mul_eq_mul_div, div_eq_iff hD]
    linear_combination (-2 : ℝ) * hid

/-- If the values `mu γ ρ j` for `j < N` are integers, every real root of `M γ ρ N` is an
algebraic integer. -/
theorem isIntegral_of_M_root {γ ρ lam : ℝ} {N : ℕ}
    (hint : ∀ j < N, ∃ z : ℤ, mu γ ρ j = z) (hM : M γ ρ N lam = 0) : IsIntegral ℤ lam := by
  choose z hz using hint
  let f : ℕ → ℤ := fun j => if hj : j < N then z j hj else 0
  have hf : ∀ j ∈ range N, ((f j : ℤ) : ℝ) = mu γ ρ j := by
    intro j hj
    have hj' : j < N := mem_range.mp hj
    simp only [f, hj', ↓reduceDIte]
    exact (hz j hj').symm
  refine ⟨(Polynomial.X ^ N + ∑ i ∈ range N,
      Polynomial.C (f i) * Polynomial.X ^ i : Polynomial ℤ), ?_, ?_⟩
  · exact Polynomial.monic_X_pow_add
      (by simp_rw [← Fin.sum_univ_eq_sum_range, Polynomial.degree_sum_fin_lt])
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    simp only [eq_intCast]
    rw [← hM]
    unfold M
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [hf i hi]

/-- Let `γ > 0`, `0 ≤ ρ` and `γ * (ρ + 2 * N + 3) < mu γ ρ N - 1`. Then `M γ ρ N` has a root in
`(0, 1)`. -/
theorem M_root_exists {γ ρ : ℝ} {N : ℕ} (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (h : γ * (ρ + 2 * N + 3) < mu γ ρ N - 1) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ M γ ρ N lam = 0 := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hργ : 0 ≤ ρ * γ := mul_nonneg hρ hγ.le
  have hD : 0 < mu γ ρ N - 1 := by nlinarith [mul_nonneg hγ.le hN0]
  have h2γ : 2 * γ < mu γ ρ N - 1 := by nlinarith [mul_nonneg hγ.le hN0]
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 2 := by
    rcases N with _ | _ | K
    · exfalso
      have h0 : mu γ ρ 0 = ρ * γ := rfl
      rw [h0] at h
      push_cast at h
      nlinarith
    · exfalso
      have h1 : mu γ ρ (0 + 1) = γ * (2 - 3 * (ρ * γ)) := rfl
      rw [h1] at h
      push_cast at h
      nlinarith [mul_nonneg hργ hγ.le]
    · exact ⟨K, rfl⟩
  set y0 : ℝ := γ / (mu γ ρ (K + 2) - 1) with hy0
  have hy0pos : 0 < y0 := div_pos hγ hD
  have hy0lt : y0 < 1 := by
    rw [hy0, div_lt_one hD]; linarith
  have hDy : (mu γ ρ (K + 2) - 1) * y0 = γ := by
    rw [hy0]; field_simp
  have hpow : y0 ^ (K + 1) ≤ y0 := pow_le_of_le_one hy0pos.le hy0lt.le (Nat.succ_ne_zero K)
  have hsum : y0 ≤ ∑ i ∈ range (K + 2), y0 ^ (i + 1) := by
    have := single_le_sum (f := fun i => y0 ^ (i + 1)) (s := range (K + 2))
      (fun i _ => by positivity) (mem_range.mpr (Nat.succ_pos (K + 1)))
    simpa using this
  have hm0 : 0 < M γ ρ (K + 2) y0 := by
    have hid := M_identity γ ρ (K + 2) y0
    have h31 : (0 : ℝ) < 3 * γ * y0 + 1 := by positivity
    have hP : 0 ≤ y0 ^ (K + 2 + 1) := by positivity
    have hsplit : (mu γ ρ (K + 2) - 1) * y0 ^ (K + 2) = γ * y0 ^ (K + 1) := by
      rw [pow_succ' y0 (K + 1), ← mul_assoc, hDy]
    have hrhs : 0 < γ * (ρ + 2 * ∑ i ∈ range (K + 2), y0 ^ (i + 1) + 3 * y0 ^ (K + 2 + 1))
        - (mu γ ρ (K + 2) - 1) * y0 ^ (K + 2) := by
      rw [hsplit]
      have h1 : γ * y0 ^ (K + 1) ≤ γ * y0 := mul_le_mul_of_nonneg_left hpow hγ.le
      have h2 : γ * (2 * y0) ≤
          γ * (ρ + 2 * ∑ i ∈ range (K + 2), y0 ^ (i + 1) + 3 * y0 ^ (K + 2 + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hγ.le
      nlinarith [mul_pos hγ hy0pos]
    rw [← hid] at hrhs
    exact (pos_iff_pos_of_mul_pos hrhs).mp h31
  have hm1 : M γ ρ (K + 2) 1 < 0 := by
    have hid := M_identity γ ρ (K + 2) 1
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hid
    have h31 : (0 : ℝ) < 3 * γ + 1 := by linarith
    by_contra hcon
    push Not at hcon
    have := mul_nonneg h31.le hcon
    nlinarith
  have hcont : ContinuousOn (M γ ρ (K + 2)) (Set.Icc y0 1) := by
    unfold M
    fun_prop
  obtain ⟨lam, ⟨hl0, hl1⟩, hlam⟩ := intermediate_value_Ioo' hy0lt.le hcont ⟨hm1, hm0⟩
  exact ⟨lam, by linarith, hl1, hlam⟩

/-! ### The trivial list -/

/-- A rational on the trivial list reaches `1` or `2` under `mirrorStep lam`, for every `lam`. -/
private theorem hits_of_list (lam : ℝ) {ρ : ℚ}
    (hlist : ρ = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (ρ - 1) = ρ + 2) :
    ∃ m : ℕ, (mirrorStep lam)^[m] (ρ : ℝ) = 1 ∨ (mirrorStep lam)^[m] (ρ : ℝ) = 2 := by
  rcases hlist with rfl | ⟨k, hk⟩
  · exact ⟨0, Or.inl (by simp)⟩
  · exact ⟨k, Or.inr (iterate_eq_two lam k _ (by exact_mod_cast hk))⟩

/-- A real start that reaches `1` or `2` is positive. -/
private theorem pos_of_hits {lam ρ : ℝ}
    (h : ∃ m : ℕ, (mirrorStep lam)^[m] ρ = 1 ∨ (mirrorStep lam)^[m] ρ = 2) : 0 < ρ := by
  obtain ⟨m, hm⟩ := h
  by_contra h0
  push Not at h0
  have := iterate_nonpos lam h0 m
  rcases hm with h | h <;> rw [h] at this <;> norm_num at this

/-- A rational on the trivial list is at most `2`: under the multiplier `0` a point above `2`
goes to `0` and stays non-positive, while a point on the list reaches `2`. -/
private theorem list_le_two {s : ℚ} (hlist : s = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (s - 1) = s + 2) :
    s ≤ 2 := by
  rcases hlist with rfl | ⟨k, hk⟩
  · norm_num
  · by_contra h2
    push Not at h2
    have h2R : (2 : ℝ) < s := by exact_mod_cast h2
    have h := iterate_eq_two 0 k (s : ℝ) (by exact_mod_cast hk)
    cases k with
    | zero =>
      rw [Function.iterate_zero, id] at h
      linarith
    | succ k =>
      rw [Function.iterate_succ_apply] at h
      have hstep : mirrorStep 0 (s : ℝ) = 0 := by
        simp [mirrorStep, h2R]
      rw [hstep] at h
      have := iterate_nonpos 0 (le_refl (0 : ℝ)) k
      linarith

/-! ### Rational parameters -/

/-- Let `γ ρ` be rational and let `lam > 0` be a real root of `M γ ρ N`. If `ρ` reaches `1` or `2`
under `mirrorStep lam`, then the set of rational starts that reach `1` or `2` is not the trivial
list: the rational `2 + 2 * γ / (mu γ ρ N - 1)` is above `2` and reaches `ρ`. -/
theorem not_classified_of_root (γ ρ : ℚ) (N : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hM : M (γ : ℝ) (ρ : ℝ) N lam = 0)
    (hreach : ∃ m : ℕ, (mirrorStep lam)^[m] (ρ : ℝ) = 1 ∨ (mirrorStep lam)^[m] (ρ : ℝ) = 2) :
    ¬ ∀ s : ℚ, ((∃ m : ℕ, (mirrorStep lam)^[m] (s : ℝ) = 1 ∨ (mirrorStep lam)^[m] (s : ℝ) = 2) ↔
      (s = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (s - 1) = s + 2)) := by
  intro hall
  obtain ⟨⟨hx, -⟩, hreach'⟩ := address_of_root (pos_of_hits hreach).le hlam hM
  obtain ⟨m, hm⟩ := hreach
  set s : ℚ := 2 + 2 * γ / (mu γ ρ N - 1) with hs
  have hc : (s : ℝ) = 2 + 2 * (γ : ℝ) / (mu (γ : ℝ) (ρ : ℝ) N - 1) := by
    rw [hs]
    push_cast
    rw [mu_ratCast]
  have hlo : (2 : ℚ) < s := by
    have : (2 : ℝ) < s := by rw [hc]; linarith
    exact_mod_cast this
  have hA : ∃ m' : ℕ, (mirrorStep lam)^[m'] (s : ℝ) = 1 ∨ (mirrorStep lam)^[m'] (s : ℝ) = 2 :=
    ⟨m + (N + 3), by rw [Function.iterate_add_apply, hc, hreach']; exact hm⟩
  linarith [list_le_two ((hall s).mp hA)]

/-- Let `γ` be a positive rational and `ρ` a rational on the trivial list with
`γ * (ρ + 2 * N + 3) < mu γ ρ N - 1`, such that `mu γ ρ j` is an integer for `j < N`. Then some
algebraic integer `lam ∈ (0, 1)` is a root of `M γ ρ N` (over `ℝ`), and for it the set of rational
starts that reach `1` or `2` is not the trivial list. -/
theorem classification_fails_of_family (γ ρ : ℚ) (N : ℕ) (hγ : 0 < γ)
    (h : γ * (ρ + 2 * N + 3) < mu γ ρ N - 1)
    (hint : ∀ j < N, ∃ z : ℤ, mu γ ρ j = z)
    (hlist : ρ = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (ρ - 1) = ρ + 2) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ IsIntegral ℤ lam ∧ M (γ : ℝ) (ρ : ℝ) N lam = 0 ∧
      ¬ ∀ s : ℚ, ((∃ m : ℕ, (mirrorStep lam)^[m] (s : ℝ) = 1 ∨ (mirrorStep lam)^[m] (s : ℝ) = 2) ↔
        (s = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (s - 1) = s + 2)) := by
  have hγR : (0 : ℝ) < γ := by exact_mod_cast hγ
  have hρR : (0 : ℝ) < ρ := pos_of_hits (hits_of_list 1 hlist)
  have hR : (γ : ℝ) * ((ρ : ℝ) + 2 * N + 3) < mu (γ : ℝ) (ρ : ℝ) N - 1 := by
    rw [← mu_ratCast]; exact_mod_cast h
  obtain ⟨lam, h0, h1, hM⟩ := M_root_exists hγR hρR.le hR
  have hintR : ∀ j < N, ∃ z : ℤ, mu (γ : ℝ) (ρ : ℝ) j = z := by
    intro j hj
    obtain ⟨z, hz⟩ := hint j hj
    exact ⟨z, by rw [← mu_ratCast, hz]; norm_cast⟩
  exact ⟨lam, h0, h1, isIntegral_of_M_root hintR hM, hM,
    not_classified_of_root γ ρ N h0 hM (hits_of_list lam hlist)⟩

/-! ### Quadratic multipliers -/

/-- Let `T n` be integers with `1 ≤ n` and `n + 2 ≤ T` such that `ρ = n * (3 * n - 2) / T` is on
the trivial list. Then the root `lam ∈ (0, 1)` of `y ^ 2 - T * y + n` is an algebraic integer for
which the set of rational starts that reach `1` or `2` is not the trivial list. -/
theorem quadratic_classification_fails (T n : ℤ) (hn : 1 ≤ n) (hT : n + 2 ≤ T)
    (hlist : (n : ℚ) * (3 * n - 2) / T = 1 ∨
      ∃ k : ℕ, 4 * (-2) ^ k * ((n : ℚ) * (3 * n - 2) / T - 1) = (n : ℚ) * (3 * n - 2) / T + 2) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ lam ^ 2 - T * lam + n = 0 ∧ IsIntegral ℤ lam ∧
      ¬ ∀ s : ℚ, ((∃ m : ℕ, (mirrorStep lam)^[m] (s : ℝ) = 1 ∨ (mirrorStep lam)^[m] (s : ℝ) = 2) ↔
        (s = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (s - 1) = s + 2)) := by
  have hnQ : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hTQ : (n : ℚ) + 2 ≤ T := by exact_mod_cast hT
  have h3 : (0 : ℚ) < 3 * n - 2 := by linarith
  have hT0 : (0 : ℚ) < T := by linarith
  set γ : ℚ := T / (3 * n - 2) with hγ
  set ρ : ℚ := n * (3 * n - 2) / T with hρ
  have hγρ : γ * ρ = n := by rw [hγ, hρ]; field_simp
  have h0 : mu γ ρ 0 = n := by rw [mu_zero, mul_comm]; exact hγρ
  have h1 : mu γ ρ 1 = -T := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, mu_succ, h0, hγ]
    field_simp
    ring
  have h2 : mu γ ρ 2 = γ * (2 + 3 * T) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, mu_succ, h1]
    ring
  have key : (n + 1 : ℚ) * (3 * n - 2) < T * (3 * T - 5) := by nlinarith
  have hbig : (n : ℚ) + 1 < T * (3 * T - 5) / (3 * n - 2) := by
    rw [lt_div_iff₀ h3]; linarith
  have hγ35 : γ * (3 * T - 5) = T * (3 * T - 5) / (3 * n - 2) := by rw [hγ]; ring
  have hineq : γ * (ρ + 2 * ((2 : ℕ) : ℚ) + 3) < mu γ ρ 2 - 1 := by
    rw [h2]; push_cast; nlinarith
  have hint : ∀ j < 2, ∃ z : ℤ, mu γ ρ j = z := by
    intro j hj
    interval_cases j
    · exact ⟨n, h0⟩
    · exact ⟨-T, by rw [h1]; push_cast; ring⟩
  obtain ⟨lam, hl0, hl1, hI, hM, hnot⟩ := classification_fails_of_family γ ρ 2
    (div_pos hT0 h3) hineq hint hlist
  refine ⟨lam, hl0, hl1, ?_, hI, hnot⟩
  have hmu0 : mu (γ : ℝ) (ρ : ℝ) 0 = n := by rw [← mu_ratCast, h0]; norm_cast
  have hmu1 : mu (γ : ℝ) (ρ : ℝ) 1 = -T := by rw [← mu_ratCast, h1]; push_cast; ring
  simp only [M, sum_range_succ, sum_range_zero, hmu0, hmu1] at hM
  linear_combination hM

/-! ### The integer family `γ = q r`, `ρ = p / q` -/

/-- The integer sequence `bSeq p q r 0 = p`, `bSeq p q r (j + 1) = -3 q r bSeq p q r j + 2 q`. -/
def bSeq (p q r : ℤ) : ℕ → ℤ
  | 0 => p
  | j + 1 => -3 * q * r * bSeq p q r j + 2 * q

private theorem bSeq_zero (p q r : ℤ) : bSeq p q r 0 = p := rfl

private theorem bSeq_succ (p q r : ℤ) (j : ℕ) :
    bSeq p q r (j + 1) = -3 * q * r * bSeq p q r j + 2 * q := rfl

private theorem bSeq_two_step (p q r : ℤ) (j : ℕ) :
    bSeq p q r (j + 2) = 9 * q ^ 2 * r ^ 2 * bSeq p q r j - 6 * q ^ 2 * r + 2 * q := by
  rw [bSeq_succ, bSeq_succ]
  ring

/-- For integers `p q r` with `q ≠ 0`, in every field of characteristic zero,
`mu (q * r) (p / q) j = r * bSeq p q r j`. -/
private theorem mu_bridge {K : Type*} [Field K] [CharZero K] {p q r : ℤ} (hq : q ≠ 0) (j : ℕ) :
    mu ((q : K) * r) ((p : K) / q) j = (r : K) * (bSeq p q r j : K) := by
  have hq' : (q : K) ≠ 0 := Int.cast_ne_zero.mpr hq
  induction j with
  | zero =>
    rw [mu_zero, bSeq_zero, div_mul_eq_mul_div, div_eq_iff hq']
    ring
  | succ j ih =>
    rw [mu_succ, ih, bSeq_succ]
    push_cast
    ring

private theorem bSeq_step {p q r : ℤ} (hq : 1 ≤ q) (hr : 1 ≤ r) {j : ℕ}
    (hb : 8 ≤ bSeq p q r j) : bSeq p q r j + 4 * q ≤ bSeq p q r (j + 2) := by
  rw [bSeq_two_step]
  have hb0 : 0 ≤ bSeq p q r j := by linarith
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have E : 1 ≤ q ^ 2 * r ^ 2 := by nlinarith
  have F : bSeq p q r j ≤ q ^ 2 * r ^ 2 * bSeq p q r j := le_mul_of_one_le_left hb0 E
  have B : q ^ 2 * r ≤ q ^ 2 * r ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg q)
  have hq2r : 0 ≤ q ^ 2 * r := mul_nonneg (sq_nonneg q) (by linarith)
  have A : q ^ 2 * r * 8 ≤ q ^ 2 * r * bSeq p q r j := mul_le_mul_of_nonneg_left hb hq2r
  have C : q ^ 2 * r * bSeq p q r j ≤ q ^ 2 * r ^ 2 * bSeq p q r j :=
    mul_le_mul_of_nonneg_right B hb0
  have D : q ≤ q ^ 2 * r := by nlinarith
  nlinarith

private theorem bSeq_growth_aux {p q r : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    ∀ t : ℕ, ¬ (t = 0 ∧ r = 1 ∧ p = 1 ∧ q ≤ 2) →
      p + (4 * t + 7) * q + 2 ≤ bSeq p q r (2 * t + 2) := by
  intro t
  induction t with
  | zero =>
    intro hne
    rw [show 2 * 0 + 2 = 0 + 2 by rfl, bSeq_two_step, bSeq_zero]
    push_cast
    have hq2' : 1 ≤ q ^ 2 := one_le_pow₀ hq
    have hr2' : 1 ≤ r ^ 2 := one_le_pow₀ hr
    have hqr2 : 1 ≤ q ^ 2 * r ^ 2 := by nlinarith
    rcases eq_or_lt_of_le hr with h1 | h2
    · subst h1
      rcases le_or_gt q 2 with hq2 | hq3
      · have hp2 : 2 ≤ p := by
          by_contra h
          exact hne ⟨rfl, rfl, by omega, hq2⟩
        interval_cases q <;> nlinarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show (0 : ℤ) ≤ 9 * q ^ 2 - 1 by nlinarith),
          mul_nonneg (show (0 : ℤ) ≤ q - 3 by omega) (show (0 : ℤ) ≤ 3 * q + 4 by omega)]
    · have h2' : 2 ≤ r := h2
      nlinarith [mul_nonneg (sub_nonneg.mpr hp)
          (show (0 : ℤ) ≤ 9 * q ^ 2 * r ^ 2 - 1 by nlinarith),
        mul_nonneg (sq_nonneg q) (show (0 : ℤ) ≤ (r - 2) * (3 * r + 4) by nlinarith)]
  | succ t ih =>
    intro _
    rw [show 2 * (t + 1) + 2 = (2 * t + 2) + 2 by ring]
    by_cases h0 : t = 0 ∧ r = 1 ∧ p = 1 ∧ q ≤ 2
    · obtain ⟨rfl, rfl, rfl, hq2⟩ := h0
      interval_cases q <;> decide
    · have ih' := ih h0
      have ht : (0 : ℤ) ≤ t := by positivity
      have hb8 : 8 ≤ bSeq p q r (2 * t + 2) := by nlinarith
      have hs := bSeq_step (p := p) hq hr hb8
      push_cast at ih' ⊢
      nlinarith

/-- Let `p q r` be integers with `1 ≤ p`, `1 ≤ q`, `1 ≤ r`, and let `N ≥ 2` be even with
`(N, r, p) ≠ (2, 1, 1)` or `q > 2`. Then `p + (2 * N + 3) * q + 2 ≤ bSeq p q r N`. -/
theorem bSeq_growth {p q r : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) {N : ℕ}
    (hN : Even N) (hN2 : 2 ≤ N) (hne : ¬ (N = 2 ∧ r = 1 ∧ p = 1 ∧ q ≤ 2)) :
    p + (2 * N + 3) * q + 2 ≤ bSeq p q r N := by
  obtain ⟨u, rfl⟩ := hN
  obtain ⟨t, rfl⟩ : ∃ t, u = t + 1 := ⟨u - 1, by omega⟩
  have h := bSeq_growth_aux hp hq hr t (by
    rintro ⟨h0, h1, h2, h3⟩
    exact hne ⟨by omega, h1, h2, h3⟩)
  rw [show t + 1 + (t + 1) = 2 * t + 2 by ring] at *
  push_cast at h ⊢
  nlinarith

private theorem family_ineq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p q r : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) {N : ℕ}
    (hN : Even N) (hN2 : 2 ≤ N) (hne : ¬ (N = 2 ∧ r = 1 ∧ p = 1 ∧ q ≤ 2)) :
    (q : K) * r * ((p : K) / q + 2 * N + 3) < mu ((q : K) * r) ((p : K) / q) N - 1 := by
  have hqK : (1 : K) ≤ q := by exact_mod_cast hq
  have hrK : (1 : K) ≤ r := by exact_mod_cast hr
  have hq0 : (q : K) ≠ 0 := ne_of_gt (by linarith)
  have hg : (p : K) + (2 * N + 3) * q + 2 ≤ (bSeq p q r N : K) := by
    exact_mod_cast bSeq_growth hp hq hr hN hN2 hne
  have hqp : (q : K) * r * ((p : K) / q) = r * p := by field_simp
  rw [mu_bridge (by omega)]
  nlinarith [mul_le_mul_of_nonneg_left hg (by linarith : (0 : K) ≤ r)]

/-- Let `p q r` be integers with `1 ≤ p`, `1 ≤ q`, `1 ≤ r`, and let `N ≥ 2` be even, outside
the case `N = 2`, `r = 1`, `p = 1`, `q ≤ 2`. Then some algebraic integer `lam ∈ (0, 1)` is a
root of `M (q * r) (p / q) N`, and the rational `x₀ = 2 + 2 * q * r / (r * bSeq p q r N - 1)`
lies in `(2, 3)` and reaches `p / q` after `N + 3` steps of `mirrorStep lam`. -/
theorem integer_family_main (p q r : ℤ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (N : ℕ)
    (hN : Even N) (hN2 : 2 ≤ N) (hne : ¬ (N = 2 ∧ r = 1 ∧ p = 1 ∧ q ≤ 2)) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ IsIntegral ℤ lam ∧ M ((q : ℝ) * r) ((p : ℝ) / q) N lam = 0 ∧
      let x0 : ℚ := 2 + 2 * q * r / (r * bSeq p q r N - 1)
      (2 < x0 ∧ x0 < 3) ∧ (mirrorStep lam)^[N + 3] (x0 : ℝ) = (p : ℝ) / q := by
  have hq0 : q ≠ 0 := by omega
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hρ : (0 : ℝ) ≤ (p : ℝ) / q := (div_pos (by linarith) (by linarith)).le
  obtain ⟨lam, h0, h1, hM⟩ := M_root_exists (mul_pos (by linarith) (by linarith)) hρ
    (family_ineq hp hq hr hN hN2 hne)
  obtain ⟨⟨hx0, hx1⟩, haddr⟩ := address_of_root hρ h0 hM
  refine ⟨lam, h0, h1, isIntegral_of_M_root
    (fun j _ => ⟨r * bSeq p q r j, by rw [mu_bridge (K := ℝ) hq0, Int.cast_mul]⟩) hM, hM, ?_⟩
  intro x0
  have hc : ((x0 : ℚ) : ℝ) = 2 + 2 * ((q : ℝ) * r) / (mu ((q : ℝ) * r) ((p : ℝ) / q) N - 1) := by
    rw [mu_bridge (K := ℝ) hq0]
    simp only [x0]
    push_cast
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : (2 : ℝ) < x0 := by rw [hc]; linarith
    exact_mod_cast this
  · have : ((x0 : ℚ) : ℝ) < 3 := by rw [hc]; linarith
    exact_mod_cast this
  · rw [hc]
    exact haddr

/-- Let `q r` be integers with `1 ≤ q`, `1 ≤ r`, let `N ≥ 2` be even, outside the case `N = 2`,
`r = 1`, `p = 1`, `q ≤ 2`, and let `p / q` be on the trivial list. Then some algebraic integer
`lam ∈ (0, 1)` is a root of `M (q * r) (p / q) N` for which the set of rational starts that reach
`1` or `2` is not the trivial list. -/
theorem integer_family_classification_fails (p q r : ℤ) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (N : ℕ) (hN : Even N) (hN2 : 2 ≤ N) (hne : ¬ (N = 2 ∧ r = 1 ∧ p = 1 ∧ q ≤ 2))
    (hlist : (p : ℚ) / q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * ((p : ℚ) / q - 1) = (p : ℚ) / q + 2) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ IsIntegral ℤ lam ∧ M ((q : ℝ) * r) ((p : ℝ) / q) N lam = 0 ∧
      ¬ ∀ s : ℚ, ((∃ n : ℕ, (mirrorStep lam)^[n] (s : ℝ) = 1 ∨ (mirrorStep lam)^[n] (s : ℝ) = 2) ↔
        (s = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (s - 1) = s + 2)) := by
  have hp : 1 ≤ p := by
    have hpos : (0 : ℝ) < ((p : ℚ) / q : ℚ) := pos_of_hits (hits_of_list 1 hlist)
    have hqR : (0 : ℝ) < q := by exact_mod_cast (show (0 : ℤ) < q by omega)
    have hpR : (0 : ℝ) < p := by
      push_cast at hpos
      have := mul_pos hpos hqR
      rwa [div_mul_cancel₀ _ hqR.ne'] at this
    have : (0 : ℤ) < p := by exact_mod_cast hpR
    omega
  have hq0 : q ≠ 0 := by omega
  have hqQ : (1 : ℚ) ≤ q := by exact_mod_cast hq
  have hrQ : (1 : ℚ) ≤ r := by exact_mod_cast hr
  obtain ⟨lam, h0, h1, hI, hM, hnot⟩ := classification_fails_of_family ((q : ℚ) * r)
    ((p : ℚ) / q) N (mul_pos (by linarith) (by linarith)) (family_ineq hp hq hr hN hN2 hne)
    (fun j _ => ⟨r * bSeq p q r j, by rw [mu_bridge hq0, Int.cast_mul]⟩) hlist
  refine ⟨lam, h0, h1, hI, ?_, hnot⟩
  push_cast at hM
  exact hM

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorIntegralExceptions
