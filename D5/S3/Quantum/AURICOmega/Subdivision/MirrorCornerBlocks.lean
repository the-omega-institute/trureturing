/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorCornerBlocks
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorCornerBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: If c t^n = sum_{i<n} a_i t^i with c nonzero, a_i >= 0 and t > 0, then every complex z with the same relation has |z| <= t, with z = t when |z| = t and a_{n-1} > 0. For an algebraic integer lam in (0, 1) a run of j >= 1 corner steps of the mirror-line reading never joins two rationals. If a positive algebraic integer lam satisfies x (rho + 2 sum_{i<j} lam^(i+1) + 3 lam^(j+1)) = 2 lam^j with rational x and rho >= 0, or a nonzero algebraic integer lam takes a rational start above 2 to a rational by one corner step, one further step and a run of corner steps, then Q(lam) has a real embedding sigma with lam sigma(lam) >= 1 and every other conjugate of lam is sigma(lam), lam or of modulus less than lam. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` sends `t > 2` to `lam * (t - 2)`
(corner step) and `t ≤ 2` to `2 / t - 1` (central step).

**A polynomial with one sign change.** If `c ≠ 0`, `a i ≥ 0` for `i < n`, `t > 0` and
`c t ^ n = ∑ i < n, a i t ^ i`, then `c > 0`, and every complex `z` with
`c z ^ n = ∑ i < n, a i z ^ i` satisfies `‖z‖ ≤ t`: for `s = ‖z‖ > t` the triangle inequality gives
`c s ^ n ≤ ∑ a i s ^ i`, while `s ^ i t ^ n < t ^ i s ^ n` for `i < n` gives the reverse strict
inequality. When `‖z‖ = t > 0` and `a (n - 1) > 0`, multiplying the relation by `conj z ^ n` and
taking real parts forces equality term by term, and the term `i = n - 1` gives `z = t`.

**Runs of corner steps.** After `j` corner steps a start `u` is at
`lam ^ j u - 2 ∑ i < j, lam ^ (i + 1)`. For rational `r`, `ρ ≥ 0`, `r ≠ 2` and `j ≥ 1` the
relation `lam ^ j r - 2 ∑ i < j, lam ^ (i + 1) = ρ` has one sign change, and every embedding of
`ℚ⟮lam⟯` into `ℂ` carries it over, so every conjugate of `lam` is `lam` or has modulus less than
`lam`. When `lam` is an algebraic integer in `(0, 1)`, Kronecker's theorem then excludes the
relation, so a run of corner steps from a rational start never ends at a rational.

**One corner step, one further step, a corner run.** The key relation
`x (ρ + 2 ∑ i < j, y ^ (i + 1) + 3 y ^ (j + 1)) = 2 y ^ j` factors as `(y - b)` times a polynomial
with one sign change at each of its positive roots `b`. Hence, for `lam > 0` and `ρ ≥ 0`, it has a
real root `β ≥ lam` such that each complex root is `β`, `lam` or of modulus less than `lam`. When
`lam` is an algebraic integer and `x`, `ρ` are rational, the norm of `lam` is a nonzero integer,
so the product of the moduli of the conjugates is at least `1`; this gives a real embedding `σ`
with `lam * σ lam ≥ 1`. A rational start that reaches a rational after one corner step, one central
step and `k` corner steps yields the key relation, or `lam` rational when `k = 0`. If the second
step is a corner step too, the whole run consists of corner steps, and the corner-run bound applies
for `lam ≥ 1`; a negative `lam` sends the start below `-1` in two steps, so `k = 0`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks

open Finset IntermediateField
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress

/-! ### A polynomial with one sign change -/

/-- For `0 < t < s` and `i < n`: `s ^ i * t ^ n < t ^ i * s ^ n`. -/
private theorem pow_cross_lt {s t : ℝ} (ht : 0 < t) (hts : t < s) {i n : ℕ} (hi : i < n) :
    s ^ i * t ^ n < t ^ i * s ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + (k + 1) := ⟨n - i - 1, by omega⟩
  have hk : t ^ (k + 1) < s ^ (k + 1) := pow_lt_pow_left₀ hts ht.le (by omega)
  have hs : 0 < s := ht.trans hts
  have hpos : 0 < s ^ i * t ^ i := by positivity
  rw [pow_add t i (k + 1), pow_add s i (k + 1)]
  calc s ^ i * (t ^ i * t ^ (k + 1)) = (s ^ i * t ^ i) * t ^ (k + 1) := by ring
    _ < (s ^ i * t ^ i) * s ^ (k + 1) := mul_lt_mul_of_pos_left hk hpos
    _ = t ^ i * (s ^ i * s ^ (k + 1)) := by ring

/-- The triangle inequality for a root of `c z ^ n = ∑ i < n, a i z ^ i` with `c, a i ≥ 0`. -/
private theorem norm_sum_ineq {c : ℝ} {a : ℕ → ℝ} {n : ℕ} {z : ℂ} (hc : 0 ≤ c)
    (ha : ∀ i < n, 0 ≤ a i)
    (hz : (c : ℂ) * z ^ n = ∑ i ∈ range n, (a i : ℂ) * z ^ i) :
    c * ‖z‖ ^ n ≤ ∑ i ∈ range n, a i * ‖z‖ ^ i := by
  have := congrArg norm hz
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc] at this
  rw [this]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i hi => ?_))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (ha i (mem_range.1 hi))]


/-- Let `c ≠ 0`, `a i ≥ 0` for `i < n` and `t > 0` with `c t ^ n = ∑ i < n, a i t ^ i`. Then every
complex `z` with `c z ^ n = ∑ i < n, a i z ^ i` has `‖z‖ ≤ t`. -/
theorem norm_le_of_dominant_root {c t : ℝ} {a : ℕ → ℝ} {n : ℕ} {z : ℂ}
    (hc : c ≠ 0) (ha : ∀ i < n, 0 ≤ a i) (ht : 0 < t)
    (hreal : c * t ^ n = ∑ i ∈ range n, a i * t ^ i)
    (hz : (c : ℂ) * z ^ n = ∑ i ∈ range n, (a i : ℂ) * z ^ i) : ‖z‖ ≤ t := by
  have hc0 : 0 < c := by
    have hsum : 0 ≤ ∑ i ∈ range n, a i * t ^ i :=
      sum_nonneg fun i hi => mul_nonneg (ha i (mem_range.1 hi)) (pow_nonneg ht.le i)
    have htn : 0 < t ^ n := pow_pos ht n
    rcases lt_or_gt_of_ne hc with h | h
    · nlinarith
    · exact h
  by_contra hlt
  push Not at hlt
  set s := ‖z‖ with hs
  have hs0 : 0 < s := ht.trans hlt
  have h1 : c * s ^ n ≤ ∑ i ∈ range n, a i * s ^ i := norm_sum_ineq hc0.le ha hz
  by_cases hpos : ∃ i < n, 0 < a i
  · obtain ⟨k, hk, hak⟩ := hpos
    have h2 : t ^ n * ∑ i ∈ range n, a i * s ^ i < s ^ n * ∑ i ∈ range n, a i * t ^ i := by
      rw [mul_sum, mul_sum]
      apply sum_lt_sum
      · intro i hi
        have hi' := mem_range.1 hi
        have := (pow_cross_lt ht hlt hi').le
        have := mul_le_mul_of_nonneg_left this (ha i hi')
        nlinarith
      · refine ⟨k, mem_range.2 hk, ?_⟩
        have := mul_lt_mul_of_pos_left (pow_cross_lt ht hlt hk) hak
        nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg ht.le n)
    rw [← hreal] at h2
    nlinarith
  · push Not at hpos
    have h0 : ∑ i ∈ range n, a i * t ^ i = 0 :=
      sum_eq_zero fun i hi => by
        have := le_antisymm (hpos i (mem_range.1 hi)) (ha i (mem_range.1 hi))
        rw [this, zero_mul]
    rw [h0] at hreal
    have : 0 < c * t ^ n := by positivity
    linarith

/-- Let `a i ≥ 0` for `i < n`, `c t ^ n = ∑ i < n, a i t ^ i`, `1 ≤ n` and `a (n - 1) > 0`. Then
a complex `z` with `c z ^ n = ∑ i < n, a i z ^ i` and `‖z‖ = t` is `t`. -/
theorem eq_of_dominant_root_of_norm_eq {c t : ℝ} {a : ℕ → ℝ} {n : ℕ} {z : ℂ}
    (ha : ∀ i < n, 0 ≤ a i)
    (hreal : c * t ^ n = ∑ i ∈ range n, a i * t ^ i)
    (hz : (c : ℂ) * z ^ n = ∑ i ∈ range n, (a i : ℂ) * z ^ i)
    (hn : 1 ≤ n) (hlast : 0 < a (n - 1)) (hnorm : ‖z‖ = t) : z = (t : ℂ) := by
  rcases (show (0 : ℝ) ≤ t from hnorm ▸ norm_nonneg z).lt_or_eq with ht | ht
  swap
  · rw [norm_eq_zero.1 (hnorm.trans ht.symm), ← ht, Complex.ofReal_zero]
  set Z := (starRingEnd ℂ) z with hZ
  have hzZ : z * Z = ((t ^ 2 : ℝ) : ℂ) := by
    rw [hZ, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
  have hmul : (c : ℂ) * (z * Z) ^ n = ∑ i ∈ range n, (a i : ℂ) * (z ^ i * Z ^ n) := by
    rw [mul_pow, ← mul_assoc, hz, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have hre := congrArg Complex.re hmul
  rw [hzZ, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.re_sum] at hre
  simp only [Complex.re_ofReal_mul] at hre
  have hterm : ∀ i ∈ range n, 0 ≤ a i * (t ^ i * t ^ n) - a i * (z ^ i * Z ^ n).re := by
    intro i hi
    have hle : (z ^ i * Z ^ n).re ≤ t ^ i * t ^ n := by
      refine (Complex.re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, norm_pow, norm_pow, hZ, Complex.norm_conj, hnorm]
    have := mul_le_mul_of_nonneg_left hle (ha i (mem_range.1 hi))
    linarith
  have hsum : ∑ i ∈ range n, (a i * (t ^ i * t ^ n) - a i * (z ^ i * Z ^ n).re) = 0 := by
    rw [sum_sub_distrib, ← hre]
    have : ∑ i ∈ range n, a i * (t ^ i * t ^ n) = (∑ i ∈ range n, a i * t ^ i) * t ^ n := by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    rw [this, ← hreal]; ring
  have hlast0 := (sum_eq_zero_iff_of_nonneg hterm).1 hsum (n - 1) (mem_range.2 (by omega))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hlast0 hlast
  have hkey : (z ^ m * Z ^ (m + 1)) = ((t ^ (2 * m) : ℝ) : ℂ) * Z := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, hzZ, ← Complex.ofReal_pow, ← pow_mul]
  rw [hkey, Complex.re_ofReal_mul, hZ, Complex.conj_re] at hlast0
  have hre_eq : z.re = t := by
    have h' : a m * t ^ (2 * m) * (t - z.re) = 0 := by
      have : t ^ m * t ^ (m + 1) = t ^ (2 * m) * t := by ring
      rw [this] at hlast0; linarith
    have hne : a m * t ^ (2 * m) ≠ 0 := by positivity
    have := (mul_eq_zero.1 h').resolve_left hne
    linarith
  have him : z.im = 0 := by
    have h2 : Complex.normSq z = t ^ 2 := by rw [Complex.normSq_eq_norm_sq, hnorm]
    rw [Complex.normSq_apply, hre_eq] at h2
    nlinarith [sq_nonneg z.im]
  apply Complex.ext <;> simp [hre_eq, him]

/-! ### Runs of corner steps -/

/-- Along a run of corner steps the orbit has a closed form. -/
private theorem iterate_corner_closed (lam u : ℝ) : ∀ j : ℕ,
    (∀ i < j, 2 < (mirrorStep lam)^[i] u) →
      (mirrorStep lam)^[j] u = lam ^ j * u - 2 * ∑ i ∈ range j, lam ^ (i + 1)
  | 0, _ => by simp
  | j + 1, h => by
    have ih := iterate_corner_closed lam u j (fun i hi => h i (by omega))
    have h2 := h j (by omega)
    rw [ih] at h2
    have hs : ∑ i ∈ range (j + 1), lam ^ (i + 1) = lam * ∑ i ∈ range j, lam ^ (i + 1) + lam := by
      rw [sum_range_succ', mul_sum]
      congr 1
      · exact sum_congr rfl fun i _ => by ring
      · ring
    rw [Function.iterate_succ_apply', ih, hs]
    simp only [mirrorStep, h2, ite_true]
    ring

/-- The coefficients `ρ, 2, 2, …` of the corner relation read as a polynomial identity. -/
private noncomputable def cornerCoef (ρ : ℝ) (i : ℕ) : ℝ := if i = 0 then ρ else 2

private theorem cornerCoef_zero (ρ : ℝ) : cornerCoef ρ 0 = ρ := by simp [cornerCoef]

private theorem cornerCoef_succ (ρ : ℝ) (i : ℕ) : cornerCoef ρ (i + 1) = 2 := by simp [cornerCoef]

private theorem cornerCoef_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (i : ℕ) : 0 ≤ cornerCoef ρ i := by
  unfold cornerCoef; split_ifs <;> linarith

/-- For `j = m + 1` the corner relation is a polynomial identity with one sign change. -/
private theorem corner_rel_iff {R : Type*} [CommRing R] (y r ρ : R) (b : ℕ → R) (h0 : b 0 = ρ)
    (hs : ∀ i, b (i + 1) = 2) (m : ℕ) :
    y ^ (m + 1) * r - 2 * ∑ i ∈ range (m + 1), y ^ (i + 1) = ρ ↔
      (r - 2) * y ^ (m + 1) = ∑ i ∈ range (m + 1), b i * y ^ i := by
  rw [sum_range_succ' (fun i => b i * y ^ i), sum_range_succ (fun i => y ^ (i + 1))]
  simp only [hs, h0, pow_zero, mul_one]
  rw [← mul_sum]
  constructor <;> intro h <;> linear_combination h

/-- Let `lam > 0`, `j ≥ 1` and rationals `r ≠ 2`, `ρ ≥ 0` with
`lam ^ j * r - 2 * ∑ i < j, lam ^ (i + 1) = ρ`. Then every embedding `τ` of `ℚ⟮lam⟯` into `ℂ` sends
`lam` to `lam` or to a number of modulus less than `lam`. -/
theorem corner_relation_conj {lam : ℝ} (hlam : 0 < lam) {j : ℕ} (hj : 1 ≤ j) {r ρ : ℚ}
    (hρ : 0 ≤ ρ) (hr : r ≠ 2)
    (h : lam ^ j * (r : ℝ) - 2 * ∑ i ∈ range j, lam ^ (i + 1) = (ρ : ℝ))
    (τ : ℚ⟮lam⟯ →+* ℂ) :
    τ (AdjoinSimple.gen ℚ lam) = (lam : ℂ) ∨ ‖τ (AdjoinSimple.gen ℚ lam)‖ < lam := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  set a := cornerCoef (ρ : ℝ) with ha_def
  have ha0 : a 0 = ρ := cornerCoef_zero _
  have has : ∀ i, a (i + 1) = 2 := cornerCoef_succ _
  have hρ' : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hanonneg : ∀ i < m + 1, 0 ≤ a i := fun i _ => cornerCoef_nonneg hρ' i
  have hreal := (corner_rel_iff lam (r : ℝ) ρ a ha0 has m).1 h
  have hsum0 : 0 ≤ ∑ i ∈ range (m + 1), a i * lam ^ i :=
    sum_nonneg fun i hi => mul_nonneg (hanonneg i (mem_range.1 hi)) (by positivity)
  have hc : (0 : ℝ) < r - 2 := by
    have hne : (r : ℝ) ≠ 2 := by exact_mod_cast hr
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((r : ℝ) - 2) * lam ^ (m + 1) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith
    · linarith
  set g := AdjoinSimple.gen ℚ lam
  have hK : g ^ (m + 1) * (r : ℚ⟮lam⟯) - 2 * ∑ i ∈ range (m + 1), g ^ (i + 1) = (ρ : ℚ⟮lam⟯) := by
    apply (algebraMap ℚ⟮lam⟯ ℝ).injective
    simp only [map_sub, map_mul, map_pow, map_sum, map_ratCast, map_ofNat, g,
      AdjoinSimple.algebraMap_gen]
    exact h
  have hC := congrArg τ hK
  simp only [map_sub, map_mul, map_pow, map_sum, map_ratCast, map_ofNat] at hC
  have hz := (corner_rel_iff (τ g) (r : ℂ) (ρ : ℂ) (fun i => ((a i : ℝ) : ℂ))
    (by simp [ha0]) (fun i => by simp [has]) m).1 hC
  have hz' : (((r : ℝ) - 2 : ℝ) : ℂ) * τ g ^ (m + 1) =
      ∑ i ∈ range (m + 1), (a i : ℂ) * τ g ^ i := by
    rw [← hz]; push_cast; ring
  rcases (norm_le_of_dominant_root hc.ne' hanonneg hlam hreal hz').lt_or_eq with hlt | heq
  · exact Or.inr hlt
  · left
    refine eq_of_dominant_root_of_norm_eq hanonneg hreal hz' (by omega) ?_ heq
    simp only [Nat.add_sub_cancel]
    cases m with
    | zero =>
      rw [ha0]
      rcases hρ'.lt_or_eq with hpos | hzero
      · exact hpos
      · exfalso
        have hs1 : ∑ i ∈ range (0 + 1), a i * lam ^ i = a 0 := by simp
        rw [hs1, ha0, ← hzero] at hreal
        have := mul_pos hc (pow_pos hlam (0 + 1))
        linarith
    | succ k => rw [has]; norm_num

/-- The generator of `ℚ⟮lam⟯` for a nonzero algebraic integer `lam` is a nonzero algebraic
integer. -/
private theorem gen_integral_ne_zero {lam : ℝ} (hint : IsIntegral ℤ lam) (hlam : lam ≠ 0) :
    IsIntegral ℤ (AdjoinSimple.gen ℚ lam) ∧ AdjoinSimple.gen ℚ lam ≠ 0 := by
  refine ⟨(isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ⟮lam⟯ ℝ)
    (algebraMap ℚ⟮lam⟯ ℝ).injective).1 ?_, fun h => hlam ?_⟩
  · rw [IsScalarTower.coe_toAlgHom', AdjoinSimple.algebraMap_gen]
    exact hint
  · rw [← AdjoinSimple.algebraMap_gen ℚ lam, h, map_zero]

/-- Let `lam` be an algebraic integer in `(0, 1)` and `r`, `ρ` rationals with `ρ ≥ 0`. Then
`lam ^ j * r - 2 * ∑ i < j, lam ^ (i + 1) = ρ` holds exactly when `j = 0` and `r = ρ`, or `j = 1`,
`ρ = 0` and `r = 2`. -/
theorem corner_relation_iff {lam : ℝ} (hint : IsIntegral ℤ lam) (h0 : 0 < lam) (h1 : lam < 1)
    (j : ℕ) (r ρ : ℚ) (hρ : 0 ≤ ρ) :
    lam ^ j * (r : ℝ) - 2 * ∑ i ∈ range j, lam ^ (i + 1) = (ρ : ℝ) ↔
      (j = 0 ∧ r = ρ) ∨ (j = 1 ∧ ρ = 0 ∧ r = 2) := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · left; refine ⟨rfl, ?_⟩
      simp only [pow_zero, one_mul, range_zero, sum_empty, mul_zero, sub_zero] at h
      exact_mod_cast h
    right
    by_cases hr : r = 2
    · subst hr
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      set a := cornerCoef (ρ : ℝ) with ha_def
      have ha0 : a 0 = ρ := cornerCoef_zero _
      have has : ∀ i, a (i + 1) = 2 := cornerCoef_succ _
      have hρ' : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
      have hanonneg : ∀ i ∈ range (m + 1), 0 ≤ a i * lam ^ i := fun i _ =>
        mul_nonneg (cornerCoef_nonneg hρ' i) (by positivity)
      have hreal := (corner_rel_iff lam ((2 : ℚ) : ℝ) ρ a ha0 has m).1 h
      have hl : (((2 : ℚ) : ℝ) - 2) * lam ^ (m + 1) = 0 := by push_cast; ring
      rw [hl] at hreal
      have h0' := single_le_sum hanonneg (mem_range.2 (Nat.zero_lt_succ m))
      cases m with
      | zero =>
        refine ⟨rfl, ?_, rfl⟩
        have : a 0 * lam ^ 0 ≤ 0 := by rw [← hreal] at h0'; exact h0'
        rw [ha0, pow_zero, mul_one] at this
        exact_mod_cast le_antisymm this hρ'
      | succ k =>
        exfalso
        have h1' := single_le_sum hanonneg (mem_range.2 (show k + 1 < k + 1 + 1 by omega))
        rw [has, ← hreal] at h1'
        have : 0 < 2 * lam ^ (k + 1) := by positivity
        linarith
    · exfalso
      set g := AdjoinSimple.gen ℚ lam
      have hQ : IsIntegral ℚ lam := hint.tower_top
      have : FiniteDimensional ℚ ℚ⟮lam⟯ := adjoin.finiteDimensional hQ
      have : NumberField ℚ⟮lam⟯ := ⟨⟩
      obtain ⟨hgi, hg0⟩ := gen_integral_ne_zero hint h0.ne'
      have hnorm : ∀ φ : ℚ⟮lam⟯ →+* ℂ, ‖φ g‖ ≤ 1 := by
        intro φ
        rcases corner_relation_conj h0 hj hρ hr h φ with he | hlt
        · rw [he, Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1.le
        · exact hlt.le.trans h1.le
      obtain ⟨k, hk, hgk⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one
        (K := ℚ⟮lam⟯) (A := ℂ) hg0 hgi hnorm
      have := congrArg (algebraMap ℚ⟮lam⟯ ℝ) hgk
      rw [map_pow, AdjoinSimple.algebraMap_gen, map_one] at this
      have := pow_lt_one₀ h0.le h1 hk.ne'
      linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · simp
    · simp; ring

/-- Let `lam` be an algebraic integer in `(0, 1)`, `r` rational and `j ≥ 1`. If the first `j`
points of the orbit of `r` under `mirrorStep lam` are above `2`, then the point after `j` steps is
irrational. -/
theorem corner_run_irrational {lam : ℝ} (hint : IsIntegral ℤ lam) (h0 : 0 < lam) (h1 : lam < 1)
    (r : ℚ) {j : ℕ} (hj : 1 ≤ j) (hrun : ∀ i < j, 2 < (mirrorStep lam)^[i] (r : ℝ)) :
    Irrational ((mirrorStep lam)^[j] (r : ℝ)) := by
  rintro ⟨ρ, hρ⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hpos : 0 < (mirrorStep lam)^[m + 1] (r : ℝ) := by
    have h2 := hrun m (by omega)
    rw [Function.iterate_succ_apply']
    simp only [mirrorStep, h2, ite_true]
    exact mul_pos h0 (by linarith)
  have hρpos : (0 : ℝ) < ρ := hρ ▸ hpos
  have hrel := iterate_corner_closed lam r (m + 1) hrun
  rw [← hρ] at hrel
  rcases (corner_relation_iff hint h0 h1 (m + 1) r ρ (by exact_mod_cast hρpos.le)).1 hrel.symm
    with ⟨h, _⟩ | ⟨_, hρ0, _⟩
  · omega
  · rw [hρ0] at hρpos; norm_num at hρpos

/-! ### The key relation: factorisation -/

/-- The coefficients of the cofactor of `y - b` in the key relation. -/
private noncomputable def coef {K : Type*} [Field K] (x ρ b : K) (i : ℕ) : K :=
  x * (ρ + 2 * ∑ m ∈ range i, b ^ (m + 1)) / b ^ (i + 1)

private theorem coef_telescope {K : Type*} [Field K] (x ρ b y : K) (hb : b ≠ 0) (j : ℕ) :
    (y - b) * ∑ i ∈ range j, coef x ρ b i * y ^ i =
      b * coef x ρ b j * y ^ j - x * ρ - 2 * x * ∑ i ∈ range j, y ^ (i + 1) := by
  induction j with
  | zero => simp [coef]; field_simp; ring
  | succ j ih =>
    have hc : b * coef x ρ b (j + 1) = coef x ρ b j + 2 * x := by
      simp only [coef, sum_range_succ]; field_simp; ring
    rw [sum_range_succ, mul_add, ih, sum_range_succ, hc]; ring

/-- At a nonzero root `b` of the key relation, the key polynomial is `(y - b)` times the cofactor
`3 x y ^ j - ∑ i < j, coef x ρ b i y ^ i`. -/
private theorem key_factor {K : Type*} [Field K] (x ρ b y : K) (hb : b ≠ 0) (j : ℕ)
    (hkey : x * (ρ + 2 * ∑ i ∈ range j, b ^ (i + 1) + 3 * b ^ (j + 1)) = 2 * b ^ j) :
    x * (ρ + 2 * ∑ i ∈ range j, y ^ (i + 1) + 3 * y ^ (j + 1)) - 2 * y ^ j =
      (y - b) * (3 * x * y ^ j - ∑ i ∈ range j, coef x ρ b i * y ^ i) := by
  have hc : b * coef x ρ b j = 2 - 3 * x * b := by
    have hbj : b ^ j ≠ 0 := pow_ne_zero _ hb
    have hP : x * (ρ + 2 * ∑ m ∈ range j, b ^ (m + 1)) = 2 * b ^ j - 3 * x * b ^ (j + 1) := by
      linear_combination hkey
    simp only [coef]
    rw [hP]
    field_simp
    ring
  rw [mul_sub, coef_telescope x ρ b y hb j, hc]; ring

private theorem coef_ofReal (x ρ b : ℝ) (i : ℕ) :
    coef (x : ℂ) (ρ : ℂ) (b : ℂ) i = ((coef x ρ b i : ℝ) : ℂ) := by
  simp [coef]

private theorem coef_nonneg {x ρ b : ℝ} (hx : 0 ≤ x) (hρ : 0 ≤ ρ) (hb : 0 < b) (i : ℕ) :
    0 ≤ coef x ρ b i := by
  unfold coef; positivity

private theorem coef_last_pos {x ρ b : ℝ} (hx : 0 < x) (hρ : 0 ≤ ρ) (hb : 0 < b) {j : ℕ}
    (hj : 1 ≤ j) (hdeg : ¬ (j = 1 ∧ ρ = 0)) : 0 < coef x ρ b (j - 1) := by
  unfold coef
  apply div_pos (mul_pos hx ?_) (by positivity)
  rcases Nat.lt_or_ge 1 j with h1 | h1
  · have : 0 < ∑ m ∈ range (j - 1), b ^ (m + 1) :=
      sum_pos (fun i _ => by positivity) (nonempty_range_iff.2 (by omega))
    linarith
  · have hj1 : j = 1 := by omega
    have : ρ ≠ 0 := fun h => hdeg ⟨hj1, h⟩
    subst hj1
    simp only [Nat.sub_self, range_zero, sum_empty, mul_zero, add_zero]
    exact lt_of_le_of_ne hρ (Ne.symm this)

/-- A complex root `z ≠ b` of the key relation is a root of the cofactor at `b`. -/
private theorem cofactor_root_C {x ρ b : ℝ} (hb : b ≠ 0) {j : ℕ}
    (hkey : x * (ρ + 2 * ∑ i ∈ range j, b ^ (i + 1) + 3 * b ^ (j + 1)) = 2 * b ^ j) {z : ℂ}
    (hz : (x : ℂ) * ((ρ : ℂ) + 2 * ∑ i ∈ range j, z ^ (i + 1) + 3 * z ^ (j + 1)) = 2 * z ^ j)
    (hne : z ≠ b) :
    ((3 * x : ℝ) : ℂ) * z ^ j = ∑ i ∈ range j, ((coef x ρ b i : ℝ) : ℂ) * z ^ i := by
  have hkC := congrArg (fun r : ℝ => (r : ℂ)) hkey
  push_cast at hkC
  have h := key_factor (x : ℂ) ρ b z (by exact_mod_cast hb) j hkC
  rw [hz, sub_self] at h
  rcases mul_eq_zero.1 h.symm with h | h
  · exact absurd (sub_eq_zero.1 h) hne
  · simp_rw [coef_ofReal] at h; push_cast; linear_combination h

/-- A real `y ≠ b` is a root of the key relation exactly when it is a root of the cofactor at
`b`. -/
private theorem cofactor_root_R {x ρ b : ℝ} (hb : b ≠ 0) {j : ℕ}
    (hkey : x * (ρ + 2 * ∑ i ∈ range j, b ^ (i + 1) + 3 * b ^ (j + 1)) = 2 * b ^ j) {y : ℝ}
    (hne : y ≠ b) :
    x * (ρ + 2 * ∑ i ∈ range j, y ^ (i + 1) + 3 * y ^ (j + 1)) = 2 * y ^ j ↔
      3 * x * y ^ j = ∑ i ∈ range j, coef x ρ b i * y ^ i := by
  have h := key_factor x ρ b y hb j hkey
  have hne' : y - b ≠ 0 := sub_ne_zero.2 hne
  constructor
  · intro hy
    rw [hy, sub_self] at h
    rcases mul_eq_zero.1 h.symm with h | h
    · exact absurd h hne'
    · linarith
  · intro hy
    rw [hy, sub_self, mul_zero] at h
    linarith

/-! ### The key relation: roots and conjugates -/

/-- Let `lam > 0` and `ρ ≥ 0` be real with `x (ρ + 2 ∑ i < j, lam ^ (i + 1) + 3 lam ^ (j + 1)) =
2 lam ^ j`. Then the same relation has a real root `β ≥ lam` such that every complex root is `β`,
`lam`, or of modulus less than `lam`. -/
theorem key_relation_roots {lam x ρ : ℝ} (hlam : 0 < lam) (hρ : 0 ≤ ρ) (j : ℕ)
    (hkey : x * (ρ + 2 * ∑ i ∈ range j, lam ^ (i + 1) + 3 * lam ^ (j + 1)) = 2 * lam ^ j) :
    ∃ β : ℝ, lam ≤ β ∧
      x * (ρ + 2 * ∑ i ∈ range j, β ^ (i + 1) + 3 * β ^ (j + 1)) = 2 * β ^ j ∧
      ∀ z : ℂ, (x : ℂ) * ((ρ : ℂ) + 2 * ∑ i ∈ range j, z ^ (i + 1) + 3 * z ^ (j + 1)) = 2 * z ^ j →
        z = (β : ℂ) ∨ z = (lam : ℂ) ∨ ‖z‖ < lam := by
  have hx : 0 < x := by
    have hB : 0 < ρ + 2 * ∑ i ∈ range j, lam ^ (i + 1) + 3 * lam ^ (j + 1) := by positivity
    have : 0 < 2 * lam ^ j := by positivity
    by_contra h
    push Not at h
    nlinarith
  have ha : ∀ b : ℝ, 0 < b → ∀ i < j, 0 ≤ coef x ρ b i := fun b hb i _ =>
    coef_nonneg hx.le hρ hb i
  -- degenerate shapes: the cofactor has no nonzero root
  by_cases hdeg : j = 0 ∨ (j = 1 ∧ ρ = 0)
  · refine ⟨lam, le_rfl, hkey, fun z hz => ?_⟩
    by_cases hzl : z = lam
    · exact Or.inl hzl
    have h := cofactor_root_C hlam.ne' hkey hz hzl
    rcases hdeg with rfl | ⟨rfl, rfl⟩
    · simp only [pow_zero, mul_one, range_zero, sum_empty] at h
      exact absurd (by exact_mod_cast h) (by positivity : (3 * x : ℝ) ≠ 0)
    · simp only [range_one, sum_singleton, coef, pow_zero, mul_one, pow_one, zero_add,
        range_zero, sum_empty, mul_zero, zero_div, Complex.ofReal_zero] at h
      have hz0 : z = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · exact absurd (by exact_mod_cast h) (by positivity : (3 * x : ℝ) ≠ 0)
        · exact h
      right; right; rw [hz0, norm_zero]; exact hlam
  push Not at hdeg
  have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hdeg.1
  have hdeg' : ¬ (j = 1 ∧ ρ = 0) := fun h => hdeg.2 h.1 h.2
  by_cases hcase : ∃ t, lam < t ∧ 3 * x * t ^ j = ∑ i ∈ range j, coef x ρ lam i * t ^ i
  · obtain ⟨t, hlt, ht⟩ := hcase
    have htpos : 0 < t := hlam.trans hlt
    have hkt := (cofactor_root_R hlam.ne' hkey hlt.ne').2 ht
    refine ⟨t, hlt.le, hkt, fun z hz => ?_⟩
    by_cases hzt : z = t
    · exact Or.inl hzt
    have hG := cofactor_root_C htpos.ne' hkt hz hzt
    have hGl := (cofactor_root_R htpos.ne' hkt hlt.ne).1 hkey
    have hle := norm_le_of_dominant_root (by positivity) (ha t htpos) hlam hGl hG
    rcases hle.lt_or_eq with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (eq_of_dominant_root_of_norm_eq (ha t htpos) hGl
        hG hj (coef_last_pos hx hρ htpos hj hdeg') h))
  · push Not at hcase
    refine ⟨lam, le_rfl, hkey, fun z hz => ?_⟩
    by_cases hzl : z = lam
    · exact Or.inl hzl
    right; right
    by_contra hge
    push Not at hge
    have hG := cofactor_root_C hlam.ne' hkey hz hzl
    set a := coef x ρ lam with ha_def
    set s := ‖z‖ with hs_def
    have hs0 : 0 ≤ s := norm_nonneg z
    have hGs : 3 * x * s ^ j - ∑ i ∈ range j, a i * s ^ i ≤ 0 := by
      have := norm_sum_ineq (by positivity) (ha lam hlam) hG
      linarith
    set A := ∑ i ∈ range j, a i with hA_def
    have hA : 0 ≤ A := sum_nonneg fun i hi => ha lam hlam i (mem_range.1 hi)
    set Y := s + 1 + A / (3 * x) with hY_def
    have hAY : 3 * x * (A / (3 * x)) = A := by field_simp
    have hY1 : 1 ≤ Y := by
      have : 0 ≤ A / (3 * x) := by positivity
      linarith
    have hsumle : ∑ i ∈ range j, a i * Y ^ i ≤ A * Y ^ (j - 1) := by
      rw [hA_def, sum_mul]
      refine sum_le_sum fun i hi => ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY1 (by have := mem_range.1 hi; omega))
        (ha lam hlam i (mem_range.1 hi))
    have hpowY : Y ^ j = Y * Y ^ (j - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hGY : 0 < 3 * x * Y ^ j - ∑ i ∈ range j, a i * Y ^ i := by
      have hYp : 0 < Y ^ (j - 1) := by positivity
      have : A < 3 * x * Y := by rw [hY_def, mul_add, hAY]; nlinarith
      rw [hpowY]; nlinarith
    have hcont : ContinuousOn (fun y : ℝ => 3 * x * y ^ j - ∑ i ∈ range j, a i * y ^ i)
        (Set.Icc s Y) := (by fun_prop : Continuous _).continuousOn
    obtain ⟨t, ⟨hts, -⟩, ht0⟩ := intermediate_value_Icc
      (by have : 0 ≤ A / (3 * x) := by positivity
          linarith) hcont
      ⟨hGs, hGY.le⟩
    simp only at ht0
    have htl : t = lam := by
      by_contra hne
      exact hcase t (lt_of_le_of_ne (hge.trans hts) (Ne.symm hne)) (by linarith)
    have hsl : s = lam := le_antisymm (htl ▸ hts) hge
    have hGl : 3 * x * lam ^ j = ∑ i ∈ range j, a i * lam ^ i := by rw [← htl]; linarith
    exact hzl (eq_of_dominant_root_of_norm_eq (ha lam hlam) hGl hG hj
      (coef_last_pos hx hρ hlam hj hdeg') hsl)

private theorem prod_le_one_factor {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) {a : ι} (h : ∀ i, i ≠ a → f i ≤ 1) : ∏ i, f i ≤ f a := by
  rw [← mul_prod_erase univ f (mem_univ a)]
  have : ∏ i ∈ univ.erase a, f i ≤ 1 :=
    prod_le_one₀ (fun i _ => hf i) (fun i hi => h i (ne_of_mem_erase hi))
  exact mul_le_of_le_one_right (hf a) this

private theorem prod_le_two_factors {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) {a b : ι} (hab : a ≠ b) (h : ∀ i, i ≠ a → i ≠ b → f i ≤ 1) :
    ∏ i, f i ≤ f a * f b := by
  rw [← mul_prod_erase univ f (mem_univ a),
    ← mul_prod_erase (univ.erase a) f (mem_erase.2 ⟨hab.symm, mem_univ b⟩), ← mul_assoc]
  have : ∏ i ∈ (univ.erase a).erase b, f i ≤ 1 := by
    refine prod_le_one₀ (fun i _ => hf i) (fun i hi => ?_)
    obtain ⟨hib, hi'⟩ := mem_erase.1 hi
    exact h i (ne_of_mem_erase hi') hib
  exact mul_le_of_le_one_right (mul_nonneg (hf a) (hf b)) this

/-- The key relation, transported along any embedding of `ℚ⟮lam⟯`. -/
private theorem key_map {lam : ℝ} {x ρ : ℚ} {j : ℕ}
    (hkey : (x : ℝ) * ((ρ : ℝ) + 2 * ∑ i ∈ range j, lam ^ (i + 1) + 3 * lam ^ (j + 1)) =
      2 * lam ^ j) (τ : ℚ⟮lam⟯ →+* ℂ) :
    ((x : ℝ) : ℂ) * (((ρ : ℝ) : ℂ) + 2 * ∑ i ∈ range j, (τ (AdjoinSimple.gen ℚ lam)) ^ (i + 1) +
      3 * (τ (AdjoinSimple.gen ℚ lam)) ^ (j + 1)) = 2 * (τ (AdjoinSimple.gen ℚ lam)) ^ j := by
  have hK : (x : ℚ⟮lam⟯) * ((ρ : ℚ⟮lam⟯) + 2 * ∑ i ∈ range j, AdjoinSimple.gen ℚ lam ^ (i + 1) +
      3 * AdjoinSimple.gen ℚ lam ^ (j + 1)) = 2 * AdjoinSimple.gen ℚ lam ^ j := by
    apply (algebraMap ℚ⟮lam⟯ ℝ).injective
    simp only [map_mul, map_add, map_sum, map_pow, map_ratCast, map_ofNat,
      AdjoinSimple.algebraMap_gen]
    exact hkey
  have := congrArg τ hK
  simp only [map_mul, map_add, map_sum, map_pow, map_ratCast, map_ofNat] at this
  rw [Complex.ofReal_ratCast, Complex.ofReal_ratCast]
  exact this

private theorem ringHom_ext_gen {lam : ℝ} (hintQ : IsIntegral ℚ lam) {τ₁ τ₂ : ℚ⟮lam⟯ →+* ℂ}
    (h : τ₁ (AdjoinSimple.gen ℚ lam) = τ₂ (AdjoinSimple.gen ℚ lam)) : τ₁ = τ₂ := by
  have := (adjoin.powerBasis hintQ).algHom_ext (f := τ₁.toRatAlgHom) (g := τ₂.toRatAlgHom)
    (by simpa using h)
  ext y
  exact DFunLike.congr_fun this y

/-- A complex embedding sending `lam` to a real number `β` comes from a real embedding. -/
private theorem exists_real_emb {lam : ℝ} (hintQ : IsIntegral ℚ lam) {τ₀ : ℚ⟮lam⟯ →+* ℂ}
    {β : ℝ} (h : τ₀ (AdjoinSimple.gen ℚ lam) = (β : ℂ)) :
    ∃ σ : ℚ⟮lam⟯ →+* ℝ, σ (AdjoinSimple.gen ℚ lam) = β := by
  set pb := adjoin.powerBasis hintQ
  have hβ : Polynomial.aeval β (minpoly ℚ pb.gen) = 0 := by
    have h1 : Polynomial.aeval (τ₀.toRatAlgHom pb.gen) (minpoly ℚ pb.gen) = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    rw [RingHom.toRatAlgHom_apply, adjoin.powerBasis_gen, h] at h1
    rw [adjoin.powerBasis_gen]
    have h2 := Polynomial.aeval_algebraMap_apply (A := ℝ) ℂ β (minpoly ℚ (AdjoinSimple.gen ℚ lam))
    rw [Complex.coe_algebraMap] at h2
    rw [h2] at h1
    exact_mod_cast h1
  exact ⟨(pb.lift β hβ).toRingHom, by simpa [pb] using pb.lift_gen β hβ⟩

/-- The moduli of the conjugates of a nonzero algebraic integer have product at least `1`. -/
private theorem one_le_prod_norm {lam : ℝ} (hint : IsIntegral ℤ lam) (hlam : lam ≠ 0)
    [NumberField ℚ⟮lam⟯] : 1 ≤ ∏ τ : ℚ⟮lam⟯ →+* ℂ, ‖τ (AdjoinSimple.gen ℚ lam)‖ := by
  set g := AdjoinSimple.gen ℚ lam
  obtain ⟨hg, hg0⟩ := gen_integral_ne_zero hint hlam
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ hg)
  have hN0 : Algebra.norm ℚ g ≠ 0 := Algebra.norm_ne_zero_iff.2 hg0
  have hm0 : m ≠ 0 := by
    rintro rfl; apply hN0; rw [← hm]; simp
  have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ g
  have hnorm := congrArg norm hprod
  rw [norm_prod, ← hm, eq_ratCast, eq_intCast, Rat.cast_intCast, Complex.norm_intCast] at hnorm
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom ℚ⟮lam⟯ ℂ) (fun f => ‖f g‖)
    (fun φ => ‖φ g‖) fun _ => by simp [RingHom.equivRatAlgHom_apply], ← hnorm]
  exact_mod_cast Int.one_le_abs hm0

/-- Let `lam > 0` be an algebraic integer and `x`, `ρ` rationals with `ρ ≥ 0` and
`x (ρ + 2 ∑ i < j, lam ^ (i + 1) + 3 lam ^ (j + 1)) = 2 lam ^ j`. Then `ℚ⟮lam⟯` has a real
embedding `σ` with `1 ≤ lam * σ lam`, and every complex embedding sends `lam` to `σ lam`, to `lam`,
or to a number of modulus less than `lam`. -/
theorem key_relation_conj {lam : ℝ} (hint : IsIntegral ℤ lam) (hlam : 0 < lam) {x ρ : ℚ}
    (hρ : 0 ≤ ρ) (j : ℕ)
    (hkey : (x : ℝ) * ((ρ : ℝ) + 2 * ∑ i ∈ range j, lam ^ (i + 1) + 3 * lam ^ (j + 1)) =
      2 * lam ^ j) :
    ∃ σ : ℚ⟮lam⟯ →+* ℝ, 1 ≤ lam * σ (AdjoinSimple.gen ℚ lam) ∧
      ∀ τ : ℚ⟮lam⟯ →+* ℂ,
        τ (AdjoinSimple.gen ℚ lam) = ((σ (AdjoinSimple.gen ℚ lam) : ℝ) : ℂ) ∨
        τ (AdjoinSimple.gen ℚ lam) = (lam : ℂ) ∨ ‖τ (AdjoinSimple.gen ℚ lam)‖ < lam := by
  classical
  have hintQ : IsIntegral ℚ lam := hint.tower_top
  have : FiniteDimensional ℚ ℚ⟮lam⟯ := adjoin.finiteDimensional hintQ
  have : NumberField ℚ⟮lam⟯ := ⟨⟩
  set g := AdjoinSimple.gen ℚ lam
  obtain ⟨β, hlβ, -, hroots⟩ := key_relation_roots hlam (by exact_mod_cast hρ) j hkey
  have hτ : ∀ τ : ℚ⟮lam⟯ →+* ℂ, τ g = β ∨ τ g = lam ∨ ‖τ g‖ < lam :=
    fun τ => hroots _ (key_map hkey τ)
  have hι : algebraMap ℚ⟮lam⟯ ℝ g = lam := AdjoinSimple.algebraMap_gen ℚ lam
  set ιC : ℚ⟮lam⟯ →+* ℂ := (algebraMap ℝ ℂ).comp (algebraMap ℚ⟮lam⟯ ℝ)
  have hιC : ιC g = lam := by
    simp only [ιC, RingHom.coe_comp, Function.comp_apply, hι, Complex.coe_algebraMap]
  have hprod := one_le_prod_norm hint hlam.ne'
  have hfnn : ∀ τ : ℚ⟮lam⟯ →+* ℂ, 0 ≤ ‖τ g‖ := fun τ => norm_nonneg _
  by_cases hex : ∃ τ₀ : ℚ⟮lam⟯ →+* ℂ, τ₀ g = β ∧ β ≠ lam
  · obtain ⟨τ₀, h0, hne⟩ := hex
    obtain ⟨σ, hσ⟩ := exists_real_emb hintQ h0
    refine ⟨σ, ?_, fun τ => by rw [hσ]; exact hτ τ⟩
    rw [hσ]
    rcases le_or_gt 1 lam with h1 | h1
    · nlinarith
    have hne' : τ₀ ≠ ιC := by
      intro h
      apply hne
      have := congrArg (fun f : ℚ⟮lam⟯ →+* ℂ => f g) h
      simp only [h0, hιC] at this
      exact_mod_cast this
    have hrest : ∀ τ, τ ≠ τ₀ → τ ≠ ιC → ‖τ g‖ ≤ 1 := by
      intro τ h1' h2'
      rcases hτ τ with h | h | h
      · exact absurd (ringHom_ext_gen hintQ (h.trans h0.symm)) h1'
      · exact absurd (ringHom_ext_gen hintQ (h.trans hιC.symm)) h2'
      · linarith
    have := prod_le_two_factors (fun τ : ℚ⟮lam⟯ →+* ℂ => ‖τ g‖) hfnn hne' hrest
    simp only [h0, hιC, Complex.norm_real, Real.norm_of_nonneg hlam.le,
      Real.norm_of_nonneg (hlam.le.trans hlβ)] at this
    nlinarith
  · push Not at hex
    refine ⟨algebraMap ℚ⟮lam⟯ ℝ, ?_, fun τ => ?_⟩
    · rw [hι]
      by_contra hlt
      push Not at hlt
      have hl1 : lam < 1 := by nlinarith
      have hrest : ∀ τ, τ ≠ ιC → ‖τ g‖ ≤ 1 := by
        intro τ h2'
        rcases hτ τ with h | h | h
        · exact absurd (ringHom_ext_gen hintQ ((h.trans (by rw [hex τ h])).trans hιC.symm)) h2'
        · exact absurd (ringHom_ext_gen hintQ (h.trans hιC.symm)) h2'
        · linarith
      have := prod_le_one_factor (fun τ : ℚ⟮lam⟯ →+* ℂ => ‖τ g‖) hfnn hrest
      simp only [hιC, Complex.norm_real, Real.norm_of_nonneg hlam.le] at this
      linarith
    · rw [hι]
      rcases hτ τ with h | h | h
      · left; rw [h, hex τ h]
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

/-! ### One corner step, one further step, a corner run -/

/-- The case of a central second step: `lam * (r - 2) ≤ 2`. -/
private theorem corner_central_run_conj {lam : ℝ} (hint : IsIntegral ℤ lam) (hlam : lam ≠ 0)
    {r ρ : ℚ} {k : ℕ} (hr : 2 < r) (hc : lam * ((r : ℝ) - 2) ≤ 2)
    (hrun : ∀ i < k, 2 < (mirrorStep lam)^[i + 2] (r : ℝ))
    (hend : (mirrorStep lam)^[k + 2] (r : ℝ) = (ρ : ℝ)) :
    ∃ σ : ℚ⟮lam⟯ →+* ℝ, 1 ≤ lam * σ (AdjoinSimple.gen ℚ lam) ∧
      ∀ τ : ℚ⟮lam⟯ →+* ℂ,
        τ (AdjoinSimple.gen ℚ lam) = ((σ (AdjoinSimple.gen ℚ lam) : ℝ) : ℂ) ∨
        τ (AdjoinSimple.gen ℚ lam) = (lam : ℂ) ∨ ‖τ (AdjoinSimple.gen ℚ lam)‖ < lam := by
  have hr' : (2 : ℝ) < r := by exact_mod_cast hr
  have hX : 0 < (r : ℝ) - 2 := by linarith
  have hX' : (r : ℝ) - 2 ≠ 0 := hX.ne'
  have h2 : (mirrorStep lam)^[2] (r : ℝ) = 2 / (lam * ((r : ℝ) - 2)) - 1 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, mirrorStep, mirrorStep,
      ite_eq_left_of_eq_true _ _ (eq_true hr'),
      ite_eq_right_of_eq_false _ _ (eq_false (not_lt.2 hc))]
  have hiter : ∀ i, (mirrorStep lam)^[i + 2] (r : ℝ) =
      (mirrorStep lam)^[i] ((mirrorStep lam)^[2] (r : ℝ)) := fun i =>
    Function.iterate_add_apply _ _ _ _
  cases k with
  | zero =>
    rw [zero_add, h2] at hend
    have hρ1 : (ρ : ℝ) + 1 ≠ 0 := by
      rw [← hend, sub_add_cancel]
      exact div_ne_zero two_ne_zero (mul_ne_zero hlam hX')
    have hq : lam = ((2 / ((r - 2) * (ρ + 1)) : ℚ) : ℝ) := by
      push_cast
      rw [← hend]
      field_simp
      ring
    have hqint : IsIntegral ℤ (2 / ((r - 2) * (ρ + 1)) : ℚ) := by
      refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℝ)
        (algebraMap ℚ ℝ).injective).1 ?_
      rw [IsScalarTower.coe_toAlgHom', eq_ratCast, ← hq]
      exact hint
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hqint
    have hlm : lam = (m : ℝ) := by
      rw [hq, ← hm, eq_intCast, Rat.cast_intCast]
    have hm0 : m ≠ 0 := by rintro rfl; exact hlam (by simp [hlm])
    have hm1 : (1 : ℝ) ≤ (m : ℝ) * m := by
      exact_mod_cast (by nlinarith [Int.one_le_abs hm0, abs_mul_abs_self m] : (1 : ℤ) ≤ m * m)
    have hι : algebraMap ℚ⟮lam⟯ ℝ (AdjoinSimple.gen ℚ lam) = lam :=
      AdjoinSimple.algebraMap_gen ℚ lam
    have hgm : AdjoinSimple.gen ℚ lam = (m : ℚ⟮lam⟯) := by
      apply (algebraMap ℚ⟮lam⟯ ℝ).injective
      rw [hι, map_intCast, hlm]
    refine ⟨algebraMap ℚ⟮lam⟯ ℝ, by rw [hι, hlm]; exact hm1, fun τ => Or.inr (Or.inl ?_)⟩
    rw [hgm, map_intCast, hlm, Complex.ofReal_intCast]
  | succ j =>
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · -- the second point is below `-1`, so no corner step follows
      have h0 := hrun 0 (by omega)
      rw [zero_add, h2] at h0
      have : 2 / (lam * ((r : ℝ) - 2)) < 0 :=
        div_neg_of_pos_of_neg two_pos (mul_neg_of_neg_of_pos hneg hX)
      linarith
    have hrun' : ∀ i < j + 1, 2 < (mirrorStep lam)^[i] ((mirrorStep lam)^[2] (r : ℝ)) :=
      fun i hi => by rw [← hiter]; exact hrun i hi
    rw [hiter] at hend
    have hcl := iterate_corner_closed lam _ (j + 1) hrun'
    have hρpos : (0 : ℝ) < ρ := by
      have := hrun' j (by omega)
      rw [← hend, Function.iterate_succ_apply', mirrorStep,
        ite_eq_left_of_eq_true _ _ (eq_true this)]
      nlinarith
    rw [hend, h2, sum_range_succ] at hcl
    have hkey : ((r - 2 : ℚ) : ℝ) * ((ρ : ℝ) + 2 * ∑ i ∈ range j, lam ^ (i + 1) +
        3 * lam ^ (j + 1)) = 2 * lam ^ j := by
      push_cast
      rw [hcl]
      field_simp
      ring
    exact key_relation_conj hint hpos (by exact_mod_cast hρpos.le) j hkey

/-- Let `lam ≠ 0` be an algebraic integer and `r`, `ρ` rationals with `2 < r`, so that the orbit
of `r` under `mirrorStep lam` starts with a corner step. If the points after `2, …, k + 1` steps are
above `2` and the point after `k + 2` steps is `ρ`, then `ℚ⟮lam⟯` has a real embedding `σ` with
`1 ≤ lam * σ lam`, and every complex embedding sends `lam` to `σ lam`, to `lam`, or to a number of
modulus less than `lam`. -/
theorem corner_step_run_conj {lam : ℝ} (hint : IsIntegral ℤ lam) (hlam : lam ≠ 0)
    {r ρ : ℚ} {k : ℕ} (hr : 2 < r)
    (hrun : ∀ i < k, 2 < (mirrorStep lam)^[i + 2] (r : ℝ))
    (hend : (mirrorStep lam)^[k + 2] (r : ℝ) = (ρ : ℝ)) :
    ∃ σ : ℚ⟮lam⟯ →+* ℝ, 1 ≤ lam * σ (AdjoinSimple.gen ℚ lam) ∧
      ∀ τ : ℚ⟮lam⟯ →+* ℂ,
        τ (AdjoinSimple.gen ℚ lam) = ((σ (AdjoinSimple.gen ℚ lam) : ℝ) : ℂ) ∨
        τ (AdjoinSimple.gen ℚ lam) = (lam : ℂ) ∨ ‖τ (AdjoinSimple.gen ℚ lam)‖ < lam := by
  by_cases hc : lam * ((r : ℝ) - 2) ≤ 2
  · exact corner_central_run_conj hint hlam hr hc hrun hend
  push Not at hc -- the second step is a corner step too: the whole run consists of corner steps
  have hr' : (2 : ℝ) < r := by exact_mod_cast hr
  have hpos : 0 < lam := by nlinarith
  have hrun' : ∀ i < k + 2, 2 < (mirrorStep lam)^[i] (r : ℝ) := by
    intro i hi
    rcases i with _ | _ | i
    · exact hr'
    · show 2 < mirrorStep lam (r : ℝ)
      simp only [mirrorStep, hr', ite_true]; exact hc
    · exact hrun i (by omega)
  rcases lt_or_ge lam 1 with h1 | h1
  · exact absurd ⟨ρ, hend.symm⟩ (corner_run_irrational hint hpos h1 r (by omega) hrun')
  have hcl := iterate_corner_closed lam r (k + 2) hrun'
  have hρpos : (0 : ℝ) < ρ := by
    have h2 := hrun' (k + 1) (by omega)
    rw [← hend, Function.iterate_succ_apply']
    simp only [mirrorStep, h2, ite_true]
    exact mul_pos hpos (by linarith)
  rw [hend] at hcl
  refine ⟨algebraMap ℚ⟮lam⟯ ℝ, by rw [AdjoinSimple.algebraMap_gen]; nlinarith, fun τ => ?_⟩
  rcases corner_relation_conj hpos (j := k + 2) (by omega) (by exact_mod_cast hρpos.le)
      (ne_of_gt hr) hcl.symm τ with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorCornerBlocks
