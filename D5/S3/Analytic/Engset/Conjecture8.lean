/- GID: D5/S3/Analytic/Engset/Conjecture8
   generality: G
   mirror-B: D5/B/S3/Analytic/Engset/Conjecture8
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Engset quotient limits are convex on the nonnegative half-line. -/

import D5.S3.Analytic.KarpZhangReciprocal.Result

/-!
# Azimzadeh–Carpenter, Conjecture 8

The finite coefficient method is the one in Azimzadeh–Carpenter,
*Fast Engset computation*, Lemma 11 (arXiv:1511.00291v5), and Karp–Sitnik,
*Log-convexity and log-concavity of hypergeometric-like functions*, Lemma 1
(arXiv:0902.3073v1). Here the last numerator coefficient vanishes, as
allowed by Lemma 11. The top pair supplies strictness directly.
-/

open Finset Filter Set
open scoped Topology
namespace D5.S3.Analytic.Engset.Conjecture8

noncomputable section

open D5.S3.Analytic.KarpZhangReciprocal.Result (IsLogConcave balanced_step)

private def binomial (n m : ℕ) (y : ℝ) : ℝ :=
  ∑ r ∈ range (m + 1), (n.choose r : ℝ) * (y - 1) ^ (m - r)

private def polynomial (m : ℕ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), a k * y ^ k

private def shiftedCoeff (n m k : ℕ) : ℝ :=
  if k ≤ m then ((n - k).choose (m - k) : ℝ) else 0

private def monomialCoeff (m k : ℕ) : ℝ := if k = m then 1 else 0

private theorem binomial_full (m : ℕ) (y : ℝ) : binomial m m y = y ^ m := by
  have h := add_pow (1 : ℝ) (y - 1) m
  rw [show 1 + (y - 1) = y by ring] at h
  rw [h]
  simp [binomial, mul_comm]

private theorem binomial_translate (n m : ℕ) (hm : m ≤ n) (y : ℝ) :
    binomial (n + 1) m y = polynomial m (shiftedCoeff n m) y := by
  induction m with
  | zero => simp [binomial, polynomial, shiftedCoeff]
  | succ m ih =>
    have hrec : binomial (n + 1) (m + 1) y =
        binomial (n + 1) m y * (y - 1) + ((n + 1).choose (m + 1) : ℝ) := by
      unfold binomial
      rw [Finset.sum_range_succ, Finset.sum_mul]
      simp only [Nat.sub_self, pow_zero, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      have hr' := Finset.mem_range.mp hr
      have hs : m + 1 - r = (m - r) + 1 := by omega
      rw [hs, pow_succ, mul_assoc]
    rw [hrec, ih (by omega)]
    have hconstant : ((n + 1).choose (m + 1) : ℝ) =
        (n.choose (m + 1) : ℝ) + (n.choose m : ℝ) := by
      rw [Nat.choose_succ_succ', Nat.cast_add, add_comm]
    rw [hconstant]
    have hleft : polynomial (m + 1) (shiftedCoeff n (m + 1)) y =
        (n.choose (m + 1) : ℝ) +
          ((∑ k ∈ range m, ((n - (k + 1)).choose (m - k) : ℝ) * y ^ (k + 1)) +
            y ^ (m + 1)) := by
      unfold polynomial
      rw [Finset.sum_range_succ', Finset.sum_range_succ, add_comm]
      have hshift :
          (∑ k ∈ range m, if k ≤ m then
            ((n - (k + 1)).choose (m - k) : ℝ) * y ^ (k + 1) else 0) =
          ∑ k ∈ range m, ((n - (k + 1)).choose (m - k) : ℝ) * y ^ (k + 1) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [ite_eq_left (Finset.mem_range.mp hk).le]
      simp [shiftedCoeff, Nat.add_sub_add_right, hshift]
    have hold : polynomial m (shiftedCoeff n m) y =
        (n.choose m : ℝ) + ∑ k ∈ range m, shiftedCoeff n m (k + 1) * y ^ (k + 1) := by
      unfold polynomial
      rw [Finset.sum_range_succ']
      simp [shiftedCoeff, add_comm]
    have hy : polynomial m (shiftedCoeff n m) y * y =
        (∑ k ∈ range m, shiftedCoeff n m k * y ^ (k + 1)) + y ^ (m + 1) := by
      unfold polynomial
      rw [Finset.sum_mul, Finset.sum_range_succ, pow_succ]
      simp [shiftedCoeff, pow_succ, mul_assoc]
    have hsum :
        (∑ k ∈ range m, shiftedCoeff n m k * y ^ (k + 1)) =
          (∑ k ∈ range m, ((n - (k + 1)).choose (m - k) : ℝ) * y ^ (k + 1)) +
          ∑ k ∈ range m, shiftedCoeff n m (k + 1) * y ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hnk : n - k = (n - (k + 1)) + 1 := by omega
      have hmk : m - k = (m - (k + 1)) + 1 := by omega
      simp only [shiftedCoeff, ite_eq_left (by omega : k ≤ m),
        ite_eq_left (by omega : k + 1 ≤ m)]
      nth_rw 1 [hnk, hmk]
      rw [Nat.choose_succ_succ', Nat.cast_add, add_mul]
      rw [show m - (k + 1) + 1 = m - k by omega, add_comm]
    rw [mul_sub, mul_one, hy, hsum, hold, hleft]
    ring

private theorem shiftedCoeff_pos {n m k : ℕ} (hm : m ≤ n) (hk : k ≤ m) :
    0 < shiftedCoeff n m k := by
  rw [shiftedCoeff, ite_eq_left hk]
  exact_mod_cast Nat.choose_pos (show m - k ≤ n - k by omega)

private theorem shiftedCoeff_step {n m k : ℕ} (hm : m ≤ n) (hk : k < m) :
    ((n - k : ℕ) : ℝ) * shiftedCoeff n m (k + 1) =
      ((m - k : ℕ) : ℝ) * shiftedCoeff n m k := by
  simp only [shiftedCoeff, ite_eq_left (by omega : k ≤ m), ite_eq_left (by omega : k + 1 ≤ m)]
  exact_mod_cast (show (n - k) * (n - (k + 1)).choose (m - (k + 1)) =
      (m - k) * (n - k).choose (m - k) by
    have h := Nat.add_one_mul_choose_eq (n - (k + 1)) (m - (k + 1))
    rwa [show n - (k + 1) + 1 = n - k by omega,
      show m - (k + 1) + 1 = m - k by omega, mul_comm ((n - k).choose _) _] at h)

private theorem shiftedCoeff_logConcave {n m : ℕ} (hm : m ≤ n) :
    IsLogConcave (shiftedCoeff n m) := by
  have hnonneg (k : ℕ) : 0 ≤ shiftedCoeff n m k := by
    by_cases hk : k ≤ m
    · exact (shiftedCoeff_pos hm hk).le
    · simp [shiftedCoeff, hk]
  refine ⟨hnonneg, ⟨m, (shiftedCoeff_pos hm le_rfl).ne'⟩, ?_, ?_⟩
  · intro k hk
    by_cases hkm : k < m
    · let a := shiftedCoeff n m
      let u : ℝ := (m - k : ℕ)
      let v : ℝ := (n - k : ℕ)
      have hv : 0 < v := by dsimp [v]; exact_mod_cast (show 0 < n - k by omega)
      have hu : 0 < u := by dsimp [u]; exact_mod_cast (show 0 < m - k by omega)
      have huv : u ≤ v := by dsimp [u, v]; exact_mod_cast (show m - k ≤ n - k by omega)
      have hp := shiftedCoeff_step hm (show k - 1 < m by omega)
      rw [show k - 1 + 1 = k by omega,
        show n - (k - 1) = (n - k) + 1 by omega,
        show m - (k - 1) = (m - k) + 1 by omega, Nat.cast_add, Nat.cast_add,
        Nat.cast_one] at hp
      change (v + 1) * a k = (u + 1) * a (k - 1) at hp
      have hq : v * a (k + 1) = u * a k := shiftedCoeff_step hm hkm
      change a (k - 1) * a (k + 1) ≤ a k ^ 2
      apply le_of_mul_le_mul_left _ (mul_pos hv (by linarith : 0 < u + 1))
      calc
        (v * (u + 1)) * (a (k - 1) * a (k + 1)) =
            ((u + 1) * a (k - 1)) * (v * a (k + 1)) := by ring
        _ = (u * (v + 1)) * a k ^ 2 := by rw [← hp, hq]; ring
        _ ≤ (v * (u + 1)) * a k ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          nlinarith
    · simp only [shiftedCoeff, ite_eq_right (show ¬ k + 1 ≤ m by omega), mul_zero]
      exact sq_nonneg _
  · intro k hz
    have hk : m < k := by
      by_contra! hh
      exact (shiftedCoeff_pos hm hh).ne' hz
    exact Or.inl fun i => by simp [shiftedCoeff, show ¬ k + i ≤ m by omega]

private theorem monomialCoeff_logConcave (m : ℕ) : IsLogConcave (monomialCoeff m) := by
  refine ⟨fun k => by unfold monomialCoeff; split <;> norm_num,
    ⟨m, by simp [monomialCoeff]⟩, ?_, ?_⟩
  · intro k hk
    by_cases h : k + 1 = m
    · simp only [monomialCoeff, ite_eq_left h, ite_eq_right (show k - 1 ≠ m by omega), zero_mul]
      exact sq_nonneg _
    · simp only [monomialCoeff, ite_eq_right h, mul_zero]
      exact sq_nonneg _
  · intro k hz
    have hk : k ≠ m := by rintro rfl; simp [monomialCoeff] at hz
    by_cases hh : m < k
    · exact Or.inl fun i => by simp [monomialCoeff, show k + i ≠ m by omega]
    · exact Or.inr fun i _ => by simp [monomialCoeff, show k - i ≠ m by omega]

private def coeff (N m : ℕ) : ℕ → ℝ :=
  if N = m + 1 then monomialCoeff m else shiftedCoeff (N - 2) m

private theorem exact_translation {N m : ℕ} (hmN : m < N) (y : ℝ) :
    binomial (N - 1) m y = polynomial m (coeff N m) y := by
  by_cases h : N = m + 1
  · rw [coeff, ite_eq_left h, show N - 1 = m by omega, binomial_full]
    simp [polynomial, monomialCoeff, Finset.mem_range]
  · rw [coeff, ite_eq_right h, show N - 1 = N - 2 + 1 by omega]
    exact binomial_translate _ _ (by omega) _

private theorem coeff_logConcave {N m : ℕ} (hmN : m < N) : IsLogConcave (coeff N m) := by
  unfold coeff
  split
  · exact monomialCoeff_logConcave m
  · exact shiftedCoeff_logConcave (by omega)

private theorem coeff_top (N m : ℕ) : coeff N m m = 1 := by
  unfold coeff
  split <;> simp [monomialCoeff, shiftedCoeff]

private theorem coeff_off {N m k : ℕ} (hk : m < k) : coeff N m k = 0 := by
  unfold coeff
  split <;> simp [monomialCoeff, shiftedCoeff, show k ≠ m by omega, not_le.mpr hk]


private def slopeCoeff (a : ℕ → ℝ) (k : ℕ) : ℝ := (k + 1 : ℕ) * a (k + 1)
private def weighted (a : ℕ → ℝ) (k : ℕ) : ℝ := (k : ℝ) * a k
private def productCoeff (a : ℕ → ℝ) (k : ℕ) : ℝ := (k + 1 : ℕ) * a k

private theorem weighted_eq_mul_slope (m : ℕ) (a : ℕ → ℝ) (y : ℝ)
    (ha : a (m + 1) = 0) :
    polynomial m (weighted a) y = y * polynomial m (slopeCoeff a) y := by
  unfold polynomial
  rw [Finset.sum_range_succ', Finset.sum_range_succ (n := m)]
  simp only [weighted, slopeCoeff, Nat.cast_zero, zero_mul, mul_zero, add_zero, ha]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

private theorem hasDeriv_poly (m : ℕ) (a : ℕ → ℝ) (y : ℝ) :
    HasDerivAt (polynomial m a)
      (∑ k ∈ range (m + 1), a k * ((k : ℝ) * y ^ (k - 1))) y := by
  unfold polynomial
  refine HasDerivAt.fun_sum (A := fun k z => a k * z ^ k) (fun k _ => ?_)
  simpa using (((hasDerivAt_id y).pow k).const_mul (a k))

private theorem hasDeriv_poly_slope (m : ℕ) (a : ℕ → ℝ) (y : ℝ)
    (ha : a (m + 1) = 0) :
    HasDerivAt (polynomial m a) (polynomial m (slopeCoeff a) y) y := by
  convert hasDeriv_poly m a y using 1
  unfold polynomial
  rw [Finset.sum_range_succ (n := m), Finset.sum_range_succ']
  simp only [slopeCoeff, Nat.cast_zero, zero_mul, mul_zero, add_zero, ha,
    Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem mul_deriv_poly (m : ℕ) (a : ℕ → ℝ) (y : ℝ) :
    y * deriv (polynomial m a) y = polynomial m (weighted a) y := by
  rw [(hasDeriv_poly m a y).deriv, polynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  cases k with
  | zero => simp [weighted]
  | succ k => simp [weighted, pow_succ]; ring

private theorem product_poly (m : ℕ) (a : ℕ → ℝ) (y : ℝ) (ha : a (m + 1) = 0) :
    polynomial m (productCoeff a) y =
      polynomial m a y + y * polynomial m (slopeCoeff a) y := by
  rw [← weighted_eq_mul_slope m a y ha]
  unfold polynomial
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp [productCoeff, weighted]
  ring

private theorem weighted_determinant (m : ℕ) (u v : ℕ → ℝ) (y : ℝ) :
    polynomial m u y * polynomial m (weighted v) y -
      polynomial m (weighted u) y * polynomial m v y =
      ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
        ((j : ℝ) - i) * (u i * v j) * (y ^ i * y ^ j) := by
  unfold polynomial
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold weighted
  ring

private theorem determinant_pos {m : ℕ} {a : ℕ → ℝ} (ha : IsLogConcave a)
    (hm : 0 < m) (htop : a m = 1) (hoff : a (m + 1) = 0) {y : ℝ} (hy : 0 < y) :
    0 < polynomial m (slopeCoeff a) y * polynomial m (weighted (productCoeff a)) y -
      polynomial m (weighted (slopeCoeff a)) y * polynomial m (productCoeff a) y := by
  let u := slopeCoeff a
  let v := productCoeff a
  let term (i j : ℕ) := ((j : ℝ) - i) * (u i * v j) * (y ^ i * y ^ j)
  let cross (i j : ℕ) := term i j + term j i
  have hterm (i j : ℕ) :
      cross i j = ((j : ℝ) - i) * ((i + 1 : ℕ) * (j + 1 : ℕ) : ℝ) *
        (a (i + 1) * a j - a i * a (j + 1)) * (y ^ i * y ^ j) := by
    dsimp [cross, term, u, v, slopeCoeff, productCoeff]
    ring
  have hminor (i j : ℕ) (hij : i < j) :
      a i * a (j + 1) ≤ a (i + 1) * a j := by
    have h := balanced_step ha (i + j + 1) i (by omega)
    rwa [show i + j + 1 - i = j + 1 by omega,
      show i + j + 1 - (i + 1) = j by omega] at h
  have hforward (i j : ℕ) (hij : i ≤ j) : 0 ≤ cross i j := by
    rcases hij.eq_or_lt with rfl | hlt
    · simp [hterm]
    · rw [hterm]
      exact mul_nonneg (mul_nonneg
        (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hij)) (by positivity))
        (sub_nonneg.mpr (hminor i j hlt))) (by positivity)
  have hnonneg (i j : ℕ) : 0 ≤ cross i j := by
    rcases le_total i j with hij | hji
    · exact hforward i j hij
    · simpa [cross, add_comm] using hforward j i hji
  have hlast : 0 < cross (m - 1) m := by
    have hcast : ((m - 1 : ℕ) : ℝ) < m := by exact_mod_cast (show m - 1 < m by omega)
    rw [hterm, show m - 1 + 1 = m by omega, htop, hoff]
    simp only [mul_one, mul_zero, sub_zero]
    exact mul_pos (mul_pos (sub_pos.mpr hcast) (by positivity)) (by positivity)
  have hsum : 0 < ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), cross i j := by
    apply Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j)
    refine ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.sum_pos' (fun j _ => hnonneg (m - 1) j) ⟨m, by simp, hlast⟩
  simp only [cross, Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f := fun i j => term j i)] at hsum
  rw [weighted_determinant]
  change 0 < ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), term i j
  linarith

private theorem reciprocal_curvature_numerator {m : ℕ} {a : ℕ → ℝ} (ha : IsLogConcave a)
    (hm : 0 < m) (htop : a m = 1) (hoff : a (m + 1) = 0) {y : ℝ} (hy : 0 < y) :
    0 < 2 * polynomial m (slopeCoeff a) y ^ 2 -
      polynomial m a y * deriv (polynomial m (slopeCoeff a)) y := by
  let H := polynomial m a
  let A := polynomial m (slopeCoeff a)
  let B := polynomial m (productCoeff a)
  have hB : B = fun z => H z + z * A z := funext fun z => product_poly m a z hoff
  have hA := hasDeriv_poly m (slopeCoeff a) y
  have hBd : deriv B y = 2 * A y + y * deriv A y := by
    rw [hB]
    have hAd : HasDerivAt A (deriv A y) y := by simpa only [A, hA.deriv] using hA
    have hd := (hasDeriv_poly_slope m a y hoff).add ((hasDerivAt_id y).mul hAd)
    change HasDerivAt (fun z => H z + z * A z)
      (A y + (1 * A y + y * deriv A y)) y at hd
    rw [hd.deriv]
    ring
  have h := determinant_pos ha hm htop hoff hy
  change 0 < A y * _ - _ * B y at h
  rw [← mul_deriv_poly, ← mul_deriv_poly, hBd, congrFun hB y] at h
  apply pos_of_mul_pos_left _ hy.le
  change 0 < (2 * A y ^ 2 - H y * deriv A y) * y
  convert h using 1
  ring

private theorem poly_pos {m : ℕ} {a : ℕ → ℝ} (ha : IsLogConcave a) (htop : a m = 1)
    {y : ℝ} (hy : 0 < y) : 0 < polynomial m a y := by
  apply Finset.sum_pos' (fun k _ => mul_nonneg (ha.1 k) (pow_nonneg hy.le k))
  exact ⟨m, by simp, by rw [htop, one_mul]; exact pow_pos hy _⟩

private def reciprocal (N m : ℕ) (y : ℝ) : ℝ :=
  ((N - 1).choose m : ℝ) / polynomial m (coeff N m) y

private theorem reciprocal_curvature {N m : ℕ} (hm : 0 < m) (hmN : m < N) {y : ℝ}
    (hy : 0 < y) : 0 < deriv (deriv (reciprocal N m)) y := by
  let C : ℝ := (N - 1).choose m
  let H := polynomial m (coeff N m)
  let A := polynomial m (slopeCoeff (coeff N m))
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos (show m ≤ N - 1 by omega)
  have hH (z : ℝ) (hz : 0 < z) : 0 < H z :=
    poly_pos (coeff_logConcave hmN) (coeff_top N m) hz
  have hHd (z : ℝ) : HasDerivAt H (A z) z :=
    hasDeriv_poly_slope m _ z (coeff_off (by omega))
  have hf (z : ℝ) (hz : 0 < z) : deriv (reciprocal N m) z = -C * A z / H z ^ 2 := by
    have hd := (hasDerivAt_const z C).div (hHd z) (hH z hz).ne'
    change HasDerivAt (reciprocal N m) ((0 * H z - C * A z) / H z ^ 2) z at hd
    rw [hd.deriv]
    ring
  have heq : deriv (reciprocal N m) =ᶠ[𝓝 y] fun z => -C * A z / H z ^ 2 := by
    filter_upwards [lt_mem_nhds hy] with z hz
    exact hf z hz
  have hAp := hasDeriv_poly m (slopeCoeff (coeff N m)) y
  have hAd : HasDerivAt A (deriv A y) y := by simpa only [A, hAp.deriv] using hAp
  have hd := ((hAd.const_mul (-C)).div ((hHd y).pow 2)
    (pow_ne_zero _ (hH y hy).ne')).congr_of_eventuallyEq heq
  rw [hd.deriv]
  have hk := reciprocal_curvature_numerator (coeff_logConcave hmN) hm
    (coeff_top N m) (coeff_off (by omega : m < m + 1)) hy
  have he : (-C * deriv A y * H y ^ 2 - -C * A y * (2 * H y ^ (2 - 1) * A y)) /
      (H y ^ 2) ^ 2 = C * (2 * A y ^ 2 - H y * deriv A y) / H y ^ 3 := by
    field_simp [(hH y hy).ne']
    ring
  change 0 < (-C * deriv A y * H y ^ 2 - -C * A y *
    (2 * H y ^ (2 - 1) * A y)) / (H y ^ 2) ^ 2
  rw [he]
  exact div_pos (mul_pos hC hk) (pow_pos (hH y hy) _)

private def firstDenominator (α t : ℝ) : ℝ := 1 - α * (1 - t)
private def traffic (α t : ℝ) : ℝ := α / firstDenominator α t
private def secondDenominator (N m : ℕ) (α t : ℝ) : ℝ :=
  ∑ r ∈ range (m + 1), ((N - 1).choose r : ℝ) * traffic α t ^ r

def rawDomain (N m : ℕ) (α : ℝ) : Set ℝ :=
  {t | firstDenominator α t ≠ 0 ∧ secondDenominator N m α t ≠ 0}

def raw (N m : ℕ) (α t : ℝ) : ℝ :=
  ((N - 1).choose m : ℝ) * traffic α t ^ m / secondDenominator N m α t

private def engset (N m : ℕ) (α t : ℝ) : ℝ := reciprocal N m (t + α⁻¹)

private theorem firstDenominator_factor {α : ℝ} (hα : 0 < α) (t : ℝ) :
    firstDenominator α t = α * (t + α⁻¹ - 1) := by
  unfold firstDenominator
  field_simp [hα.ne']
  ring

private theorem raw_denominator_factor {N m : ℕ} {α t : ℝ} (hα : 0 < α)
    (hpole : t ≠ 1 - α⁻¹) :
    traffic α t ≠ 0 ∧
    secondDenominator N m α t = traffic α t ^ m * binomial (N - 1) m (t + α⁻¹) := by
  let x := t + α⁻¹ - 1
  have hx : x ≠ 0 := by
    intro hz
    apply hpole
    dsimp [x] at hz
    linarith
  have hM : traffic α t = x⁻¹ := by
    rw [traffic, firstDenominator_factor hα]
    change α / (α * x) = x⁻¹
    field_simp [hα.ne', hx]
  refine ⟨hM ▸ inv_ne_zero hx, ?_⟩
  unfold secondDenominator binomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hr' := Finset.mem_range.mp hr
  have hmr : m = r + (m - r) := by omega
  rw [hM]
  change ((N - 1).choose r : ℝ) * x⁻¹ ^ r =
    x⁻¹ ^ m * (((N - 1).choose r : ℝ) * x ^ (m - r))
  rw [show x⁻¹ ^ m = x⁻¹ ^ r * x⁻¹ ^ (m - r) by
    nth_rw 1 [hmr]
    rw [pow_add]]
  calc
    _ = ((N - 1).choose r : ℝ) * x⁻¹ ^ r * 1 := by ring
    _ = ((N - 1).choose r : ℝ) * x⁻¹ ^ r * (x⁻¹ ^ (m - r) * x ^ (m - r)) := by
      rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
    _ = _ := by ring

private theorem raw_eq_and_mem {N m : ℕ} {α t : ℝ} (hmN : m < N) (hα : 0 < α)
    (ht : 0 < t + α⁻¹) (hpole : t ≠ 1 - α⁻¹) :
    t ∈ rawDomain N m α ∧ raw N m α t = engset N m α t := by
  obtain ⟨hM, hd⟩ := raw_denominator_factor (N := N) (m := m) hα hpole
  rw [exact_translation hmN] at hd
  have hH := (poly_pos (coeff_logConcave hmN) (coeff_top N m) ht).ne'
  have hMt := pow_ne_zero m hM
  refine ⟨⟨?_, hd ▸ mul_ne_zero hMt hH⟩, ?_⟩
  · exact (fun hz => hM (by simp [traffic, hz]))
  · rw [raw, engset, reciprocal, hd]
    field_simp [hMt, hH]

private theorem continuousAt_engset {N m : ℕ} {α t : ℝ} (hmN : m < N)
    (ht : 0 < t + α⁻¹) : ContinuousAt (engset N m α) t := by
  unfold engset reciprocal
  apply continuousAt_const.div
  · exact ((hasDeriv_poly m _ _).continuousAt).comp
      (continuous_id.add continuous_const).continuousAt
  · exact (poly_pos (coeff_logConcave hmN) (coeff_top N m) ht).ne'

private theorem source_limit {N m : ℕ} {α P : ℝ} (hmN : m < N) (hα : 0 < α) (hP : 0 ≤ P) :
    (𝓝[rawDomain N m α \ {P}] P).NeBot ∧
      Tendsto (raw N m α) (𝓝[rawDomain N m α \ {P}] P) (𝓝 (engset N m α P)) := by
  have hpositive : ∀ᶠ t in 𝓝[≠] P, 0 < t + α⁻¹ := by
    have hmem : -(α⁻¹) < P := by linarith [inv_pos.mpr hα]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hmem)] with t ht
    linarith
  have hne : ∀ᶠ t in 𝓝[≠] P, t ≠ 1 - α⁻¹ := by
    by_cases hp : P = 1 - α⁻¹
    · rw [← hp]
      exact self_mem_nhdsWithin
    · exact eventually_ne_nhdsWithin hp
  have hdomain : rawDomain N m α ∈ 𝓝[≠] P := by
    filter_upwards [hpositive, hne] with t ht hp
    exact (raw_eq_and_mem hmN hα ht hp).1
  rw [Set.sdiff_eq, nhdsWithin_inter_of_mem hdomain]
  refine ⟨inferInstance, ?_⟩
  have hc := continuousAt_engset (N := N) (m := m) (α := α)
    (t := P) hmN (add_pos_of_nonneg_of_pos hP (inv_pos.mpr hα))
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [hpositive, hne] with t ht hp
  exact (raw_eq_and_mem hmN hα ht hp).2.symm

private theorem engset_curvature {N m : ℕ} {α P : ℝ} (hm : 0 < m) (hmN : m < N)
    (hP : -(α⁻¹) < P) : 0 < deriv (deriv (engset N m α)) P := by
  have h : deriv (engset N m α) = fun P => deriv (reciprocal N m) (P + α⁻¹) :=
    funext fun P => deriv_comp_add_const (reciprocal N m) α⁻¹ P
  rw [h, deriv_comp_add_const]
  exact reciprocal_curvature hm hmN (by linarith)

private theorem strict_on_halfLine {N m : ℕ} {α : ℝ} (hm : 0 < m) (hmN : m < N)
    (hα : 0 < α) : StrictConvexOn ℝ (Ici 0) (engset N m α) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ici 0)
  · intro P hP
    have hpositive := add_pos_of_nonneg_of_pos hP (inv_pos.mpr hα)
    exact (continuousAt_engset hmN hpositive).continuousWithinAt
  · intro P hP
    exact engset_curvature hm hmN (by have : 0 ≤ P := hP; linarith [inv_pos.mpr hα])

/-- The witness is the finite real limit of the published quotient at each nonnegative argument. -/
theorem conjecture8 (N m : ℕ) (α : ℝ) (hm : 0 < m) (hmN : m < N) (hα : 0 < α) :
    ∃ f : ℝ → ℝ,
      (∀ P ≥ 0, (𝓝[rawDomain N m α \ {P}] P).NeBot ∧
        Tendsto (raw N m α) (𝓝[rawDomain N m α \ {P}] P) (𝓝 (f P))) ∧
      ConvexOn ℝ (Ici 0) f :=
  ⟨engset N m α, fun _ hP => source_limit hmN hα hP,
    (strict_on_halfLine hm hmN hα).convexOn⟩

end

end D5.S3.Analytic.Engset.Conjecture8
