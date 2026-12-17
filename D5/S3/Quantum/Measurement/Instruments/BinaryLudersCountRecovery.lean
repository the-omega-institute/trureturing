/- GID: D5/S3/Quantum/Measurement/Instruments/BinaryLudersCountRecovery
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Instruments/BinaryLudersCountRecovery
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: []
   utility: none
   digest: The number of distinct known binary Lüders spectral values fixes the first informative count length. -/

import D5.S3.Analytic.GoldenTomography.FiniteVandermondeTomography
import D5.S3.TotalVariation.HeightReuseInverseGain
import Mathlib.RingTheory.Polynomial.Bernstein

/-!
Count laws of repeated binary Lüders measurements with a fixed known spectrum.
The physical count-law identification is Haapasalo–Heinosaari–Kuramochi, §6.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery

open Finset Matrix
open D5.S3.Analytic.GoldenTomography.FiniteVandermondeTomography
open D5.S3.TotalVariation.Pinsker (totalVariation)

variable {r N : ℕ}

/-- The row for success count `k` and column for a spectral value `nodes j`. -/
def countMatrix (N : ℕ) (nodes : Fin r → ℝ) : Matrix (Fin (N + 1)) (Fin r) ℝ :=
  fun k j => (N.choose k : ℝ) * nodes j ^ (k : ℕ) * (1 - nodes j) ^ (N - k)

/-- The count law is the binomial mixture with the given spectral populations. -/
def countLaw (N : ℕ) (nodes p : Fin r → ℝ) : Fin (N + 1) → ℝ :=
  countMatrix N nodes *ᵥ p

/-- Spectral populations are nonnegative masses with total mass one. -/
def IsPopulation (p : Fin r → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1

private theorem column_mass (nodes : Fin r → ℝ) (j : Fin r) :
    ∑ k, countMatrix N nodes k j = 1 := by
  have h := congrArg (Polynomial.eval (nodes j)) (bernsteinPolynomial.sum ℝ N)
  let f (k : ℕ) := (N.choose k : ℝ) * nodes j ^ k * (1 - nodes j) ^ (N - k)
  change (∑ k : Fin (N + 1), f k) = 1
  rw [Fin.sum_univ_eq_sum_range]
  simpa [Polynomial.eval_finsetSum, f, bernsteinPolynomial] using h

private theorem law_mass (nodes p : Fin r → ℝ) :
    ∑ k, countLaw N nodes p k = ∑ j, p j := by
  simp only [countLaw, mulVec, dotProduct]
  rw [sum_comm]
  simp_rw [← sum_mul, column_mass, one_mul]

private theorem power_from_counts (x : ℝ) {m N : ℕ} (hm : m ≤ N) :
    x ^ m = ∑ t : Fin (N - m + 1),
      ((N - m).choose t : ℝ) / (N.choose (m + t) : ℝ) *
        countMatrix N (fun _ : Fin 1 => x) ⟨m + t, by omega⟩ 0 := by
  calc
    x ^ m = x ^ m * (x + (1 - x)) ^ (N - m) := by simp
    _ = _ := by
      let f (t : ℕ) := ((N - m).choose t : ℝ) / (N.choose (m + t) : ℝ) *
        ((N.choose (m + t) : ℝ) * x ^ (m + t) * (1 - x) ^ (N - (m + t)))
      change _ = ∑ t : Fin (N - m + 1), f t
      rw [add_pow, Fin.sum_univ_eq_sum_range, mul_sum]
      apply sum_congr rfl
      intro t ht
      have ht' := mem_range.mp ht
      have hc : (N.choose (m + t) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : m + t ≤ N)).ne'
      dsimp [f]
      rw [show N - (m + t) = N - m - t by omega, pow_add]
      field_simp

private theorem law_injective (nodes : Fin r → ℝ) (hnodes : StrictMono nodes)
    (hN : r ≤ N + 1) : Function.Injective (countLaw N nodes) := by
  intro p q heq
  apply (finite_moments_eq_iff hnodes.injective).mp
  funext m
  simp only [finite_moment_readout_apply]
  have blend (v : Fin r → ℝ) :
      (∑ j, v j * nodes j ^ (m : ℕ)) =
        ∑ t : Fin (N - m + 1), ((N - m).choose t : ℝ) / (N.choose (m + t) : ℝ) *
          countLaw N nodes v ⟨m + t, by omega⟩ := by
    simp_rw [power_from_counts _ (show (m : ℕ) ≤ N by omega), mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    simp only [countLaw, mulVec, dotProduct, mul_sum, countMatrix]
    apply sum_congr rfl
    intro j _
    ring
  rw [blend, blend, heq]

private theorem normalized_parts (e : Fin r → ℝ) (he : e ≠ 0) (hsum : ∑ j, e j = 0) :
    ∃ (p q : Fin r → ℝ) (m : ℝ), IsPopulation p ∧ IsPopulation q ∧ 0 < m ∧
      totalVariation p q = 1 ∧ e = m • (p - q) := by
  let pos (j : Fin r) := max (e j) 0
  let neg (j : Fin r) := max (-e j) 0
  let mass := ∑ j, pos j
  have hsplit (j : Fin r) : pos j - neg j = e j := by dsimp [pos, neg]; grind
  have hnorm (j : Fin r) : pos j + neg j = |e j| := by dsimp [pos, neg]; grind
  have hneg : ∑ j, neg j = mass := by
    apply (sub_eq_zero.mp ?_).symm
    dsimp [mass]
    rw [← sum_sub_distrib]
    simpa only [hsplit] using hsum
  have hm : 0 < mass := by
    by_contra! hm
    have hz : mass = 0 := le_antisymm hm (sum_nonneg fun j _ => le_max_right _ _)
    have hp := (sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ univ) =>
      le_max_right (e j) 0).mp hz
    have hq := (sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ univ) =>
      le_max_right (-e j) 0).mp (hneg.trans hz)
    apply he
    funext j
    have hj := hsplit j
    dsimp [pos, neg] at hj
    rw [hp j (mem_univ j), hq j (mem_univ j), sub_self] at hj
    exact hj.symm
  let p (j : Fin r) := pos j / mass
  let q (j : Fin r) := neg j / mass
  refine ⟨p, q, mass, ⟨fun j => div_nonneg (le_max_right _ _) hm.le, ?_⟩,
    ⟨fun j => div_nonneg (le_max_right _ _) hm.le, ?_⟩, hm, ?_, ?_⟩
  · simp [p, ← sum_div, mass, hm.ne']
  · simp [q, ← sum_div, hneg, hm.ne']
  · simp only [totalVariation, p, q, ← sub_div, hsplit, abs_div, abs_of_pos hm,
      ← hnorm, sum_add_distrib, ← sum_div, hneg]
    field_simp
    ring
  · funext j
    change e j = mass * (pos j / mass - neg j / mass)
    rw [← sub_div, hsplit]
    field_simp

private theorem law_collision (nodes : Fin r → ℝ) (hnodes : StrictMono nodes)
    (hN : N + 1 < r) :
    ∃ p q, IsPopulation p ∧ IsPopulation q ∧
      totalVariation p q = 1 ∧ countLaw N nodes p = countLaw N nodes q := by
  classical
  let L := (countMatrix N nodes).mulVecLin
  let e (j : Fin r) : ℝ := (∏ i ∈ univ.erase j, (nodes j - nodes i))⁻¹
  have hweights (j : Fin r) : e j ≠ 0 :=
    inv_ne_zero (prod_ne_zero_iff.mpr fun i hi =>
      sub_ne_zero.mpr fun hij => (mem_erase.mp hi).1 (hnodes.injective hij).symm)
  have he : countLaw N nodes e = 0 := by
    funext k
    let P := bernsteinPolynomial ℝ N k
    have hP : P.natDegree ≤ N := by
      have h1 : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
        simpa using Polynomial.natDegree_sub_le (1 : Polynomial ℝ) Polynomial.X
      have h2 := Polynomial.natDegree_pow_le_of_le (N - (k : ℕ)) h1
      have h3 : (Polynomial.X ^ (k : ℕ) : Polynomial ℝ).natDegree ≤ (k : ℕ) := by simp
      have h4 : ((N.choose k : Polynomial ℝ)).natDegree ≤ 0 := by simp
      have h := Polynomial.natDegree_mul_le_of_le
        (Polynomial.natDegree_mul_le_of_le h4 h3) h2
      have hk : (k : ℕ) ≤ N := by omega
      simpa [P, bernsteinPolynomial, Nat.add_sub_of_le hk] using h
    have hPv : P.degree < ↑(univ : Finset (Fin r)).card :=
      P.degree_le_natDegree.trans_lt (by
        simp only [card_univ, Fintype.card_fin, Nat.cast_lt]
        omega)
    have hL := Lagrange.coeff_eq_sum (s := univ) hnodes.injective.injOn hPv
    have hzero : P.coeff ((univ : Finset (Fin r)).card - 1) = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      simp only [card_univ, Fintype.card_fin]
      omega
    rw [hzero] at hL
    simpa [countLaw, mulVec, dotProduct, countMatrix, P, bernsteinPolynomial, e, div_eq_mul_inv]
      using hL.symm
  have hsum : ∑ j, e j = 0 := by rw [← law_mass (N := N) nodes, he]; simp
  have en : e ≠ 0 := by
    intro hz
    exact hweights ⟨0, by omega⟩ (congrFun hz ⟨0, by omega⟩)
  obtain ⟨p, q, m, hp, hq, hm, ht, hd⟩ := normalized_parts e en hsum
  refine ⟨p, q, hp, hq, ht, ?_⟩
  change L p = L q
  have hz : L e = 0 := he
  rw [hd, map_smul, map_sub, smul_eq_zero] at hz
  exact sub_eq_zero.mp (hz.resolve_left hm.ne')

/-- The first informative length is one less than the number of distinct nodes.
At every shorter length, two populations at total variation one have the same count law. -/
theorem informative_length (nodes : Fin r → ℝ) (hnodes : StrictMono nodes) :
    let law := countLaw N nodes
    ((∀ p q, IsPopulation p → IsPopulation q → law p = law q → p = q) ↔ r ≤ N + 1) ∧
    (N + 1 < r → ∃ p q, IsPopulation p ∧ IsPopulation q ∧
      totalVariation p q = 1 ∧ law p = law q) := by
  dsimp only
  refine ⟨⟨?_, fun h p q _ _ heq => law_injective nodes hnodes h heq⟩, law_collision nodes hnodes⟩
  intro hinj
  by_contra! h
  obtain ⟨p, q, hp, hq, htv, hlaw⟩ := law_collision nodes hnodes h
  rw [hinj p q hp hq hlaw] at htv
  simp [totalVariation] at htv

open D5.S3.TotalVariation.HeightReuseInverseGain (decode errorSize signed_gain_iff_columns)

/-- Total variation between two columns of the inverse count matrix. -/
def inverseColumnDistance {n : ℕ} (nodes : Fin (n + 1) → ℝ)
    (a b : Fin (n + 1)) : ℝ :=
  totalVariation (fun j => (countMatrix n nodes)⁻¹ j a) (fun j => (countMatrix n nodes)⁻¹ j b)

/-- The maximum inverse column distance at the first informative count length. -/
def inverseGain {n : ℕ} (nodes : Fin (n + 1) → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun ab : Fin (n + 1) × Fin (n + 1) =>
    inverseColumnDistance nodes ab.1 ab.2

private theorem column_le_gain {n : ℕ} (nodes : Fin (n + 1) → ℝ)
    (a b : Fin (n + 1)) : inverseColumnDistance nodes a b ≤ inverseGain nodes := by
  unfold inverseGain
  exact le_sup' (s := univ) (b := (a, b))
    (fun ab : Fin (n + 1) × Fin (n + 1) => inverseColumnDistance nodes ab.1 ab.2)
    (mem_univ _)

private theorem tv_scale_difference {k : ℕ} {u v x y : Fin k → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (h : u - v = t • (x - y)) :
    totalVariation u v = t * totalVariation x y := by
  have hi (i : Fin k) : u i - v i = t * (x i - y i) := congrFun h i
  simp only [totalVariation, hi, abs_mul, abs_of_nonneg ht, ← mul_sum]
  ring

private theorem tv_le_one {p q : Fin r → ℝ}
    (hp : IsPopulation p) (hq : IsPopulation q) : totalVariation p q ≤ 1 := by
  have h : (∑ i, |p i - q i|) ≤ ∑ i, (p i + q i) :=
    sum_le_sum fun i _ => by
      rw [abs_le]
      exact ⟨by linarith [hp.1 i], by linarith [hq.1 i]⟩
  rw [sum_add_distrib, hp.2, hq.2] at h
  unfold totalVariation
  linarith

private theorem interpolate_pop {p q : Fin r → ℝ} (hp : IsPopulation p)
    (hq : IsPopulation q) {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) :
    IsPopulation (t • p + (1 - t) • q) := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg hl (hp.1 i)) (mul_nonneg (sub_nonneg.mpr hu) (hq.1 i))
  · simp [sum_add_distrib, ← mul_sum, hp.2, hq.2]

private theorem contrast_tv {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    totalVariation (Pi.single a 1 : Fin k → ℝ) (Pi.single b 1) = 1 := by
  have h (i : Fin k) : |(Pi.single a 1 : Fin k → ℝ) i - (Pi.single b 1 : Fin k → ℝ) i| =
      (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
    by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all
  norm_num [totalVariation, h, sum_add_distrib]

/-- At the first informative length for at least two distinct nodes, the gain is the maximum
inverse column distance. A pair of populations at distance one attains the bound. Every
nonnegative error budget has an attainable maximum equal to the linear bound capped at one. -/
theorem inverse_gain_and_modulus {n : ℕ} (nodes : Fin (n + 2) → ℝ)
    (hnodes : StrictMono nodes) :
    let A := inverseGain nodes
    IsLeast {C : ℝ | ∀ p q, IsPopulation p → IsPopulation q →
      totalVariation p q ≤ C * totalVariation (countLaw (n + 1) nodes p)
        (countLaw (n + 1) nodes q)} A ∧
    (∃ p q, IsPopulation p ∧ IsPopulation q ∧ totalVariation p q = 1 ∧
      totalVariation (countLaw (n + 1) nodes p) (countLaw (n + 1) nodes q) = 1 / A) ∧
    (∀ s : ℝ, 0 ≤ s → IsGreatest {d : ℝ | ∃ p q, IsPopulation p ∧ IsPopulation q ∧
      totalVariation (countLaw (n + 1) nodes p) (countLaw (n + 1) nodes q) ≤ s ∧
      d = totalVariation p q} (min 1 (A * s))) := by
  dsimp only
  let B := countMatrix (n + 1) nodes
  let A := inverseGain nodes
  have hu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (law_injective nodes hnodes le_rfl))
  have hleft (p : Fin (n + 2) → ℝ) : B⁻¹ *ᵥ (B *ᵥ p) = p := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have hright (p : Fin (n + 2) → ℝ) : B *ᵥ (B⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have nonneg (a b : Fin (n + 2)) : 0 ≤ inverseColumnDistance nodes a b := by
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
  have pos_of_ne (a b : Fin (n + 2)) (hab : a ≠ b) :
      0 < inverseColumnDistance nodes a b := by
    by_contra! hz
    have hs : ∑ i, |B⁻¹ i a - B⁻¹ i b| = 0 := by
      have hl := nonneg a b
      change (1 / 2 : ℝ) * ∑ i, |B⁻¹ i a - B⁻¹ i b| ≤ 0 at hz
      change 0 ≤ (1 / 2 : ℝ) * ∑ i, |B⁻¹ i a - B⁻¹ i b| at hl
      linarith
    have heq : B⁻¹ *ᵥ Pi.single a 1 = B⁻¹ *ᵥ Pi.single b 1 := by
      rw [mulVec_single_one, mulVec_single_one]
      funext i
      exact sub_eq_zero.mp (abs_eq_zero.mp
        ((sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ univ) => abs_nonneg _).mp hs i
          (mem_univ i)))
    have hc := congrArg (fun v => B *ᵥ v) heq
    rw [hright, hright] at hc
    have := congrFun hc a
    simp [hab] at this
  have hA : 0 < A :=
    (pos_of_ne 0 1 (by intro h; have := congrArg Fin.val h; simp at this)).trans_le (column_le_gain nodes 0 1)
  have gainBound (p q : Fin (n + 2) → ℝ) (hp : IsPopulation p) (hq : IsPopulation q) :
      totalVariation p q ≤ A * totalVariation (countLaw (n + 1) nodes p)
        (countLaw (n + 1) nodes q) := by
    let e := countLaw (n + 1) nodes p - countLaw (n + 1) nodes q
    have he : ∑ k, e k = 0 := by
      simp only [e, Pi.sub_apply, sum_sub_distrib, law_mass, hp.2, hq.2, sub_self]
    have bound := (signed_gain_iff_columns (fun j k => B⁻¹ j k) hA.le).mpr
      (column_le_gain nodes) e he
    have hd : decode (fun j k => B⁻¹ j k) e = p - q := by
      change B⁻¹ *ᵥ (B *ᵥ p - B *ᵥ q) = p - q
      rw [mulVec_sub, hleft, hleft]
    simpa [hd, errorSize, totalVariation, e] using bound
  obtain ⟨⟨a, b⟩, -, heq⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty
    (fun ab : Fin (n + 2) × Fin (n + 2) => inverseColumnDistance nodes ab.1 ab.2)
  change A = inverseColumnDistance nodes a b at heq
  have hab : a ≠ b := by
    intro h
    subst b
    rw [heq] at hA
    simp [inverseColumnDistance, totalVariation] at hA
  let u : Fin (n + 2) → ℝ := Pi.single a 1
  let v : Fin (n + 2) → ℝ := Pi.single b 1
  let e := B⁻¹ *ᵥ (u - v)
  have he : countLaw (n + 1) nodes e = u - v := hright _
  have hz : ∑ i, e i = 0 := by
    rw [← law_mass (N := n + 1) nodes, he]
    simp [u, v, Pi.single_apply, sum_sub_distrib]
  have hcontrast : totalVariation u v = 1 := contrast_tv hab
  have heA : totalVariation e 0 = A := by
    rw [heq]
    simp [e, u, v, mulVec_sub, inverseColumnDistance, totalVariation, B]
  have hne : e ≠ 0 := by
    intro h
    simp [h, totalVariation] at heA
    linarith
  obtain ⟨p, q, m, hp, hq, hm, htv, hd⟩ := normalized_parts e hne hz
  have hmA : m = A := by
    have h := tv_scale_difference (v := 0) hm.le (by simpa using hd)
    rw [heA, htv, mul_one] at h
    exact h.symm
  have hcount : totalVariation (countLaw (n + 1) nodes p) (countLaw (n + 1) nodes q) =
      1 / A := by
    have h : u - v = m • (countLaw (n + 1) nodes p - countLaw (n + 1) nodes q) := by
      rw [← he, hd]
      exact (mulVec_smul B m _).trans (congrArg (m • ·) (mulVec_sub B p q))
    have hs := tv_scale_difference hm.le h
    rw [hcontrast, hmA] at hs
    exact (eq_div_iff hA.ne').mpr (by simpa [mul_comm] using hs.symm)
  refine ⟨⟨gainBound, ?_⟩, ⟨p, q, hp, hq, htv, hcount⟩, ?_⟩
  · intro C hC
    have hc := hC p q hp hq
    rw [htv, hcount, mul_one_div] at hc
    simpa only [one_mul] using (le_div_iff₀ hA).mp hc
  · intro s hs
    let t := min 1 (A * s)
    have ht : 0 ≤ t := le_min zero_le_one (mul_nonneg hA.le hs)
    have ht1 : t ≤ 1 := min_le_left _ _
    have hts : t ≤ A * s := min_le_right _ _
    let p' := t • p + (1 - t) • q
    have hp' : IsPopulation p' := interpolate_pop hp hq ht ht1
    have hd' : p' - q = t • (p - q) := by
      funext i
      change t * p i + (1 - t) * q i - q i = t * (p i - q i)
      ring
    have ht' : totalVariation p' q = t := by
      rw [tv_scale_difference ht hd', htv, mul_one]
    have hl' : countLaw (n + 1) nodes p' - countLaw (n + 1) nodes q =
        t • (countLaw (n + 1) nodes p - countLaw (n + 1) nodes q) := by
      change B *ᵥ p' - B *ᵥ q = t • (B *ᵥ p - B *ᵥ q)
      rw [← mulVec_sub, hd', mulVec_smul, mulVec_sub]
    have hlaw' : totalVariation (countLaw (n + 1) nodes p')
        (countLaw (n + 1) nodes q) ≤ s := by
      rw [tv_scale_difference ht hl', hcount, mul_one_div, div_le_iff₀ hA, mul_comm]
      exact hts
    refine ⟨⟨p', q, hp', hq, hlaw', ht'.symm⟩, ?_⟩
    rintro d ⟨x, y, hx, hy, hdist, rfl⟩
    exact le_min (tv_le_one hx hy)
      ((gainBound x y hx hy).trans (mul_le_mul_of_nonneg_left hdist hA.le))

#print axioms informative_length
#print axioms inverse_gain_and_modulus

end D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery
