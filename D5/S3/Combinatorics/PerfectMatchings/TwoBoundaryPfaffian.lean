/- GID: D5/S3/Combinatorics/PerfectMatchings/TwoBoundaryPfaffian
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/TwoBoundaryPfaffian
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Interval coefficient positivity bounds a bordered Pfaffian by its corner term. -/

import D5.S3.Combinatorics.PerfectMatchings.IntervalPfaffianPolynomial
import Mathlib.Basic.Real.Basic

/-!
# Two-boundary coefficient extraction

The interval coefficient theorem implies positivity of a zero-corner bordered
Pfaffian. The board uses labels `1,…,m+2`, with interior entries shifted from
`1,…,m`. Only strict upper entries enter the supplier's signed matching sum.
-/

namespace D5.S3.Combinatorics.PerfectMatchings.TwoBoundaryPfaffian

open Finset MvPolynomial IntervalPfaffianPolynomial

private def nonnegCoeffs (σ : Type*) : Subsemiring (MvPolynomial σ ℝ) where
  carrier := {p | ∀ d, 0 ≤ p.coeff d}
  mul_mem' := by
    intro p q hp hq d
    classical
    rw [coeff_mul]
    exact sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)
  one_mem' := by
    intro d
    classical
    rw [coeff_one]
    split_ifs <;> norm_num
  add_mem' := by
    intro p q hp hq d
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
    exact add_nonneg (hp d) (hq d)
  zero_mem' := by
    intro d
    simp

private theorem C_nonnegCoeffs {σ : Type*} {r : ℝ} (hr : 0 ≤ r) :
    (C r : MvPolynomial σ ℝ) ∈ nonnegCoeffs σ := by
  intro d
  classical
  rw [coeff_C]
  split_ifs
  · exact hr
  · exact le_rfl

private theorem X_nonnegCoeffs {σ : Type*} (i : σ) :
    (X i : MvPolynomial σ ℝ) ∈ nonnegCoeffs σ := by
  intro d
  classical
  rw [coeff_X]
  split_ifs <;> norm_num

/-- Substitution of real polynomials with nonnegative coefficients into an
integer polynomial with nonnegative coefficients preserves coefficient signs. -/
private theorem aeval_int_coeff_nonneg {σ τ : Type*} (p : MvPolynomial τ ℤ)
    (hp : ∀ d, 0 ≤ p.coeff d) (b : τ → MvPolynomial σ ℝ)
    (hb : ∀ i d, 0 ≤ (b i).coeff d) (d : σ →₀ ℕ) :
    0 ≤ (aeval b p).coeff d := by
  have h : aeval b p ∈ nonnegCoeffs σ := by
    rw [aeval_def, eval₂_eq]
    refine sum_mem fun e _ => mul_mem ?_ (prod_mem fun i _ => pow_mem (show b i ∈ nonnegCoeffs σ from hb i) _)
    have he : 0 ≤ (p.coeff e : ℝ) := by exact_mod_cast hp e
    have hcast : algebraMap ℤ (MvPolynomial σ ℝ) (p.coeff e) = C (p.coeff e : ℝ) := by
      simp
    rw [hcast]
    exact C_nonnegCoeffs he
  exact h d

abbrev BoundaryPolynomial := MvPolynomial (Fin 2) ℝ

/-- Exponent of the monomial containing one copy of each boundary variable. -/
noncomputable def boundaryExponent : Fin 2 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1

/-- With `v 0 = 0`, the strict upper entries are obtained by assigning the
interior mixed differences, the left interval variable, and the right suffix
increments. The formula is padded outside the interval board. -/
noncomputable def boundaryMatrix (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ) :
    Matrix ℕ ℕ BoundaryPolynomial :=
  fun i j => if i = 0 ∨ m + 2 < j then 0 else
    C (pad m B (i - 1) (j - 1)) +
      (if j ≤ m + 1 then X 0 else 0) + C (v (i - 1)) * X 1

/-- Upper entries of the real bordered comparison with arbitrary corner. -/
def borderedMatrix (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ) (c : ℝ) :
    Matrix ℕ ℕ ℝ :=
  fun i j => if i = 1 then (if j = m + 2 then c else 1)
    else if j = m + 2 then v (i - 1) else B (i - 1) (j - 1)

private theorem boundary_pad (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ) (i j : ℕ) :
    pad (m + 2) (boundaryMatrix m B v) i j = boundaryMatrix m B v i j := by
  by_cases h : i = 0 ∨ j = m + 2 + 1
  · rcases h with rfl | rfl <;> simp [pad, boundaryMatrix]
  · simp [pad, h]

/-- These are exactly the three families of substituted interval coefficients.
The full-board interval is zero, including the two-vertex case. -/
private theorem boundary_alpha (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ)
    (hv : v 0 = 0) {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) (hq : q ≤ m + 2) :
    alpha (m + 2) (boundaryMatrix m B v) (p,q) =
      if p = 1 then (if q = m + 1 then X 0 else 0)
      else if q = m + 2 then C (v (p - 1) - v (p - 2)) * X 1
      else C (alpha m B (p - 1, q - 1)) := by
  have hq0 : ¬m + 2 < q := by omega
  have hp0 : p ≠ 0 := by omega
  have hqq : q + 1 - 1 = q := by omega
  have hpp : p - 1 - 1 = p - 2 := by omega
  rw [alpha]
  simp only [boundary_pad, boundaryMatrix, hp0, false_or,
    hq0, ite_false, hqq, hpp]
  by_cases h1 : p = 1
  · subst p
    by_cases h2 : q = m + 2
    · subst q
      simp [pad, hv, show ¬ m + 2 ≤ m + 1 by omega]
    · have h3 : ¬m + 2 < q + 1 := by omega
      have h4 : q ≤ m + 1 := by omega
      by_cases h5 : q = m + 1
      · simp [pad, hv, h5, show ¬ m + 1 + 1 ≤ m + 1 by omega]
      · simp [pad, hv, h3, h4, h5, show q + 1 ≤ m + 1 by omega]
  · have hp1 : p - 1 ≠ 0 := by omega
    simp only [h1, ite_false, hp1, false_or]
    by_cases h2 : q = m + 2
    · subst q
      have hsub : m + 2 - 1 = m + 1 := by omega
      simp [pad, hsub, show ¬ m + 2 ≤ m + 1 by omega, map_sub]
      ring
    · have h3 : ¬m + 2 < q + 1 := by omega
      have h4 : q ≤ m + 1 := by omega
      have hsub : q - 1 + 1 = q := by omega
      simp only [h2, ite_false, h3, h4, ite_true, alpha, hpp, hsub, map_add, map_sub]
      by_cases h5 : q = m + 1
      · simp only [h5, show ¬ m + 1 + 1 ≤ m + 1 by omega, ite_false]
        ring
      · simp only [show q + 1 ≤ m + 1 by omega, ite_true]
        ring

/-- All coefficients of the substituted real bivariate Pfaffian are nonnegative. -/
private theorem boundary_coeff_nonneg (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ)
    (hv : v 0 = 0)
    (hB : ∀ J ∈ intervals m, 0 ≤ alpha m B J)
    (hstep : ∀ j, 1 ≤ j → j ≤ m → v (j - 1) ≤ v j)
    (d : Fin 2 →₀ ℕ) :
    0 ≤ (pfaffian (Icc 1 (m + 2)) (boundaryMatrix m B v)).coeff d := by
  rw [interval_decomposition_pfaffian]
  apply aeval_int_coeff_nonneg _ (coeff_nonneg (m + 2))
  intro J e
  obtain ⟨⟨hp, hp'⟩, ⟨hq', hq⟩, hpq⟩ :
      (1 ≤ J.val.1 ∧ J.val.1 ≤ m + 2) ∧
        (1 ≤ J.val.2 ∧ J.val.2 ≤ m + 2) ∧ J.val.1 < J.val.2 := by
    simpa [intervals, mem_filter, mem_product, mem_Icc, and_assoc] using J.property
  rw [boundary_alpha m B v hv hp hpq hq]
  split_ifs with h1 h2 h3
  · exact X_nonnegCoeffs 0 e
  · simp
  · exact (mul_mem (C_nonnegCoeffs (sub_nonneg.mpr (hstep (J.val.1 - 1) (by omega) (by omega))))
      (X_nonnegCoeffs 1) : _ ∈ nonnegCoeffs (Fin 2)) e
  · exact C_nonnegCoeffs (hB _ (by
      simp only [intervals, mem_filter, mem_product, mem_Icc]
      omega)) e

private theorem boundary_left (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ)
    (hv : v 0 = 0) {j : ℕ} (_hj : 1 < j) (hj' : j < m + 2) :
    boundaryMatrix m B v 1 j = X 0 := by
  simp [boundaryMatrix, pad, hv, show j ≤ m + 1 by omega,
    show ¬ m + 2 < j by omega]

private theorem boundary_right (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ)
    {i : ℕ} (hi : 1 < i) :
    boundaryMatrix m B v i (m + 2) = C (v (i - 1)) * X 1 := by
  simp [boundaryMatrix, pad, show i ≠ 0 by omega,
    show m + 2 - 1 = m + 1 by omega, show ¬ m + 2 ≤ m + 1 by omega]

private theorem boundary_corner (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ) (hv : v 0 = 0) :
    boundaryMatrix m B v 1 (m + 2) = 0 := by
  simp [boundaryMatrix, pad, hv, show ¬ m + 2 ≤ m + 1 by omega]

private theorem boundary_interior (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ)
    {i j : ℕ} (hi : 1 < i) (hj : j < m + 2) :
    boundaryMatrix m B v i j = C (B (i - 1) (j - 1)) + X 0 + C (v (i - 1)) * X 1 := by
  simp [boundaryMatrix, pad, show i ≠ 0 by omega, show i - 1 ≠ 0 by omega,
    show j - 1 ≠ m + 1 by omega, show j ≤ m + 1 by omega, show ¬ m + 2 < j by omega]

private theorem matching_incident {S : Finset ℕ} {M : Finset (ℕ × ℕ)}
    (hM : M ∈ perfectMatchings S) {t : ℕ} (ht : t ∈ S) :
    ∃ e ∈ M, e.1 = t ∨ e.2 = t := by
  have hc := (mem_perfectMatchings.mp hM).2 t ht
  have hpos : 0 < #({e ∈ M | e.1 = t ∨ e.2 = t}) := by omega
  obtain ⟨e, he⟩ := card_pos.mp hpos
  exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩

private theorem coeff_boundary_product (a : ℝ) (P : BoundaryPolynomial) :
    (X 0 * (C a * X 1) * P).coeff boundaryExponent = a * constantCoeff P := by
  rw [show X 0 * (C a * X 1) * P = C a * (X 0 * (X 1 * P)) by ring]
  rw [coeff_C_mul, boundaryExponent, coeff_X_mul]
  rw [show Finsupp.single (1 : Fin 2) 1 = Finsupp.single (1 : Fin 2) 1 + 0 by simp,
    coeff_X_mul]
  rfl

/-- The two boundary edges are distinct unless the corner itself occurs.
All remaining factors contribute their constant terms. -/
private theorem matching_coeff (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ) (hv : v 0 = 0)
    {M : Finset (ℕ × ℕ)} (hM : M ∈ perfectMatchings (Icc 1 (m + 2))) :
    (∏ e ∈ M, boundaryMatrix m B v e.1 e.2).coeff boundaryExponent =
      ∏ e ∈ M, borderedMatrix m B v 0 e.1 e.2 := by
  by_cases hc : (1,m+2) ∈ M
  · rw [prod_eq_zero hc (boundary_corner m B v hv),
      prod_eq_zero hc (by simp [borderedMatrix])]
    simp
  · have hleft : 1 ∈ Icc 1 (m+2) := by simp
    have hright : m+2 ∈ Icc 1 (m+2) := by simp
    obtain ⟨l, hl, hlv⟩ := matching_incident hM hleft
    obtain ⟨r, hr, hrv⟩ := matching_incident hM hright
    have hle := PerfectMatching.edge hM hl
    have hre := PerfectMatching.edge hM hr
    simp only [mem_Icc] at hle hre
    have hl1 : l.1 = 1 := by omega
    have hr2 : r.2 = m+2 := by omega
    have hl2 : l.2 < m+2 := by
      by_contra! h
      have heq : l = (1,m+2) := Prod.ext hl1 (by omega)
      exact hc (heq ▸ hl)
    have hr1 : 1 < r.1 := by
      by_contra! h
      have heq : r = (1,m+2) := Prod.ext (by omega) hr2
      exact hc (heq ▸ hr)
    have hne : r ≠ l := fun h => by rw [h, hl1] at hr1; omega
    have hr' : r ∈ M.erase l := mem_erase.mpr ⟨hne, hr⟩
    let N := (M.erase l).erase r
    have hinterior : ∀ e ∈ N, 1 < e.1 ∧ e.2 < m+2 := by
      intro e he
      have he' := mem_erase.mp (mem_erase.mp he).2
      have hm := PerfectMatching.edge hM he'.2
      simp only [mem_Icc] at hm
      have h1 : e.1 ≠ 1 := fun h => he'.1
        (PerfectMatching.eq_of_mem hM hleft he'.2 hl (Or.inl h) (Or.inl hl1))
      have h2 : e.2 ≠ m+2 := fun h => (mem_erase.mp he).1
        (PerfectMatching.eq_of_mem hM hright he'.2 hr (Or.inr h) (Or.inr hr2))
      omega
    have hprodH :
        ∏ e ∈ M, boundaryMatrix m B v e.1 e.2 =
          X 0 * (C (v (r.1-1)) * X 1) * ∏ e ∈ N, boundaryMatrix m B v e.1 e.2 := by
      rw [← mul_prod_erase M _ hl, ← mul_prod_erase (M.erase l) _ hr',
        hl1, hr2, boundary_left m B v hv (by omega) hl2, boundary_right m B v hr1]
      ring
    have hprodE :
        ∏ e ∈ M, borderedMatrix m B v 0 e.1 e.2 =
          v (r.1-1) * ∏ e ∈ N, borderedMatrix m B v 0 e.1 e.2 := by
      rw [← mul_prod_erase M _ hl, ← mul_prod_erase (M.erase l) _ hr', hl1, hr2]
      simp [borderedMatrix, show l.2 ≠ m+2 by omega, show r.1 ≠ 1 by omega, N]
    rw [hprodH, hprodE, coeff_boundary_product, map_prod]
    congr 1
    apply prod_congr rfl
    intro e he
    obtain ⟨hi, hj⟩ := hinterior e he
    rw [boundary_interior m B v hi hj]
    simp [borderedMatrix, show e.1 ≠ 1 by omega, show e.2 ≠ m+2 by omega]

/-- The signed matching expansion identifies the coefficient of the monomial
with exponent `(1,1)` with the real zero-corner bordered Pfaffian. -/
private theorem boundary_coeff_eq (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ) (hv : v 0 = 0) :
    (pfaffian (Icc 1 (m+2)) (boundaryMatrix m B v)).coeff boundaryExponent =
      pfaffian (Icc 1 (m+2)) (borderedMatrix m B v 0) := by
  rw [pfaffian, pfaffian, coeff_sum]
  apply sum_congr rfl
  intro M hM
  rw [show (-1 : BoundaryPolynomial) ^ crossings M = C ((-1 : ℝ) ^ crossings M) by simp,
    coeff_C_mul, matching_coeff m B v hv hM]

/-- Zero-corner bordered comparison, with no kernel-normalization assumption. -/
private theorem bordered_zero_nonneg (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ)
    (hv : v 0 = 0)
    (hB : ∀ J ∈ intervals m, 0 ≤ alpha m B J)
    (hstep : ∀ j, 1 ≤ j → j ≤ m → v (j - 1) ≤ v j) :
    0 ≤ pfaffian (Icc 1 (m+2)) (borderedMatrix m B v 0) := by
  rw [← boundary_coeff_eq m B v hv]
  exact boundary_coeff_nonneg m B v hv hB hstep boundaryExponent

private theorem interior_board (m : ℕ) :
    Icc 1 (m+2) \ {(1 : ℕ), m+2} = Icc 2 (m+1) := by
  ext t
  simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton]
  omega

private theorem outer_crossings (m : ℕ) {M : Finset (ℕ × ℕ)}
    (hM : M ∈ perfectMatchings (Icc 2 (m+1))) :
    crossings (insert (1,m+2) M) = crossings M := by
  have hb : ∀ e ∈ M, 2 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ m+1 := by
    intro e he
    have h := PerfectMatching.edge hM he
    simp only [mem_Icc] at h
    omega
  have hnot : (1,m+2) ∉ M := fun h => by
    have := hb _ h
    omega
  rw [crossings_eq_sum_sum, crossings_eq_sum_sum, sum_insert hnot]
  simp_rw [sum_insert hnot]
  have hz : ∀ e ∈ M, (if e.1 < (1 : ℕ) ∧ 1 < e.2 ∧ e.2 < m+2 then 1 else 0 : ℕ) = 0 := by
    intro e he
    have := hb e he
    exact ite_eq_right (by omega)
  have hz' : ∀ e ∈ M, (if (1 : ℕ) < e.1 ∧ e.1 < m+2 ∧ m+2 < e.2 then 1 else 0 : ℕ) = 0 := by
    intro e he
    have := hb e he
    exact ite_eq_right (by omega)
  simp only [lt_self_iff_false, false_and, ite_false]
  rw [sum_eq_zero hz', sum_congr rfl (fun e he => by rw [hz e he])]
  simp

private theorem corner_sum (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ) (c : ℝ) :
    ∑ M ∈ perfectMatchings (Icc 1 (m+2)) with (1,m+2) ∈ M,
      (-1 : ℝ) ^ crossings M * ∏ e ∈ M, borderedMatrix m B v c e.1 e.2 =
      c * pfaffian (Icc 2 (m+1)) (borderedMatrix m B v c) := by
  rw [sum_perfectMatchings_filter_mem (by simp) (by simp) (by omega), interior_board,
    pfaffian, mul_sum]
  refine sum_congr rfl fun M hM => ?_
  have hnot : (1,m+2) ∉ M := by
    intro h
    have hh := (PerfectMatching.edge hM h).1
    simp at hh
  rw [outer_crossings m hM, prod_insert hnot]
  simp only [borderedMatrix, ite_true]
  ring

private theorem no_corner_sum (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ) (c : ℝ) :
    ∑ M ∈ perfectMatchings (Icc 1 (m+2)) with (1,m+2) ∉ M,
      (-1 : ℝ) ^ crossings M * ∏ e ∈ M, borderedMatrix m B v c e.1 e.2 =
    ∑ M ∈ perfectMatchings (Icc 1 (m+2)) with (1,m+2) ∉ M,
      (-1 : ℝ) ^ crossings M * ∏ e ∈ M, borderedMatrix m B v 0 e.1 e.2 := by
  refine sum_congr rfl fun M hM => ?_
  congr 1
  refine prod_congr rfl fun e he => ?_
  have hc := (mem_filter.mp hM).2
  by_cases hi : e.1 = 1
  · have hj : e.2 ≠ m+2 := fun h => hc ((show e = (1, m+2) from Prod.ext hi h) ▸ he)
    simp [borderedMatrix, hi, hj]
  · simp [borderedMatrix, hi]

private theorem interior_pfaffian (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ) (c : ℝ) :
    pfaffian (Icc 2 (m+1)) (borderedMatrix m B v c) = pfaffian (Icc 1 m) B := by
  have hmono : StrictMono (fun i : ℕ => i+1) := fun i j h => Nat.add_lt_add_right h 1
  have himage : (Icc 1 m).image (fun i => i+1) = Icc 2 (m+1) := by
    ext t
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro ht
      exact ⟨t-1, ⟨by omega, by omega⟩, by omega⟩
  rw [← himage, pfaffian_image_strictMono hmono]
  apply pfaffian_congr
  intro i hi j hj hij
  simp only [mem_Icc] at hi hj
  simp [Matrix.submatrix, borderedMatrix, show i ≠ 0 by omega, show j ≠ m+1 by omega]

/-- The corner edge has positive crossing sign and its deletion leaves the
interior board. This decomposition holds for every real corner. -/
private theorem bordered_corner_decomposition (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ) (c : ℝ) :
    pfaffian (Icc 1 (m+2)) (borderedMatrix m B v c) =
      c * pfaffian (Icc 1 m) B + pfaffian (Icc 1 (m+2)) (borderedMatrix m B v 0) := by
  have hsplit (a : ℝ) :
      pfaffian (Icc 1 (m+2)) (borderedMatrix m B v a) =
        (∑ M ∈ perfectMatchings (Icc 1 (m+2)) with (1,m+2) ∈ M,
          (-1 : ℝ) ^ crossings M * ∏ e ∈ M, borderedMatrix m B v a e.1 e.2) +
        (∑ M ∈ perfectMatchings (Icc 1 (m+2)) with (1,m+2) ∉ M,
          (-1 : ℝ) ^ crossings M * ∏ e ∈ M, borderedMatrix m B v a e.1 e.2) := by
    rw [pfaffian, sum_filter_add_sum_filter_not]
  rw [hsplit c, hsplit 0, corner_sum, corner_sum, interior_pfaffian, interior_pfaffian,
    no_corner_sum m B v c, zero_mul, zero_add]

/-- The bordered Pfaffian dominates the corner times the interior Pfaffian. -/
theorem bordered_ge_corner (m : ℕ) (B : Matrix ℕ ℕ ℝ) (v : ℕ → ℝ) (c : ℝ)
    (hv : v 0 = 0)
    (hB : ∀ J ∈ intervals m, 0 ≤ alpha m B J)
    (hstep : ∀ j, 1 ≤ j → j ≤ m → v (j - 1) ≤ v j) :
    c * pfaffian (Icc 1 m) B ≤ pfaffian (Icc 1 (m+2)) (borderedMatrix m B v c) := by
  rw [bordered_corner_decomposition]
  exact le_add_of_nonneg_right (bordered_zero_nonneg m B v hv hB hstep)

end D5.S3.Combinatorics.PerfectMatchings.TwoBoundaryPfaffian
