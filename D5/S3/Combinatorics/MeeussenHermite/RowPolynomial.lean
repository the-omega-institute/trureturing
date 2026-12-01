/- GID: D5/S3/Combinatorics/MeeussenHermite/RowPolynomial
   generality: G
   mirror-B: D5/B/S3/Combinatorics/MeeussenHermite/RowPolynomial
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The normalized A-triangle row is the rational polynomial obtained from the exact labelled skeleton count; its reversal has a deficit shift of 2p-t for a skeleton of size p and support t. -/

/-
admission_basis: #37598 for the all-index identity and its cancellation.
  The row evaluation and alpha boundary statements have a separate escape-witness
  basis: exact polynomial identification from the actual count and the three conventions of (3.1).
Direct frozen dependencies: D5/S3/Analytic/Polynomial/HermiteSignedMode.physicistsHermite,
  module statement_id sha256:89f77e0ee85ef97e7ebf55a6489995d58174783eb92fccc67eee8f128c5b60d0.
proof_shape and escape_witness:
  rowTerm_eval: content, the quadratic factors form a descending factorial after evaluation,
    and the separate r<t branch vanishes before the natural subtraction is used.
  rowPolynomial_eval: content, expanding rowTerm_eval and labelledCount_formula identifies every
    evaluation with the normalized count via the exact support-fiber decomposition.
  rowPolynomial_degree: content, the skeleton term has degree at most 2m-2p+t by the active-axis bound.
  beta_recurrence: content, the common finite skeleton family and the strict deficit gap leave
    only the empty skeleton in each difference. The recurrence is also consumed by the result's Reg binding.
  result: content, expanding the empty-skeleton cancellation and topDifference_hermite gives both
    the strict difference-order estimate and the comparison to the frozen polynomial.
  alpha_boundaries: content, the positive deficit of nonempty skeletons leaves leading coefficient
    one. The zero-axis ideal count and rowPolynomial_eval give the zero constant coefficient for m>0.
Utility: none. The identities quantify over all rows and indices.
-/

import D5.S3.Combinatorics.MeeussenHermite.LabelledCount
import D5.S3.Combinatorics.MeeussenHermite.CoefficientDifferences
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.MeeussenHermite

open Polynomial Finset
open D5.S3.Analytic.Polynomial.HermiteSignedMode (physicistsHermite)
open scoped BigOperators fwdDiff

/-- The normalized free-pair product, before reversal. -/
noncomputable def quadraticProduct (b : ℕ) : ℕ → Polynomial ℚ
  | 0 => 1
  | q + 1 => quadraticProduct b q * (X ^ 2 + X - C (2 * (b + q : ℕ) : ℚ))

private theorem factor_degree (c : ℚ) : (X ^ 2 + X - C c).natDegree ≤ 2 := by
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (by simp)) (by simp))

private theorem quadratic_degree (b q : ℕ) : (quadraticProduct b q).natDegree ≤ 2 * q := by
  induction q with
  | zero => simp [quadraticProduct]
  | succ q ih =>
    rw [quadraticProduct]
    exact natDegree_mul_le.trans (by have := factor_degree (2 * (b + q : ℕ) : ℚ); omega)

private theorem factor_reflect (c : ℚ) :
    (X ^ 2 + X - C c).reflect 2 = 1 + X - C c * X ^ 2 := by
  have he : X ^ 2 + X - C c = X ^ 2 + X + C (-c) := by simp [sub_eq_add_neg]
  rw [he, reflect_add, reflect_add, reflect_monomial, ← pow_one (X : Polynomial ℚ),
    reflect_monomial, reflect_C]
  simp [revAt_le, sub_eq_add_neg]

private theorem quadratic_reflect (b q : ℕ) :
    (quadraticProduct b q).reflect (2 * q) = reciprocalProduct b q := by
  induction q with
  | zero => simp [quadraticProduct, reciprocalProduct]
  | succ q ih =>
    rw [quadraticProduct, reciprocalProduct, Nat.mul_succ,
      reflect_mul _ _ (quadratic_degree b q) (factor_degree _), ih, factor_reflect]

private theorem quadratic_eval (b q r : ℕ) :
    (quadraticProduct b q).eval (r : ℚ) =
      2 ^ q * (descPochhammer ℚ q).eval (((r + 1).choose 2 : ℚ) - b) := by
  induction q with
  | zero => simp [quadraticProduct]
  | succ q ih =>
    rw [quadraticProduct, eval_mul, ih, descPochhammer_succ_eval, pow_succ]
    simp only [eval_sub, eval_add, eval_X, eval_C, Nat.cast_add]
    simp only [pow_one, eval_mul, eval_X]
    rw [Nat.cast_choose_two]
    push_cast
    ring

/-- A skeleton contribution after multiplication by 2^m m!. The descending
    factorial supplies the zero extension at rows smaller than the skeleton. -/
noncomputable def rowTerm (m t : ℕ) (K : Finset (Multiset (Fin t))) : Polynomial ℚ :=
  C (2 ^ K.card * (m.descFactorial K.card : ℚ) / t.factorial) *
    descPochhammer ℚ t * quadraticProduct (forcedQuadratics K).card (m - K.card)

private theorem compressed_properties {m t : ℕ} {K : Finset (Multiset (Fin t))}
    (hK : K ∈ compressedSkeletons m t) :
    IsSkeleton K ∧ K.card ≤ m ∧ activeAxes K = univ := by
  obtain ⟨h, ht⟩ := mem_filter.mp hK
  exact ⟨(mem_skeletons m K).mp h |>.1, (mem_skeletons m K).mp h |>.2, ht⟩

private theorem compressed_axes_le {m t : ℕ} {K : Finset (Multiset (Fin t))}
    (hK : K ∈ compressedSkeletons m t) : t ≤ K.card := by
  obtain ⟨hsk, _, ha⟩ := compressed_properties hK
  have hb : (activeAxes K).card ≤ K.card := by
    by_cases h : K.Nonempty
    · exact (activeAxes_lt_card K hsk h).le
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [activeAxes]
  simpa [ha] using hb

private theorem forced_card_le (r t : ℕ) (K : Finset (Multiset (Fin t))) (h : t ≤ r) :
    (forcedQuadratics K).card ≤ (r + 1).choose 2 := by
  have hs : forcedQuadratics K ⊆ quadratics := by
    intro x hx
    exact mem_quadratics.mpr (mem_filter.mp hx).2
  have hh := card_le_card hs
  rw [card_quadratics] at hh
  exact hh.trans (Nat.choose_le_choose 2 (by omega))

/-- Evaluation of each normalized skeleton contribution, including r<t. -/
theorem rowTerm_eval {m t : ℕ} (r : ℕ) (K : Finset (Multiset (Fin t)))
    (hK : K ∈ compressedSkeletons m t) :
    (rowTerm m t K).eval (r : ℚ) =
      2 ^ m * (m.factorial : ℚ) * (r.choose t : ℚ) *
        (((r + 1).choose 2 - (forcedQuadratics K).card).choose (m - K.card) : ℚ) := by
  have hp := (compressed_properties hK).2.1
  by_cases hr : t ≤ r
  · have hb := forced_card_le r t K hr
    let q := m - K.card
    let D := (r + 1).choose 2 - (forcedQuadratics K).card
    have hq : K.card + q = m := Nat.add_sub_of_le hp
    have hf : (m.descFactorial K.card : ℚ) * (q.factorial : ℚ) = m.factorial := by
      exact_mod_cast (Nat.mul_comm _ _).trans (Nat.factorial_mul_descFactorial hp)
    have ht : (t.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
    rw [rowTerm, eval_mul, eval_mul, eval_C, quadratic_eval, ← Nat.cast_sub hb,
      descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial]
    change 2 ^ K.card * (m.descFactorial K.card : ℚ) / t.factorial * (r.descFactorial t : ℚ) *
      (2 ^ q * (D.descFactorial q : ℚ)) =
      2 ^ m * (m.factorial : ℚ) * (r.choose t : ℚ) * (D.choose q : ℚ)
    rw [Nat.descFactorial_eq_factorial_mul_choose r t, Nat.descFactorial_eq_factorial_mul_choose D q,
      Nat.cast_mul, Nat.cast_mul]
    calc
      _ = (2 ^ K.card * 2 ^ q) * ((m.descFactorial K.card : ℚ) * q.factorial) *
          (r.choose t : ℚ) * (D.choose q : ℚ) := by field_simp
      _ = _ := by rw [← pow_add, hq, hf]
  · have hz : r.choose t = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hz' : r.descFactorial t = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [rowTerm, descPochhammer_eval_eq_descFactorial, hz, hz']

private theorem rowTerm_degree {m t : ℕ} {K : Finset (Multiset (Fin t))}
    (hK : K ∈ compressedSkeletons m t) :
    (rowTerm m t K).natDegree ≤ 2 * m := by
  have hp := (compressed_properties hK).2.1
  have ht := compressed_axes_le hK
  unfold rowTerm
  calc
    _ ≤ (C (2 ^ K.card * (m.descFactorial K.card : ℚ) / t.factorial) *
        descPochhammer ℚ t).natDegree + (quadraticProduct (forcedQuadratics K).card (m - K.card)).natDegree :=
      natDegree_mul_le
    _ ≤ t + 2 * (m - K.card) := by
      apply Nat.add_le_add _ (quadratic_degree _ _)
      exact natDegree_mul_le.trans (by simp [descPochhammer_natDegree])
    _ ≤ 2 * m := by omega

/-- The actual normalized polynomial row of (3.1). -/
noncomputable def rowPolynomial (m : ℕ) : Polynomial ℚ :=
  ∑ t ∈ range (m + 1), ∑ K ∈ compressedSkeletons m t, rowTerm m t K

/-- The polynomial represents 2^m m! times the finite ideal count at every
    nonnegative integral axis number. -/
theorem rowPolynomial_eval (m r : ℕ) :
    (rowPolynomial m).eval (r : ℚ) = 2 ^ m * (m.factorial : ℚ) * idealCount r m := by
  rw [rowPolynomial, labelledCount_formula]
  simp only [eval_finsetSum, Nat.cast_sum, Nat.cast_mul, mul_sum]
  apply sum_congr rfl
  intro t ht
  apply sum_congr rfl
  intro K hK
  rw [rowTerm_eval r K hK]
  ring

/-- The polynomial has the degree range specified in (3.1). -/
theorem rowPolynomial_degree (m : ℕ) : (rowPolynomial m).natDegree ≤ 2 * m := by
  apply natDegree_sum_le_of_forall_le
  intro t ht
  apply natDegree_sum_le_of_forall_le
  intro K hK
  exact rowTerm_degree hK

-- The reversed contribution has the additional deficit 2p-t.
private noncomputable def reciprocalTerm (m t : ℕ) (K : Finset (Multiset (Fin t))) :
    Polynomial ℚ :=
  C (2 ^ K.card * (m.descFactorial K.card : ℚ) / t.factorial) *
    ((descPochhammer ℚ t).reflect t * reciprocalProduct (forcedQuadratics K).card (m - K.card)) *
    X ^ (2 * K.card - t)

private theorem rowTerm_reflect {m t : ℕ} {K : Finset (Multiset (Fin t))}
    (hK : K ∈ compressedSkeletons m t) :
    (rowTerm m t K).reflect (2 * m) = reciprocalTerm m t K := by
  have hp := (compressed_properties hK).2.1
  have ht := compressed_axes_le hK
  let q := m - K.card
  let s := 2 * K.card - t
  let c : ℚ := 2 ^ K.card * (m.descFactorial K.card : ℚ) / t.factorial
  have h1 : (C c * descPochhammer ℚ t).natDegree ≤ t :=
    natDegree_mul_le.trans (by simp [descPochhammer_natDegree])
  have h2 : (rowTerm m t K).natDegree ≤ t + 2 * q :=
    natDegree_mul_le.trans (Nat.add_le_add h1 (quadratic_degree _ _))
  have h3 : t + 2 * q + s = 2 * m := by dsimp [q, s]; omega
  calc
    _ = ((rowTerm m t K) * 1).reflect (t + 2 * q + s) := by rw [mul_one, h3]
    _ = (rowTerm m t K).reflect (t + 2 * q) * (1 : Polynomial ℚ).reflect s :=
      reflect_mul _ _ h2 (by simp)
    _ = _ := by
      rw [reflect_one]
      change (C c * descPochhammer ℚ t * quadraticProduct _ q).reflect (t + 2 * q) * X ^ s =
        C c * ((descPochhammer ℚ t).reflect t * reciprocalProduct _ q) * X ^ s
      rw [reflect_mul _ _ h1 (quadratic_degree _ _), reflect_C_mul, quadratic_reflect]
      simp only [mul_assoc]

/-- The literal alpha coefficient from (3.1), extended by zero outside its row. -/
noncomputable def alpha (m z : ℕ) : ℚ :=
  if z ≤ 2 * m then (rowPolynomial m).coeff (2 * m - z) else 0

private theorem alpha_reflect (m z : ℕ) :
    alpha m z = ((rowPolynomial m).reflect (2 * m)).coeff z := by
  by_cases h : z ≤ 2 * m
  · simp [alpha, h, coeff_reflect, revAt_le]
  · rw [alpha, ite_eq_right h, coeff_reflect, revAt_eq_self_of_lt (by omega)]
    exact (coeff_eq_zero_of_natDegree_lt ((rowPolynomial_degree m).trans_lt (by omega))).symm

private theorem alpha_sum (m z : ℕ) :
    alpha m z =
      ∑ t ∈ range (m + 1), ∑ K ∈ compressedSkeletons m t, (reciprocalTerm m t K).coeff z := by
  rw [alpha_reflect]
  simp only [coeff_reflect, rowPolynomial, finsetSum_coeff]
  apply sum_congr rfl
  intro t ht
  apply sum_congr rfl
  intro K hK
  rw [← coeff_reflect, rowTerm_reflect hK]

private theorem compressed_mono {m n t : ℕ} (h : m ≤ n) :
    compressedSkeletons m t ⊆ compressedSkeletons n t := by
  intro K hK
  obtain ⟨hsk, hp, ha⟩ := compressed_properties hK
  exact mem_filter.mpr ⟨(mem_skeletons n K).mpr ⟨hsk, hp.trans h⟩, ha⟩

private theorem reciprocalTerm_zero {m t : ℕ} {K : Finset (Multiset (Fin t))}
    (h : m < K.card) : reciprocalTerm m t K = 0 := by
  simp [reciprocalTerm, Nat.descFactorial_eq_zero_iff_lt.mpr h]

-- All rows occurring in the nth difference use one finite family of skeletons.
private theorem alpha_sum_extend (m n : ℕ) (hmn : m ≤ n) :
    alpha m n =
      ∑ t ∈ range (n + 1), ∑ K ∈ compressedSkeletons n t, (reciprocalTerm m t K).coeff n := by
  rw [alpha_sum]
  calc
    _ = ∑ t ∈ range (m + 1), ∑ K ∈ compressedSkeletons n t, (reciprocalTerm m t K).coeff n := by
      apply sum_congr rfl
      intro t ht
      apply sum_subset (compressed_mono hmn)
      intro K hK hnK
      obtain ⟨hsk, hp, ha⟩ := compressed_properties hK
      have hlt : m < K.card := by
        by_contra hh
        exact hnK (mem_filter.mpr ⟨(mem_skeletons m K).mpr ⟨hsk, by omega⟩, ha⟩)
      rw [reciprocalTerm_zero hlt, coeff_zero]
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro t ht ht'
      apply sum_eq_zero
      intro K hK
      have hh := compressed_axes_le hK
      have hlt : m < K.card := by
        have hmt : m + 1 ≤ t := by simpa [mem_range] using ht'
        omega
      rw [reciprocalTerm_zero hlt, coeff_zero]

private theorem nonempty_cancels (n t : ℕ) (K : Finset (Multiset (Fin t)))
    (hK : K ∈ compressedSkeletons n t) (hne : K.Nonempty) :
    (fwdDiff 1)^[n] (fun m => (reciprocalTerm m t K).coeff n) 0 = 0 := by
  obtain ⟨hsk, hp, ha⟩ := compressed_properties hK
  have ht : t < K.card := by
    simpa [ha] using activeAxes_lt_card K hsk hne
  let s := 2 * K.card - t
  by_cases hs : s ≤ n
  · let d := n - s
    let b := (forcedQuadratics K).card
    let P := (descPochhammer ℚ t).reflect t
    have he : (fun m => (reciprocalTerm m t K).coeff n) =
        ∑ ij ∈ antidiagonal d,
          ((2 ^ K.card / (t.factorial : ℚ)) * P.coeff ij.1) •
            (fun m : ℕ => (m.descFactorial K.card : ℚ) * deficit b ij.2 (m - K.card)) := by
      funext m
      change ((C (2 ^ K.card * (m.descFactorial K.card : ℚ) / t.factorial) *
        (P * reciprocalProduct b (m - K.card))) * X ^ s).coeff n = _
      rw [coeff_mul_X_pow', ite_eq_left hs, coeff_C_mul, coeff_mul]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_sum]
      apply sum_congr rfl
      intro ij hij
      change (2 ^ K.card * (m.descFactorial K.card : ℚ) / t.factorial) *
        (P.coeff ij.1 * deficit b ij.2 (m - K.card)) = _
      ring
    rw [he, fwdDiff_iter_finsetSum]
    simp only [fwdDiff_iter_const_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply sum_eq_zero
    intro ij hij
    have hh := mem_antidiagonal.mp hij
    rw [shifted_deficit_diff_zero b ij.2 K.card n (by dsimp [s, d] at hh hs; omega), mul_zero]
  · have he : (fun m => (reciprocalTerm m t K).coeff n) = (0 : ℕ → ℚ) := by
      funext m
      simp [reciprocalTerm, coeff_mul_X_pow', show ¬ 2 * K.card - t ≤ n from hs]
    rw [he, fwdDiff_iter_eq_sum_shift]
    simp

private theorem compressed_zero (m : ℕ) :
    compressedSkeletons m 0 = {∅} := by
  ext K
  simp only [mem_singleton]
  constructor
  · intro hK
    have hsk := (compressed_properties hK).1
    by_contra h
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr h
    have hxpos : 0 < x.card := by have := (hsk.1 x hx).1; omega
    obtain ⟨i, _⟩ := Multiset.card_pos_iff_exists_mem.mp hxpos
    exact Fin.elim0 i
  · rintro rfl
    exact mem_filter.mpr ⟨(mem_skeletons m _).mpr
      ⟨⟨by simp [IsExtraIdeal], by simp [skeleton]⟩, by simp⟩, by simp [activeAxes]⟩

private theorem compressed_nonempty {m t : ℕ} {K : Finset (Multiset (Fin (t + 1)))}
    (hK : K ∈ compressedSkeletons m (t + 1)) : K.Nonempty := by
  by_contra h
  have hh := (compressed_properties hK).2.2
  rw [not_nonempty_iff_eq_empty.mp h] at hh
  have hm : (0 : Fin (t + 1)) ∈ activeAxes (∅ : Finset (Multiset (Fin (t + 1)))) := by
    rw [hh]
    exact mem_univ _
  simp [activeAxes] at hm

private theorem reciprocal_empty (m : ℕ) :
    reciprocalTerm m 0 (∅ : Finset (Multiset (Fin 0))) = reciprocalProduct 0 m := by
  simp [reciprocalTerm, forcedQuadratics]

/-- The literal beta first column from equation (3.4), for all n including zero. -/
noncomputable def beta (n : ℕ) : ℚ :=
  ∑ m ∈ range (n + 1), (-1 : ℚ) ^ (m + n) * (n.choose m : ℚ) * alpha m n

private theorem alternating_difference (f : ℕ → ℚ) (n : ℕ) :
    (fwdDiff 1)^[n] f 0 =
      ∑ m ∈ range (n + 1), (-1 : ℚ) ^ (m + n) * (n.choose m : ℚ) * f m := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply sum_congr rfl
  intro m hm
  have hmn : m ≤ n := by have := mem_range.mp hm; omega
  have he : m + n = n - m + 2 * m := by omega
  rw [he, pow_add, pow_mul]
  norm_num

private theorem beta_eq_topDifference (n : ℕ) : beta n = topDifference 0 n := by
  let f : ℕ → ℚ := fun m =>
    ∑ t ∈ range (n + 1), ∑ K ∈ compressedSkeletons n t, (reciprocalTerm m t K).coeff n
  have hbeta : beta n = (fwdDiff 1)^[n] f 0 := by
    rw [beta, alternating_difference]
    apply sum_congr rfl
    intro m hm
    rw [alpha_sum_extend m n (by have := mem_range.mp hm; omega)]
  rw [hbeta]
  have hf : f = ∑ t ∈ range (n + 1), ∑ K ∈ compressedSkeletons n t,
      (fun m => (reciprocalTerm m t K).coeff n) := by
    funext m
    simp [f, Finset.sum_apply]
  rw [hf, fwdDiff_iter_finsetSum]
  simp only [fwdDiff_iter_finsetSum, Finset.sum_apply]
  rw [sum_range_succ']
  have hz : (∑ t ∈ range n, ∑ K ∈ compressedSkeletons n (t + 1),
      (fwdDiff 1)^[n] (fun m => (reciprocalTerm m (t + 1) K).coeff n) 0) = 0 := by
    apply sum_eq_zero
    intro t ht
    apply sum_eq_zero
    intro K hK
    exact nonempty_cancels n (t + 1) K hK (compressed_nonempty hK)
  rw [hz, zero_add, compressed_zero, sum_singleton]
  simp only [reciprocal_empty]
  rfl

/-- The physicists' recurrence holds for the actual beta column, including
    both starting values. -/
theorem beta_recurrence :
    beta 0 = 1 ∧ beta 1 = 1 ∧
      ∀ n : ℕ, beta (n + 2) = beta (n + 1) - 2 * (n + 1 : ℕ) * beta n := by
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [beta_eq_topDifference, topDifference_hermite]
    norm_num [physicistsHermite, eval_finsetSum, Finset.sum_range_succ]
  · rw [beta_eq_topDifference, topDifference_hermite]
    norm_num [physicistsHermite, eval_finsetSum, Finset.sum_range_succ]
  · simp only [beta_eq_topDifference, topDifference_step]

/-- The first column is exactly the physicists' Hermite polynomial evaluated
    at one half (Govindarajan, arXiv:1203.4419v1, Conjecture 3.3). -/
theorem result (n : ℕ) : beta n = (physicistsHermite n).eval (1 / 2) := by
  rw [beta_eq_topDifference, topDifference_hermite]

private theorem idealCount_zero_axes (m : ℕ) (hm : 0 < m) : idealCount 0 m = 0 := by
  rw [labelledCount_formula, sum_range_succ']
  have hz : (∑ t ∈ range m, (0 : ℕ).choose (t + 1) *
      ∑ K ∈ compressedSkeletons m (t + 1),
        ((0 + 1).choose 2 - (forcedQuadratics K).card).choose (m - K.card)) = 0 := by simp
  rw [hz, zero_add, compressed_zero, sum_singleton]
  simp [forcedQuadratics, Nat.choose_eq_zero_of_lt hm]

/-- The three boundary conventions in (3.1). -/
theorem alpha_boundaries (m : ℕ) :
    alpha m 0 = 1 ∧ (∀ z > 2 * m, alpha m z = 0) ∧ (0 < m → alpha m (2*m) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [alpha_sum, sum_range_succ']
    have hz : (∑ t ∈ range m, ∑ K ∈ compressedSkeletons m (t + 1),
        (reciprocalTerm m (t + 1) K).coeff 0) = 0 := by
      apply sum_eq_zero
      intro t ht
      apply sum_eq_zero
      intro K hK
      have hlt : t + 1 < K.card := by
        simpa [(compressed_properties hK).2.2] using
          activeAxes_lt_card K (compressed_properties hK).1 (compressed_nonempty hK)
      have hs : 0 < 2 * K.card - (t + 1) := by omega
      rw [reciprocalTerm, coeff_mul_X_pow', ite_eq_right (by omega : ¬ 2 * K.card - (t + 1) ≤ 0)]
    rw [hz, zero_add, compressed_zero, sum_singleton, reciprocal_empty]
    exact deficit_zero 0 m
  · intro z hz
    simp [alpha, show ¬ z ≤ 2*m by omega]
  · intro hm
    simp only [alpha, le_refl, ite_true, Nat.sub_self]
    have he := rowPolynomial_eval m 0
    simp [idealCount_zero_axes m hm] at he
    simpa [Polynomial.coeff_zero_eq_eval_zero] using he

end D5.S3.Combinatorics.MeeussenHermite
