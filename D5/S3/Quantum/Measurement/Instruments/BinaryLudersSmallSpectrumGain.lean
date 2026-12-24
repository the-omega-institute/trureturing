/- GID: D5/S3/Quantum/Measurement/Instruments/BinaryLudersSmallSpectrumGain
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Instruments/BinaryLudersSmallSpectrumGain
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: []
   utility: none
   digest: Two and three known binary Lüders spectral values give closed inverse gain formulas. -/

import D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain

open Finset Matrix BinaryLudersCountRecovery
open D5.S3.TotalVariation.Pinsker (totalVariation)

private theorem distance_symm {n : ℕ} (nodes : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    inverseColumnDistance nodes i j = inverseColumnDistance nodes j i := by
  simp only [inverseColumnDistance, totalVariation, abs_sub_comm]

private theorem distance_self {n : ℕ} (nodes : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    inverseColumnDistance nodes i i = 0 := by
  simp [inverseColumnDistance, totalVariation]

/-- With two distinct values, the gain at one observation is the reciprocal spectral gap. -/
theorem two_value_gain {a b : ℝ} (hab : a < b) :
    inverseGain ![a, b] = 1 / (b - a) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    !![b / (b-a), (b-1) / (b-a); -a / (b-a), (1-a) / (b-a)]
  have hd : 0 < b - a := sub_pos.mpr hab
  have hC : (countMatrix 1 ![a, b])⁻¹ = C := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [C, countMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      field_simp <;> ring
  have h01 : inverseColumnDistance ![a, b] 0 1 = 1 / (b - a) := by
    simp [inverseColumnDistance, hC, C, totalVariation, Fin.sum_univ_two, ← sub_div,
      abs_div, abs_of_pos hd]
    ring_nf
    norm_num
    ring
  unfold inverseGain
  apply le_antisymm
  · apply sup'_le
    rintro ⟨i, j⟩ _
    fin_cases i <;> fin_cases j
    · rw [distance_self]; positivity
    · exact h01.le
    · rw [distance_symm]; exact h01.le
    · rw [distance_self]; positivity
  · exact h01.symm.le.trans (le_sup' (fun ij : Fin 2 × Fin 2 =>
      inverseColumnDistance ![a, b] ij.1 ij.2) (mem_univ ((0, 1) : Fin 2 × Fin 2)))

private def inverseRow (u v d : ℝ) : Fin 3 → ℝ :=
  ![u * v / d, -((u + v) / 2 - u * v) / d, (1-u) * (1-v) / d]

private theorem row_signs {u v d : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d) :
    0 ≤ inverseRow u v d 0 ∧ inverseRow u v d 1 ≤ 0 ∧ 0 ≤ inverseRow u v d 2 := by
  have hm : 0 ≤ (u + v) / 2 - u * v := by
    nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hv.2), mul_nonneg hv.1 (sub_nonneg.mpr hu.2)]
  exact ⟨div_nonneg (mul_nonneg hu.1 hv.1) hd.le,
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) hd.le,
    div_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2)) hd.le⟩

private theorem row_adjacent {u v d : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d) :
    |inverseRow u v d 0 - inverseRow u v d 1| = (u + v) / (2*d) ∧
    |inverseRow u v d 1 - inverseRow u v d 2| = (2-u-v) / (2*d) := by
  obtain ⟨h0, h1, h2⟩ := row_signs hu hv hd
  rw [abs_of_nonneg (sub_nonneg.mpr (h1.trans h0)),
    abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
  constructor <;> simp [inverseRow] <;> field_simp <;> ring

set_option maxHeartbeats 800000 in
/-- For three ordered nodes, the extremal inverse column pair is adjacent. The two adjacent
distances give the closed gain, with the larger selected by the sum of the extreme nodes. -/
theorem three_value_gain {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 1) :
    inverseColumnDistance ![a, b, c] 0 1 = (a+c) / (2*(b-a)*(c-b)) ∧
    inverseColumnDistance ![a, b, c] 1 2 = (2-a-c) / (2*(b-a)*(c-b)) ∧
    inverseGain ![a, b, c] = (1 + |a+c-1|) / (2*(b-a)*(c-b)) := by
  let x := b-a
  let y := c-b
  have hx : 0 < x := sub_pos.mpr hab
  have hy : 0 < y := sub_pos.mpr hbc
  have hxy : 0 < x+y := add_pos hx hy
  have hxd : (c-a) = x+y := by dsimp [x, y]; ring
  have ha' : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have hb' : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc' : c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hc⟩
  let C : Matrix (Fin 3) (Fin 3) ℝ :=
    of ![inverseRow b c (x*(x+y)), -inverseRow a c (x*y), inverseRow a b ((x+y)*y)]
  have hC : (countMatrix 2 ![a, b, c])⁻¹ = C := by
    apply Matrix.inv_eq_left_inv
    have hac : 0 < c-a := sub_pos.mpr (hab.trans hbc)
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [C, countMatrix, inverseRow, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.one_apply, Pi.neg_apply, ← hxd, x, y] <;>
      field_simp [hx.ne', hy.ne', hac.ne'] <;> ring
  obtain ⟨l0, l1⟩ := row_adjacent hb' hc' (mul_pos hx hxy)
  obtain ⟨m0, m1⟩ := row_adjacent ha' hc' (mul_pos hx hy)
  obtain ⟨r0, r1⟩ := row_adjacent ha' hb' (mul_pos hxy hy)
  have value (i j : Fin 3) : inverseColumnDistance ![a, b, c] i j =
      (|inverseRow b c (x*(x+y)) i - inverseRow b c (x*(x+y)) j| +
       |inverseRow a c (x*y) i - inverseRow a c (x*y) j| +
       |inverseRow a b ((x+y)*y) i - inverseRow a b ((x+y)*y) j|) / 2 := by
    rw [inverseColumnDistance, hC]
    have h (u v : ℝ) : |-u + v| = |u - v| := by
      rw [show -u + v = v - u by ring, abs_sub_comm]
    simp [C, totalVariation, Fin.sum_univ_three, h]
    ring
  have h01 : inverseColumnDistance ![a, b, c] 0 1 = (a+c)/(2*x*y) := by
    rw [value, l0, m0, r0]
    field_simp [hx.ne', hy.ne', hxy.ne']
    dsimp [x, y]
    ring
  have h12 : inverseColumnDistance ![a, b, c] 1 2 = (2-a-c)/(2*x*y) := by
    rw [value, l1, m1, r1]
    field_simp [hx.ne', hy.ne', hxy.ne']
    dsimp [x, y]
    ring
  let A := (1 + |a+c-1|)/(2*x*y)
  have hden : 0 < 2*x*y := by positivity
  have hmax : A = max ((a+c)/(2*x*y)) ((2-a-c)/(2*x*y)) := by
    dsimp [A]
    by_cases h : 0 ≤ a+c-1
    · rw [abs_of_nonneg h, max_eq_left ((div_le_div_iff_of_pos_right hden).mpr (by linarith))]
      ring
    · have h' := le_of_not_ge h
      rw [abs_of_nonpos h', max_eq_right ((div_le_div_iff_of_pos_right hden).mpr (by linarith))]
      ring
  have h02 : inverseColumnDistance ![a, b, c] 0 2 ≤ A := by
    obtain ⟨ha0, _, ha2⟩ := row_signs hb' hc' (mul_pos hx hxy)
    obtain ⟨hb0, _, hb2⟩ := row_signs ha' hc' (mul_pos hx hy)
    obtain ⟨hc0, _, hc2⟩ := row_signs ha' hb' (mul_pos hxy hy)
    rw [value]
    have bound (u v d : ℝ) (h0 : 0 ≤ inverseRow u v d 0)
        (h2 : 0 ≤ inverseRow u v d 2) :
        |inverseRow u v d 0 - inverseRow u v d 2| ≤ inverseRow u v d 0 + inverseRow u v d 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hs := add_le_add (add_le_add (bound b c _ ha0 ha2) (bound a c _ hb0 hb2))
      (bound a b _ hc0 hc2)
    have hsum :
        (inverseRow b c (x*(x+y)) 0 + inverseRow b c (x*(x+y)) 2 +
         (inverseRow a c (x*y) 0 + inverseRow a c (x*y) 2) +
         (inverseRow a b ((x+y)*y) 0 + inverseRow a b ((x+y)*y) 2)) / 2 =
          (2 - 2*(a+c) + 2*(a*c + b*(a+c-b)))/(2*x*y) := by
      simp [inverseRow]
      field_simp [hx.ne', hy.ne', hxy.ne']
      dsimp [x, y]
      ring
    refine ((div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mpr hs).trans ?_
    rw [hsum, hmax]
    by_cases h : a+c ≤ 1
    · apply le_trans ?_ (le_max_right _ _)
      apply (div_le_div_iff_of_pos_right hden).mpr
      have hnon : 0 ≤ a+c := add_nonneg ha hc'.1
      nlinarith [sq_nonneg (a-c), sq_nonneg (2*b-a-c), mul_nonneg hnon (sub_nonneg.mpr h)]
    · apply le_trans ?_ (le_max_left _ _)
      apply (div_le_div_iff_of_pos_right hden).mpr
      have hnon : 0 ≤ 2-a-c := by linarith [ha'.2]
      have hup : 2-a-c ≤ 1 := by linarith [lt_of_not_ge h]
      nlinarith [sq_nonneg (a-c), sq_nonneg (2*b-a-c), mul_nonneg hnon (sub_nonneg.mpr hup)]
  refine ⟨h01, h12, ?_⟩
  have hb01 : inverseColumnDistance ![a, b, c] 0 1 ≤ A := h01 ▸ hmax.symm ▸ le_max_left _ _
  have hb12 : inverseColumnDistance ![a, b, c] 1 2 ≤ A := h12 ▸ hmax.symm ▸ le_max_right _ _
  have hnon : 0 ≤ A := by dsimp [A]; positivity
  unfold inverseGain
  apply le_antisymm
  · apply sup'_le
    rintro ⟨i, j⟩ _
    fin_cases i <;> fin_cases j
    · rw [distance_self]; exact hnon
    · exact hb01
    · exact h02
    · rw [distance_symm]; exact hb01
    · rw [distance_self]; exact hnon
    · exact hb12
    · rw [distance_symm]; exact h02
    · rw [distance_symm]; exact hb12
    · rw [distance_self]; exact hnon
  · change A ≤ _
    rw [hmax, max_le_iff, ← h01, ← h12]
    exact ⟨le_sup' (fun ij : Fin 3 × Fin 3 =>
      inverseColumnDistance ![a,b,c] ij.1 ij.2) (mem_univ ((0,1) : Fin 3 × Fin 3)),
      le_sup' (fun ij : Fin 3 × Fin 3 =>
      inverseColumnDistance ![a,b,c] ij.1 ij.2) (mem_univ ((1,2) : Fin 3 × Fin 3))⟩

#print axioms two_value_gain
#print axioms three_value_gain

end D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain
