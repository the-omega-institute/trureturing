/- GID: D5/S3/Quantum/PureState/TrineDesignatedSuccess
   generality: G
   mirror-B: D5/B/S3/Quantum/PureState/TrineDesignatedSuccess
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp designated-label success and the attaining Gram pair for heralded trine cloning. -/

import D5.S3.Quantum.PureState.TrineHeraldedCloning
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

namespace D5.S3.Quantum.PureState.TrineDesignatedSuccess

open Matrix D5.S3.Quantum.PureState.TrineHeraldedCloning
open scoped ComplexOrder

noncomputable section

private def phaseConjugate (z : Fin 3 → ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal z * M * (diagonal z)ᴴ

private theorem phaseConjugate_entry (z : Fin 3 → ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ)
    (i k : Fin 3) : phaseConjugate z M i k = z i * M i k * star (z k) := by
  simp [phaseConjugate, diagonal_mul, mul_diagonal, diagonal_conjTranspose, Pi.star_apply]

private theorem phaseConjugate_inverse (z : Fin 3 → ℂ) (hz : ∀ i, z i * star (z i) = 1)
    (M : Matrix (Fin 3) (Fin 3) ℂ) : phaseConjugate (star z) (phaseConjugate z M) = M := by
  ext i k
  simp only [phaseConjugate_entry, Pi.star_apply, star_star]
  calc
    _ = (z i * star (z i)) * M i k * (z k * star (z k)) := by ring
    _ = _ := by rw [hz, hz, one_mul, mul_one]

private theorem phaseConjugate_psd (z : Fin 3 → ℂ) (hz : ∀ i, z i * star (z i) = 1)
    (M : Matrix (Fin 3) (Fin 3) ℂ) : (phaseConjugate z M).PosSemidef ↔ M.PosSemidef := by
  constructor
  · intro h
    rw [← phaseConjugate_inverse z hz M]
    exact h.mul_mul_conjTranspose_same (diagonal (star z))
  · exact fun h => h.mul_mul_conjTranspose_same (diagonal z)

/-- Conjugate by the diagonal phase matrix with entries ωʲ and swap the designated label
with coordinate zero. The same transformation acts on the success and failure Grams. -/
def designatedGauge (ω : ℂ) (j : Fin 3) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let D := diagonal (fun i : Fin 3 => ω ^ i.val)
  (D * M * Dᴴ).submatrix (Equiv.swap 0 j) (Equiv.swap 0 j)

private theorem designatedGauge_psd (ω : ℂ) (hw : IsPrimitiveRoot ω 3) (j : Fin 3)
    (M : Matrix (Fin 3) (Fin 3) ℂ) : (designatedGauge ω j M).PosSemidef ↔ M.PosSemidef :=
  (posSemidef_submatrix_equiv (Equiv.swap 0 j)).trans (phaseConjugate_psd _ (phase_unit ω hw) M)

private theorem phaseConjugate_diag (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) :
    phaseConjugate (fun k => ω ^ k.val) M i i = M i i := by
  rw [phaseConjugate_entry, mul_comm _ (M i i), mul_assoc, phase_unit ω hw i, mul_one]

private theorem designatedGauge_zero (ω : ℂ) (hw : IsPrimitiveRoot ω 3) (j : Fin 3)
    (M : Matrix (Fin 3) (Fin 3) ℂ) : designatedGauge ω j M 0 0 = M j j := by
  change phaseConjugate (fun i => ω ^ i.val) M (Equiv.swap 0 j 0) (Equiv.swap 0 j 0) = M j j
  rw [Equiv.swap_apply_left, phaseConjugate_diag ω hw]

private theorem outerGram_entry (x : Fin 3 → ℂ) (i k : Fin 3) :
    outerGram x i k = x i * star (x k) := rfl

private def flatResidual (S : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (3 / 4 : ℂ) • 1 + (1 / 4 : ℂ) • outerGram (fun _ => 1) -
    (9 / 8 : ℂ) • diagonal S.diag + (1 / 8 : ℂ) • S

private theorem phaseConjugate_residual (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (S : Matrix (Fin 3) (Fin 3) ℂ) :
    phaseConjugate (fun i => ω ^ i.val) (gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) =
      flatResidual (phaseConjugate (fun i => ω ^ i.val) S) := by
  ext i k
  rw [trine_residual_formula ω hw]
  by_cases hik : i = k
  · subst k
    rw [phaseConjugate_diag ω hw]
    simp only [flatResidual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      one_apply_eq, outerGram_entry, star_one, mul_one,
      diagonal_apply_eq, diag_apply, phaseConjugate_diag ω hw]
    have hm : trineMode ω i * star (trineMode ω i) = _ := mode_entry ω i i
    rw [hm, mul_comm (star (ω ^ i.val)), phase_unit ω hw i]
    ring
  · simp only [flatResidual, phaseConjugate_entry, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, one_apply_ne hik, diagonal_apply_ne _ hik,
      outerGram_entry, star_one, mul_one, mul_zero, zero_add, sub_zero]
    have hm : trineMode ω i * star (trineMode ω k) = _ := mode_entry ω i k
    rw [hm]
    calc
      _ = (1 / 4 : ℂ) * (ω ^ i.val * star (ω ^ i.val)) *
          (ω ^ k.val * star (ω ^ k.val)) + (1 / 8 : ℂ) * (ω ^ i.val * S i k * star (ω ^ k.val)) := by
        ring
      _ = _ := by rw [phase_unit ω hw i, phase_unit ω hw k, mul_one, mul_one]

private theorem designatedGauge_residual (ω : ℂ) (hw : IsPrimitiveRoot ω 3) (j : Fin 3)
    (S : Matrix (Fin 3) (Fin 3) ℂ) :
    designatedGauge ω j (gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) =
      flatResidual (designatedGauge ω j S) := by
  let σ := Equiv.swap (0 : Fin 3) j
  change (phaseConjugate (fun i => ω ^ i.val) (gramResidual _ _ S 1)).submatrix σ σ =
    flatResidual ((phaseConjugate (fun i => ω ^ i.val) S).submatrix σ σ)
  rw [phaseConjugate_residual ω hw]
  ext i k
  simp [flatResidual, submatrix_apply, one_apply, diagonal_apply, outerGram, vecMulVec_apply]

private def v : Fin 3 → ℂ := ![5, -1, -1]
private def a : Fin 3 → ℂ := ![10, 7, 7]
private def d : Fin 3 → ℂ := ![0, 1, -1]

/-- The exact slack identity holds for every complex success matrix in the phase gauge. -/
private theorem flat_gap (S : Matrix (Fin 3) (Fin 3) ℂ) :
    2700 * (14 / 15 - S 0 0) =
      112 * (star v ⬝ᵥ flatResidual S *ᵥ v) +
        (star a ⬝ᵥ S *ᵥ a) + 63 * (star d ⬝ᵥ S *ᵥ d) := by
  norm_num [v, a, d, flatResidual, dotProduct, mulVec, Fin.sum_univ_three,
    one_apply, diagonal_apply, outerGram_entry, map_ofNat]
  ring

private theorem flat_gap_nonneg (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : S.PosSemidef)
    (hR : (flatResidual S).PosSemidef) :
    0 ≤ (star v ⬝ᵥ flatResidual S *ᵥ v).re ∧
    0 ≤ (star a ⬝ᵥ S *ᵥ a).re ∧ 0 ≤ (star d ⬝ᵥ S *ᵥ d).re :=
  ⟨(Complex.nonneg_iff.mp (hR.dotProduct_mulVec_nonneg v)).1,
    (Complex.nonneg_iff.mp (hS.dotProduct_mulVec_nonneg a)).1,
    (Complex.nonneg_iff.mp (hS.dotProduct_mulVec_nonneg d)).1⟩

private theorem flat_gap_re (S : Matrix (Fin 3) (Fin 3) ℂ) :
    2700 * (14 / 15 - (S 0 0).re) =
      112 * (star v ⬝ᵥ flatResidual S *ᵥ v).re +
        (star a ⬝ᵥ S *ᵥ a).re + 63 * (star d ⬝ᵥ S *ᵥ d).re := by
  simpa [Complex.mul_re, Complex.div_re, Complex.div_im] using congrArg Complex.re (flat_gap S)

private theorem flat_bound (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : S.PosSemidef)
    (hR : (flatResidual S).PosSemidef) : (S 0 0).re ≤ 14 / 15 := by
  obtain ⟨hv, ha, hd⟩ := flat_gap_nonneg S hS hR
  linarith [flat_gap_re S]

private theorem flat_success_of_equality (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : S.PosSemidef)
    (hR : (flatResidual S).PosSemidef) (hp : (S 0 0).re = 14 / 15) :
    S = (2 / 105 : ℂ) • outerGram ![7, -5, -5] := by
  obtain ⟨hv, ha, hd⟩ := flat_gap_nonneg S hS hR
  have hgap := flat_gap_re S
  have quadratic_zero {x : Fin 3 → ℂ} (hx : (star x ⬝ᵥ S *ᵥ x).re = 0) : S *ᵥ x = 0 :=
    hS.dotProduct_mulVec_zero_iff.mp
      (Complex.ext hx (Complex.nonneg_iff.mp (hS.dotProduct_mulVec_nonneg x)).2.symm)
  have hak := quadratic_zero (x := a) (by linarith)
  have hdk := quadratic_zero (x := d) (by linarith)
  have column_relations (i : Fin 3) :
      S i 1 = -(5 / 7 : ℂ) * S i 0 ∧ S i 2 = -(5 / 7 : ℂ) * S i 0 := by
    have ha' := congrFun hak i
    have hd' := congrFun hdk i
    simp [a, mulVec, dotProduct, Fin.sum_univ_three] at ha'
    simp [d, mulVec, dotProduct, Fin.sum_univ_three] at hd'
    constructor
    · linear_combination (1 / 14 : ℂ) * ha' + (1 / 2 : ℂ) * hd'
    · linear_combination (1 / 14 : ℂ) * ha' - (1 / 2 : ℂ) * hd'
  have h00 : S 0 0 = 14 / 15 := by
    apply Complex.ext
    · simpa [Complex.div_re, Complex.div_im] using hp
    · simpa [Complex.div_re, Complex.div_im] using (Complex.nonneg_iff.mp (hS.diag_nonneg (i := 0))).2.symm
  have row_relations : S 1 0 = -(5 / 7 : ℂ) * S 0 0 ∧
      S 2 0 = -(5 / 7 : ℂ) * S 0 0 := by
    constructor
    · rw [← hS.isHermitian.apply 1 0, (column_relations 0).1, h00]
      norm_num
    · rw [← hS.isHermitian.apply 2 0, (column_relations 0).2, h00]
      norm_num
  ext i k
  simp only [Matrix.smul_apply, smul_eq_mul, outerGram_entry]
  fin_cases k <;> fin_cases i <;>
    norm_num [column_relations, row_relations, h00, star_ofNat]

private theorem flat_attaining_residual :
    flatResidual ((2 / 105 : ℂ) • outerGram ![7, -5, -5]) =
      (1 / 60 : ℂ) • outerGram ![2, 5, 5] + (3 / 28 : ℂ) • outerGram ![0, 1, -1] := by
  ext i k
  simp only [flatResidual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    outerGram_entry]
  fin_cases i <;> fin_cases k <;>
    norm_num [one_apply, diagonal_apply, Matrix.smul_apply, smul_eq_mul, outerGram_entry, star_ofNat]

private theorem flat_attaining_psd (t : ℂ) (ht : 0 ≤ t) (x : Fin 3 → ℂ) :
    (t • outerGram x).PosSemidef :=
  (posSemidef_vecMulVec_self_star x).smul ht

private theorem phaseConjugate_rank_le (z : Fin 3 → ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (phaseConjugate z M).rank ≤ M.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private theorem designatedGauge_rank (ω : ℂ) (hw : IsPrimitiveRoot ω 3) (j : Fin 3)
    (M : Matrix (Fin 3) (Fin 3) ℂ) : (designatedGauge ω j M).rank = M.rank := by
  let z := fun i : Fin 3 => ω ^ i.val
  let σ := Equiv.swap (0 : Fin 3) j
  change ((phaseConjugate z M).submatrix σ σ).rank = M.rank
  rw [rank_submatrix]
  refine le_antisymm (phaseConjugate_rank_le z M) ?_
  have h := phaseConjugate_rank_le (star z) (phaseConjugate z M)
  rwa [phaseConjugate_inverse z (phase_unit ω hw)] at h

private theorem rank_conjugation (P M : Matrix (Fin 3) (Fin 3) ℂ) (hP : P.det ≠ 0) :
    (P * M * Pᴴ).rank = M.rank := by
  rw [rank_mul_eq_left_of_det_ne_zero, rank_mul_eq_right_of_det_ne_zero P M hP]
  simpa [det_conjTranspose] using hP

private theorem flat_success_rank :
    ((2 / 105 : ℂ) • outerGram ![7, -5, -5]).rank = 1 := by
  let P : Matrix (Fin 3) (Fin 3) ℂ := !![7, 0, 0; -5, 1, 0; -5, 0, 1]
  let t : Fin 3 → ℂ := ![2 / 105, 0, 0]
  have hP : P.det ≠ 0 := by norm_num [P, det_fin_three]
  have h : (2 / 105 : ℂ) • outerGram ![7, -5, -5] = P * diagonal t * Pᴴ := by
    ext i k
    simp only [Matrix.smul_apply, smul_eq_mul, outerGram_entry, Matrix.mul_apply,
      conjTranspose_apply]
    fin_cases i <;> fin_cases k <;> norm_num [P, t, Fin.sum_univ_three, star_ofNat, map_ofNat]
  rw [h, rank_conjugation P _ hP, rank_diagonal, Fintype.card_subtype, Finset.card_filter]
  norm_num [t, Fin.sum_univ_three]

private theorem flat_failure_rank :
    ((1 / 60 : ℂ) • outerGram ![2, 5, 5] + (3 / 28 : ℂ) • outerGram ![0, 1, -1]).rank = 2 := by
  let P : Matrix (Fin 3) (Fin 3) ℂ := !![2, 0, 5; 5, 1, -1; 5, -1, -1]
  let t : Fin 3 → ℂ := ![1 / 60, 3 / 28, 0]
  have hP : P.det ≠ 0 := by norm_num [P, det_fin_three]
  have h : (1 / 60 : ℂ) • outerGram ![2, 5, 5] + (3 / 28 : ℂ) • outerGram ![0, 1, -1] =
      P * diagonal t * Pᴴ := by
    ext i k
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outerGram_entry, Matrix.mul_apply,
      conjTranspose_apply]
    fin_cases i <;> fin_cases k <;> norm_num [P, t, Fin.sum_univ_three, star_ofNat, map_ofNat]
  rw [h, rank_conjugation P _ hP, rank_diagonal, Fintype.card_subtype, Finset.card_filter]
  norm_num [t, Fin.sum_univ_three]

/-- For a primitive cube root and any designated label, every feasible complex success Gram
has designated success probability at most 14/15. -/
theorem designated_success_bound (ω : ℂ) (hw : IsPrimitiveRoot ω 3) (j : Fin 3)
    (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : S.PosSemidef)
    (hR : (gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1).PosSemidef) :
    (S j j).re ≤ 14 / 15 := by
  rw [← designatedGauge_zero ω hw j S]
  apply flat_bound _ ((designatedGauge_psd ω hw j S).mpr hS)
  rw [← designatedGauge_residual ω hw j S]
  exact (designatedGauge_psd ω hw j _).mpr hR

/-- The feasible pairs attaining 14/15 are characterized by their exact success and failure
Grams in the designated phase gauge. -/
theorem designated_success_eq_iff (ω : ℂ) (hw : IsPrimitiveRoot ω 3) (j : Fin 3)
    (S : Matrix (Fin 3) (Fin 3) ℂ) :
    let R := gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1
    (S.PosSemidef ∧ R.PosSemidef ∧ (S j j).re = 14 / 15) ↔
      designatedGauge ω j S = (2 / 105 : ℂ) • outerGram ![7, -5, -5] ∧
      designatedGauge ω j R =
        (1 / 60 : ℂ) • outerGram ![2, 5, 5] + (3 / 28 : ℂ) • outerGram ![0, 1, -1] ∧
      S.rank = 1 ∧ R.rank = 2 := by
  dsimp only
  rw [← designatedGauge_psd ω hw j S, ← designatedGauge_psd ω hw j (gramResidual _ _ S 1),
    ← designatedGauge_rank ω hw j S, ← designatedGauge_rank ω hw j (gramResidual _ _ S 1),
    designatedGauge_residual ω hw, ← designatedGauge_zero ω hw j S]
  constructor
  · rintro ⟨hS, hR, hp⟩
    have he := flat_success_of_equality _ hS hR hp
    have hf := he ▸ flat_attaining_residual
    exact ⟨he, hf, he ▸ flat_success_rank, hf ▸ flat_failure_rank⟩
  · rintro ⟨hS, hR, _, _⟩
    rw [hR, hS]
    refine ⟨flat_attaining_psd _ (by norm_num [Complex.nonneg_iff]) _,
      (flat_attaining_psd _ (by norm_num [Complex.nonneg_iff]) _).add
        (flat_attaining_psd _ (by norm_num [Complex.nonneg_iff]) _), ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, outerGram_entry, cons_val_zero, star_ofNat]
    norm_num [Complex.mul_re, Complex.div_re, Complex.div_im]

end

end D5.S3.Quantum.PureState.TrineDesignatedSuccess
