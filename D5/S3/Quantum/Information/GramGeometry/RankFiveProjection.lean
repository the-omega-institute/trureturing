/- GID: D5/S3/Quantum/Information/GramGeometry/RankFiveProjection
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RankFiveProjection
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: The attained rank-five projection maximum for real five-by-five flat product densities. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveExactPrefix
import D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix Finset Unitary
open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)

namespace D5.S3.Quantum.Information.GramGeometry.RankFiveProjection

private abbrev Joint := Fin 5 × Fin 5
private abbrev Gram := Matrix Joint Joint ℝ

private theorem trace_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    (conjStarAlgAut ℝ _ U A).trace = A.trace := by
  rw [conjStarAlgAut_apply, Matrix.trace_mul_cycle, coe_star_mul_self, one_mul]

private theorem trace_eq_rank {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι K} (hidem : P * P = P) : P.trace = (P.rank : K) := by
  have hMap : IsIdempotentElem P.toLin' :=
    (show IsIdempotentElem P from hidem).map
      (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K))
  have htrace := (LinearMap.IsIdempotentElem.isProj_range P.toLin' hMap).trace
  rw [Matrix.trace_toLin'_eq] at htrace
  exact htrace

private theorem diag_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian) (hidem : P * P = P) (i : ι) :
    0 ≤ P i i ∧ P i i ≤ 1 := by
  have hp : P.PosSemidef := by
    simpa only [hP.eq, hidem] using posSemidef_conjTranspose_mul_self P
  have hc : (1 - P).PosSemidef := by
    have heq : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hP.eq]
      calc
        (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
        _ = 1 - P := by rw [hidem]; abel
    rw [← heq]
    exact posSemidef_conjTranspose_mul_self (1 - P)
  exact ⟨hp.diag_nonneg, sub_nonneg.mp (by simpa using hc.diag_nonneg (i := i))⟩

private theorem weighted_prefix_le (l w : Fin 25 → ℝ) (hl : Antitone l)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hsum : ∑ i, w i = 5) :
    ∑ i, w i * l i ≤ ∑ i : Fin 5, l (Fin.castAdd 20 i) := by
  let c := l 4
  have hpoint (i : Fin 5) : w (Fin.castAdd 20 i) * (l (Fin.castAdd 20 i) - c) ≤
      l (Fin.castAdd 20 i) - c :=
    mul_le_of_le_one_left (sub_nonneg.mpr (hl (by exact Nat.le_pred_of_lt i.isLt)))
      (hw _).2
  have htail (i : Fin 20) : w (Fin.natAdd 5 i) * (l (Fin.natAdd 5 i) - c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hw _).1
      (sub_nonpos.mpr (hl (by change 4 ≤ 5 + i.val; omega)))
  calc
    _ = (∑ i, w i * (l i - c)) + 5 * c := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
      ring
    _ ≤ (∑ i : Fin 5, (l (Fin.castAdd 20 i) - c)) + 5 * c := by
      rw [Fin.sum_univ_add (a := 5) (b := 20)]
      gcongr
      exact add_le_of_le_of_nonpos (Finset.sum_le_sum fun i _ => hpoint i)
        (Finset.sum_nonpos fun i _ => htail i)
    _ = _ := by simp [Finset.sum_sub_distrib, nsmul_eq_mul]

private noncomputable def orderedIndex : Fin 25 ≃ Joint :=
  (finCongr (by decide : 25 = Fintype.card Joint)).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))

private theorem eigenvalues_ordered {A : Gram} (hA : A.IsHermitian) (i : Fin 25) :
    hA.eigenvalues (orderedIndex i) = hA.eigenvalues₀ (Fin.cast (by decide) i) := by
  simp [Matrix.IsHermitian.eigenvalues, orderedIndex]

private theorem diagonalize {A : Gram} (hA : A.IsHermitian) :
    conjStarAlgAut ℝ _ (star hA.eigenvectorUnitary) A = diagonal hA.eigenvalues := by
  simpa using hA.conjStarAlgAut_star_eigenvectorUnitary

private theorem raw_pairing_le_prefix {A P : Gram} (hA : A.IsHermitian)
    (hP : P.IsHermitian) (hidem : P * P = P) (hrank : P.rank = 5) :
    (P * A).trace ≤ ∑ i : Fin 5, hA.eigenvalues (orderedIndex (Fin.castAdd 20 i)) := by
  let U := star hA.eigenvectorUnitary
  let F := conjStarAlgAut ℝ Gram U
  let Q := F P
  have hQ : Q.IsHermitian := by
    change star (F P) = F P
    rw [← map_star, show star P = P from hP.eq]
  have hQidem : Q * Q = Q := by
    change F P * F P = F P
    rw [← map_mul, hidem]
  have hQtrace : Q.trace = 5 := by
    rw [show Q.trace = P.trace from trace_conj U P, trace_eq_rank hidem, hrank]
    rfl
  have hpair : (P * A).trace = ∑ i, Q i i * hA.eigenvalues i := by
    rw [← trace_conj U (P * A)]
    change (F (P * A)).trace = _
    rw [map_mul, show F A = diagonal hA.eigenvalues from diagonalize hA]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Q]
  rw [hpair, ← orderedIndex.sum_comp (fun i => Q i i * hA.eigenvalues i)]
  apply weighted_prefix_le
  · intro i j hij
    change hA.eigenvalues (orderedIndex j) ≤ hA.eigenvalues (orderedIndex i)
    rw [eigenvalues_ordered, eigenvalues_ordered]
    exact hA.eigenvalues₀_antitone hij
  · exact fun i => diag_bounds hQ hQidem _
  · rw [orderedIndex.sum_comp (fun i => Q i i)]
    exact hQtrace

private theorem exists_projection_eq_prefix {A : Gram} (hA : A.IsHermitian) :
    ∃ P : Gram, P.IsHermitian ∧ P * P = P ∧ P.rank = 5 ∧
      (P * A).trace = ∑ i : Fin 5, hA.eigenvalues (orderedIndex (Fin.castAdd 20 i)) := by
  let d (i : Joint) : ℝ := if (orderedIndex.symm i).val < 5 then 1 else 0
  let D := diagonal d
  let U := hA.eigenvectorUnitary
  let F := conjStarAlgAut ℝ Gram U
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint d (by rfl)
  have hidem : D * D = D := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => by unfold d; split <;> simp)
  have hsum (f : Joint → ℝ) :
      (∑ i, d i * f i) = ∑ i : Fin 5, f (orderedIndex (Fin.castAdd 20 i)) := by
    rw [← orderedIndex.sum_comp (fun i => d i * f i), Fin.sum_univ_add (a := 5) (b := 20)]
    have hhead (i : Fin 5) : d (orderedIndex (Fin.castAdd 20 i)) = 1 := by
      simp [d]
    have htail (i : Fin 20) : d (orderedIndex (Fin.natAdd 5 i)) = 0 := by
      simp [d]
    simp only [hhead, htail, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
  let P := F D
  have hP : P.IsHermitian := by
    change star (F D) = F D
    rw [← map_star, show star D = D from hD.eq]
  have hPid : P * P = P := by
    change F D * F D = F D
    rw [← map_mul, hidem]
  have htrace : P.trace = 5 := by
    rw [show P.trace = D.trace from trace_conj U D, show D.trace = ∑ i, d i from trace_diagonal d]
    simpa using hsum (fun _ => 1)
  refine ⟨P, hP, hPid, Nat.cast_inj.mp ((trace_eq_rank hPid).symm.trans htrace), ?_⟩
  have hA' : A = F (diagonal hA.eigenvalues) := by simpa [F, U] using hA.spectral_theorem
  calc
    (P * A).trace = (F (D * diagonal hA.eigenvalues)).trace := by
      rw [map_mul, ← hA']
    _ = _ := by
      rw [show (F (D * diagonal hA.eigenvalues)).trace =
        (D * diagonal hA.eigenvalues).trace from trace_conj U _]
      simpa only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, D, diagonal_apply_eq]
        using hsum hA.eigenvalues

open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveExactPrefix
  (raw_product_bounded_five_by_five_prefix_le_nineteen)
open D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
  (sharp_normalized_flat_five_by_five_purity raw_spectrum_of_maximal_flat_purity)

private theorem scale_trace (P B : Gram) :
    (P * ((25 : ℝ) • B)).trace = 25 * (P * B).trace := by
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The maximum of the trace pairing with a rank-five orthogonal projector over real
five-by-five flat product densities is attained and equals 19/25. -/
theorem sharp_normalized_flat_five_by_five_projection :
    IsGreatest {q : ℝ | ∃ B P : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ,
      (B.PosSemidef ∧ B.trace = 1 ∧
        (∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
          (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y)))) ∧
      P.IsHermitian ∧ P * P = P ∧ P.rank = 5 ∧ (P * B).trace = q} ((19 : ℝ) / 25) := by
  constructor
  · obtain ⟨B, hB, htrace, hflat, hpurity⟩ := sharp_normalized_flat_five_by_five_purity.1
    have hRaw := hB.smul (show (0 : ℝ) ≤ 25 by norm_num)
    obtain ⟨P, hP, hidem, hrank, hproj⟩ := exists_projection_eq_prefix hRaw.isHermitian
    have hsum : (∑ i : Fin 5, hRaw.isHermitian.eigenvalues
        (orderedIndex (Fin.castAdd 20 i))) = 19 := by
      simp_rw [eigenvalues_ordered, raw_spectrum_of_maximal_flat_purity B hB hflat hpurity]
      norm_num [Fin.sum_univ_succ, Fin.castAdd]
    rw [hsum, scale_trace] at hproj
    exact ⟨B, P, ⟨hB, htrace, hflat⟩, hP, hidem, hrank, by linarith only [hproj]⟩
  · rintro q ⟨B, P, ⟨hB, _, hflat⟩, hP, hidem, hrank, rfl⟩
    have hRaw := hB.smul (show (0 : ℝ) ≤ 25 by norm_num)
    have hcap (x y : Fin 5 → ℝ) :
        productVector x y ⬝ᵥ (((25 : ℝ) • B) *ᵥ productVector x y) ≤
          (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, hflat x y, smul_eq_mul, ← mul_assoc]
      norm_num
    have hprefix := (raw_product_bounded_five_by_five_prefix_le_nineteen _ hRaw hcap).1
    have hp := raw_pairing_le_prefix hRaw.isHermitian hP hidem hrank
    simp_rw [eigenvalues_ordered] at hp
    rw [scale_trace] at hp
    have hle : 25 * (P * B).trace ≤ 19 := hp.trans hprefix
    linarith only [hle]

end D5.S3.Quantum.Information.GramGeometry.RankFiveProjection
