/- GID: D5/S3/Quantum/Schatten/NikiforovS6/RealReduction
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/RealReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The normalized real matrix supplies every constraint of the finite weight model. -/

import D5.S3.Quantum.Schatten.NikiforovS6.Compression
import D5.S3.Quantum.Schatten.NikiforovS6.FiniteChecker
import D5.S3.Quantum.Schatten.NikiforovS6.Normalization

/-! Real-matrix constraints used by the finite compatibility and separation check. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6

open Matrix
open scoped BigOperators

private theorem cap_from_flat_spectrum {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hSign : IsSignMatrix A)
    {s : ℝ} (hs : 0 < s) (hsq : 6 * s ^ 2 = (n : ℝ) ^ 2)
    (hP : (1 - (s ^ 2)⁻¹ • (A * A)).PosSemidef)
    (f : Fin n → Fin 32) (hf : ∀ i j, f i = f j → A.col i = A.col j) (t : Fin 32) :
    0 ≤ frequency f t ∧ frequency f t ≤ 1 / 6 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh := frequency_le_of_projection hA hSign hs hP f hf t
  refine ⟨by unfold frequency; positivity, hh.trans ?_⟩
  rw [Fintype.card_fin, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private theorem gram_principal_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (e : Fin 6 → Fin n) :
    (A * A).submatrix e e = (A.submatrix id e)ᵀ * A.submatrix id e := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
  apply Finset.sum_congr rfl
  intro k _
  rw [hA.apply (e i) k]

private theorem weighted_quad {ι : Type*} [Fintype ι] (v : ι → Fin 6 → ℝ) (w : ι → ℝ)
    (x : Fin 6 → ℝ) :
    x ⬝ᵥ ((Matrix.of fun i j => ∑ t, w t * (v t i * v t j)) *ᵥ x) =
      ∑ t, (x ⬝ᵥ v t)^2 * w t := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul,
    pow_two]
  conv_lhs =>
    arg 2
    intro i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem pairing_cast (D : InverseData) (a b : Fin 32) :
    (D.pairing a b : ℝ) =
      (fun i => (typeVector a i : ℝ)) ⬝ᵥ
        (D.numerator.map (Int.castRingHom ℝ) *ᵥ fun i => (typeVector b i : ℝ)) := by
  unfold InverseData.pairing
  change (Int.castRingHom ℝ) _ = _
  rw [RingHom.map_dotProduct]
  congr 1
  funext i
  exact RingHom.map_mulVec (Int.castRingHom ℝ) _ _ i

/-- A normalized flat symmetric sign matrix gives the verified real weight
model for any checked inverse of its selected principal core. -/
theorem weight_model_from_matrix {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hSign : IsSignMatrix A)
    (htrace : A.trace = 0) {j : Fin n} (hj : ∀ i, A j i = 1)
    {s : ℝ} (hs : 0 < s) (hsval : s = (n : ℝ) / Real.sqrt 6)
    (hflat : ∀ i, gramSingularValue A i = 0 ∨ gramSingularValue A i = s)
    (e : Fin 6 → Fin n) (he : e 0 = j) (code : ℕ)
    (hecode : A.submatrix e e = (coreMatrix code).map (Int.castRingHom ℝ))
    (hSchur : A = A.submatrix id e * (A.submatrix e e)⁻¹ * (A.submatrix id e)ᵀ)
    (D : InverseData) (hD : D.check (coreMatrix code) = true) :
    Nonempty (WeightModel (coreMatrix code) D) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let U := A.submatrix id e
  let B := coreMatrix code
  let b := B.map (Int.castRingHom ℝ)
  let v : Fin 32 → Fin 6 → ℝ := fun t k => typeVector t k
  have hu0 i : U i 0 = 1 := by change A i (e 0) = 1; rw [he, hA.apply j i, hj]
  choose f hf using fun i => exists_type_code (U i) (fun k => hSign i (e k)) (hu0 i)
  have hU : U = Matrix.of (fun i k => v (f i) k) :=
    Matrix.ext (fun i k => hf i k)
  have hreal : A = U * b⁻¹ * Uᵀ := by simpa only [U, b, B, hecode] using hSchur
  have hdeni : 0 < D.denominator := of_decide_eq_true (Bool.and_eq_true_iff.mp hD).1
  have hden : 0 < (D.denominator : ℝ) := by exact_mod_cast hdeni
  have hinv := inverse_check_sound B D hD
  have hpair (i k : Fin n) : (D.pairing (f i) (f k) : ℝ) = D.denominator * A i k := by
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i k) hreal
    rw [hinv] at hh
    rw [pairing_cast]
    have hcalc : A i k = (D.denominator : ℝ)⁻¹ *
        (v (f i) ⬝ᵥ (D.numerator.map (Int.castRingHom ℝ) *ᵥ v (f k))) := by
      rw [hh, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_assoc, hU]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Matrix.of_apply, smul_eq_mul]
    change v (f i) ⬝ᵥ _ = _
    rw [hcalc, ← mul_assoc, mul_inv_cancel₀ hden.ne', one_mul]
  have hdiag (i : Fin n) : A i i = if D.positive (f i) then 1 else -1 := by
    unfold InverseData.positive
    rcases hSign i i with hi | hi
    · have hh : D.pairing (f i) (f i) = D.denominator := by
        exact_mod_cast (show (D.pairing (f i) (f i) : ℝ) = D.denominator by
          rw [hpair, hi, mul_one])
      simp [hi, hh]
    · have hh : D.pairing (f i) (f i) ≠ D.denominator := by
        intro hh
        have h := hpair i i
        rw [hh, hi] at h
        linarith
      simp [hi, hh]
  have hm := half_mass_of_trace_zero f D.positive A htrace hdiag
  have hA' : A.IsHermitian := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.eq
  obtain ⟨hp, hq⟩ := flat_spectrum_psd hA' hs hflat
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hroot : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by norm_num)
  have hrpos : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hsq : 6 * s ^ 2 = (n : ℝ) ^ 2 := by rw [hsval, div_pow, hroot]; ring
  have hcols i k (hh : f i = f k) : A.col i = A.col k := by
    rw [hreal, hU]
    funext l
    simp [Matrix.col, Matrix.mul_apply, hh]
  have hfreq (t : Fin 32) : frequency f t ≠ 0 ↔ ∃ i, f i = t := by
    simp [frequency, hn.ne']
  refine ⟨⟨frequency f, cap_from_flat_spectrum hn hA hSign hs hsq hp f hcols, ?_,
    ?_, hm.1, hm.2, ?_⟩⟩
  · intro t ht
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
    apply (hfreq _).mpr
    refine ⟨e k, type_vector_injective ?_⟩
    funext l
    refine Fin.cases rfl (fun a => ?_) l
    have hb : coreMatrix code k a.succ = -1 ∨ coreMatrix code k a.succ = 1 := by
      unfold coreMatrix
      split <;> simp
    have ha : (typeVector (f (e k)) a.succ : ℝ) = (coreMatrix code k a.succ : ℝ) :=
      (hf (e k) a.succ).symm.trans
        (congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M k a.succ) hecode)
    have ha' : typeVector (f (e k)) a.succ = coreMatrix code k a.succ := by exact_mod_cast ha
    rw [ha']
    simp only [typeVector, Fin.cases_succ, testBit_pack_bits]
    rcases hb with h | h <;> simp [h]
  · intro a b' ha hb
    obtain ⟨i, rfl⟩ := (hfreq a).mp ha
    obtain ⟨k, rfl⟩ := (hfreq b').mp hb
    have hh := hpair i k
    unfold InverseData.compatible
    rcases hSign i k with hs' | hs'
    · rw [hs', mul_one] at hh
      simp [show D.pairing (f i) (f k) = D.denominator by exact_mod_cast hh]
    · rw [hs', mul_neg_one] at hh
      simp [show D.pairing (f i) (f k) = -D.denominator by exact_mod_cast hh]
  · intro x σ
    let r : ℝ := (if σ then -1 else 1) * (408 / 1000)
    have hr : |r| ≤ (n : ℝ)⁻¹ * s := by
      rw [hsval, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
      have hh : (408 / 1000 : ℝ) ≤ (Real.sqrt 6)⁻¹ := by
        rw [← one_div, le_div_iff₀ hrpos]
        nlinarith [sq_nonneg ((408 / 1000 : ℝ) * Real.sqrt 6 - 1)]
      cases σ <;> simpa [r, abs_of_nonneg (show (0 : ℝ) ≤ 408 / 1000 by norm_num)] using hh
    have hps := (hq _ _ hr).submatrix e
    have hC : ((n : ℝ)⁻¹ • (Uᵀ * U)) =
        Matrix.of (fun i k => ∑ t, frequency f t * (v t i * v t k)) := by
      rw [hU]
      exact (by simpa only [Fintype.card_fin] using gram_eq_weighted_types f v)
    simp only [Matrix.submatrix_add, Matrix.submatrix_smul, Pi.add_apply, Pi.smul_apply] at hps
    rw [hecode, gram_principal_eq hA e] at hps
    change (((n : ℝ)⁻¹ • (Uᵀ * U)) + r • b).PosSemidef at hps
    rw [hC] at hps
    have hh := hps.dotProduct_mulVec_nonneg (fun i => (x i : ℝ))
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, weighted_quad] at hh
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 32)))
      (p := fun t => D.positive t = true)
      (f := fun t => ((fun i => (x i : ℝ)) ⬝ᵥ v t)^2 * frequency f t)
    have hsplit' : (∑ t, ((fun i => (x i : ℝ)) ⬝ᵥ v t)^2 * frequency f t) =
        (∑ t ∈ positiveTypes D Finset.univ, ((fun i => (x i : ℝ)) ⬝ᵥ v t)^2 * frequency f t) +
        ∑ t ∈ negativeTypes D Finset.univ, ((fun i => (x i : ℝ)) ⬝ᵥ v t)^2 * frequency f t := by
      simpa [positiveTypes, negativeTypes] using hsplit.symm
    rw [hsplit'] at hh
    have hcast (t : Fin 32) : (↑(x ⬝ᵥ typeVector t) : ℝ) =
        (fun i => (x i : ℝ)) ⬝ᵥ v t := by
      exact RingHom.map_dotProduct (Int.castRingHom ℝ) _ _
    have hcastB : (↑(x ⬝ᵥ (B *ᵥ x)) : ℝ) =
        (fun i => (x i : ℝ)) ⬝ᵥ (b *ᵥ (fun i => (x i : ℝ))) := by
      change (Int.castRingHom ℝ) _ = _
      rw [RingHom.map_dotProduct]
      congr 1
      funext i
      exact RingHom.map_mulVec (Int.castRingHom ℝ) _ _ i
    change -(if σ then (-1 : ℝ) else 1) * 408 * (↑(x ⬝ᵥ (B *ᵥ x)) : ℝ) ≤
      1000 * ((∑ t ∈ positiveTypes D Finset.univ,
      (↑(x ⬝ᵥ typeVector t) : ℝ)^2 * frequency f t) + ∑ t ∈ negativeTypes D Finset.univ,
      (↑(x ⬝ᵥ typeVector t) : ℝ)^2 * frequency f t)
    rw [hcastB]
    simp_rw [hcast]
    dsimp [r] at hh
    linarith only [hh]

end D5.S3.Quantum.Schatten.NikiforovS6
