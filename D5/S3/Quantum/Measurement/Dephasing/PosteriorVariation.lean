/- GID: D5/S3/Quantum/Measurement/Dephasing/PosteriorVariation
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/PosteriorVariation
   mirror-E: none(waiver:finite-eight-record-calibration)
   anchors: []
   utility: none
   digest: The maximum posterior total variation obtainable from a half-pinching environment with eight uniform paths has a two-orbit realizing measurement. -/
import Mathlib
import D5.S3.Quantum.QuantumChannels.ConcealmentKernelNecessityRefutation

noncomputable section
open Matrix Complex
open scoped BigOperators MatrixOrder ComplexOrder
open D5.S3.Quantum.QuantumChannels.ConcealmentKernelNecessityRefutation (IsPOVM)
namespace D5.S3.Quantum.Measurement.Dephasing.PosteriorVariation

abbrev Index := Fin 8
abbrev Mat := Matrix Index Index ℂ

/-- Columns are the path records scaled by √32. The common component gives overlap one half. -/
def record : Mat := fun i j => if i = j then 5 else 1

/-- Born pairing in record coordinates. Dividing its diagonal by eight gives the joint law. -/
def updated (E : Mat) : Mat := (1/32 : ℂ) • (recordᴴ * E * record)

private def deviation (M : Mat) (i : Index) : ℝ := (M i i).re - M.trace.re/8

/-- Total variation averaged with the outcome probabilities. The joint-mass formula also
assigns zero contribution to impossible outcomes. -/
def variation {h : Type} [Fintype h] (E : h → Mat) : ℝ :=
  (∑ m, ∑ i, |deviation (updated (E m)) i|) / 16

private def dual (M : Mat) : ℝ := (11/10) * M.trace.re - (63/640) * (∑ i, ∑ j, M i j).re

private def weight (S : Finset Index) (i : Index) : ℝ :=
  11/10 + S.card/8 - if i ∈ S then 1 else 0

private theorem weight_pos (S : Finset Index) (i) : 0 < weight S i := by
  unfold weight
  have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  split_ifs <;> linarith

private theorem inverse_budget (S : Finset Index) :
    (∑ i, (weight S i)⁻¹) ≤ 640/63 := by
  let k := S.card
  have card : k ≤ 8 := Finset.card_le_univ S
  have split (a b : ℝ) : (∑ i : Index, if i ∈ S then a else b) =
      k*a + (8-k)*b := by
    have hc : Sᶜ.card = 8-k := by simp [k, Finset.card_compl]
    rw [← Finset.sum_compl_add_sum S]
    have ht : (∑ i ∈ S, if i ∈ S then a else b) = k*a := by
      calc
        _ = ∑ _i ∈ S, a := Finset.sum_congr rfl fun _ hi => ite_eq_left hi
        _ = _ := by simp [k]
    have hf : (∑ i ∈ Sᶜ, if i ∈ S then a else b) = (8-(k:ℝ))*b := by
      calc
        _ = ∑ _i ∈ Sᶜ, b := Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_compl.mp hi)
        _ = _ := by simp [hc, Nat.cast_sub card]
    rw [ht, hf, add_comm]
  have eq : (∑ i, (weight S i)⁻¹) =
      k * (11/10+(k:ℝ)/8-1)⁻¹ + (8-(k:ℝ)) * (11/10+(k:ℝ)/8)⁻¹ := by
    rw [← split]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ S <;> simp [weight, k, h]
  rw [eq]
  have budget (n : ℕ) (hn : n ≤ 8) :
      (n:ℝ) * (11/10+(n:ℝ)/8-1)⁻¹ + (8-(n:ℝ)) * (11/10+(n:ℝ)/8)⁻¹ ≤ 640/63 := by
    interval_cases n <;> norm_num
  exact budget k card

private theorem row_bound (S : Finset Index) (z : Index → ℂ) :
    (63/640) * ‖∑ i, z i‖^2 ≤ ∑ i, weight S i * ‖z i‖^2 := by
  have H := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ)
    (s := (Finset.univ : Finset Index)) (r := fun i => ‖z i‖)
    (f := fun i => (weight S i)⁻¹) (g := fun i => weight S i * ‖z i‖^2)
    (fun i _ => inv_nonneg.mpr (weight_pos S i).le)
    (fun i _ => mul_nonneg (weight_pos S i).le (sq_nonneg _))
    (fun i _ => by rw [← mul_assoc, inv_mul_cancel₀ (weight_pos S i).ne', one_mul])
  have hh := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun i _ => norm_nonneg _))).mpr
    (norm_sum_le (Finset.univ : Finset Index) z)
  have hc := mul_le_mul_of_nonneg_right (inverse_budget S)
    (Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_nonneg (weight_pos S i).le (sq_nonneg (‖z i‖))))
  linarith

private theorem subset_bound (M : Mat) (hM : M.PosSemidef) (S : Finset Index) :
    (∑ i ∈ S, deviation M i) ≤ dual M := by
  obtain ⟨L,hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  have hdiag (i : Index) : (M i i).re = ∑ j, ‖L j i‖^2 := by
    rw [hL]
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
  have htot : (∑ i, ∑ j, M i j).re = ∑ l, ‖∑ i, L l i‖^2 := by
    have swap : (∑ i, ∑ j, ∑ l, star (L l i) * L l j) =
        ∑ l, (star (∑ i, L l i)) * ∑ j, L l j := by
      calc
        _ = ∑ i, ∑ l, ∑ j, star (L l i) * L l j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l, ∑ i, ∑ j, star (L l i) * L l j := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro l _
          simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
    rw [hL]
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply]
    change (∑ i, ∑ j, ∑ l, star (L l i) * L l j).re = _
    rw [swap, Complex.re_sum]
    simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have htr : M.trace.re = ∑ i, ∑ l, ‖L l i‖^2 := by simp [Matrix.trace, Complex.re_sum, hdiag]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun l _ => row_bound S (L l))
  have hsum : (∑ l, ∑ i, weight S i * ‖L l i‖^2) =
      (11/10+(S.card:ℝ)/8)*M.trace.re - ∑ i ∈ S, (M i i).re := by
    rw [Finset.sum_comm]
    simp only [weight, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← hdiag, Matrix.trace, Complex.re_sum, ite_mul, one_mul, zero_mul]
    simp [hdiag]
  rw [hsum, ← Finset.mul_sum, ← htot] at hs
  simp only [deviation, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, dual]
  linarith

private theorem abs_bound (M : Mat) (hM : M.PosSemidef) :
    (∑ i, |deviation M i|) ≤ 2 * dual M := by
  let S := Finset.univ.filter (fun i => 0 ≤ deviation M i)
  have hz : (∑ i, deviation M i) = 0 := by
    simp [deviation, Matrix.trace, Complex.re_sum, Finset.sum_sub_distrib]
    ring
  have eq (i : Index) : |deviation M i| = 2 * (if i ∈ S then deviation M i else 0) - deviation M i := by
    by_cases h : 0 ≤ deviation M i
    · simp [S, h, abs_of_nonneg h]
      ring
    · simp [S, h, abs_of_neg (not_le.mp h)]
  simp_rw [eq]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz, sub_zero]
  simpa [Finset.sum_ite_mem] using mul_le_mul_of_nonneg_left (subset_bound M hM S) (by norm_num : (0:ℝ) ≤ 2)

private theorem updated_sum {h : Type} [Fintype h] (E : h → Mat) :
    ∑ m, updated (E m) = updated (∑ m, E m) := by
  simp [updated, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]

private theorem dual_sum {h : Type} [Fintype h] (M : h → Mat) :
    ∑ m, dual (M m) = dual (∑ m, M m) := by
  simp only [dual, Matrix.trace_sum, Complex.re_sum, Matrix.sum_apply, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro _ _
  exact Finset.sum_comm

private theorem total_gram : updated 1 = fun i j => if i = j then 1 else 1/2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [updated, record, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, Matrix.smul_apply, smul_eq_mul, map_ofNat]

private theorem upper {h : Type} [Fintype h] (E : h → Mat) (hh : IsPOVM E) :
    variation E ≤ 841/1280 := by
  have hp (m) : (updated (E m)).PosSemidef :=
    ((hh.1 m).conjTranspose_mul_mul_same record).smul (by norm_num [Complex.nonneg_iff])
  have H := Finset.sum_le_sum (s := Finset.univ) (fun m _ => abs_bound _ (hp m))
  rw [← Finset.mul_sum, dual_sum, updated_sum, hh.2, total_gram] at H
  have value : dual (fun i j => if i = j then 1 else 1/2) = 841/160 := by
    norm_num [dual, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]
  rw [value] at H
  unfold variation
  linarith

private abbrev Label := Index × Index

private def coeff (m : Label) : ℤ :=
  if m.1 = m.2 then 37 else if m.1 < m.2 then 58 else 0

private def amp (m : Label) (a : Index) : ℤ :=
  if m.1 = m.2 then (if a = m.1 then 119 else -1)
  else if a = m.1 ∨ a = m.2 then 19 else -1

private def ket (m : Label) (a : Index) : ℂ := (amp m a : ℤ)

/-- Eight singletons and twenty-eight unordered pairs are the nonzero effects. -/
def optimizer (m : Index × Index) : Mat :=
  ((coeff m : ℂ)/672000) • vecMulVec (ket m) (star (ket m))

private theorem optimizer_povm : IsPOVM optimizer := by
  constructor
  · intro m
    apply (posSemidef_vecMulVec_self_star (ket m)).smul
    unfold coeff
    split_ifs <;> norm_num [Complex.nonneg_iff]
  · have entries : ∀ a b : Index, (∑ m : Label, coeff m * amp m a * amp m b) =
        (if a = b then 672000 else 0 : ℤ) := by decide +kernel
    ext a b
    have hc := congrArg (fun n : ℤ => (n:ℂ)) (entries a b)
    push_cast at hc
    simp only [Matrix.sum_apply, optimizer, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.star_apply, ket, star_intCast]
    simp_rw [show ∀ c x y : ℂ, c / 672000 * (x*y) = (c*x*y)/672000 by intros; ring]
    rw [← Finset.sum_div, hc]
    by_cases h : a = b <;> simp [h, Matrix.one_apply]

private def overlap (m : Label) (i : Index) : ℤ :=
  if m.1 = m.2 then (if i = m.1 then 588 else 108)
  else if i = m.1 ∨ i = m.2 then 108 else 28

private def massNumerator (m : Label) (i : Index) : ℤ := coeff m * (overlap m i)^2

private theorem born_diag (m : Label) (i : Index) :
    ((updated (optimizer m)) i i).re = (massNumerator m i : ℝ)/(32*672000) := by
  have pairing : ∀ m : Label, ∀ i : Index,
      (∑ a, amp m a * (if a = i then 5 else 1)) = overlap m i := by decide +kernel
  have hc := congrArg (fun n : ℤ => (n:ℂ)) (pairing m i)
  push_cast at hc
  have h1 : (recordᴴ *ᵥ ket m) i = (overlap m i : ℂ) := by
    simpa [Matrix.mulVec, dotProduct, record, Matrix.conjTranspose_apply, ket,
      apply_ite, map_ofNat, mul_comm] using hc
  have h2 : ((star (ket m)) ᵥ* record) i = (overlap m i : ℂ) := by
    simpa [Matrix.vecMul, dotProduct, record, ket] using hc
  simp only [updated, optimizer, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, h1, h2]
  unfold massNumerator
  push_cast
  simp [Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im]
  ring

private theorem attainment : variation optimizer = 841/1280 := by
  let offset (m : Label) (i : Index) := 8 * massNumerator m i - ∑ j, massNumerator m j
  have certificate : (∑ m : Label, ∑ i, |offset m i|) = 1808486400 := by decide +kernel
  have indiv (m : Label) (i : Index) :
      |deviation (updated (optimizer m)) i| = (|offset m i| : ℝ)/(8*32*672000) := by
    simp only [deviation, Matrix.trace, Matrix.diag_apply, Complex.re_sum, born_diag,
      ← Finset.sum_div, offset, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_sum]
    have rearrange (a b : ℝ) : a/(32*672000) - b/(32*672000)/8 =
        (8*a-b)/(8*32*672000) := by ring
    calc
      _ = |(8 * (massNumerator m i : ℝ) - ∑ j, (massNumerator m j : ℝ)) /
          (8*32*672000)| := congrArg abs (rearrange _ _)
      _ = _ := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8*32*672000)]
  simp only [variation, indiv, ← Finset.sum_div]
  have realCert := congrArg (fun n : ℤ => (n:ℝ)) certificate
  push_cast at realCert
  rw [realCert]
  norm_num

/-- Over all finite environmental POVMs, with eight equiprobable paths and half-overlap
records, the largest attainable mean posterior total variation is 841/1280. -/
theorem result : IsPOVM optimizer ∧ variation optimizer = 841/1280 ∧
    ∀ (n : ℕ) (E : Fin n → Mat), IsPOVM E → variation E ≤ 841/1280 :=
  ⟨optimizer_povm, attainment, fun _ E hE => upper E hE⟩

end D5.S3.Quantum.Measurement.Dephasing.PosteriorVariation
