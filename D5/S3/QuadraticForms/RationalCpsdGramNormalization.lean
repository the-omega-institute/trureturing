/- GID: D5/S3/QuadraticForms/RationalCpsdGramNormalization
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/RationalCpsdGramNormalization
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual rational trace Gram zero identities and full invertible-support normalization into orthogonal symmetric axis projections. -/
import D5.S3.QuadraticForms.RationalPsdRankThreeWitness
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

open Matrix
open scoped BigOperators Matrix MatrixOrder
namespace D5.S3.QuadraticForms.RationalCpsdGramNormalization
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A rational symmetric Gram combination of norm zero vanishes as an actual
matrix, rather than only as a vector in an abstract Gram model. -/
theorem rational_square_trace_zero {A : Matrix n n ℚ}
    (hs : A.transpose = A) (h : (A * A).trace = 0) : A = 0 := by
  have hsym (i j : n) : A j i = A i j := by
    have ht := congrArg (fun M : Matrix n n ℚ => M i j) hs
    simpa using ht
  have ht : (A * A).trace = ∑ i, ∑ j, (A i j)^2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym i j, pow_two]
  rw [ht] at h
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (A i j)))).mp h
  ext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (A i k))).mp (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
  rw [pow_two] at hj
  exact (mul_eq_zero.mp hj).elim id id

variable {ι : Type*} [Fintype ι]

def combination (A : ι → Matrix n n ℚ) (c : ι → ℚ) : Matrix n n ℚ :=
  ∑ i, c i • A i

theorem combination_square_trace (A : ι → Matrix n n ℚ) (c : ι → ℚ) :
    ((combination A c) * (combination A c)).trace =
        ∑ i, ∑ j, c i * c j * (A i * A j).trace := by
  unfold combination
  rw [Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Matrix.trace_smul, mul_assoc, mul_left_comm]

omit [Fintype n] [DecidableEq n] in
theorem combination_transpose (A : ι → Matrix n n ℚ) (c : ι → ℚ)
    (hs : ∀ i, (A i).transpose = A i) :
    (combination A c).transpose = combination A c := by
  simp [combination, Matrix.transpose_sum, Matrix.transpose_smul, hs]

/-- Every rational symmetric realization of the same trace data satisfies the
literal linear identity whose quadratic form vanishes in the input Gram. -/
theorem gram_zero_relation (A : ι → Matrix n n ℚ) (c : ι → ℚ)
    (hs : ∀ i, (A i).transpose = A i)
    (hz : ∑ i, ∑ j, c i * c j * (A i * A j).trace = 0) :
    combination A c = 0 := by
  apply rational_square_trace_zero (combination_transpose A c hs)
  rw [combination_square_trace, hz]

/-- Normalize complementary factors on a common invertible rational support.
Since zero contact is established separately, this lemma consumes the actual
matrix products rather than presupposing the normalized projection relation. -/
theorem normalized_complements (A B W V : Matrix n n ℚ)
    (hW : A + B = W) (hIV : V * W = 1) (hVI : W * V = 1)
    (hAB : A * B = 0) (hBA : B * A = 0) :
    let E := V * A
    let F := V * B
    E + F = 1 ∧ E * E = E ∧ F * F = F ∧ E * F = 0 ∧ F * E = 0 ∧
    W * E = A ∧ W * F = B ∧ E * W = A ∧ F * W = B := by
  have hAW : A * W = W * A := by rw [← hW]; simp [mul_add, add_mul, hAB, hBA]
  have hBW : B * W = W * B := by rw [← hW]; simp [mul_add, add_mul, hAB, hBA]
  have hAV : A * V = V * A := by
    calc
      A * V = (V * W) * (A * V) := by rw [hIV, one_mul]
      _ = V * (W * A) * V := by noncomm_ring
      _ = V * (A * W) * V := by rw [hAW]
      _ = V * A * (W * V) := by noncomm_ring
      _ = V * A := by rw [hVI, mul_one]
  have hBV : B * V = V * B := by
    calc
      B * V = (V * W) * (B * V) := by rw [hIV, one_mul]
      _ = V * (W * B) * V := by noncomm_ring
      _ = V * (B * W) * V := by rw [hBW]
      _ = V * B * (W * V) := by noncomm_ring
      _ = V * B := by rw [hVI, mul_one]
  have hE : V * A + V * B = 1 := by rw [← mul_add, hW, hIV]
  have hEF : (V * A) * (V * B) = 0 := by
    calc
      (V * A) * (V * B) = V * (A * V) * B := by noncomm_ring
      _ = V * (V * A) * B := by rw [hAV]
      _ = V * V * (A * B) := by noncomm_ring
      _ = 0 := by simp [hAB]
  have hFE : (V * B) * (V * A) = 0 := by
    calc
      (V * B) * (V * A) = V * (B * V) * A := by noncomm_ring
      _ = V * (V * B) * A := by rw [hBV]
      _ = V * V * (B * A) := by noncomm_ring
      _ = 0 := by simp [hBA]
  have hEE : (V * A) * (V * A) = V * A := by
    calc
      (V * A) * (V * A) = (V * A) * (V * A + V * B) := by rw [mul_add, hEF, add_zero]
      _ = V * A := by rw [hE, mul_one]
  have hFF : (V * B) * (V * B) = V * B := by
    calc
      (V * B) * (V * B) = (V * B) * (V * A + V * B) := by rw [mul_add, hFE, zero_add]
      _ = V * B := by rw [hE, mul_one]
  dsimp
  refine ⟨hE,hEE,hFF,hEF,hFE,?_,?_,?_,?_⟩
  · rw [← mul_assoc, hVI, one_mul]
  · rw [← mul_assoc, hVI, one_mul]
  · rw [← hAV, mul_assoc, hIV, mul_one]
  · rw [← hBV, mul_assoc, hIV, mul_one]

/-- The normalized complement projections are rational symmetric when the common
support matrix and the given factors are symmetric. -/
theorem normalized_symmetric_complements (A B W : Matrix n n ℚ)
    (hW : A + B = W) (hunit : IsUnit W.det)
    (hAs : A.transpose = A) (hBs : B.transpose = B)
    (hAB : A * B = 0) (hBA : B * A = 0) :
    let E := W⁻¹ * A
    let F := W⁻¹ * B
    E.transpose = E ∧ F.transpose = F ∧ E + F = 1 ∧ E * E = E ∧ F * F = F ∧ E * F = 0 ∧ F * E = 0 := by
  have hIV := Matrix.nonsing_inv_mul W hunit
  have hVI := Matrix.mul_nonsing_inv W hunit
  have h := normalized_complements A B W W⁻¹ hW hIV hVI hAB hBA
  dsimp at h ⊢
  obtain ⟨hE,hEE,hFF,hEF,hFE,hWE,hWF,hEW,hFW⟩ := h
  have hWs : W.transpose = W := by rw [← hW, Matrix.transpose_add, hAs, hBs]
  have hVs : W⁻¹.transpose = W⁻¹ := by rw [Matrix.transpose_nonsing_inv,hWs]
  have hAE : A * W⁻¹ = W⁻¹ * A := by
    calc
      A * W⁻¹ = (W⁻¹ * A) * W * W⁻¹ := by rw [hEW]
      _ = W⁻¹ * A := by rw [mul_assoc, hVI, mul_one]
  have hBF : B * W⁻¹ = W⁻¹ * B := by
    calc
      B * W⁻¹ = (W⁻¹ * B) * W * W⁻¹ := by rw [hFW]
      _ = W⁻¹ * B := by rw [mul_assoc, hVI, mul_one]
  refine ⟨?_,?_,hE,hEE,hFF,hEF,hFE⟩
  · rw [Matrix.transpose_mul,hAs,hVs,hAE]
  · rw [Matrix.transpose_mul,hBs,hVs,hBF]

/-- The actual repository rational-to-real matrix map, not a postulated
rational square root. Zero trace between the real PSD images forces zero
rational product at arbitrary finite width. -/
theorem zero_trace_rational_psd (A B : Matrix n n ℚ)
    (ha : (D5.S3.QuadraticForms.RationalPsdRankThreeWitness.ratRealMatrix A).PosSemidef)
    (hb : (D5.S3.QuadraticForms.RationalPsdRankThreeWitness.ratRealMatrix B).PosSemidef)
    (htrace : (A * B).trace = 0) : A * B = 0 := by
  let ar := D5.S3.QuadraticForms.RationalPsdRankThreeWitness.ratRealMatrix A
  let br := D5.S3.QuadraticForms.RationalPsdRankThreeWitness.ratRealMatrix B
  have hmap : (A * B).map (Rat.castHom ℝ) = ar * br := Matrix.map_mul
  have hh : (ar * br).trace = 0 := by
    rw [← hmap]
    simpa [Matrix.trace, Matrix.diag, Rat.cast_sum] using congrArg (fun x : ℚ => (x : ℝ)) htrace
  have hzero : ar * br = 0 := by
    change ar.PosSemidef at ha
    change br.PosSemidef at hb
    obtain ⟨X,hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
    obtain ⟨Y,hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
    have hX' : ar = X.conjTranspose * X := hX
    have hY' : br = Y.conjTranspose * Y := hY
    have hz : ((X * Yᴴ)ᴴ * (X * Yᴴ)).trace = 0 := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      calc
        (Y * Xᴴ * (X * Yᴴ)).trace = (Y * (Xᴴ * (X * Yᴴ))).trace := by simp [mul_assoc]
        _ = ((Xᴴ * (X * Yᴴ)) * Y).trace := Matrix.trace_mul_comm _ _
        _ = 0 := by rw [hX',hY'] at hh; simpa [mul_assoc] using hh
    have hxy : X * Yᴴ = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz
    calc
      ar * br = Xᴴ * (X * Yᴴ) * Y := by rw [hX',hY']; simp [mul_assoc]
      _ = 0 := by rw [hxy, mul_zero, zero_mul]
  apply Matrix.map_injective (Rat.cast_injective (α := ℝ))
  change (A*B).map (Rat.castHom ℝ) = (0 : Matrix n n ℚ).map (Rat.castHom ℝ)
  rw [hmap,hzero]
  ext i j
  simp

omit [Fintype n] [DecidableEq n] in
/-- Symmetry is recovered from actual positive semidefiniteness of the real
image, with injectivity of the rational embedding. -/
theorem rat_psd_transpose (A : Matrix n n ℚ)
    (ha : (D5.S3.QuadraticForms.RationalPsdRankThreeWitness.ratRealMatrix A).PosSemidef) :
    A.transpose = A := by
  ext i j
  apply Rat.cast_injective (α:=ℝ)
  have h := congrArg (fun M : Matrix n n ℝ => M i j) ha.isHermitian.eq
  simpa [D5.S3.QuadraticForms.RationalPsdRankThreeWitness.ratRealMatrix] using h

/-- On the invertible common support, the real-PSD pair with a zero Gram
contact normalizes to two literal rational symmetric complementary projections. -/
theorem rational_gram_complement_recovery (A B W : Matrix n n ℚ)
    (ha : (D5.S3.QuadraticForms.RationalPsdRankThreeWitness.ratRealMatrix A).PosSemidef)
    (hb : (D5.S3.QuadraticForms.RationalPsdRankThreeWitness.ratRealMatrix B).PosSemidef)
    (htrace : (A * B).trace = 0) (hW : A+B=W) (hunit : IsUnit W.det) :
    let E := W⁻¹ * A
    let F := W⁻¹ * B
    E.transpose = E ∧ F.transpose = F ∧ E + F = 1 ∧ E * E = E ∧ F * F = F ∧ E * F = 0 ∧ F * E = 0 := by
  exact normalized_symmetric_complements A B W hW hunit
    (rat_psd_transpose A ha) (rat_psd_transpose B hb)
    (zero_trace_rational_psd A B ha hb htrace)
    (zero_trace_rational_psd B A hb ha (by rw [Matrix.trace_mul_comm, htrace]))

omit [Fintype ι] in
/-- Axis Gram contacts are genuine orthogonality of rational factors. -/
theorem axis_orthogonality (A : ι → Matrix n n ℚ)
    (ha : ∀ i, (D5.S3.QuadraticForms.RationalPsdRankThreeWitness.ratRealMatrix (A i)).PosSemidef)
    (hzero : ∀ i j, i ≠ j → (A i * A j).trace = 0) :
    ∀ i j, i ≠ j → A i * A j = 0 := by
  intro i j hij
  exact zero_trace_rational_psd _ _ (ha i) (ha j) (hzero i j hij)

/-- The actual normalized axis matrices sum to the identity and resolve
orthogonal rational projections on the given invertible common support. -/
theorem normalized_axes (A : ι → Matrix n n ℚ) [DecidableEq ι]
    (ha : ∀ i, (D5.S3.QuadraticForms.RationalPsdRankThreeWitness.ratRealMatrix (A i)).PosSemidef)
    (hzero : ∀ i j, i ≠ j → (A i * A j).trace = 0)
    (hunit : IsUnit (∑ i, A i).det) :
    let W := ∑ i, A i
    let P := fun i => W⁻¹ * A i
    (∑ i, P i) = 1 ∧ (∀ i, (P i).transpose = P i ∧ P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) := by
  let W := ∑ i, A i
  let V := W⁻¹
  have hIV : V * W = 1 := Matrix.nonsing_inv_mul W hunit
  have hVI : W * V = 1 := Matrix.mul_nonsing_inv W hunit
  have horth := axis_orthogonality A ha hzero
  have hsum (i : ι) : A i + ∑ j ∈ Finset.univ.erase i, A j = W := by
    exact Finset.add_sum_erase Finset.univ A (Finset.mem_univ i)
  have hB (i : ι) : A i * (∑ j ∈ Finset.univ.erase i, A j) = 0 := by
    rw [Matrix.mul_sum]
    exact Finset.sum_eq_zero fun j hj => horth i j (Ne.symm (Finset.mem_erase.mp hj).1)
  have hB' (i : ι) : (∑ j ∈ Finset.univ.erase i, A j) * A i = 0 := by
    rw [Matrix.sum_mul]
    exact Finset.sum_eq_zero fun j hj => horth j i (Finset.mem_erase.mp hj).1
  have hWs : W.transpose = W := by simp [W, Matrix.transpose_sum, rat_psd_transpose, ha]
  have hVs : V.transpose = V := by simp [V, Matrix.transpose_nonsing_inv, hWs]
  have hleft (i : ι) : V * A i * W = A i := by
    have h := normalized_complements (A i) (∑ j ∈ Finset.univ.erase i, A j) W V (hsum i) hIV hVI (hB i) (hB' i)
    exact h.2.2.2.2.2.2.2.1
  have hcomm (i : ι) : A i * V = V * A i := by
    calc
      A i * V = (V * A i * W) * V := by rw [hleft i]
      _ = V * A i := by rw [mul_assoc, hVI, mul_one]
  dsimp
  refine ⟨?_,?_,?_⟩
  · rw [← Matrix.mul_sum]
    exact hIV
  · intro i
    have h := normalized_complements (A i) (∑ j ∈ Finset.univ.erase i, A j) W V (hsum i) hIV hVI (hB i) (hB' i)
    refine ⟨?_,h.2.1⟩
    change (V * A i).transpose = V * A i
    rw [Matrix.transpose_mul,rat_psd_transpose _ (ha i),hVs,hcomm i]
  · intro i j hij
    change (V * A i) * (V * A j) = 0
    calc
      (V * A i) * (V * A j) = V * (A i * V) * A j := by noncomm_ring
      _ = V * (V * A i) * A j := by rw [hcomm i]
      _ = V * V * (A i * A j) := by noncomm_ring
      _ = 0 := by rw [horth i j hij, mul_zero]

end D5.S3.QuadraticForms.RationalCpsdGramNormalization
