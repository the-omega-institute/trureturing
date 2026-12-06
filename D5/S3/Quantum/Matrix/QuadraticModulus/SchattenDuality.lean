/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/SchattenDuality
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/SchattenDuality
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: Finite real Schatten dual tests are constructed from the actual singular decomposition. -/

import D5.S3.Quantum.Matrix.QuadraticModulus.RectangularPadding
import D5.S3.Quantum.Schatten.Holder
import D5.S3.Quantum.Foundation.FiniteTraceDistance

/-!
# Direct finite-exponent Schatten tests

The positive finite-exponent product inequality is used at r=1. The test
is then constructed from the SAME actual matrix's singular decomposition.
No dual maximizer or norming matrix is assumed. The endpoint and rectangular
carrier arguments are separate from the finite-exponent product supplier.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace D5.S3.Quantum.Matrix.QuadraticModulus.FiniteSchatten

variable {n : Type*} [Fintype n] [DecidableEq n]

set_option maxHeartbeats 800000 in
private theorem norm_one_eq_traceNorm (A : Matrix n n ℂ) :
    schattenNorm A 1 = D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm A := by
  unfold schattenNorm D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm
  norm_num
  rw [CFC.sqrt_eq_real_sqrt (Aᴴ * A)
    (Matrix.posSemidef_conjTranspose_mul_self A).nonneg, cfcₙ_eq_cfc,
    Matrix.IsHermitian.cfc_eq (Matrix.isHermitian_conjTranspose_mul_self A)]
  congr 2
  funext t
  exact (Real.sqrt_eq_rpow t).symm

private theorem trace_re_le_norm_one (A : Matrix n n ℂ) :
    A.trace.re ≤ schattenNorm A 1 := by
  rw [norm_one_eq_traceNorm]
  exact (D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm_eq_max_re_tr_U A).2
    ⟨1, by simp⟩

private theorem norm_adjoint (A : Matrix n n ℂ) {p : ℝ} (hp : 0 < p) :
    schattenNorm Aᴴ p = schattenNorm A p := by
  have he := ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues_eq_eigenvalues_iff
    (Matrix.isHermitian_conjTranspose_mul_self A)).mpr (Matrix.charpoly_mul_comm A Aᴴ)
  have hs : singularValues Aᴴ = singularValues A := by
    funext i
    simpa only [singularValues, Matrix.conjTranspose_conjTranspose] using
      congrArg Real.sqrt (congrFun he i)
  rw [schattenNorm_eq_sum_singularValues_rpow _ hp,
    schattenNorm_eq_sum_singularValues_rpow _ hp, hs]

theorem norm_unitary_left (U : Matrix.unitaryGroup n ℂ)
    (A : Matrix n n ℂ) {p : ℝ} (hp : 0 < p) :
    schattenNorm ((U : Matrix n n ℂ) * A) p = schattenNorm A p := by
  have hU : (U : Matrix n n ℂ)ᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  have hg : ((U : Matrix n n ℂ) * A)ᴴ * ((U : Matrix n n ℂ) * A) = Aᴴ * A := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U : Matrix n n ℂ)ᴴ, hU, Matrix.one_mul]
  have he := ((Matrix.isHermitian_conjTranspose_mul_self
      ((U : Matrix n n ℂ) * A)).eigenvalues_eq_eigenvalues_iff
    (Matrix.isHermitian_conjTranspose_mul_self A)).mpr
      (congrArg Matrix.charpoly hg)
  have hs : singularValues ((U : Matrix n n ℂ) * A) = singularValues A := by
    funext i
    simpa only [singularValues, Matrix.conjTranspose_conjTranspose] using
      congrArg Real.sqrt (congrFun he i)
  rw [schattenNorm_eq_sum_singularValues_rpow _ hp,
    schattenNorm_eq_sum_singularValues_rpow _ hp, hs]

private theorem norm_unitary_right (U : Matrix.unitaryGroup n ℂ)
    (A : Matrix n n ℂ) {p : ℝ} (hp : 0 < p) :
    schattenNorm (A * (U : Matrix n n ℂ)ᴴ) p = schattenNorm A p := by
  rw [← norm_adjoint _ hp, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, norm_unitary_left U _ hp, norm_adjoint A hp]

/-- Direct finite-exponent trace duality. Both exponents are real and
strictly positive, with their exact conjugacy equation retained. -/
theorem trace_holder (Y Z : Matrix n n ℂ) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 = 1 / q + 1 / p) :
    (Yᴴ * Z).trace.re ≤ schattenNorm Y q * schattenNorm Z p := by
  have hh := schattenNorm_mul_le Yᴴ Z (r := 1) (p := q) (q := p)
    (by norm_num) hq hp (by simpa using hpq)
  exact (trace_re_le_norm_one _).trans (by simpa only [norm_adjoint Y hq] using hh)

private theorem norm_diagonal_nonneg (c : n → ℝ) (hc : ∀ i, 0 ≤ c i)
    {p : ℝ} (hp : 0 < p) :
    schattenNorm (Matrix.diagonal (fun i => (c i : ℂ))) p =
      (∑ i, c i ^ p) ^ (1 / p) := by
  let A := Matrix.diagonal (fun i => (c i : ℂ))
  let hG := Matrix.isHermitian_conjTranspose_mul_self A
  have hg : Aᴴ * A = (1 : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((c i ^ 2 : ℝ) : ℂ)) * (1 : Matrix n n ℂ)ᴴ := by
    simp [A, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Function.comp_def, pow_two]
  obtain ⟨e, he⟩ := hG.eigenvalues_eq_of_unitary_similarity_diagonal
    (U := (1 : Matrix n n ℂ)) (by simp) hg
  have hs (i : n) : singularValues A (e i) = c i := by
    have hi := congrFun he i
    change hG.eigenvalues (e i) = c i ^ 2 at hi
    simpa only [singularValues, Matrix.conjTranspose_conjTranspose, hi,
      Real.sqrt_sq (hc i)]
  rw [schattenNorm_eq_sum_singularValues_rpow _ hp]
  congr 1
  calc
    (∑ i, singularValues A i ^ p) = ∑ i, singularValues A (e i) ^ p :=
      (Equiv.sum_comp e _).symm
    _ = _ := Finset.sum_congr rfl (fun i _ => by rw [hs i])

theorem norm_unitary_diagonal (U V : Matrix.unitaryGroup n ℂ)
    (c : n → ℝ) (hc : ∀ i, 0 ≤ c i) {p : ℝ} (hp : 0 < p) :
    schattenNorm ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) *
      (V : Matrix n n ℂ)ᴴ) p = (∑ i, c i ^ p) ^ (1 / p) := by
  rw [norm_unitary_right V _ hp, norm_unitary_left U _ hp,
    norm_diagonal_nonneg c hc hp]

theorem norm_zero {p : ℝ} (hp : 0 < p) :
    schattenNorm (0 : Matrix n n ℂ) p = 0 := by
  have he := norm_diagonal_nonneg (n := n) (fun _ => 0) (fun _ => le_rfl) hp
  simpa [Real.zero_rpow (ne_of_gt hp),
    Real.zero_rpow (one_div_ne_zero (ne_of_gt hp)), one_div,
    Real.zero_rpow (inv_ne_zero (ne_of_gt hp))] using he

theorem trace_unitary_diagonal (U V : Matrix.unitaryGroup n ℂ)
    (c s : n → ℝ) :
    (((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) *
        (V : Matrix n n ℂ)ᴴ)ᴴ *
      ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) *
        (V : Matrix n n ℂ)ᴴ)).trace.re = ∑ i, c i * s i := by
  have hU : (U : Matrix n n ℂ)ᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  have hV : (V : Matrix n n ℂ)ᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.property
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.diagonal_conjTranspose, Function.comp_def, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Matrix n n ℂ)ᴴ (U : Matrix n n ℂ), hU, Matrix.one_mul]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  simp [Matrix.trace, Matrix.diag_apply]

/-- The actual nonnegative singular values admit explicit conjugate
weights. The power budget, all zero entries and the evaluated pairing
belong to the SAME sequence and normalization. -/
theorem interior_weights (s : n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (r : ℝ) (hr : 0 < r) {p : ℝ} (hp : 1 < p)
    (hrp : r ^ p = ∑ i, s i ^ p) :
    let q := p / (p - 1)
    let c := fun i => (s i / r) ^ (p - 1)
    (∀ i, 0 ≤ c i) ∧ (∀ i, s i = 0 → c i = 0) ∧
      (∑ i, c i ^ q) = 1 ∧ (∑ i, c i * s i) = r := by
  let q := p / (p - 1)
  let c := fun i => (s i / r) ^ (p - 1)
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hmul : (p - 1) * q = p := by dsimp [q]; field_simp
  have hpower (i : n) : c i ^ q = s i ^ p / r ^ p := by
    dsimp [c]
    rw [← Real.rpow_mul (div_nonneg (hs i) hr.le), hmul,
      Real.div_rpow (hs i) hr.le]
  have hpair (i : n) : c i * s i = s i ^ p / r ^ (p - 1) := by
    by_cases hi : s i = 0
    · simp [c, hi, Real.zero_rpow (ne_of_gt hp0)]
    · have hi0 : 0 < s i := lt_of_le_of_ne (hs i) (Ne.symm hi)
      dsimp [c]
      rw [Real.div_rpow (hs i) hr.le, div_mul_eq_mul_div]
      congr 1
      have he : s i ^ p = s i ^ (p - 1) * s i := by
        calc
          _ = s i ^ ((p - 1) + 1) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hi0, Real.rpow_one]
      exact he.symm
  refine ⟨(fun i => Real.rpow_nonneg (div_nonneg (hs i) hr.le) _), ?_, ?_, ?_⟩
  · intro i hi
    simp [c, hi, Real.zero_rpow (ne_of_gt hp1)]
  · change (∑ i, c i ^ q) = 1
    simp_rw [hpower]
    rw [← Finset.sum_div, ← hrp, div_self (ne_of_gt (Real.rpow_pos_of_pos hr p))]
  · change (∑ i, c i * s i) = r
    simp_rw [hpair]
    rw [← Finset.sum_div, ← hrp]
    have hid : r ^ p = r ^ (p - 1) * r := by
      calc
        _ = r ^ ((p - 1) + 1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hr, Real.rpow_one]
    rw [hid, mul_div_cancel_left₀ _ (ne_of_gt (Real.rpow_pos_of_pos hr (p - 1)))]

/-- Every nonzero actual matrix has strictly positive finite Schatten
quantity at every positive real exponent, with no rank assumption. -/
theorem norm_pos (A : Matrix n n ℂ) (hA : A ≠ 0) {p : ℝ} (hp : 0 < p) :
    0 < schattenNorm A p := by
  classical
  obtain ⟨U, V, hSVD⟩ :=
    D5.S3.Quantum.Foundation.FiniteTraceDistance.exists_svd_sqrt_eigenvalues A
  have hSVD : A = (U : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (singularValues A i : ℂ)) * (V : Matrix n n ℂ)ᴴ := by
    simpa only [singularValues, Matrix.conjTranspose_conjTranspose] using hSVD
  have hex : ∃ i, 0 < singularValues A i := by
    by_contra hn
    push_neg at hn
    have hz : singularValues A = 0 :=
      funext (fun i => le_antisymm (hn i) (singularValues_nonneg A i))
    apply hA
    simpa only [hz, Pi.zero_apply, Complex.ofReal_zero, Matrix.diagonal_zero,
      Matrix.mul_zero, Matrix.zero_mul] using hSVD
  have hsum : 0 < ∑ i, singularValues A i ^ p := by
    obtain ⟨i, hi⟩ := hex
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi p)
      (Finset.single_le_sum
        (fun j _ => Real.rpow_nonneg (singularValues_nonneg A j) p) (Finset.mem_univ i))
  rw [schattenNorm_eq_sum_singularValues_rpow A hp]
  exact Real.rpow_pos_of_pos hsum _

/-- Every nonzero actual matrix has an explicit same-real-exponent dual
normer in the interior range. It is constructed from its SAME singular
vectors and singular values; no maximizer or normer is a hypothesis. -/
theorem exists_interior_normer (A : Matrix n n ℂ) (hA : A ≠ 0)
    {p : ℝ} (hp : 1 < p) :
    ∃ Y : Matrix n n ℂ,
      schattenNorm Y (p / (p - 1)) = 1 ∧
      (Yᴴ * A).trace.re = schattenNorm A p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 hp1
  obtain ⟨U, V, hSVD⟩ :=
    D5.S3.Quantum.Foundation.FiniteTraceDistance.exists_svd_sqrt_eigenvalues A
  have hSVD : A = (U : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (singularValues A i : ℂ)) * (V : Matrix n n ℂ)ᴴ := by
    simpa only [singularValues, Matrix.conjTranspose_conjTranspose] using hSVD
  let s := singularValues A
  have hs : ∀ i, 0 ≤ s i := singularValues_nonneg A
  let r := schattenNorm A p
  have hrp : r ^ p = ∑ i, s i ^ p := schattenNorm_rpow_eq_sum_singularValues A hp0
  have hr : 0 < r := norm_pos A hA hp0
  let c := fun i => (s i / r) ^ (p - 1)
  have hw := interior_weights s hs r hr hp hrp
  have hc : ∀ i, 0 ≤ c i := hw.1
  have hsumc : ∑ i, c i ^ q = 1 := hw.2.2.1
  let Y := (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) *
    (V : Matrix n n ℂ)ᴴ
  refine ⟨Y, ?_, ?_⟩
  · change schattenNorm Y q = 1
    rw [norm_unitary_diagonal U V c hc hq, hsumc, Real.one_rpow]
  · change (Yᴴ * A).trace.re = r
    rw [hSVD, trace_unitary_diagonal U V c s]
    exact hw.2.2.2

/-- The zero branch uses the zero test and does not normalize by a zero
Schatten norm. Every actual matrix therefore has an interior unit-ball
normer, chosen from that matrix before any source replacement. -/
theorem exists_interior_unitBall_normer (A : Matrix n n ℂ) {p : ℝ} (hp : 1 < p) :
    ∃ Y : Matrix n n ℂ,
      schattenNorm Y (p / (p - 1)) ≤ 1 ∧
      (Yᴴ * A).trace.re = schattenNorm A p := by
  by_cases hA : A = 0
  · subst A
    refine ⟨0, ?_, ?_⟩
    · rw [norm_zero (div_pos (lt_trans zero_lt_one hp) (sub_pos.mpr hp))]
      exact zero_le_one
    · rw [norm_zero (lt_trans zero_lt_one hp)]
      simp
  · obtain ⟨Y, hY, he⟩ := exists_interior_normer A hA hp
    exact ⟨Y, hY.le, he⟩

private theorem opnorm_entry (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let x : EuclideanSpace ℂ n := EuclideanSpace.single j 1
  have he : A.toEuclideanLin x i = A i j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, x, Matrix.mulVec]
  calc
    ‖A i j‖ = ‖A.toEuclideanLin x i‖ := by rw [he]
    _ ≤ ‖A.toEuclideanLin x‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖A‖ * ‖x‖ := Matrix.l2_opNorm_mulVec A x
    _ = ‖A‖ := by simp [x]

private theorem trace_against_svd (Y : Matrix n n ℂ)
    (U V : Matrix.unitaryGroup n ℂ) (s : n → ℝ) :
    (Yᴴ * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) *
      (V : Matrix n n ℂ)ᴴ)).trace.re =
      ∑ i, s i * (((V : Matrix n n ℂ)ᴴ * Yᴴ * U) i i).re := by
  have he : (Yᴴ * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) *
      (V : Matrix n n ℂ)ᴴ)).trace =
      (((V : Matrix n n ℂ)ᴴ * Yᴴ * U) *
        Matrix.diagonal (fun i => (s i : ℂ))).trace := by
    rw [show Yᴴ * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (s i : ℂ)) *
        (V : Matrix n n ℂ)ᴴ) =
        (Yᴴ * U * Matrix.diagonal (fun i => (s i : ℂ))) *
          (V : Matrix n n ℂ)ᴴ by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [he]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.mul_re, mul_comm]

/-- The p=1 endpoint is direct: the full operator norm of the test
bounds the trace pairing against the actual singular decomposition. -/
theorem trace_holder_one (Y Z : Matrix n n ℂ) :
    (Yᴴ * Z).trace.re ≤ ‖Y‖ * schattenNorm Z 1 := by
  obtain ⟨U, V, hZ⟩ :=
    D5.S3.Quantum.Foundation.FiniteTraceDistance.exists_svd_sqrt_eigenvalues Z
  have hZ : Z = (U : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (singularValues Z i : ℂ)) * (V : Matrix n n ℂ)ᴴ := by
    simpa only [singularValues, Matrix.conjTranspose_conjTranspose] using hZ
  have hn : schattenNorm Z 1 = ∑ i, singularValues Z i := by
    conv_lhs => rw [hZ]
    rw [norm_unitary_diagonal U V _ (singularValues_nonneg Z) (by norm_num)]
    simp
  have hc : ‖(V : Matrix n n ℂ)ᴴ * Yᴴ * U‖ = ‖Y‖ := by
    rw [CStarRing.norm_mul_coe_unitary]
    change ‖((star V : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * Yᴴ‖ = ‖Y‖
    rw [CStarRing.norm_coe_unitary_mul (star V), Matrix.l2_opNorm_conjTranspose]
  calc
    (Yᴴ * Z).trace.re =
        ∑ i, singularValues Z i * (((V : Matrix n n ℂ)ᴴ * Yᴴ * U) i i).re := by
      conv_lhs => rw [hZ]
      exact trace_against_svd Y U V _
    _ ≤ ∑ i, singularValues Z i * ‖Y‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        ((Complex.re_le_norm _).trans ((opnorm_entry _ i i).trans_eq hc))
        (singularValues_nonneg Z i)
    _ = ‖Y‖ * schattenNorm Z 1 := by rw [← Finset.sum_mul, hn, mul_comm]

/-- The infinity endpoint uses the SAME direct trace/operator endpoint
with the two actual matrices interchanged, and complex trace conjugation. -/
theorem trace_holder_infinity (Y Z : Matrix n n ℂ) :
    (Yᴴ * Z).trace.re ≤ schattenNorm Y 1 * ‖Z‖ := by
  have he : (Yᴴ * Z).trace.re = (Zᴴ * Y).trace.re := by
    have ht := Matrix.trace_conjTranspose (Yᴴ * Z)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_re] using congrArg Complex.re ht.symm
  rw [he, mul_comm]
  exact trace_holder_one Z Y

/-- Every matrix, including zero and singular matrices, has an actual
operator-unit-ball trace normer. This proves the p=1 normer endpoint
without an infinite exponent in the finite product inequality. -/
theorem exists_one_unitBall_normer (A : Matrix n n ℂ) :
    ∃ Y : Matrix n n ℂ, ‖Y‖ ≤ 1 ∧ (Yᴴ * A).trace.re = schattenNorm A 1 := by
  classical
  obtain ⟨U, V, hA⟩ :=
    D5.S3.Quantum.Foundation.FiniteTraceDistance.exists_svd_sqrt_eigenvalues A
  have hA : A = (U : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (singularValues A i : ℂ)) * (V : Matrix n n ℂ)ᴴ := by
    simpa only [singularValues, Matrix.conjTranspose_conjTranspose] using hA
  let c := fun i => if singularValues A i = 0 then (0 : ℝ) else 1
  let Y := (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) *
    (V : Matrix n n ℂ)ᴴ
  refine ⟨Y, ?_, ?_⟩
  · change ‖(U : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) *
      (V : Matrix n n ℂ)ᴴ‖ ≤ 1
    rw [show (V : Matrix n n ℂ)ᴴ =
        ((star V : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) from rfl,
      CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    dsimp [c]
    split_ifs <;> norm_num
  · have hn : schattenNorm A 1 = ∑ i, singularValues A i := by
      conv_lhs => rw [hA]
      rw [norm_unitary_diagonal U V _ (singularValues_nonneg A) (by norm_num)]
      simp
    change (Yᴴ * A).trace.re = _
    conv_lhs => rw [hA]
    rw [trace_unitary_diagonal U V c _, hn]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [c]
    split_ifs with h <;> simp [h]

/-- An actual trace-unit-ball normer of the operator norm is obtained
from one maximal singular direction. Ties require no uniqueness, and the
zero matrix uses a zero test. -/
theorem exists_infinity_unitBall_normer (A : Matrix n n ℂ) :
    ∃ Y : Matrix n n ℂ, schattenNorm Y 1 ≤ 1 ∧ (Yᴴ * A).trace.re = ‖A‖ := by
  classical
  by_cases hzero : A = 0
  · subst A
    exact ⟨0, by rw [norm_zero (by norm_num)]; norm_num, by simp⟩
  obtain ⟨U, V, hA⟩ :=
    D5.S3.Quantum.Foundation.FiniteTraceDistance.exists_svd_sqrt_eigenvalues A
  have hA : A = (U : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (singularValues A i : ℂ)) * (V : Matrix n n ℂ)ᴴ := by
    simpa only [singularValues, Matrix.conjTranspose_conjTranspose] using hA
  have hex : ∃ i, 0 < singularValues A i := by
    by_contra hn
    push_neg at hn
    have hs : singularValues A = 0 :=
      funext (fun i => le_antisymm (hn i) (singularValues_nonneg A i))
    apply hzero
    simpa only [hs, Pi.zero_apply, Complex.ofReal_zero, Matrix.diagonal_zero,
      Matrix.mul_zero, Matrix.zero_mul] using hA
  obtain ⟨i₀, hi₀⟩ := hex
  letI : Nonempty n := ⟨i₀⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ (singularValues A)
    Finset.univ_nonempty
  have hn : ‖A‖ = singularValues A j := by
    conv_lhs => rw [hA]
    rw [show (V : Matrix n n ℂ)ᴴ =
        ((star V : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) from rfl,
      CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (singularValues_nonneg A j)).mpr
      intro i
      simpa [Complex.norm_real, abs_of_nonneg (singularValues_nonneg A i)] using
        hmax i (Finset.mem_univ i)
    · simpa [Complex.norm_real, abs_of_nonneg (singularValues_nonneg A j)] using
        norm_le_pi_norm (fun i => (singularValues A i : ℂ)) j
  let c : n → ℝ := Pi.single j 1
  let Y := (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) *
    (V : Matrix n n ℂ)ᴴ
  refine ⟨Y, ?_, ?_⟩
  · have hc : ∀ i, 0 ≤ c i := by
      intro i
      by_cases h : i = j <;> simp [c, Pi.single_apply, h]
    change schattenNorm Y 1 ≤ 1
    rw [norm_unitary_diagonal U V c hc (by norm_num)]
    simp [c]
  · change (Yᴴ * A).trace.re = _
    conv_lhs => rw [hA]
    rw [trace_unitary_diagonal U V c _, hn]
    simp [c, Pi.single_apply]

end D5.S3.Quantum.Matrix.QuadraticModulus.FiniteSchatten
