/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/RectangularSchatten
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/RectangularSchatten
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: Actual rectangular modulus norms and trace duality agree with literal square padding. -/

import D5.S3.Quantum.Matrix.QuadraticModulus.SchattenDuality
import D5.S3.Quantum.Matrix.QuadraticModulus.SupportedSource
import D5.S3.Quantum.Algebra.GramUnitaryExtension
import D5.S3.Quantum.Hiai.InverseMeanVariational
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# The full rectangular carrier

The actual right modulus is sqrt(Z* Z), with every complex row and column
retained. Literal zero padding preserves its Schatten quantities and trace
pairing. A genuine equal-Gram unitary extension supplies the polar carrier;
no normer, whitening or independent positive covariance is fitted.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace D5.S3.Quantum.Matrix.QuadraticModulus.RectangularSchatten

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private def cornerHom : Matrix n n ℂ →⋆ₙₐ[ℂ] Matrix (m ⊕ n) (m ⊕ n) ℂ where
  toFun := rightGramCorner
  map_zero' := by ext i j; cases i <;> cases j <;> rfl
  map_add' A B := by ext i j; cases i <;> cases j <;> rfl
  map_mul' A B := by
    simp [rightGramCorner, Matrix.fromBlocks_multiply]
  map_smul' z A := by
    ext i j
    cases i <;> cases j <;> simp [rightGramCorner, Matrix.fromBlocks]
  map_star' A := by
    simp [rightGramCorner, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose]

private theorem cornerHom_injective : Function.Injective (cornerHom (m := m) (n := n)) := by
  intro A B h
  ext i j
  exact congrArg (fun M => M (Sum.inr i) (Sum.inr j)) h

private theorem trace_corner (G : Matrix n n ℂ) :
    (rightGramCorner (m := m) G).trace = G.trace := by
  simp [rightGramCorner, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks]

private theorem norm_corner (G : Matrix n n ℂ) :
    ‖rightGramCorner (m := m) G‖ = ‖G‖ :=
  NonUnitalStarAlgHom.norm_map (cornerHom (m := m)) cornerHom_injective G

private theorem corner_crossGram (A B : Matrix n n ℂ) :
    (rightGramCorner (m := m) A)ᴴ * rightGramCorner (m := m) B =
      rightGramCorner (m := m) (Aᴴ * B) := by
  change star (cornerHom (m := m) A) * cornerHom (m := m) B =
    cornerHom (m := m) (star A * B)
  rw [map_mul, map_star]

/-- Literal padding preserves the actual full rectangular operator norm. -/
theorem opnorm_padding (Z : Matrix m n ℂ) : ‖rectangularPad Z‖ = ‖Z‖ := by
  have h₁ := Matrix.l2_opNorm_conjTranspose_mul_self (rectangularPad Z)
  have h₂ := Matrix.l2_opNorm_conjTranspose_mul_self Z
  rw [rectangularPad_crossGram, norm_corner] at h₁
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [pow_two] using h₁.symm.trans h₂

private theorem corner_rpow {G : Matrix n n ℂ} (hG : 0 ≤ G)
    {r : ℝ} (hr : 0 < r) :
    cornerHom (m := m) (CFC.rpow G r) =
      CFC.rpow (cornerHom (m := m) G) r := by
  let φ := cornerHom (m := m) (n := n)
  have hφ : Continuous φ := (NonUnitalStarAlgHom.isometry φ cornerHom_injective).continuous
  have hφG : 0 ≤ φ G := by
    simpa using (NonUnitalStarAlgHom.toOrderEmbedding φ cornerHom_injective).monotone hG
  have hf₀ : (0 : ℝ≥0) ^ r = 0 := NNReal.zero_rpow (ne_of_gt hr)
  have he := φ.map_cfcₙ (fun x : ℝ≥0 => x ^ r) G
    (by fun_prop) hf₀ hφ hG hφG
  simpa only [cfcₙ_eq_cfc, CFC.rpow] using he

private theorem norm_corner_finite (A : Matrix n n ℂ) {p : ℝ} (hp : 0 < p) :
    schattenNorm (rightGramCorner (m := m) A) p = schattenNorm A p := by
  apply (Real.rpow_left_inj (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _) hp.ne').mp
  rw [D5.S3.Quantum.Hiai.InverseMeanVariational.norm_rpow_gram _ hp,
    D5.S3.Quantum.Hiai.InverseMeanVariational.norm_rpow_gram _ hp]
  change (CFC.rpow ((cornerHom (m := m) A)ᴴ * cornerHom (m := m) A) (p / 2)).trace.re =
    (CFC.rpow (Aᴴ * A) (p / 2)).trace.re
  rw [show (cornerHom (m := m) A)ᴴ * cornerHom (m := m) A =
      cornerHom (m := m) (Aᴴ * A) from corner_crossGram A A,
    ← corner_rpow (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
    (half_pos hp)]
  exact congrArg Complex.re (trace_corner _)

/-- A unitary on the complete padded codomain relates the SAME actual
rectangular input to its positive right modulus. Every rank is covered. -/
theorem exists_polar_padding (Z : Matrix m n ℂ) :
    ∃ U : Matrix.unitaryGroup (m ⊕ n) ℂ,
      rectangularPad Z = (U : Matrix (m ⊕ n) (m ⊕ n) ℂ) *
        rightGramCorner (m := m) (CFC.sqrt (Zᴴ * Z)) := by
  let P := CFC.sqrt (Zᴴ * Z)
  have hP : P.IsHermitian := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hPP : Pᴴ * P = Zᴴ * Z := by
    rw [hP.eq]
    exact CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self Z).nonneg
  apply D5.S3.Quantum.Algebra.GramUnitaryExtension.exists_unitary_mul_eq_of_conjTranspose_mul_eq
  rw [rectangularPad_crossGram]
  rw [corner_crossGram P P, hPP]

/-- The padded finite Schatten norm is exactly the norm of the actual
right modulus, including zero and singular rectangular inputs. -/
theorem finite_norm_padding (Z : Matrix m n ℂ) {p : ℝ} (hp : 0 < p) :
    schattenNorm (rectangularPad Z) p = schattenNorm (CFC.sqrt (Zᴴ * Z)) p := by
  obtain ⟨U, hU⟩ := exists_polar_padding Z
  rw [hU, FiniteSchatten.norm_unitary_left U _ hp, norm_corner_finite _ hp]

/-- Full rectangular finite-exponent trace duality, at the SAME real
exponents, with norms of the actual right moduli. -/
theorem trace_holder (Y Z : Matrix m n ℂ) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 = 1 / q + 1 / p) :
    (Yᴴ * Z).trace.re ≤
      schattenNorm (CFC.sqrt (Yᴴ * Y)) q * schattenNorm (CFC.sqrt (Zᴴ * Z)) p := by
  have hh := FiniteSchatten.trace_holder (rectangularPad Y) (rectangularPad Z) hp hq hpq
  simpa only [rectangularPad_trace_pairing, finite_norm_padding _ hp,
    finite_norm_padding _ hq] using hh

/-- The rectangular p=1 endpoint is direct and uses the full operator norm. -/
theorem trace_holder_one (Y Z : Matrix m n ℂ) :
    (Yᴴ * Z).trace.re ≤ ‖Y‖ * schattenNorm (CFC.sqrt (Zᴴ * Z)) 1 := by
  have hh := FiniteSchatten.trace_holder_one (rectangularPad Y) (rectangularPad Z)
  simpa only [rectangularPad_trace_pairing, opnorm_padding,
    finite_norm_padding _ (by norm_num : (0 : ℝ) < 1)] using hh

/-- The rectangular infinity endpoint is obtained directly from its
trace/operator dual endpoint, without an infinity substitution in Holder. -/
theorem trace_holder_infinity (Y Z : Matrix m n ℂ) :
    (Yᴴ * Z).trace.re ≤ schattenNorm (CFC.sqrt (Yᴴ * Y)) 1 * ‖Z‖ := by
  have hh := FiniteSchatten.trace_holder_infinity (rectangularPad Y) (rectangularPad Z)
  simpa only [rectangularPad_trace_pairing, opnorm_padding,
    finite_norm_padding _ (by norm_num : (0 : ℝ) < 1)] using hh

private def rightHermitian (Z : Matrix m n ℂ) :
    (CFC.sqrt (Zᴴ * Z)).IsHermitian := (CFC.sqrt_nonneg _).isSelfAdjoint

private def polarTest (Z : Matrix m n ℂ) (K : Matrix n n ℂ) : Matrix m n ℂ :=
  Z * (supportedInverse (rightHermitian Z) * K)

private theorem pad_mul_corner (Z : Matrix m n ℂ) (B : Matrix n n ℂ) :
    rectangularPad (Z * B) = rectangularPad Z * rightGramCorner (m := m) B := by
  simp [rectangularPad, rightGramCorner, Matrix.fromBlocks_multiply]

private theorem polarTest_padding (Z : Matrix m n ℂ) (K : Matrix n n ℂ)
    (hK : supportProjection (rightHermitian Z) * K = K) :
    ∃ U : Matrix.unitaryGroup (m ⊕ n) ℂ,
      rectangularPad Z = (U : Matrix (m ⊕ n) (m ⊕ n) ℂ) *
        rightGramCorner (m := m) (CFC.sqrt (Zᴴ * Z)) ∧
      rectangularPad (polarTest Z K) =
        (U : Matrix (m ⊕ n) (m ⊕ n) ℂ) * rightGramCorner (m := m) K := by
  obtain ⟨U, hU⟩ := exists_polar_padding Z
  refine ⟨U, hU, ?_⟩
  rw [polarTest, pad_mul_corner, hU, Matrix.mul_assoc]
  change (U : Matrix (m ⊕ n) (m ⊕ n) ℂ) *
    (cornerHom (m := m) (CFC.sqrt (Zᴴ * Z)) *
      cornerHom (m := m) (supportedInverse (rightHermitian Z) * K)) = _
  rw [← map_mul, ← Matrix.mul_assoc, source_mul_inverse (rightHermitian Z), hK]

private theorem polarTest_pairing (Z : Matrix m n ℂ) (K : Matrix n n ℂ) :
    (polarTest Z K)ᴴ * Z = Kᴴ * CFC.sqrt (Zᴴ * Z) := by
  have hPP : CFC.sqrt (Zᴴ * Z) * CFC.sqrt (Zᴴ * Z) = Zᴴ * Z :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self Z).nonneg
  have hInv : supportedInverse (rightHermitian Z) * (Zᴴ * Z) = CFC.sqrt (Zᴴ * Z) := by
    rw [← hPP, ← Matrix.mul_assoc, inverse_mul_source (rightHermitian Z),
      support_mul_source (rightHermitian Z)]
  simp only [polarTest, Matrix.conjTranspose_mul,
    (supportedInverse_isHermitian (rightHermitian Z)).eq, Matrix.mul_assoc]
  rw [hInv]

private def spectralForm {P : Matrix n n ℂ} (hP : P.IsHermitian) (c : n → ℝ) :
    Matrix n n ℂ :=
  Matrix.conjStarAlgAut ℂ _ hP.eigenvectorUnitary (Matrix.diagonal (fun i => (c i : ℂ)))

private theorem spectralForm_supported {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (c : n → ℝ) (hc : ∀ i, hP.eigenvalues i = 0 → c i = 0) :
    supportProjection hP * spectralForm hP c = spectralForm hP c := by
  unfold supportProjection spectralForm Matrix.IsHermitian.cfc
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  congr 1
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : hP.eigenvalues i = 0 <;> simp [Function.comp_def, hi, hc i]

/-- One actual rectangular test realizes the full spectral coefficient
family of its SAME right modulus. The kernel condition is proved for the
chosen coefficients before transfer through the genuine polar carrier.
The same test has every displayed norm and pairing simultaneously. -/
theorem exists_spectral_test (Z : Matrix m n ℂ) (c : n → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hzero : ∀ i, (rightHermitian Z).eigenvalues i = 0 → c i = 0) :
    ∃ Y : Matrix m n ℂ,
      (∀ q : ℝ, 0 < q → schattenNorm (CFC.sqrt (Yᴴ * Y)) q =
        (∑ i, c i ^ q) ^ (1 / q)) ∧
      ‖Y‖ = ‖(fun i => (c i : ℂ))‖ ∧
      (Yᴴ * Z).trace.re = ∑ i, c i * (rightHermitian Z).eigenvalues i := by
  let hP := rightHermitian Z
  let K := spectralForm hP c
  have hK : supportProjection hP * K = K := spectralForm_supported hP c hzero
  obtain ⟨U, hUZ, hUY⟩ := polarTest_padding Z K hK
  let V := hP.eigenvectorUnitary
  have hKform : K = (V : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) *
      (V : Matrix n n ℂ)ᴴ := by
    simp only [K, spectralForm, Matrix.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, V]
  have hPform : CFC.sqrt (Zᴴ * Z) = (V : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) * (V : Matrix n n ℂ)ᴴ := by
    simpa only [Matrix.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, V] using hP.spectral_theorem
  refine ⟨polarTest Z K, ?_, ?_, ?_⟩
  · intro q hq
    rw [← finite_norm_padding _ hq, hUY, FiniteSchatten.norm_unitary_left U _ hq,
      norm_corner_finite _ hq, hKform, FiniteSchatten.norm_unitary_diagonal V V c hc hq]
  · rw [← opnorm_padding, hUY, CStarRing.norm_coe_unitary_mul, norm_corner, hKform,
      ← Matrix.star_eq_conjTranspose, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  · rw [polarTest_pairing]
    conv_lhs => rw [hKform, hPform]
    exact FiniteSchatten.trace_unitary_diagonal V V c _

private theorem modulus_spectral_norm (Z : Matrix m n ℂ) {p : ℝ} (hp : 0 < p) :
    schattenNorm (CFC.sqrt (Zᴴ * Z)) p =
      (∑ i, (rightHermitian Z).eigenvalues i ^ p) ^ (1 / p) := by
  let hP := rightHermitian Z
  let U := hP.eigenvectorUnitary
  have hspec : CFC.sqrt (Zᴴ * Z) = (U : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
    simpa only [Matrix.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, U] using hP.spectral_theorem
  have ht : ∀ i, 0 ≤ hP.eigenvalues i := (CFC.sqrt_nonneg _).posSemidef.eigenvalues_nonneg
  calc
    _ = schattenNorm ((U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) * (U : Matrix n n ℂ)ᴴ) p :=
      congrArg (fun A => schattenNorm A p) hspec
    _ = _ := FiniteSchatten.norm_unitary_diagonal U U _ ht hp

/-- The full rectangular operator norm equals the operator norm of its
actual positive right modulus, including zero and singular matrices. -/
theorem opnorm_modulus (Z : Matrix m n ℂ) : ‖CFC.sqrt (Zᴴ * Z)‖ = ‖Z‖ := by
  have hP : (CFC.sqrt (Zᴴ * Z)).IsHermitian := rightHermitian Z
  have hPP : (CFC.sqrt (Zᴴ * Z))ᴴ * CFC.sqrt (Zᴴ * Z) = Zᴴ * Z := by
    rw [hP.eq]
    exact CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self Z).nonneg
  have h₁ := Matrix.l2_opNorm_conjTranspose_mul_self (CFC.sqrt (Zᴴ * Z))
  have h₂ := Matrix.l2_opNorm_conjTranspose_mul_self Z
  rw [hPP] at h₁
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [pow_two] using h₁.symm.trans h₂

private theorem modulus_ne_zero {Z : Matrix m n ℂ} (hZ : Z ≠ 0) :
    CFC.sqrt (Zᴴ * Z) ≠ 0 := by
  intro h
  have he := CFC.sqrt_mul_sqrt_self (Zᴴ * Z)
    (Matrix.posSemidef_conjTranspose_mul_self Z).nonneg
  rw [h, Matrix.zero_mul] at he
  apply hZ
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (by rw [← he, Matrix.trace_zero])

/-- At every chosen interior real exponent, an actual rectangular
unit-ball normer exists. The SAME spectral coefficients supply its
support, dual norm and exact pairing. Zero inputs are direct. -/
theorem exists_interior_normer (Z : Matrix m n ℂ) {p : ℝ} (hp : 1 < p) :
    ∃ Y : Matrix m n ℂ,
      schattenNorm (CFC.sqrt (Yᴴ * Y)) (p / (p - 1)) ≤ 1 ∧
      (Yᴴ * Z).trace.re = schattenNorm (CFC.sqrt (Zᴴ * Z)) p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 (sub_pos.mpr hp)
  by_cases hZ : Z = 0
  · subst Z
    refine ⟨0, ?_, ?_⟩
    · simpa [FiniteSchatten.norm_zero hq] using (zero_le_one : (0 : ℝ) ≤ 1)
    · simp [FiniteSchatten.norm_zero hp0]
  let t := (rightHermitian Z).eigenvalues
  have ht : ∀ i, 0 ≤ t i := (CFC.sqrt_nonneg _).posSemidef.eigenvalues_nonneg
  let r := schattenNorm (CFC.sqrt (Zᴴ * Z)) p
  have hr : 0 < r := FiniteSchatten.norm_pos _ (modulus_ne_zero hZ) hp0
  have hsum : 0 ≤ ∑ i, t i ^ p :=
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (ht i) p)
  have hrp : r ^ p = ∑ i, t i ^ p := by
    rw [show r = (∑ i, t i ^ p) ^ (1 / p) from modulus_spectral_norm Z hp0,
      ← Real.rpow_mul hsum, one_div_mul_cancel (ne_of_gt hp0), Real.rpow_one]
  let c := fun i => (t i / r) ^ (p - 1)
  have hw := FiniteSchatten.interior_weights t ht r hr hp hrp
  obtain ⟨Y, hnorm, hop, hpair⟩ := exists_spectral_test Z c hw.1 hw.2.1
  refine ⟨Y, ?_, ?_⟩
  · have hy := hnorm q hq
    rw [show (∑ i, c i ^ q) = 1 from hw.2.2.1, Real.one_rpow] at hy
    exact hy.le
  · exact hpair.trans hw.2.2.2

/-- The actual rectangular p=1 normer is the polar support test; no
infinite exponent is fed to the finite Holder supplier. -/
theorem exists_one_normer (Z : Matrix m n ℂ) :
    ∃ Y : Matrix m n ℂ, ‖Y‖ ≤ 1 ∧
      (Yᴴ * Z).trace.re = schattenNorm (CFC.sqrt (Zᴴ * Z)) 1 := by
  classical
  let t := (rightHermitian Z).eigenvalues
  let c := fun i => if t i = 0 then (0 : ℝ) else 1
  have hc : ∀ i, 0 ≤ c i := by intro i; dsimp [c]; split_ifs <;> norm_num
  have hzero : ∀ i, t i = 0 → c i = 0 := by intro i hi; simp [c, hi]
  obtain ⟨Y, hn, hop, he⟩ := exists_spectral_test Z c hc hzero
  refine ⟨Y, ?_, ?_⟩
  · rw [hop]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    dsimp [c]
    split_ifs <;> norm_num
  · rw [he, modulus_spectral_norm Z (by norm_num)]
    simp only [Real.rpow_one, div_self (by norm_num : (1 : ℝ) ≠ 0)]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [c]
    split_ifs with h <;> simp [h]

/-- The actual rectangular infinity normer uses one maximal positive
spectral direction. Every tie is allowed; the zero case uses no inverse. -/
theorem exists_infinity_normer (Z : Matrix m n ℂ) :
    ∃ Y : Matrix m n ℂ, schattenNorm (CFC.sqrt (Yᴴ * Y)) 1 ≤ 1 ∧
      (Yᴴ * Z).trace.re = ‖Z‖ := by
  classical
  by_cases hZ : Z = 0
  · subst Z
    refine ⟨0, ?_, by simp⟩
    simp [FiniteSchatten.norm_zero (by norm_num : (0 : ℝ) < 1)]
  let hP := rightHermitian Z
  let t := hP.eigenvalues
  have ht : ∀ i, 0 ≤ t i := (CFC.sqrt_nonneg _).posSemidef.eigenvalues_nonneg
  have hex : ∃ i, 0 < t i := by
    by_contra hn
    push_neg at hn
    have he : t = 0 := funext (fun i => le_antisymm (hn i) (ht i))
    apply modulus_ne_zero hZ
    have hs := hP.spectral_theorem
    simpa only [← t, he, Function.comp_def, Pi.zero_apply, Complex.ofReal_zero,
      Matrix.diagonal_zero, map_zero] using hs
  obtain ⟨i₀, hi₀⟩ := hex
  letI : Nonempty n := ⟨i₀⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  have htj : 0 < t j := lt_of_lt_of_le hi₀ (hmax i₀ (Finset.mem_univ i₀))
  have hnorm : ‖Z‖ = t j := by
    rw [← opnorm_modulus Z]
    have hs := hP.spectral_theorem
    conv_lhs => rw [hs]
    rw [Matrix.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (ht j)).mpr
      intro i
      simpa [Complex.norm_real, abs_of_nonneg (ht i)] using hmax i (Finset.mem_univ i)
    · simpa [Complex.norm_real, abs_of_nonneg (ht j)] using
        norm_le_pi_norm (fun i => (t i : ℂ)) j
  let c : n → ℝ := Pi.single j 1
  have hc : ∀ i, 0 ≤ c i := by
    intro i
    by_cases hi : i = j <;> simp [c, Pi.single_apply, hi]
  have hzero : ∀ i, t i = 0 → c i = 0 := by
    intro i hi
    have hij : i ≠ j := by intro h; subst i; linarith
    simp [c, Pi.single_apply, hij]
  obtain ⟨Y, hn, hop, he⟩ := exists_spectral_test Z c hc hzero
  refine ⟨Y, ?_, ?_⟩
  · have hy := hn 1 (by norm_num)
    simpa [c] using hy.le
  · rw [he, hnorm]
    simp [c]

/-- The finite-p dual quantity has the direct operator endpoint at one
and the conjugate real exponent in the interior. -/
theorem finite_trace_duality (Y Z : Matrix m n ℂ) {p : ℝ} (hp : 1 ≤ p) :
    (Yᴴ * Z).trace.re ≤
      (if p = 1 then ‖Y‖ else
        schattenNorm (CFC.sqrt (Yᴴ * Y)) (p / (p - 1))) *
          schattenNorm (CFC.sqrt (Zᴴ * Z)) p := by
  by_cases hp1 : p = 1
  · subst p
    simpa only [if_pos rfl] using trace_holder_one Y Z
  · have hp' : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    have hp0 : 0 < p := lt_trans zero_lt_one hp'
    have hq : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp')
    have he : 1 = 1 / (p / (p - 1)) + 1 / p := by
      field_simp
      ring
    simpa only [if_neg hp1] using trace_holder Y Z hp0 hq he

/-- EVERY actual rectangular input and EVERY finite real p at least one
has a constructed common test that is globally bounded at the SAME p
and attains the input's norm. Its dual quantity is one at nonzero inputs.
No test, optimizer or normer is assumed. -/
theorem exists_finite_normer (Z : Matrix m n ℂ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ Y : Matrix m n ℂ,
      (if p = 1 then ‖Y‖ else
        schattenNorm (CFC.sqrt (Yᴴ * Y)) (p / (p - 1))) ≤ 1 ∧
      (∀ X : Matrix m n ℂ, (Yᴴ * X).trace.re ≤
        schattenNorm (CFC.sqrt (Xᴴ * X)) p) ∧
      (Yᴴ * Z).trace.re = schattenNorm (CFC.sqrt (Zᴴ * Z)) p ∧
      (Z ≠ 0 → (if p = 1 then ‖Y‖ else
        schattenNorm (CFC.sqrt (Yᴴ * Y)) (p / (p - 1))) = 1) := by
  have hex : ∃ Y : Matrix m n ℂ,
      (if p = 1 then ‖Y‖ else
        schattenNorm (CFC.sqrt (Yᴴ * Y)) (p / (p - 1))) ≤ 1 ∧
      (Yᴴ * Z).trace.re = schattenNorm (CFC.sqrt (Zᴴ * Z)) p := by
    by_cases hp1 : p = 1
    · subst p
      simpa only [if_pos rfl] using exists_one_normer Z
    · have hp' : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      simpa only [if_neg hp1] using exists_interior_normer Z hp'
  obtain ⟨Y, hY, he⟩ := hex
  refine ⟨Y, hY, ?_, he, ?_⟩
  · intro X
    exact (finite_trace_duality Y X hp).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hY
        (schattenNorm_nonneg (CFC.sqrt (Xᴴ * X)) p))
  · intro hZ
    have hr := FiniteSchatten.norm_pos (CFC.sqrt (Zᴴ * Z)) (modulus_ne_zero hZ)
      (lt_of_lt_of_le zero_lt_one hp)
    have hb := finite_trace_duality Y Z hp
    rw [he] at hb
    have hg : 1 ≤ (if p = 1 then ‖Y‖ else
        schattenNorm (CFC.sqrt (Yᴴ * Y)) (p / (p - 1))) :=
      (mul_le_mul_iff_of_pos_right hr).mp (by simpa only [one_mul] using hb)
    exact le_antisymm hY hg

/-- The infinity normer is likewise an actual globally bounded test,
with trace dual quantity one whenever the input is nonzero. -/
theorem exists_operator_normer (Z : Matrix m n ℂ) :
    ∃ Y : Matrix m n ℂ, schattenNorm (CFC.sqrt (Yᴴ * Y)) 1 ≤ 1 ∧
      (∀ X : Matrix m n ℂ, (Yᴴ * X).trace.re ≤ ‖X‖) ∧
      (Yᴴ * Z).trace.re = ‖Z‖ ∧
      (Z ≠ 0 → schattenNorm (CFC.sqrt (Yᴴ * Y)) 1 = 1) := by
  obtain ⟨Y, hY, he⟩ := exists_infinity_normer Z
  refine ⟨Y, hY, ?_, he, ?_⟩
  · intro X
    exact (trace_holder_infinity Y X).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hY (norm_nonneg X))
  · intro hZ
    have hr : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
    have hb := trace_holder_infinity Y Z
    rw [he] at hb
    have hg : 1 ≤ schattenNorm (CFC.sqrt (Yᴴ * Y)) 1 :=
      (mul_le_mul_iff_of_pos_right hr).mp (by simpa only [one_mul] using hb)
    exact le_antisymm hY hg

/-- The SAME actual Cartesian stack has right modulus Q of the original.
All complex phases, both components and all output rows are retained. -/
theorem hermitianStack_modulus (H : Fin 2 → Matrix n n ℂ)
    (hH : ∀ a, (H a).IsHermitian) :
    CFC.sqrt ((hermitianStack H)ᴴ * hermitianStack H) =
      quadraticModulus (H 0 + Complex.I • H 1) := by
  unfold quadraticModulus
  rw [hermitianStack_gram_of_isHermitian H hH, cartesian_square (hH 0) (hH 1)]
  simp only [Fin.sum_univ_two]

/-- The full actual Cartesian stack is real linear on complex originals.
The canonical Mathlib real and imaginary self-adjoint parts are reused. -/
def stackMap : Matrix n n ℂ →ₗ[ℝ] Matrix (Fin 2 × n) n ℂ where
  toFun A := hermitianStack ![(realPart A : Matrix n n ℂ), (imaginaryPart A : Matrix n n ℂ)]
  map_add' A B := by
    ext i j
    rcases i with ⟨a, i⟩
    fin_cases a <;> simp [hermitianStack, map_add]
  map_smul' r A := by
    ext i j
    rcases i with ⟨a, i⟩
    fin_cases a <;> simp [hermitianStack, map_smul]

/-- For EVERY complex original, the full stack's actual right modulus
is its quadratic modulus. No normality, rank or invertibility is assumed. -/
theorem stackMap_modulus (A : Matrix n n ℂ) :
    CFC.sqrt ((stackMap A)ᴴ * stackMap A) = quadraticModulus A := by
  let H : Fin 2 → Matrix n n ℂ :=
    ![(realPart A : Matrix n n ℂ), (imaginaryPart A : Matrix n n ℂ)]
  have hH : ∀ a, (H a).IsHermitian := by
    intro a
    fin_cases a
    · exact (realPart A).property
    · exact (imaginaryPart A).property
  have he := hermitianStack_modulus H hH
  change CFC.sqrt ((hermitianStack H)ᴴ * hermitianStack H) = _
  simpa [H, realPart_add_I_smul_imaginaryPart] using he

/-- The finite Schatten quantity of the literal full padded stack equals
the SAME-exponent quantity of the actual quadratic modulus. -/
theorem finite_stack_norm (A : Matrix n n ℂ) {p : ℝ} (hp : 0 < p) :
    schattenNorm (rectangularPad (stackMap A)) p = schattenNorm (quadraticModulus A) p := by
  rw [finite_norm_padding _ hp, stackMap_modulus]

/-- The full rectangular operator stack equals the operator norm of the
actual quadratic modulus, without using the norm of the unstacked A. -/
theorem operator_stack_norm (A : Matrix n n ℂ) : ‖stackMap A‖ = ‖quadraticModulus A‖ := by
  rw [← opnorm_modulus (stackMap A), stackMap_modulus]

end D5.S3.Quantum.Matrix.QuadraticModulus.RectangularSchatten
