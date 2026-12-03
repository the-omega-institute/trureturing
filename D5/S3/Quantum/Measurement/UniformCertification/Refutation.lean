/- GID: D5/S3/Quantum/Measurement/UniformCertification/Refutation
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/UniformCertification/Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Measurement/UniformCertification/Protocol.claim; result=D5/S3/Quantum/Measurement/UniformCertification/Refutation.result; claim=D5/S3/Quantum/Measurement/UniformCertification/Protocol.claim
   digest: The general purity-promise implication in Mao-Wang-Gu-Li Conjecture 2 fails. -/

import D5.S3.Quantum.Measurement.UniformCertification.Protocol
import D5.S3.Quantum.Measurement.UniformCertification.Sampling
import D5.S3.Quantum.Measurement.UniformCertification.ZeroPadding
import D5.S3.Quantum.Measurement.UniformCertification.ComplexDistances
import D5.S3.Quantum.Measurement.UniformCertification.SingletAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.UniformCertification

open Matrix BigOperators
open scoped Matrix ComplexOrder
noncomputable section

/-! ### Rational witness -/

/-- The coefficients of the target amplitude in the singlet columns. -/
def targetCoefficients : Fin 5 → ℚ := ![3, -4, -3, -8, -5]

/-- The mixed state's coefficient matrix in the same columns. -/
def mixedCoefficients : Matrix (Fin 5) (Fin 5) ℚ :=
  !![15, -9, -6, -19, -12;
     -9, 16, 8, 27, 16;
     -6, 8, 9, 19, 14;
     -19, 27, 19, 54, 35;
     -12, 16, 14, 35, 25]

private def lower : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1, 0, 0, 0, 0;
     -3 / 5, 1, 0, 0, 0;
     -2 / 5, 22 / 53, 1, 0, 0;
     -19 / 15, 78 / 53, 261 / 253, 1, 0;
     -4 / 5, 44 / 53, 294 / 253, 855 / 1438, 1]

private def pivots : Fin 5 → ℚ := ![15, 53 / 5, 253 / 53, 1438 / 759, 1407 / 1438]

private theorem factorization :
    lower * diagonal pivots * lowerᵀ = mixedCoefficients := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The target's unnormalized amplitude. -/
def targetNumerator : Bits 6 → ℚ := singletColumns *ᵥ targetCoefficients

/-- The target numerator as a rank-one matrix. -/
def pureNumerator : Matrix (Bits 6) (Bits 6) ℚ :=
  vecMulVec targetNumerator targetNumerator

/-- The mixed numerator before the common normalization. -/
def mixedNumerator : Matrix (Bits 6) (Bits 6) ℚ :=
  singletColumns * mixedCoefficients * singletColumnsᵀ

/-- The normalized pure witness. -/
def pureState : Matrix (Bits 6) (Bits 6) ℚ := (596 : ℚ)⁻¹ • pureNumerator

/-- The normalized mixed witness. -/
def mixedState : Matrix (Bits 6) (Bits 6) ℚ := (596 : ℚ)⁻¹ • mixedNumerator

set_option maxRecDepth 100000 in
theorem target_norm : trace pureNumerator = 596 := by
  simp only [pureNumerator, trace, diag, vecMulVec]
  decide +kernel

set_option maxRecDepth 100000 in
theorem matching_diagonal : ∀ b : Bits 6, mixedNumerator b b = pureNumerator b b := by
  simp only [mixedNumerator, pureNumerator, Matrix.mul_apply, Matrix.transpose_apply,
    vecMulVec_apply, singletColumns, targetNumerator, Matrix.mulVec, dotProduct, of_apply]
  decide +kernel

set_option maxRecDepth 100000 in
theorem mixed_trace : trace mixedNumerator = 596 := by
  calc
    _ = trace pureNumerator := Finset.sum_congr rfl fun b _ => matching_diagonal b
    _ = _ := target_norm

private abbrev castRat := algebraMap ℚ ℂ

private lemma cast_transpose {ι κ : Type*} (A : Matrix ι κ ℚ) :
    Aᵀ.map castRat = (A.map castRat)ᴴ := by
  ext i j
  change ((A j i : ℚ) : ℂ) = star ((A j i : ℚ) : ℂ)
  rw [star_ratCast]

private lemma cast_diagonal :
    (diagonal pivots).map castRat = diagonal (fun i => castRat (pivots i)) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal, h]

private lemma coefficients_psd : (mixedCoefficients.map castRat).PosSemidef := by
  rw [← factorization]
  simp only [Matrix.map_mul, cast_transpose, cast_diagonal]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num [pivots, Complex.nonneg_iff]

/-- The matrix with the given mixed rational entries is positive semidefinite over ℂ. -/
theorem mixed_positive : (mixedState.map castRat).PosSemidef := by
  have h := coefficients_psd.mul_mul_conjTranspose_same columns
  have hnum : (mixedNumerator.map castRat).PosSemidef := by
    simpa only [mixedNumerator, Matrix.map_mul, cast_transpose, columns] using h
  have hs : 0 ≤ (596 : ℂ)⁻¹ := by norm_num [Complex.nonneg_iff]
  have he : mixedState.map castRat = (596 : ℂ)⁻¹ • mixedNumerator.map castRat := by
    ext i j
    simp [mixedState]
  rw [he]
  exact hnum.smul hs

set_option maxRecDepth 100000 in
theorem gram_fidelity_numerator :
    trace (pureNumerator * mixedNumerator) = 316768 := by
  simp only [pureNumerator, mixedNumerator, Matrix.mul_apply, Matrix.transpose_apply,
    vecMulVec, trace, diag]
  decide +kernel

theorem exact_fidelity :
    trace (pureState * mixedState) = (19798 : ℚ) / 22201 := by
  simp [pureState, mixedState, trace_smul]
  rw [gram_fidelity_numerator]
  norm_num

/-! ### Support in the computational and Hadamard bases -/

/-- The Hamming weight of a computational basis label. -/
def weight (b : Bits 6) : ℕ := ∑ i, (b i).val

/-- The unnormalized six-qubit Walsh transform. -/
def walsh : Matrix (Bits 6) (Bits 6) ℚ :=
  of fun b c => (-1) ^ (∑ i, (b i).val * (c i).val)

private abbrev bitLabel : Fin 64 ≃ Bits 6 := (finFunctionFinEquiv (m := 2) (n := 6)).symm

private def triples : Fin 20 → Fin 64 :=
  ![7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56]

private def excluded : Fin 15 → Fin 64 :=
  ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20]

private def recoveryRows : Fin 5 → Fin 64 := ![7, 11, 35, 49, 41]

private def recovery : Matrix (Fin 5) (Fin 5) ℚ :=
  !![0, 0, 0, 1, 1; 0, 0, 0, 1, 0; 0, 0, -1, 0, 0; 1, 1, 0, 0, 0; 1, 0, 0, 0, 0]

private def remainder : Matrix (Fin 20) (Fin 15) ℚ :=
  (1 / 4 : ℚ) •
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -1, -1, 1, -1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0;
    1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, -1, 1, 0, 0;
    1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1;
    0, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, -1, 0, -1, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1;
    -1, 0, 0, -1, 0, -1, -1, 0, -1, -1, 0, 0, -1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, -1, 1, -1, 0, 1, -1, 0, 0, 1, -1, 0, 0;
    -1, 0, -1, 0, -1, 0, -1, 0, 0, -1, -1, 0, 0, -1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1;
    0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, -1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0;
    1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0;
    1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]

private def A : Matrix (Fin 20) (Fin 5) ℚ :=
  of fun i j => singletColumns (bitLabel (triples i)) j

private def B : Matrix (Fin 5) (Fin 20) ℚ :=
  of fun i j => if recoveryRows i = triples j then 1 else 0

private def C : Matrix (Fin 15) (Fin 20) ℚ :=
  of fun i j => walsh (bitLabel (excluded i)) (bitLabel (triples j))

set_option maxRecDepth 100000 in
private lemma reconstruction : A * recovery * B + remainder * C = 1 := by
  ext i j
  have row : ∀ k : Fin 400,
      (A * recovery * B + remainder * C) ((finProdFinEquiv (m := 20) (n := 20)).symm k).1
        ((finProdFinEquiv (m := 20) (n := 20)).symm k).2 =
      (1 : Matrix (Fin 20) (Fin 20) ℚ) ((finProdFinEquiv (m := 20) (n := 20)).symm k).1
        ((finProdFinEquiv (m := 20) (n := 20)).symm k).2 := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, A, B, C,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, remainder]
    decide +kernel
  have h := row ((finProdFinEquiv (m := 20) (n := 20)) (i, j))
  rwa [Equiv.symm_apply_apply] at h

private lemma excluded_weight (i : Fin 15) : weight (bitLabel (excluded i)) ≠ 3 := by
  revert i
  decide +kernel

private lemma off_weight_columns (b : Bits 6) (hb : weight b ≠ 3) (j : Fin 5) :
    singletColumns b j = 0 := by
  have h : ∀ i : Fin 64, weight (bitLabel i) ≠ 3 →
      ∀ j : Fin 5, singletColumns (bitLabel i) j = 0 := by decide +kernel
  simpa using h (bitLabel.symm b) (by simpa) j

private lemma triples_injective : Function.Injective triples := by
  intro i j h
  have verified : ∀ a b : Fin 20, triples a = triples b → a = b := by decide +kernel
  exact verified i j h

private lemma triples_cover (b : Bits 6) (hb : weight b = 3) :
    ∃ j : Fin 20, bitLabel (triples j) = b := by
  have h : ∀ i : Fin 64, weight (bitLabel i) = 3 → ∃ j : Fin 20, triples j = i := by
    decide +kernel
  obtain ⟨j, hj⟩ := h (bitLabel.symm b) (by simpa)
  exact ⟨j, by rw [hj, Equiv.apply_symm_apply]⟩

/-- Weight-three support in both bases forces a complex amplitude into the singlet span. -/
theorem singlet_span (v : Bits 6 → ℂ)
    (hz : ∀ b, weight b ≠ 3 → v b = 0)
    (hx : ∀ b, weight b ≠ 3 → (walsh.map castRat *ᵥ v) b = 0) :
    ∃ z : Fin 5 → ℂ, columns *ᵥ z = v := by
  let y : Fin 20 → ℂ := fun i => v (bitLabel (triples i))
  have hCy : C.map castRat *ᵥ y = 0 := by
    funext i
    rw [Pi.zero_apply, ← hx _ (excluded_weight i)]
    change ∑ j : Fin 20, castRat (C i j) * y j =
      ∑ b : Bits 6, castRat (walsh (bitLabel (excluded i)) b) * v b
    let embed : Fin 20 ↪ Bits 6 :=
      ⟨fun j => bitLabel (triples j), fun _ _ h => triples_injective (bitLabel.injective h)⟩
    let f (b : Bits 6) := castRat (walsh (bitLabel (excluded i)) b) * v b
    change (∑ j : Fin 20, f (embed j)) = _
    rw [← Finset.sum_map]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hb
    have hwt : weight b ≠ 3 := by
      intro h
      obtain ⟨j, hj⟩ := triples_cover b h
      exact hb (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
    simp [f, hz b hwt]
  let z := recovery.map castRat *ᵥ (B.map castRat *ᵥ y)
  have hrec := congrArg (fun M : Matrix (Fin 20) (Fin 20) ℚ => M.map castRat *ᵥ y)
    reconstruction
  change ((A * recovery * B + remainder * C).map castRat *ᵥ y) =
    (1 : Matrix (Fin 20) (Fin 20) ℚ).map castRat *ᵥ y at hrec
  have hmapped : (A * recovery * B + remainder * C).map castRat =
      A.map castRat * recovery.map castRat * B.map castRat +
        remainder.map castRat * C.map castRat := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
    ext i j
    exact map_add castRat _ _
  rw [hmapped, Matrix.map_one _ (map_zero castRat) (map_one castRat), Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCy, Matrix.mulVec_zero, add_zero,
    Matrix.one_mulVec] at hrec
  refine ⟨z, funext fun b => ?_⟩
  by_cases hb : weight b = 3
  · obtain ⟨j, rfl⟩ := triples_cover b hb
    exact congrFun hrec j
  · simp [hz b hb, Matrix.mulVec, dotProduct, columns, off_weight_columns b hb]

/-- The singlet columns vanish on labels outside weight three. -/
theorem target_support (b : Bits 6) (hb : weight b ≠ 3) : targetNumerator b = 0 := by
  simp [targetNumerator, Matrix.mulVec, dotProduct, off_weight_columns b hb]

/-! ### Exact identification and mixed-state ambiguity -/

private def s : ℂ := (Real.sqrt 596 : ℝ)

private lemma s_sq : s ^ 2 = 596 := by
  rw [s, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma s_ne : s ≠ 0 := by
  intro h
  have hs := s_sq
  rw [h] at hs
  norm_num at hs

/-- Unit amplitude of the target state. -/
def target (b : Bits 6) : ℂ := castRat (targetNumerator b) / s

/-- Mixed density in complex computational coordinates. -/
def competitor : Matrix (Bits 6) (Bits 6) ℂ := mixedState.map castRat

private lemma target_pure : pureMatrix target = pureState.map castRat := by
  ext i j
  have hstar : star s = s := by simp [s]
  simp only [pureMatrix, vecMulVec_apply, Pi.star_apply, target, star_div₀, hstar, pureState,
    Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, pureNumerator, map_mul, map_inv₀, map_ofNat]
  have hc : star (castRat (targetNumerator j)) = castRat (targetNumerator j) := star_ratCast _
  rw [hc]
  field_simp [s_ne]
  linear_combination -(castRat (targetNumerator i) * castRat (targetNumerator j)) * s_sq

private lemma trace_cast {B : Type*} [Fintype B] (M : Matrix B B ℚ) :
    trace (M.map castRat) = castRat (trace M) := by
  simp only [trace, diag, Matrix.map_apply, map_sum]

private lemma target_unit : star target ⬝ᵥ target = 1 := by
  rw [dotProduct_comm, ← trace_vecMulVec]
  change trace (pureMatrix target) = 1
  rw [target_pure, trace_cast, pureState, trace_smul, target_norm]
  norm_num

private lemma competitor_trace : trace competitor = 1 := by
  rw [competitor, trace_cast, mixedState, trace_smul, mixed_trace]
  norm_num

private lemma target_fidelity : fidelity target competitor = 19798 / 22201 := by
  unfold fidelity competitor
  rw [target_pure, ← Matrix.map_mul, trace_cast, exact_fidelity]
  norm_num

private lemma columns_transpose :
    singletColumnsᵀ.map castRat = columnsᴴ := by
  ext i j
  exact (star_ratCast _).symm

private lemma target_eq_columns :
    target = columns *ᵥ (fun j => castRat (targetCoefficients j) / s) := by
  funext b
  simp only [target, targetNumerator, Matrix.mulVec, dotProduct, map_sum, map_mul,
    columns, Matrix.map_apply]
  change (∑ i, castRat (singletColumns b i) * castRat (targetCoefficients i)) / s =
    ∑ i, castRat (singletColumns b i) * (castRat (targetCoefficients i) / s)
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma pure_conjugate (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    parallel 6 U * pureMatrix target * (parallel 6 U)ᴴ = pureMatrix target := by
  rw [target_eq_columns]
  let z : Fin 5 → ℂ := fun j => castRat (targetCoefficients j) / s
  change parallel 6 U * pureMatrix (columns *ᵥ z) * (parallel 6 U)ᴴ = pureMatrix (columns *ᵥ z)
  have h : pureMatrix (columns *ᵥ z) = columns * pureMatrix z * columnsᴴ := by
    rw [pureMatrix, pureMatrix, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  rw [h]
  exact parallel_conjugate U hU _

private lemma mixed_conjugate (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    parallel 6 U * competitor * (parallel 6 U)ᴴ = competitor := by
  have he : competitor = (596 : ℂ)⁻¹ • (columns * mixedCoefficients.map castRat * columnsᴴ) := by
    ext i j
    simp only [competitor, mixedState, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
      map_inv₀, map_ofNat]
    rw [← columns_transpose, columns, ← Matrix.map_mul, ← Matrix.map_mul]
    rfl
  rw [he, Matrix.mul_smul, Matrix.smul_mul, parallel_conjugate U hU]

private lemma matching_born (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (b : Bits 6) :
    born U (pureMatrix target) b = born U competitor b := by
  unfold born
  rw [pure_conjugate U hU, mixed_conjugate U hU, target_pure]
  simp [competitor, pureState, mixedState, matching_diagonal]

/-- The X-basis change is the single-qubit Hadamard. -/
def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  (↑(Real.sqrt 2) : ℂ)⁻¹ • of (fun i j => (-1) ^ (i.val * j.val))

private lemma sqrt2_sq : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma sqrt2_ne : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by
  intro h
  have h' := sqrt2_sq
  rw [h] at h'
  norm_num at h'

lemma hadamard_unitary : hadamard ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [sqrt2_ne] <;> linear_combination -sqrt2_sq

private lemma parallel_hadamard : parallel 6 hadamard = (1 / 8 : ℂ) • walsh.map castRat := by
  ext b c
  change (∏ j : Fin 6, (↑(Real.sqrt 2) : ℂ)⁻¹ * (-1) ^ ((b j).val * (c j).val)) = _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  simp only [Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    walsh, Matrix.of_apply, ← Finset.prod_pow_eq_pow_sum, inv_pow]
  have h6 : (↑(Real.sqrt 2) : ℂ) ^ 6 = 8 := by
    calc
      _ = ((↑(Real.sqrt 2) : ℂ) ^ 2) ^ 3 := by ring
      _ = _ := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h6, map_prod]
  simp only [map_pow, map_neg, map_one, one_div]

private lemma measured_support (v : Bits 6 → ℂ)
    (hz : ∀ b, born 1 (pureMatrix v) b = born 1 (pureMatrix target) b)
    (hx : ∀ b, born hadamard (pureMatrix v) b = born hadamard (pureMatrix target) b) :
    ∃ z : Fin 5 → ℂ, columns *ᵥ z = v := by
  have ht (b : Bits 6) (hb : weight b ≠ 3) : target b = 0 := by
    simp [target, target_support b hb]
  apply singlet_span
  · intro b hb
    have h := hz b
    simp only [born_pure, parallel_one, Matrix.one_mulVec, ht b hb, Complex.normSq_zero] at h
    exact Complex.normSq_eq_zero.mp h
  · intro b hb
    have h := hx b
    unfold born at h
    rw [pure_conjugate hadamard hadamard_unitary] at h
    change born hadamard (pureMatrix v) b = _ at h
    rw [born_pure, parallel_hadamard, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Complex.normSq_mul] at h
    have hz' : ((pureMatrix target) b b).re = 0 := by
      simp [vecMulVec_apply, ht b hb]
    rw [hz'] at h
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num [Complex.normSq_apply]))

private def label (b : ℕ) : Bits 6 := fun i => ⟨(b / 2 ^ i.val) % 2, Nat.mod_lt _ (by decide)⟩

private def nineLabels : Fin 9 → ℕ := ![49, 35, 7, 41, 37, 25, 13, 19, 11]

private def distances : Matrix (Fin 9) (Fin 5) ℚ :=
  !![0,1,0,0,0; 0,0,-1,0,0; 0,0,0,0,1;
    1,-1,0,0,0; -1,0,1,0,0; -1,0,0,0,1;
    0,1,0,-1,0; 0,0,1,-1,0; 0,0,0,1,-1]

private lemma selected_rows (i : Fin 9) (j : Fin 5) :
    singletColumns (label (nineLabels i)) j = distances i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private lemma selected_target (i : Fin 9) :
    targetNumerator (label (nineLabels i)) ^ 2 =
      (![16, 9, 25, 49, 36, 64, 16, 25, 9] : Fin 9 → ℚ) i := by
  fin_cases i <;> decide +kernel

/-- The computational and Hadamard laws determine the target projector among all complex pure states. -/
theorem two_basis_unique (v : Bits 6 → ℂ)
    (hz : ∀ b, born 1 (pureMatrix v) b = born 1 (pureMatrix target) b)
    (hx : ∀ b, born hadamard (pureMatrix v) b = born hadamard (pureMatrix target) b) :
    pureMatrix v = pureMatrix target := by
  obtain ⟨z, hzv⟩ := measured_support v hz hx
  let u (j : Fin 5) := s * z j
  have h (i : Fin 9) :
      Complex.normSq ((distances.map castRat *ᵥ u) i) =
        ((![16, 9, 25, 49, 36, 64, 16, 25, 9] : Fin 9 → ℚ) i : ℝ) := by
    let b := label (nineLabels i)
    have hv := congrFun hzv b
    have hrow : (distances.map castRat *ᵥ u) i = s * v b := by
      rw [← hv]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, columns, u, ← selected_rows, b,
        Finset.mul_sum]
      change (∑ j, castRat (singletColumns (label (nineLabels i)) j) * (s * z j)) =
        ∑ j, s * (castRat (singletColumns (label (nineLabels i)) j) * z j)
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hp := hz b
    simp only [born_pure, parallel_one, Matrix.one_mulVec] at hp
    rw [hrow, Complex.normSq_mul, hp, target, ← Complex.normSq_mul]
    have hcancel : s * (castRat (targetNumerator b) / s) = castRat (targetNumerator b) := by
      field_simp [s_ne]
    rw [hcancel]
    have hr := congrArg (fun q : ℚ => (q : ℝ)) (selected_target i)
    simpa [Complex.normSq_apply, pow_two, b] using hr
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  norm_num [distances, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg,
    add_comm, Complex.normSq_neg] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have negSub (a b : ℂ) : Complex.normSq (-a + b) = Complex.normSq (a - b) := by
    rw [show -a + b = -(a - b) by ring, Complex.normSq_neg]
  have h3' : Complex.normSq (u 0 - u 1) = 49 := by rw [show u 0 - u 1 = -u 1 + u 0 by ring]; exact h3
  have h4' : Complex.normSq (u 0 - u 2) = 36 := by rw [← negSub, add_comm]; exact h4
  have h5' : Complex.normSq (u 0 - u 4) = 64 := by simpa [negSub, add_comm] using h5
  have h6' : Complex.normSq (u 3 - u 1) = 16 := by rw [← negSub, add_comm]; exact h6
  have h7' : Complex.normSq (u 3 - u 2) = 25 := by rw [← negSub, add_comm]; exact h7
  have h8' : Complex.normSq (u 3 - u 4) = 9 := by simpa [sub_eq_add_neg, add_comm] using h8
  obtain ⟨w, hw, ha, hb, hc, hd, he⟩ :=
    complex_distances _ _ _ _ _ h0 h1 h2 h3' h4' h5' h6' h7' h8'
  have hu (j : Fin 5) : u j = castRat (targetCoefficients j) * w := by
    fin_cases j <;> norm_num [targetCoefficients, ← neg_mul] <;> assumption
  have hv : v = w • target := by
    rw [← hzv, target_eq_columns, ← Matrix.mulVec_smul]
    congr 1
    funext j
    have hj := hu j
    change s * z j = _ at hj
    change z j = w * (castRat (targetCoefficients j) / s)
    field_simp [s_ne]
    simpa [mul_comm] using hj
  have hphase : w * star w = 1 := by
    rw [mul_comm]
    change starRingEnd ℂ w * w = 1
    rw [← Complex.normSq_eq_conj_mul_self, hw]
    norm_num
  rw [hv]
  ext b c
  simp only [pureMatrix, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul]
  calc
    _ = (w * star w) * (target b * star (target c)) := by ring
    _ = _ := by rw [hphase, one_mul]

/-- Six-qubit exact identification under the purity promise and mixed-state ambiguity
for every labelled uniform measurement, with exact squared fidelity. -/
theorem six_qubit_exact :
    star target ⬝ᵥ target = 1 ∧ competitor.PosSemidef ∧ trace competitor = 1 ∧
    (∀ v : Bits 6 → ℂ,
      (∀ b, born 1 (pureMatrix v) b = born 1 (pureMatrix target) b) →
      (∀ b, born hadamard (pureMatrix v) b = born hadamard (pureMatrix target) b) →
      pureMatrix v = pureMatrix target) ∧
    (∀ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      ∀ b : Bits 6, born U (pureMatrix target) b = born U competitor b) ∧
    fidelity target competitor = 19798 / 22201 :=
  ⟨target_unit, mixed_positive, competitor_trace, two_basis_unique, matching_born, target_fidelity⟩


lemma target_mass : mass target = 1 := by
  have h := six_qubit_exact.1
  rw [← mass_eq_normSq] at h
  exact_mod_cast h

/-! ### Finite-copy certification -/

private def testLaw (k : ℕ) (ρ : Matrix (Bits (6+k)) (Bits (6+k)) ℂ) :
    SummaryIndex → Bits (6+k) → ℝ :=
  fun i b => born (summarySetting hadamard i) ρ b

private def testEvent (k : ℕ) (i : SummaryIndex) (b : Bits (6+k)) : Bool :=
  decide (b ∈ summaryEvent k i)

private lemma test_mean (k : ℕ) (v : Bits (6+k) → ℂ) (i : SummaryIndex) :
    eventMean (testLaw k (pureMatrix v)) (testEvent k) i = paddedSummary hadamard k v i := by
  classical
  simp only [eventMean, testLaw, testEvent, decide_eq_true_eq, mul_ite, mul_one, mul_zero,
    paddedSummary, eventProb]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext b; simp) fun _ _ => rfl

private def sampleIndex (m : ℕ) : SummaryIndex × Fin m ≃ Fin (Fintype.card (SummaryIndex × Fin m)) :=
  Fintype.equivFin _

private def empiricalPolicy (k m : ℕ) (d : ℝ) :
    Policy (6+k) (Fintype.card (SummaryIndex × Fin m)) where
  setting j _ := ⟨summarySetting hadamard ((sampleIndex m).symm j).1,
    summarySetting_unitary hadamard hadamard_unitary ((sampleIndex m).symm j).1⟩
  accept x := decide (∀ i, |frequency (testEvent k) m (x ∘ sampleIndex m) i -
    paddedSummary hadamard k (pad k target) i| < d/2)

private lemma acceptance_formula (k m : ℕ) (d : ℝ)
    (ρ : Matrix (Bits (6+k)) (Bits (6+k)) ℂ) :
    acceptance (empiricalPolicy k m d) ρ =
      ∑ x : SummaryIndex × Fin m → Bits (6+k),
        if ∀ i, |frequency (testEvent k) m x i - paddedSummary hadamard k (pad k target) i| < d/2
          then sampleWeight (testLaw k ρ) m x else 0 := by
  classical
  let e : (SummaryIndex × Fin m → Bits (6+k)) ≃
      (Fin (Fintype.card (SummaryIndex × Fin m)) → Bits (6+k)) :=
    Equiv.arrowCongr (sampleIndex m) (Equiv.refl _)
  unfold acceptance
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro x _
  have he : e x ∘ sampleIndex m = x := by
    funext j
    simp [e, Equiv.arrowCongr]
  have ht : transcript (empiricalPolicy k m d) ρ (e x) = sampleWeight (testLaw k ρ) m x := by
    unfold transcript sampleWeight
    rw [← Equiv.prod_comp (sampleIndex m)]
    apply Finset.prod_congr rfl
    intro j _
    simp [empiricalPolicy, testLaw, e, Equiv.arrowCongr]
  rw [ht]
  simp [empiricalPolicy, he]

private lemma observed_gap (k : ℕ) (d : ℝ) (hd : 0 < d)
    (v : Bits (6+k) → ℂ)
    (h : d ≤ ‖paddedSummary hadamard k v - paddedSummary hadamard k (pad k target)‖) :
    ∃ i : SummaryIndex, d ≤ |paddedSummary hadamard k v i - paddedSummary hadamard k (pad k target) i| := by
  by_contra hn
  push Not at hn
  have hlt : ‖paddedSummary hadamard k v - paddedSummary hadamard k (pad k target)‖ < d :=
    (pi_norm_lt_iff hd).mpr (fun i => hn i)
  exact (not_lt_of_ge h) hlt

private lemma threshold_separation (d : ℝ) (hd : 0 < d) :
    ∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1/(64*((6+k : ℕ) : ℝ)^2) ∧
      8 * ((6+k : ℕ) : ℝ) * Real.sqrt ε = 1/10 ∧ 2 * Real.sqrt (2*ε) < d/4 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1/d)
  let N : ℝ := (6+k : ℕ)
  let ε : ℝ := 1/(6400*N^2)
  have hN : 0 < N := by dsimp [N]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hs : Real.sqrt ε = 1/(80*N) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    dsimp [ε]
    field_simp
    ring
  have hroot : Real.sqrt (2*ε) ≤ 2 * Real.sqrt ε := by
    have h := Real.sq_sqrt (show 0 ≤ 2*ε by positivity)
    have h' := Real.sq_sqrt hε.le
    nlinarith [Real.sqrt_nonneg (2*ε), Real.sqrt_nonneg ε]
  refine ⟨k, ε, hε, ?_, ?_, ?_⟩
  · change ε < 1/(64*N^2)
    dsimp [ε]
    gcongr
    norm_num
  · change 8*N*Real.sqrt ε = _
    rw [hs]
    field_simp
    ring
  · have hNd : 1 < N*d := by
      have h' := (div_lt_iff₀ hd).mp hk
      dsimp [N]
      push_cast
      nlinarith
    have hbound : 4 * (1/(80*N)) < d/4 := by
      rw [mul_one_div]
      apply (div_lt_iff₀ (show 0 < 80*N by positivity)).2
      nlinarith
    rw [hs] at hroot
    nlinarith

private lemma promised_certification (k : ℕ) (d ε : ℝ) (hd : 0 < d)
    (hw : mass (pad k target) = 1) (hclose : 2*Real.sqrt (2*ε) < d/4)
    (hthreshold : 8*((6+k : ℕ) : ℝ)*Real.sqrt ε = 1/10)
    (hgap : ∀ v : Bits (6+k) → ℂ, mass v = 1 →
      fidelity (pad k target) (pureMatrix v) ≤ 9/10 →
      d ≤ ‖paddedSummary hadamard k v - paddedSummary hadamard k (pad k target)‖) :
    Certifies (pad k target) ε Pure := by
  classical
  let e := d/4
  have he : 0 < e := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (3*(Fintype.card SummaryIndex : ℝ)/e^2)
  have hm' : 0 < m := by
    have hh : 0 ≤ 3*(Fintype.card SummaryIndex : ℝ)/e^2 := by positivity
    exact_mod_cast hh.trans_lt hm
  have herror : (Fintype.card SummaryIndex : ℝ)/(m*e^2) ≤ 1/3 := by
    apply (div_le_iff₀ (by positivity : 0 < (m : ℝ)*e^2)).2
    nlinarith [(div_lt_iff₀ (by positivity : 0 < e^2)).mp hm]
  let P := empiricalPolicy k m d
  have estimates (v : Bits (6+k) → ℂ) (hv : mass v = 1) :
      (∑ x ∈ Finset.univ.filter (fun x : SummaryIndex × Fin m → Bits (6+k) =>
        ∃ i, e ≤ |frequency (testEvent k) m x i - paddedSummary hadamard k v i|),
        sampleWeight (testLaw k (pureMatrix v)) m x) ≤ 1/3 := by
    have hρ := pure_density (ρ := pureMatrix v) ⟨v, hv, rfl⟩
    have h := concentration (testLaw k (pureMatrix v))
      (fun i => born_sum _ (summarySetting_unitary hadamard hadamard_unitary i) hρ)
      (fun i b => born_nonneg _ hρ b) (testEvent k) m hm' e he
    simp_rw [test_mean] at h
    exact h.trans herror
  have total (v : Bits (6+k) → ℂ) (hv : mass v = 1) :
      ∑ x, sampleWeight (testLaw k (pureMatrix v)) m x = 1 := by
    exact weight_sum _ (fun i => born_sum _ (summarySetting_unitary hadamard hadamard_unitary i)
      (pure_density ⟨v, hv, rfl⟩)) m
  have nonneg (v : Bits (6+k) → ℂ) (hv : mass v = 1) (x : SummaryIndex × Fin m → Bits (6+k)) :
      0 ≤ sampleWeight (testLaw k (pureMatrix v)) m x :=
    Finset.prod_nonneg fun _ _ => born_nonneg _ (pure_density ⟨v, hv, rfl⟩) _
  refine ⟨_, deterministic P, ?_, ?_⟩
  · intro ρ _ hρ hf
    obtain ⟨v, hv, rfl⟩ := hρ
    rw [deterministic_acceptance, acceptance_formula]
    have hnear (i : SummaryIndex) :
        |paddedSummary hadamard k v i - paddedSummary hadamard k (pad k target) i| < e := by
      have h := event_fidelity_bound _ (summarySetting_unitary hadamard hadamard_unitary i) v (pad k target)
        (summaryEvent k i) hv hw
      change |paddedSummary hadamard k v i - paddedSummary hadamard k (pad k target) i| ≤ _ at h
      exact h.trans_lt ((mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith : 2*(1-fidelity (pad k target) (pureMatrix v)) ≤ 2*ε))
        (by norm_num)).trans_lt hclose)
    have hbad := estimates v hv
    rw [Finset.sum_filter] at hbad
    have hsum : (∑ x : SummaryIndex × Fin m → Bits (6+k),
        if ∀ i, |frequency (testEvent k) m x i - paddedSummary hadamard k (pad k target) i| < d/2
          then sampleWeight (testLaw k (pureMatrix v)) m x else 0) +
        (∑ x : SummaryIndex × Fin m → Bits (6+k),
          if ∃ i, e ≤ |frequency (testEvent k) m x i - paddedSummary hadamard k v i|
            then sampleWeight (testLaw k (pureMatrix v)) m x else 0) ≥ 1 := by
      rw [← Finset.sum_add_distrib, ← total v hv]
      apply Finset.sum_le_sum
      intro x _
      by_cases hb : ∃ i, e ≤ |frequency (testEvent k) m x i - paddedSummary hadamard k v i|
      · simp only [hb, ite_true]
        split <;> linarith [nonneg v hv x]
      · have hg (i : SummaryIndex) :
            |frequency (testEvent k) m x i - paddedSummary hadamard k (pad k target) i| < d/2 := by
          have hi := lt_of_not_ge (fun hh => hb ⟨i, hh⟩)
          have hh := abs_add_le (frequency (testEvent k) m x i - paddedSummary hadamard k v i)
            (paddedSummary hadamard k v i - paddedSummary hadamard k (pad k target) i)
          rw [show frequency (testEvent k) m x i - paddedSummary hadamard k v i +
            (paddedSummary hadamard k v i - paddedSummary hadamard k (pad k target) i) =
            frequency (testEvent k) m x i - paddedSummary hadamard k (pad k target) i by ring] at hh
          dsimp [e] at hi
          have h' := hnear i
          dsimp [e] at h'
          linarith
        simp [hb, hg]
    linarith
  · intro ρ _ hρ hf
    obtain ⟨v, hv, rfl⟩ := hρ
    rw [hthreshold] at hf
    obtain ⟨i, hi⟩ := observed_gap k d hd (v := v)
      (hgap v hv (by linarith))
    rw [deterministic_acceptance, acceptance_formula]
    have hbad := estimates v hv
    rw [Finset.sum_filter] at hbad
    apply le_trans _ hbad
    apply Finset.sum_le_sum
    intro x _
    split
    · rename_i hx
      have hb : ∃ j, e ≤ |frequency (testEvent k) m x j - paddedSummary hadamard k v j| := by
        refine ⟨i, ?_⟩
        have hh := abs_add_le (paddedSummary hadamard k v i - frequency (testEvent k) m x i)
          (frequency (testEvent k) m x i - paddedSummary hadamard k (pad k target) i)
        rw [show paddedSummary hadamard k v i - frequency (testEvent k) m x i +
          (frequency (testEvent k) m x i - paddedSummary hadamard k (pad k target) i) =
          paddedSummary hadamard k v i - paddedSummary hadamard k (pad k target) i by ring,
          abs_sub_comm (paddedSummary hadamard k v i) (frequency (testEvent k) m x i)] at hh
        have hx' := hx i
        dsimp [e]
        linarith
      simp [hb]
    · split <;> simp [nonneg v hv x]

/-- Mao, Wang, Gu, and Li, arXiv:2508.09259v2, supplementary Conjecture 2,
is false for general pure targets even at the linked thresholds of Theorem 1. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨δ, hδ, hbase⟩ := compact_gap hadamard target target_mass (fun v _ heq => by
    apply two_basis_unique
    · intro b
      simpa [summary] using congrFun heq (0, b)
    · intro b
      simpa [summary] using congrFun heq (1, b)) (1/20) (by norm_num)
  obtain ⟨d, hd, hgap⟩ := padded_gap hadamard hadamard_unitary target target_mass δ hδ hbase
  obtain ⟨k, ε, hε, hεbound, hth, hnear⟩ := threshold_separation d hd
  obtain ⟨_, hpos, htrace, _, heq, hf⟩ := six_qubit_exact
  obtain ⟨hv, hposPad, htracePad, heqPad, hfPad⟩ :=
    padded_ambiguity k target competitor target_mass hpos htrace heq
  have hp := promised_certification k d ε hd hv hnear hth (hgap k)
  have hall := h (6+k) (by omega) (pad k target) hv ε hε hεbound hp
  apply no_unpromised (pad k target) hv (padState k competitor) ⟨hposPad, htracePad⟩ ε hε _ _ hall
  · rw [hfPad, hf, hth]
    norm_num
  · intro U b
    exact heqPad U.val U.property b

end
end D5.S3.Quantum.Measurement.UniformCertification
