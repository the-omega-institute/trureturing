/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/ActualReplacement
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/ActualReplacement
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: One constructed same-p test gives actual per-slot fixed-modulus replacements for arbitrary complex tuples. -/

import D5.S3.Quantum.Matrix.QuadraticModulus.SourceCharts
import D5.S3.Quantum.Matrix.QuadraticModulus.RectangularSchatten

/-!
# Literal same-exponent replacements

An actual rectangular normer of the old total is selected before the
individual fibers. Each source and its full common test are carried through
the same minimum-mode chart. Physical radical attainments preserve every
individual Q and both component traces. The common-test gain is exactly
the sum of the evaluated nonnegative gains; the new norm gain is at least
that sum. The total itself is allowed to change.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace D5.S3.Quantum.Matrix.QuadraticModulus

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

theorem cartesianParts_map (φ : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix k k ℂ)
    (A : Matrix n n ℂ) (a : Fin 2) :
    cartesianParts (φ A) a = φ (cartesianParts A a) := by
  fin_cases a
  · exact (map_realPart φ A).symm
  · exact (map_imaginaryPart φ A).symm

theorem cartesianParts_reconstruct (H : Fin 2 → Matrix n n ℂ)
    (hH : ∀ a, (H a).IsHermitian) (a : Fin 2) :
    cartesianParts (H 0 + Complex.I • H 1) a = H a := by
  fin_cases a
  · simp only [cartesianParts, Matrix.cons_val_zero, map_add, realPart_I_smul,
      (hH 0).coe_realPart, (hH 1).imaginaryPart, neg_zero, add_zero]
  · simp only [cartesianParts, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_add, imaginaryPart_I_smul, (hH 0).imaginaryPart,
      (hH 1).coe_realPart, zero_add]

theorem cartesianParts_zero : cartesianParts (0 : Matrix n n ℂ) = 0 := by
  funext a
  fin_cases a <;> simp [cartesianParts]

/-- Zero quadratic modulus forces the actual original to be zero; the
rank of the original is never identified with the rank of its modulus. -/
theorem quadraticModulus_eq_zero_iff (A : Matrix n n ℂ) :
    quadraticModulus A = 0 ↔ A = 0 := by
  constructor
  · intro hA
    let G := (1 / 2 : ℂ) • (Aᴴ * A + A * Aᴴ)
    have hp : 0 ≤ Aᴴ * A := (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
    have hq : 0 ≤ A * Aᴴ := (Matrix.posSemidef_self_mul_conjTranspose A).nonneg
    have hG : 0 ≤ G := smul_nonneg (by norm_num : (0 : ℂ) ≤ 1 / 2) (add_nonneg hp hq)
    have he := CFC.sqrt_mul_sqrt_self G hG
    change quadraticModulus A * quadraticModulus A = G at he
    rw [hA, zero_mul] at he
    have hsum : Aᴴ * A + A * Aᴴ = 0 := by
      have hz : (1 / 2 : ℂ) • (Aᴴ * A + A * Aᴴ) = 0 := he.symm
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
    have hle : Aᴴ * A ≤ 0 := by
      simpa only [hsum] using (le_add_of_nonneg_right hq : Aᴴ * A ≤ Aᴴ * A + A * Aᴴ)
    have hz : Aᴴ * A = 0 := le_antisymm hle hp
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hz, Matrix.trace_zero])
  · rintro rfl
    simp [quadraticModulus]

variable [Nonempty n]

def minimumMode (A : Matrix n n ℂ) : n :=
  Classical.choose (exists_actual_minimum_chart A)

private theorem minimumMode_cancellation (A : Matrix n n ℂ) :
    blockCancellation
      (fun a => blockScalar (cartesianParts (sourceChart A (minimumMode A) A) a))
      (fun a => blockPlane (cartesianParts (sourceChart A (minimumMode A) A) a))
      (blockColumns (cartesianParts (sourceChart A (minimumMode A) A))) = 0 :=
  (Classical.choose_spec (exists_actual_minimum_chart A)).2

/-- An evaluated source-specific radical gain, using the same complete
chart for the original and the full tests. It is not an optimizer definition. -/
def actualReplacementGain (A : Matrix n n ℂ) (E : Fin 2 → Matrix n n ℂ) : ℝ :=
  let φ := sourceChart A (minimumMode A)
  let H := cartesianParts (φ A)
  let h := fun a => blockScalar (H a)
  let B := fun a => blockPlane (H a)
  let W := blockColumns H
  let K := testCoupling (fun a => φ (E a))
  2 * (fiberSupportValue h B W K - (Kᴴ * W).trace.re)

/-- A zero original has zero evaluated gain for EVERY fixed full test,
including tests with nonzero coupling. No zero normer is assumed. -/
theorem actualReplacementGain_zero (E : Fin 2 → Matrix n n ℂ) :
    actualReplacementGain (0 : Matrix n n ℂ) E = 0 := by
  unfold actualReplacementGain
  dsimp only
  rw [map_zero, cartesianParts_zero]
  change 2 * (fiberSupportValue _ _ (0 : Matrix
    {i : n // i ≠ minimumMode (0 : Matrix n n ℂ)} (Fin 2) ℂ) _ - _) = 0
  simp only [fiberSupportValue_zero_factor, Matrix.mul_zero, Matrix.trace_zero,
    Complex.zero_re, sub_self, mul_zero]

/-- For every original and one fixed pair of full Hermitian tests, the
evaluated covariance support is physically attained in an actual SAME-Q
source. Both original component traces and every complex phase are kept. -/
theorem exists_actual_test_replacement (A : Matrix n n ℂ)
    (E : Fin 2 → Matrix n n ℂ) (hE : ∀ a, (E a).IsHermitian) :
    ∃ A' : Matrix n n ℂ,
      quadraticModulus A' = quadraticModulus A ∧
      (∀ a, (cartesianParts A' a).trace = (cartesianParts A a).trace) ∧
      0 ≤ actualReplacementGain A E ∧
      (∑ a : Fin 2, (E a * cartesianParts A' a).trace.re) -
        (∑ a : Fin 2, (E a * cartesianParts A a).trace.re) =
          actualReplacementGain A E := by
  let φ := sourceChart A (minimumMode A)
  let H := cartesianParts (φ A)
  let h := fun a => blockScalar (H a)
  let B := fun a => blockPlane (H a)
  let W₀ := blockColumns H
  let E' := fun a => φ (E a)
  have hB a : (B a).IsHermitian := (cartesianParts_isHermitian (φ A) a).submatrix Sum.inr
  have hE' a : (E' a).IsHermitian := by
    change star (φ (E a)) = _
    rw [← map_star, hE a]
  have hc : blockCancellation h B W₀ = 0 := minimumMode_cancellation A
  obtain ⟨W, hW, hQ, hp⟩ := exists_same_modulus_attainer h hB W₀ (testCoupling E') W₀ rfl hc
  let A' := φ.symm (blockOriginal h B W)
  have hinit : blockOriginal h B W₀ = φ A := blockOriginal_of_source (φ A)
  have hnew : ∀ a, cartesianParts (blockOriginal h B W) a =
      hermitianBlock (h a) (B a) (fun i => W i a) := by
    intro a
    exact cartesianParts_reconstruct _ (fun a => hermitianBlock_isHermitian _ (hB a) _) a
  have hold : ∀ a, H a = hermitianBlock (h a) (B a) (fun i => W₀ i a) :=
    fun a => (hermitianBlock_of_source (cartesianParts_isHermitian (φ A) a)).symm
  have ht (X : Matrix n n ℂ) : (φ X).trace = X.trace := sourceChart_trace A X _
  have ht' (X) : (φ.symm X).trace = X.trace := by
    have he := ht (φ.symm X)
    rw [φ.apply_symm_apply] at he
    exact he.symm
  refine ⟨A', ?_, ?_, ?_, ?_⟩
  · apply φ.injective
    rw [← quadraticModulus_map, φ.apply_symm_apply, hQ, hinit, quadraticModulus_map]
  · intro a
    rw [cartesianParts_map, ht', hnew, trace_hermitianBlock,
      ← trace_hermitianBlock (h a) (B a) (fun i => W₀ i a), ← hold]
    rw [cartesianParts_map]
    exact ht _
  · have hb := compatible_pairing_le_support h B W₀ (testCoupling E') W₀ ⟨rfl, hc⟩
    change 0 ≤ 2 * (fiberSupportValue h B W₀ (testCoupling E') - _)
    linarith
  · have hpair (X : Matrix n n ℂ) (a : Fin 2) :
        (E a * cartesianParts X a).trace =
          (E' a * cartesianParts (φ X) a).trace := by
      rw [cartesianParts_map, ← map_mul]
      exact (ht _).symm
    simp_rw [hpair]
    change (∑ a, (E' a * cartesianParts (φ (φ.symm (blockOriginal h B W))) a).trace.re) -
      (∑ a, (E' a * H a).trace.re) = _
    rw [φ.apply_symm_apply]
    simp_rw [hnew, hold]
    rw [test_pairing_decomposition h B E' hE', test_pairing_decomposition h B E' hE', hp]
    change _ = 2 * (fiberSupportValue h B W₀ (testCoupling E') - _)
    ring

/-- The full rectangular common test induces TWO full Hermitian tests. -/
def stackTests (Y : Matrix (Fin 2 × n) n ℂ) (a : Fin 2) : Matrix n n ℂ :=
  realPart (fun i j => Y (a, i) j)

theorem stackTests_pairing (Y : Matrix (Fin 2 × n) n ℂ) (A : Matrix n n ℂ) :
    (Yᴴ * RectangularSchatten.stackMap A).trace.re =
      ∑ a : Fin 2, (stackTests Y a * cartesianParts A a).trace.re := by
  have hH := cartesianParts_isHermitian A
  have hreal (V H : Matrix n n ℂ) (hh : H.IsHermitian) :
      (Vᴴ * H).trace.re = ((realPart V : Matrix n n ℂ) * H).trace.re := by
    have he := congrArg Complex.re (Matrix.trace_conjTranspose (Vᴴ * H))
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hh.eq,
      Matrix.trace_mul_comm H V, Complex.star_def, Complex.conj_re] at he
    rw [realPart_apply_coe, smul_mul_assoc, add_mul, Matrix.trace_smul,
      Matrix.trace_add]
    simp only [Complex.real_smul, Complex.add_re]
    rw [he]
    ring
  change (Yᴴ * hermitianStack (cartesianParts A)).trace.re = _
  have hcross : Yᴴ * hermitianStack (cartesianParts A) =
      ∑ a : Fin 2, ((fun i j => Y (a, i) j) : Matrix n n ℂ)ᴴ * cartesianParts A a := by
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hermitianStack,
      Fintype.sum_prod_type]
  rw [hcross, Matrix.trace_sum, map_sum]
  exact Finset.sum_congr rfl (fun a _ => hreal _ _ (hH a))

variable {κ : Type*} [Fintype κ]

/-- Every literal complex tuple and every finite real p>=1 has one
constructed old-total normer, actual SAME-Q per-slot replacements, exact
common-test sum gain, and at least that gain in its actual SAME-p norm.
The number of slots is unchanged and the denominator sum Q is exact. -/
theorem exists_finite_actual_tuple_replacements (A : κ → Matrix n n ℂ)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ (Y : Matrix (Fin 2 × n) n ℂ) (A' : κ → Matrix n n ℂ),
      (if p = 1 then ‖Y‖ else
        schattenNorm (CFC.sqrt (Yᴴ * Y)) (p / (p - 1))) ≤ 1 ∧
      (∀ X : Matrix (Fin 2 × n) n ℂ, (Yᴴ * X).trace.re ≤
        schattenNorm (CFC.sqrt (Xᴴ * X)) p) ∧
      ((∑ i, A i) ≠ 0 → (if p = 1 then ‖Y‖ else
        schattenNorm (CFC.sqrt (Yᴴ * Y)) (p / (p - 1))) = 1) ∧
      (∀ i, quadraticModulus (A' i) = quadraticModulus (A i)) ∧
      (∀ i, A i = 0 → A' i = 0) ∧
      (∀ i a, (cartesianParts (A' i) a).trace = (cartesianParts (A i) a).trace) ∧
      (∑ i, quadraticModulus (A' i)) = ∑ i, quadraticModulus (A i) ∧
      (∀ i, 0 ≤ actualReplacementGain (A i) (stackTests Y)) ∧
      (Yᴴ * RectangularSchatten.stackMap (∑ i, A i)).trace.re =
        schattenNorm (quadraticModulus (∑ i, A i)) p ∧
      (Yᴴ * RectangularSchatten.stackMap (∑ i, A' i)).trace.re -
        (Yᴴ * RectangularSchatten.stackMap (∑ i, A i)).trace.re =
          ∑ i, actualReplacementGain (A i) (stackTests Y) ∧
      schattenNorm (quadraticModulus (∑ i, A i)) p +
        (∑ i, actualReplacementGain (A i) (stackTests Y)) ≤
          schattenNorm (quadraticModulus (∑ i, A' i)) p := by
  obtain ⟨Y, hY, hbound, hnorm, hunit⟩ := RectangularSchatten.exists_finite_normer
    (RectangularSchatten.stackMap (∑ i, A i)) hp
  rw [RectangularSchatten.stackMap_modulus] at hnorm
  have hunit' (hA : (∑ i, A i) ≠ 0) :
      (if p = 1 then ‖Y‖ else
        schattenNorm (CFC.sqrt (Yᴴ * Y)) (p / (p - 1))) = 1 := by
    apply hunit
    intro hz
    apply hA
    apply (quadraticModulus_eq_zero_iff _).mp
    rw [← RectangularSchatten.stackMap_modulus, hz]
    simp
  have hE a : (stackTests Y a).IsHermitian := (realPart _).property
  choose A' hQ htr hδ hgain using fun i => exists_actual_test_replacement (A i) (stackTests Y) hE
  have hsum (X : κ → Matrix n n ℂ) :
      (Yᴴ * RectangularSchatten.stackMap (∑ i, X i)).trace.re =
        ∑ i, ∑ a : Fin 2, (stackTests Y a * cartesianParts (X i) a).trace.re := by
    rw [map_sum, Matrix.mul_sum, Matrix.trace_sum, map_sum]
    exact Finset.sum_congr rfl (fun i _ => stackTests_pairing Y (X i))
  have hg : (Yᴴ * RectangularSchatten.stackMap (∑ i, A' i)).trace.re -
      (Yᴴ * RectangularSchatten.stackMap (∑ i, A i)).trace.re =
        ∑ i, actualReplacementGain (A i) (stackTests Y) := by
    rw [hsum, hsum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hgain i)
  have hzero i (hi : A i = 0) : A' i = 0 := by
    apply (quadraticModulus_eq_zero_iff _).mp
    rw [hQ i, hi]
    exact (quadraticModulus_eq_zero_iff _).mpr rfl
  refine ⟨Y, A', hY, hbound, hunit', hQ, hzero, htr,
    Finset.sum_congr rfl (fun i _ => hQ i), hδ, hnorm, hg, ?_⟩
  have hb := hbound (RectangularSchatten.stackMap (∑ i, A' i))
  rw [RectangularSchatten.stackMap_modulus] at hb
  linarith

/-- The operator endpoint uses the direct actual rectangular trace-norm
dual, with the SAME complete per-slot reconstruction and literal costs. -/
theorem exists_operator_actual_tuple_replacements (A : κ → Matrix n n ℂ) :
    ∃ (Y : Matrix (Fin 2 × n) n ℂ) (A' : κ → Matrix n n ℂ),
      schattenNorm (CFC.sqrt (Yᴴ * Y)) 1 ≤ 1 ∧
      (∀ X : Matrix (Fin 2 × n) n ℂ, (Yᴴ * X).trace.re ≤ ‖X‖) ∧
      ((∑ i, A i) ≠ 0 → schattenNorm (CFC.sqrt (Yᴴ * Y)) 1 = 1) ∧
      (∀ i, quadraticModulus (A' i) = quadraticModulus (A i)) ∧
      (∀ i, A i = 0 → A' i = 0) ∧
      (∀ i a, (cartesianParts (A' i) a).trace = (cartesianParts (A i) a).trace) ∧
      (∑ i, quadraticModulus (A' i)) = ∑ i, quadraticModulus (A i) ∧
      (∀ i, 0 ≤ actualReplacementGain (A i) (stackTests Y)) ∧
      (Yᴴ * RectangularSchatten.stackMap (∑ i, A i)).trace.re =
        ‖quadraticModulus (∑ i, A i)‖ ∧
      (Yᴴ * RectangularSchatten.stackMap (∑ i, A' i)).trace.re -
        (Yᴴ * RectangularSchatten.stackMap (∑ i, A i)).trace.re =
          ∑ i, actualReplacementGain (A i) (stackTests Y) ∧
      ‖quadraticModulus (∑ i, A i)‖ +
        (∑ i, actualReplacementGain (A i) (stackTests Y)) ≤
          ‖quadraticModulus (∑ i, A' i)‖ := by
  obtain ⟨Y, hY, hbound, hnorm, hunit⟩ := RectangularSchatten.exists_operator_normer
    (RectangularSchatten.stackMap (∑ i, A i))
  rw [RectangularSchatten.operator_stack_norm] at hnorm
  have hunit' (hA : (∑ i, A i) ≠ 0) : schattenNorm (CFC.sqrt (Yᴴ * Y)) 1 = 1 := by
    apply hunit
    intro hz
    apply hA
    apply (quadraticModulus_eq_zero_iff _).mp
    rw [← RectangularSchatten.stackMap_modulus, hz]
    simp
  have hE a : (stackTests Y a).IsHermitian := (realPart _).property
  choose A' hQ htr hδ hgain using fun i => exists_actual_test_replacement (A i) (stackTests Y) hE
  have hsum (X : κ → Matrix n n ℂ) :
      (Yᴴ * RectangularSchatten.stackMap (∑ i, X i)).trace.re =
        ∑ i, ∑ a : Fin 2, (stackTests Y a * cartesianParts (X i) a).trace.re := by
    rw [map_sum, Matrix.mul_sum, Matrix.trace_sum, map_sum]
    exact Finset.sum_congr rfl (fun i _ => stackTests_pairing Y (X i))
  have hg : (Yᴴ * RectangularSchatten.stackMap (∑ i, A' i)).trace.re -
      (Yᴴ * RectangularSchatten.stackMap (∑ i, A i)).trace.re =
        ∑ i, actualReplacementGain (A i) (stackTests Y) := by
    rw [hsum, hsum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hgain i)
  have hzero i (hi : A i = 0) : A' i = 0 := by
    apply (quadraticModulus_eq_zero_iff _).mp
    rw [hQ i, hi]
    exact (quadraticModulus_eq_zero_iff _).mpr rfl
  refine ⟨Y, A', hY, hbound, hunit', hQ, hzero, htr,
    Finset.sum_congr rfl (fun i _ => hQ i), hδ, hnorm, hg, ?_⟩
  have hb := hbound (RectangularSchatten.stackMap (∑ i, A' i))
  rw [RectangularSchatten.operator_stack_norm] at hb
  linarith

end D5.S3.Quantum.Matrix.QuadraticModulus
