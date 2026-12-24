/- GID: D5/S3/Quantum/Entanglement/Dephasing/MissingCornerPartialTranspose
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/Dephasing/MissingCornerPartialTranspose
   mirror-E: none(waiver:symbolic-arbitrary-dimension-construction)
   anchors: []
   utility: none
   digest: The support of a pure state decides whether partial dephasing makes its partial transpose positive. -/
import D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)

namespace D5.S3.Quantum.Entanglement.Dephasing.MissingCornerPartialTranspose

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- The vector `ψ = ∑ c i j • eᵢ ⊗ fⱼ` with coefficient array `c`. -/
def coefficientVector {A B : Type*} (c : A → B → ℂ) : A × B → ℂ := fun p => c p.1 p.2

/-- The partially dephased pure operator `(1 - η) ψψ* + η diag(|c i j|²)`. -/
noncomputable def dephasedPure (c : A → B → ℂ) (η : ℝ) : Matrix (A × B) (A × B) ℂ :=
  (1 - η) • vecMulVec (coefficientVector c) (star (coefficientVector c)) +
    η • diagonal fun p => ((‖coefficientVector c p‖ ^ 2 : ℝ) : ℂ)

private def crossed {A B : Type*} (c : A → B → ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun p q => c p.1 q.2 * star (c q.1 p.2)

private theorem partialTranspose_dephasedPure (c : A → B → ℂ) (η : ℝ) :
    partialTranspose (dephasedPure c η) =
      (1 - η) • crossed c + η • diagonal fun p => ((‖c p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [partialTranspose, dephasedPure, crossed, coefficientVector, vecMulVec_apply,
      hi, hj, eq_comm]

/-- **A missing corner destroys positivity of the partial transpose.** If `c i j = 0` while row `i`
and column `j` are both used, then no dephasing strength `η < 1` makes the partial transpose of
`(1 - η) ψψ* + η diag(|c|²)` positive semidefinite. -/
theorem missing_corner_not_ppt (c : A → B → ℂ) {η : ℝ} (hη : η < 1) {i i' : A} {j j' : B}
    (h0 : c i j = 0) (h1 : c i j' ≠ 0) (h2 : c i' j ≠ 0) :
    ¬ (partialTranspose (dephasedPure c η)).PosSemidef := by
  intro h
  have hj : j ≠ j' := by rintro rfl; exact h1 h0
  rw [partialTranspose_dephasedPure] at h
  have hd := (h.submatrix ![(i, j), (i', j')]).det_nonneg
  have hval : (((1 - η) • crossed c + η • diagonal fun p : A × B =>
      ((‖c p.1 p.2‖ ^ 2 : ℝ) : ℂ)).submatrix ![(i, j), (i', j')] ![(i, j), (i', j')]).det =
      ((-((1 - η) ^ 2 * (‖c i j'‖ ^ 2 * ‖c i' j‖ ^ 2)) : ℝ) : ℂ) := by
    rw [det_fin_two]
    simp only [submatrix_apply, crossed, cons_val_zero, cons_val_one, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply, Prod.mk.injEq, h0, hj, hj.symm, and_false, ite_false, ite_true, norm_zero,
      Complex.real_smul]
    push_cast
    rw [← Complex.mul_conj' (c i j'), ← Complex.mul_conj' (c i' j)]
    simp only [Complex.star_def, map_zero]
    ring
  rw [hval, Complex.zero_le_real] at hd
  have := mul_pos (pow_pos (sub_pos.2 hη) 2)
    (mul_pos (pow_pos (norm_pos_iff.2 h1) 2) (pow_pos (norm_pos_iff.2 h2) 2))
  linarith

section Finite

variable [Fintype A] [Fintype B]

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
private theorem crossed_isHermitian (c : A → B → ℂ) : (crossed c).IsHermitian := by
  ext p q
  simp [crossed, conjTranspose_apply, mul_comm]

/-- The quadratic form of the crossed pure part. -/
private noncomputable def crossForm (c : A → B → ℂ) (x : A × B → ℂ) : ℝ :=
  (star x ⬝ᵥ (crossed c *ᵥ x)).re

private noncomputable def diagForm (c : A → B → ℂ) (x : A × B → ℂ) : ℝ :=
  ∑ p : A × B, (‖c p.1 p.2‖ * ‖x p‖) ^ 2

private theorem ppt_iff_forms (c : A → B → ℂ) (η : ℝ) :
    (partialTranspose (dephasedPure c η)).PosSemidef ↔
      ∀ x, 0 ≤ (1 - η) * crossForm c x + η * diagForm c x := by
  have hform (x : A × B → ℂ) : star x ⬝ᵥ (partialTranspose (dephasedPure c η) *ᵥ x) =
      (((1 - η) * crossForm c x + η * diagForm c x : ℝ) : ℂ) := by
    have hre : star x ⬝ᵥ (crossed c *ᵥ x) = (crossForm c x : ℂ) :=
      Complex.ext rfl ((crossed_isHermitian c).im_star_dotProduct_mulVec_self x)
    have hdiag : star x ⬝ᵥ ((diagonal fun p : A × B => ((‖c p.1 p.2‖ ^ 2 : ℝ) : ℂ)) *ᵥ x) =
        (diagForm c x : ℂ) := by
      simp only [dotProduct, mulVec_diagonal, diagForm, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast
      rw [mul_pow, ← Complex.mul_conj' (x p)]
      simp only [Pi.star_apply, Complex.star_def]
      ring
    rw [partialTranspose_dephasedPure, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, hre, hdiag]
    simp
  have hherm : (partialTranspose (dephasedPure c η)).IsHermitian := by
    rw [partialTranspose_dephasedPure]
    refine ((crossed_isHermitian c).smul (IsSelfAdjoint.all _)).add
      (IsHermitian.smul (isHermitian_diagonal_of_self_adjoint _ ?_) (IsSelfAdjoint.all _))
    ext p
    simp
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h x
    have := h.2 x
    rwa [hform, Complex.zero_le_real] at this
  · intro h
    refine ⟨hherm, fun x => ?_⟩
    rw [hform, Complex.zero_le_real]
    exact h x

omit [DecidableEq A] [DecidableEq B] in
/-- Without a missing corner every entry of the crossed part is controlled by the moduli of `c` at
its row and column, so a multiple of the diagonal dominates it. -/
private theorem crossForm_bound (c : A → B → ℂ)
    (hc : ∀ i i' j j', c i j' ≠ 0 → c i' j ≠ 0 → c i j ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, -(K * diagForm c x) ≤ crossForm c x := by
  let w (p : A × B) : ℝ := ‖c p.1 p.2‖
  let k (p q : A × B) : ℝ := ‖crossed c p q‖ / (w p * w q)
  have hk0 (p q) : 0 ≤ k p q := by positivity
  have hentry (p q) : ‖crossed c p q‖ = k p q * (w p * w q) := by
    by_cases h : crossed c p q = 0
    · simp [k, h]
    · have h' : c p.1 q.2 ≠ 0 ∧ c q.1 p.2 ≠ 0 := by simpa [crossed] using h
      have hp : w p ≠ 0 := norm_ne_zero_iff.2 (hc _ _ _ _ h'.1 h'.2)
      have hq : w q ≠ 0 := norm_ne_zero_iff.2 (hc _ _ _ _ h'.2 h'.1)
      simp only [k]
      field_simp
  refine ⟨∑ p, ∑ q, k p q, Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hk0 p q,
    fun x => ?_⟩
  have hterm (p q : A × B) : (w p * ‖x p‖) * (w q * ‖x q‖) ≤ diagForm c x := by
    have hle (r : A × B) : (w r * ‖x r‖) ^ 2 ≤ diagForm c x :=
      Finset.single_le_sum (f := fun r : A × B => (w r * ‖x r‖) ^ 2)
        (fun r _ => sq_nonneg _) (Finset.mem_univ r)
    nlinarith [hle p, hle q, sq_nonneg (w p * ‖x p‖ - w q * ‖x q‖)]
  have habs : ‖star x ⬝ᵥ (crossed c *ᵥ x)‖ ≤ (∑ p, ∑ q, k p q) * diagForm c x := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [norm_mul, norm_mul, hentry, Pi.star_apply, norm_star]
    calc ‖x p‖ * (k p q * (w p * w q) * ‖x q‖)
        = k p q * ((w p * ‖x p‖) * (w q * ‖x q‖)) := by ring
      _ ≤ k p q * diagForm c x := mul_le_mul_of_nonneg_left (hterm p q) (hk0 p q)
  exact (neg_le_neg habs).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))

omit [DecidableEq A] [DecidableEq B] in
/-- The crossed form takes the value `-2 |det|²` on the antisymmetric vector of a `2 × 2` minor, so
it is nonnegative only when all minors vanish. -/
private theorem crossForm_nonneg_iff (c : A → B → ℂ) :
    (∀ x, 0 ≤ crossForm c x) ↔ ∃ (x : A → ℂ) (y : B → ℂ), ∀ i j, c i j = x i * y j := by
  constructor
  · intro h
    have hpsd : (crossed c).PosSemidef := by
      refine posSemidef_iff_dotProduct_mulVec.2 ⟨crossed_isHermitian c, fun x => ?_⟩
      have hre : star x ⬝ᵥ (crossed c *ᵥ x) = (crossForm c x : ℂ) :=
        Complex.ext rfl ((crossed_isHermitian c).im_star_dotProduct_mulVec_self x)
      rw [hre, Complex.zero_le_real]
      exact h x
    have hminor (i i' : A) (j j' : B) : c i j * c i' j' = c i j' * c i' j := by
      have hq := (hpsd.submatrix ![(i, j), (i, j'), (i', j), (i', j')]).dotProduct_mulVec_nonneg
        ![c i j', -c i j, c i' j', -c i' j]
      have hval : star ![c i j', -c i j, c i' j', -c i' j] ⬝ᵥ
          ((crossed c).submatrix ![(i, j), (i, j'), (i', j), (i', j')]
            ![(i, j), (i, j'), (i', j), (i', j')] *ᵥ
              ![c i j', -c i j, c i' j', -c i' j]) =
          ((-(2 * ‖c i j * c i' j' - c i j' * c i' j‖ ^ 2) : ℝ) : ℂ) := by
        push_cast
        rw [← Complex.mul_conj']
        simp [dotProduct, mulVec, Fin.sum_univ_succ, crossed]
        ring
      rw [hval, Complex.zero_le_real] at hq
      have hz : ‖c i j * c i' j' - c i j' * c i' j‖ ^ 2 = 0 :=
        le_antisymm (by linarith) (sq_nonneg _)
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz))
    by_cases hz : ∀ i j, c i j = 0
    · exact ⟨0, 0, fun i j => by simp [hz]⟩
    · push Not at hz
      obtain ⟨a, b, hab⟩ := hz
      refine ⟨fun i => c i b, fun j => c a j / c a b, fun i j => ?_⟩
      field_simp
      linear_combination hminor i a j b
  · rintro ⟨u, v, huv⟩ x
    have hc : crossed c = vecMulVec (fun p : A × B => u p.1 * star (v p.2))
        (star fun p : A × B => u p.1 * star (v p.2)) := by
      ext p q
      simp only [crossed, huv, vecMulVec_apply, Pi.star_apply, star_mul', star_star]
      ring
    have := (posSemidef_vecMulVec_self_star
      (fun p : A × B => u p.1 * star (v p.2))).dotProduct_mulVec_nonneg x
    rw [← hc] at this
    exact (Complex.le_def.1 this).1

/-- **The dephasing threshold of the partial transpose.** For every coefficient array `c` the
dephasing strengths in `[0, 1]` for which the partial transpose is positive semidefinite form an
interval `[η₀, 1]`. The interval is everything exactly when `c` is a product array, and is the
single point `1` exactly when the support of `c` has a missing corner. -/
theorem exists_ppt_threshold (c : A → B → ℂ) :
    ∃ η₀ ∈ Set.Icc (0 : ℝ) 1,
      (∀ η ∈ Set.Icc (0 : ℝ) 1,
        (partialTranspose (dephasedPure c η)).PosSemidef ↔ η₀ ≤ η) ∧
      (η₀ = 0 ↔ ∃ (x : A → ℂ) (y : B → ℂ), ∀ i j, c i j = x i * y j) ∧
      (η₀ = 1 ↔ ∃ i i' j j', c i j = 0 ∧ c i j' ≠ 0 ∧ c i' j ≠ 0) := by
  have hd (x) : 0 ≤ diagForm c x := Finset.sum_nonneg fun p _ => sq_nonneg _
  let S : Set ℝ := Set.Icc 0 1 ∩ {η | ∀ x, 0 ≤ (1 - η) * crossForm c x + η * diagForm c x}
  have hS : IsCompact S := by
    refine isCompact_Icc.inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)
  have h1 : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, fun x => by simpa using hd x⟩
  have hmem : sInf S ∈ S := hS.sInf_mem ⟨1, h1⟩
  have hmin (η) (h : η ∈ S) : sInf S ≤ η := csInf_le hS.bddBelow h
  have hiff (η) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
      (partialTranspose (dephasedPure c η)).PosSemidef ↔ sInf S ≤ η := by
    rw [ppt_iff_forms]
    refine ⟨fun h => hmin η ⟨hη, h⟩, fun h x => ?_⟩
    have h0 := hmem.2 x
    rcases le_or_gt 0 (crossForm c x) with ha | ha
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 hη.2) ha) (mul_nonneg hη.1 (hd x))
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (ha.le.trans (hd x)))]
  refine ⟨sInf S, hmem.1, hiff, ?_, ?_⟩
  · rw [← crossForm_nonneg_iff]
    constructor
    · intro h x
      simpa [h] using hmem.2 x
    · intro h
      exact le_antisymm (hmin 0 ⟨⟨le_rfl, zero_le_one⟩, fun x => by simpa using h x⟩) hmem.1.1
  · constructor
    · intro h
      by_contra hc
      push Not at hc
      obtain ⟨K, hK, hb⟩ := crossForm_bound c fun i i' j j' h1 h2 h0 => h2 (hc i i' j j' h0 h1)
      have hK1 : 0 < 1 + K := by linarith
      have hlt : K / (1 + K) < 1 := (div_lt_one hK1).2 (by linarith)
      have : sInf S ≤ K / (1 + K) := by
        refine hmin _ ⟨⟨by positivity, hlt.le⟩, fun x => ?_⟩
        have he : (1 - K / (1 + K)) * crossForm c x + K / (1 + K) * diagForm c x =
            (crossForm c x + K * diagForm c x) / (1 + K) := by
          field_simp
          ring
        rw [he]
        exact div_nonneg (by linarith [hb x]) hK1.le
      linarith
    · rintro ⟨i, i', j, j', h0, h1, h2⟩
      refine le_antisymm hmem.1.2 (not_lt.1 fun hlt => ?_)
      exact missing_corner_not_ppt c hlt h0 h1 h2 ((hiff _ hmem.1).2 le_rfl)

end Finite

end D5.S3.Quantum.Entanglement.Dephasing.MissingCornerPartialTranspose
