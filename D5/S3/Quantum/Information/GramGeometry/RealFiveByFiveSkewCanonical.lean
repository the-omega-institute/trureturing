/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSkewCanonical
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Real skew canonical form and polar trace for the five-by-five prefix bound. -/

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewCanonical

section

open Matrix
open scoped BigOperators

set_option autoImplicit false

namespace SkewBlock

abbrev Two := Fin 2
abbrev Four := Two ⊕ Two

private def exchange : Equiv.Perm Four := Equiv.sumComm Two Two

private theorem exchange_sign : Equiv.Perm.sign exchange = 1 := by
  let e₀ := Equiv.swap (Sum.inl (0 : Two) : Four) (Sum.inr 0)
  let e₁ := Equiv.swap (Sum.inl (1 : Two) : Four) (Sum.inr 1)
  have h : exchange = e₀ * e₁ := by
    ext i
    rcases i with i | i <;> fin_cases i <;> decide
  rw [h, Equiv.Perm.sign_mul]
  simp [e₀, e₁]

private theorem det_block {S : Type*} [CommRing S] (L R : Matrix Two Two S) :
    (fromBlocks 0 (-Lᵀ) L R).det = L.det ^ 2 := by
  let K := fromBlocks 0 (-Lᵀ) L R
  have h : K.submatrix id exchange = fromBlocks (-Lᵀ) 0 R L := by
    exact fromBlocks_submatrix_sum_swap_right (0 : Matrix Two Two S) (-Lᵀ) L R id
  have hdet := det_permute' exchange K
  rw [h, exchange_sign] at hdet
  simpa [K, det_neg, det_transpose, pow_two, Fintype.card_fin] using hdet.symm

private theorem det_block_reindex {S ι : Type*} [CommRing S] [Fintype ι] [DecidableEq ι]
    (e : Four ≃ ι) (L R : Matrix Two Two S) :
    (reindex e e (fromBlocks 0 (-Lᵀ) L R)).det = L.det ^ 2 := by
  rw [det_reindex_self, det_block]

def frobSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

theorem trace_transpose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : (Aᵀ * A).trace = frobSq A := by
  simp only [trace, diag_apply, mul_apply, transpose_apply, frobSq, pow_two]
  exact Finset.sum_comm

private theorem frobSq_block (L R : Matrix Two Two ℝ) :
    frobSq (fromBlocks 0 (-Lᵀ) L R) = 2 * frobSq L + frobSq R := by
  simp only [frobSq, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, transpose_apply,
    zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_add, neg_sq, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => L j i ^ 2)]
  ring

open Polynomial

def skewCanonical (M m : ℝ) : Matrix Four Four ℝ :=
  let D := diagonal (![M, m] : Two → ℝ)
  fromBlocks 0 (-D) D 0

theorem canonical_gram (M m : ℝ) :
    (skewCanonical M m)ᵀ * skewCanonical M m =
      diagonal (Sum.elim (![M ^ 2, m ^ 2] : Two → ℝ) ![M ^ 2, m ^ 2]) := by
  unfold skewCanonical
  simp only [fromBlocks_transpose, transpose_zero, diagonal_transpose, transpose_neg,
    fromBlocks_multiply, zero_mul, mul_zero, zero_add, add_zero, neg_mul, mul_neg,
    neg_neg, neg_zero, diagonal_mul_diagonal]
  rw [fromBlocks_diagonal]
  apply congrArg diagonal
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [pow_two]

theorem gram_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C Q : Matrix ι ι ℝ) (hQ : Qᵀ * Q = 1) :
    (Q * C * Qᵀ)ᵀ * (Q * C * Qᵀ) = Q * (Cᵀ * C) * Qᵀ := by
  simp only [transpose_mul, transpose_transpose]
  calc
    Q * (Cᵀ * Qᵀ) * (Q * C * Qᵀ) = Q * Cᵀ * (Qᵀ * Q) * C * Qᵀ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQ, mul_one, ← Matrix.mul_assoc]

theorem trace_orthogonal_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C Q : Matrix ι ι ℝ) (hQ : Qᵀ * Q = 1) :
    (Q * C * Qᵀ).trace = C.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hQ, one_mul]

theorem det_orthogonal_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C Q : Matrix ι ι ℝ) (hQ : Qᵀ * Q = 1) :
    (Q * C * Qᵀ).det = C.det := by
  have h := congrArg det hQ
  rw [det_mul, det_one] at h
  rw [det_mul, det_mul, mul_comm Q.det, mul_assoc, mul_comm Q.det, h, mul_one]

private theorem charpoly_orthogonal_conjugation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C Q : Matrix ι ι ℝ) (hQ : Qᵀ * Q = 1) :
    (Q * C * Qᵀ).charpoly = C.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, hQ, one_mul]

private theorem canonical_frobSq (M m : ℝ) :
    frobSq (skewCanonical M m) = 2 * (M ^ 2 + m ^ 2) := by
  rw [← trace_transpose_mul_self, canonical_gram, trace_diagonal, Fintype.sum_sum_type]
  simp [Fin.sum_univ_two]
  ring

private theorem canonical_det (M m : ℝ) :
    (skewCanonical M m).det = M ^ 2 * m ^ 2 := by
  have h := det_block (diagonal (![M, m] : Two → ℝ)) 0
  rw [diagonal_transpose] at h
  rw [skewCanonical, h, det_diagonal, Fin.prod_univ_two]
  simp
  ring

private theorem canonical_gram_roots (M m : ℝ) :
    (((skewCanonical M m)ᵀ * skewCanonical M m).charpoly.roots : Multiset ℝ) =
      ([M ^ 2, M ^ 2, m ^ 2, m ^ 2] : List ℝ) := by
  rw [canonical_gram, charpoly_diagonal, Fintype.prod_sum_type,
    Fin.prod_univ_two, Fin.prod_univ_two]
  let p := X - C (M ^ 2)
  let q := X - C (m ^ 2)
  change ((p * q) * (p * q)).roots = _
  have hp : p ≠ 0 := X_sub_C_ne_zero _
  have hq : q ≠ 0 := X_sub_C_ne_zero _
  have hr : p * q ≠ 0 := mul_ne_zero hp hq
  rw [roots_mul (mul_ne_zero hr hr), roots_mul hr]
  simp only [p, q, roots_X_sub_C]
  change (({M ^ 2} : Multiset ℝ) + {m ^ 2}) + ({M ^ 2} + {m ^ 2}) =
    {M ^ 2} + ({M ^ 2} + ({m ^ 2} + {m ^ 2}))
  ac_rfl

theorem gramHermitian {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    (Aᵀ * A).IsHermitian := by
  simp [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul]

private theorem sq_singularValues_eq_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i : Fin (Fintype.card ι)) :
    A.toEuclideanLin.singularValues i ^ 2 =
      (gramHermitian A).eigenvalues₀ i := by
  have h :
      (Aᵀ * A).toEuclideanLin = A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
    exact toLpLin_mul_same _ _ _
  unfold IsHermitian.eigenvalues₀
  rw [LinearMap.sq_singularValues_fin _ finrank_euclideanSpace]
  have congr_eigenvalues
      (T U : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
      (hT : T.IsSymmetric) (hU : U.IsSymmetric) (heq : T = U) :
      hT.eigenvalues finrank_euclideanSpace i = hU.eigenvalues finrank_euclideanSpace i := by
    subst U
    rfl
  exact congr_eigenvalues _ _ _ _ h.symm


private theorem orthogonal_canonical_gram_roots (K Q : Matrix Four Four ℝ) (M m : ℝ)
    (hQ : Qᵀ * Q = 1) (hK : K = Q * skewCanonical M m * Qᵀ) :
    ((Kᵀ * K).charpoly.roots : Multiset ℝ) = ([M ^ 2, M ^ 2, m ^ 2, m ^ 2] : List ℝ) := by
  rw [hK, gram_conjugation _ _ hQ, charpoly_orthogonal_conjugation _ _ hQ, canonical_gram_roots]

theorem paired_singularValues (K Q : Matrix Four Four ℝ) (M m : ℝ)
    (hQ : Qᵀ * Q = 1) (hK : K = Q * skewCanonical M m * Qᵀ)
    (hm : 0 ≤ m) (hmM : m ≤ M) :
    let σ := K.toEuclideanLin.singularValues
    σ 0 = M ∧ σ 1 = M ∧ σ 2 = m ∧ σ 3 = m := by
  let d : Fin 4 → ℝ := ![M ^ 2, M ^ 2, m ^ 2, m ^ 2]
  have hsquare : m ^ 2 ≤ M ^ 2 := by nlinarith
  have hd : (List.ofFn d).Pairwise (· ≥ ·) := by
    change [M ^ 2, M ^ 2, m ^ 2, m ^ 2].Pairwise (· ≥ ·)
    simp [List.pairwise_cons, hsquare]
  have hs := (gramHermitian K).sort_roots_charpoly_eq_eigenvalues₀
  change ((Kᵀ * K).charpoly.roots.map id).sort (· ≥ ·) =
    List.ofFn (gramHermitian K).eigenvalues₀ at hs
  rw [Multiset.map_id, orthogonal_canonical_gram_roots K Q M m hQ hK] at hs
  change ((List.ofFn d : List ℝ) : Multiset ℝ).sort (· ≥ ·) =
    List.ofFn (gramHermitian K).eigenvalues₀ at hs
  rw [Multiset.coe_sort, List.mergeSort_of_pairwise] at hs
  · have hcard : Fintype.card Four = 4 := by decide
    have hσ (i : Fin 4) :
        K.toEuclideanLin.singularValues (i : ℕ) ^ 2 = d i := by
      let j : Fin (Fintype.card Four) := i.cast hcard.symm
      have hz := congrArg (fun xs : List ℝ => xs[i.val]?) hs
      change (List.ofFn d)[i.val]? = (List.ofFn (gramHermitian K).eigenvalues₀)[j.val]? at hz
      simp only [List.getElem?_ofFn, Fin.isLt, dite_eq_left, Fin.eta, Option.some.injEq] at hz
      rw [show i.val = j.val from rfl, sq_singularValues_eq_eigenvalues₀]
      exact hz.symm
    have hM : 0 ≤ M := hm.trans hmM
    have heq (i : Fin 4) (x : ℝ) (hx : 0 ≤ x) (hi : d i = x ^ 2) :
        K.toEuclideanLin.singularValues (i : ℕ) = x := by
      exact (sq_eq_sq₀ (K.toEuclideanLin.singularValues_nonneg i) hx).mp ((hσ i).trans hi)
    exact ⟨heq 0 M hM rfl, heq 1 M hM rfl, heq 2 m hm rfl, heq 3 m hm rfl⟩
  · simpa using hd


theorem frobSq_det_of_canonical (K Q : Matrix Four Four ℝ) (M m : ℝ)
    (hQ : Qᵀ * Q = 1) (hK : K = Q * skewCanonical M m * Qᵀ) :
    frobSq K = 2 * (M ^ 2 + m ^ 2) ∧ K.det = M ^ 2 * m ^ 2 := by
  constructor
  · rw [← trace_transpose_mul_self, hK, gram_conjugation _ _ hQ,
      trace_orthogonal_conjugation _ _ hQ, trace_transpose_mul_self, canonical_frobSq]
  · rw [hK, det_orthogonal_conjugation _ _ hQ, canonical_det]

theorem frobSq_det_of_singularValues (L : Matrix Two Two ℝ) :
    let σ := L.toEuclideanLin.singularValues
    frobSq L = σ 0 ^ 2 + σ 1 ^ 2 ∧ L.det ^ 2 = σ 0 ^ 2 * σ 1 ^ 2 := by
  let hL := gramHermitian L
  let e : Fin (Fintype.card Two) ≃ Two := Fintype.equivOfCardEq (Fintype.card_fin 2)
  have hsum :
      (∑ i : Two, hL.eigenvalues i) = ∑ i : Fin (Fintype.card Two), hL.eigenvalues₀ i := by
    unfold IsHermitian.eigenvalues
    exact Equiv.sum_comp e.symm _
  have hprod :
      (∏ i : Two, hL.eigenvalues i) = ∏ i : Fin (Fintype.card Two), hL.eigenvalues₀ i := by
    unfold IsHermitian.eigenvalues
    exact Equiv.prod_comp e.symm _
  have h0 : hL.eigenvalues₀ 0 = L.toEuclideanLin.singularValues 0 ^ 2 :=
    (sq_singularValues_eq_eigenvalues₀ L 0).symm
  have h1 : hL.eigenvalues₀ 1 = L.toEuclideanLin.singularValues 1 ^ 2 :=
    (sq_singularValues_eq_eigenvalues₀ L 1).symm
  have htrace : (Lᵀ * L).trace = ∑ i : Two, hL.eigenvalues i :=
    hL.trace_eq_sum_eigenvalues
  have hdet : (Lᵀ * L).det = ∏ i : Two, hL.eigenvalues i :=
    hL.det_eq_prod_eigenvalues
  let f : Fin 2 → ℝ := fun i => hL.eigenvalues₀ i
  have hdet_sq : L.det ^ 2 = (Lᵀ * L).det := by
    rw [det_mul, det_transpose, pow_two]
  constructor
  · rw [← trace_transpose_mul_self, htrace, hsum]
    change (∑ i, f i) = _
    rw [Fin.sum_univ_two]
    exact congrArg₂ (· + ·) h0 h1
  · rw [hdet_sq, hdet, hprod]
    change (∏ i, f i) = _
    rw [Fin.prod_univ_two]
    exact congrArg₂ (· * ·) h0 h1

/-- The squared sum retains the full contribution of the lower-right block. -/
private theorem block_singular_transfer (L R : Matrix Two Two ℝ) (Q : Matrix Four Four ℝ)
    (M m : ℝ) (hQ : Qᵀ * Q = 1) (hK : fromBlocks 0 (-Lᵀ) L R = Q * skewCanonical M m * Qᵀ)
    (hm : 0 ≤ m) (hmM : m ≤ M) :
    let τ₀ := L.toEuclideanLin.singularValues 0
    let τ₁ := L.toEuclideanLin.singularValues 1
    τ₀ ^ 2 * τ₁ ^ 2 = m ^ 2 * M ^ 2 ∧
      (m + M) ^ 2 = (τ₀ + τ₁) ^ 2 + frobSq R / 2 := by
  let τ₀ := L.toEuclideanLin.singularValues 0
  let τ₁ := L.toEuclideanLin.singularValues 1
  change τ₀ ^ 2 * τ₁ ^ 2 = m ^ 2 * M ^ 2 ∧ (m + M) ^ 2 = (τ₀ + τ₁) ^ 2 + frobSq R / 2
  obtain ⟨hfrobK, hdetK⟩ := frobSq_det_of_canonical _ Q M m hQ hK
  obtain ⟨hfrobL, hdetL⟩ := frobSq_det_of_singularValues L
  have hdet : τ₀ ^ 2 * τ₁ ^ 2 = m ^ 2 * M ^ 2 := by
    rw [det_block] at hdetK
    rw [← hdetL, hdetK, mul_comm]
  have hprod : τ₀ * τ₁ = m * M := by
    apply (sq_eq_sq₀ (mul_nonneg (L.toEuclideanLin.singularValues_nonneg 0)
      (L.toEuclideanLin.singularValues_nonneg 1)) (mul_nonneg hm (hm.trans hmM))).mp
    simpa only [mul_pow] using hdet
  rw [frobSq_block, hfrobL] at hfrobK
  exact ⟨hdet, by nlinarith only [hfrobK, hprod]⟩

theorem deficit_and_polar_sum (L R : Matrix Two Two ℝ) (Q : Matrix Four Four ℝ)
    (M m : ℝ) (hQ : Qᵀ * Q = 1) (hK : fromBlocks 0 (-Lᵀ) L R = Q * skewCanonical M m * Qᵀ)
    (hm : 0 ≤ m) (hmM : m ≤ M) (hM : M ≤ 1)
    (hτ0 : L.toEuclideanLin.singularValues 0 ≤ 1)
    (hτ1 : L.toEuclideanLin.singularValues 1 ≤ 1) :
    let τ₀ := L.toEuclideanLin.singularValues 0
    let τ₁ := L.toEuclideanLin.singularValues 1
    let t := 2 - τ₀ ^ 2 - τ₁ ^ 2
    0 ≤ t ∧ 1 - m ^ 2 ≤ t ∧ (τ₀ + τ₁) ^ 2 ≤ (m + M) ^ 2 ∧
      (t ≤ 1 → (1 + Real.sqrt (1 - t)) ^ 2 ≤ (τ₀ + τ₁) ^ 2) := by
  let τ₀ := L.toEuclideanLin.singularValues 0
  let τ₁ := L.toEuclideanLin.singularValues 1
  let t := 2 - τ₀ ^ 2 - τ₁ ^ 2
  change 0 ≤ t ∧ 1 - m ^ 2 ≤ t ∧ (τ₀ + τ₁) ^ 2 ≤ (m + M) ^ 2 ∧
    (t ≤ 1 → (1 + Real.sqrt (1 - t)) ^ 2 ≤ (τ₀ + τ₁) ^ 2)
  have h0 := L.toEuclideanLin.singularValues_nonneg 0
  have h1 := L.toEuclideanLin.singularValues_nonneg 1
  have hM0 := hm.trans hmM
  have hτ₀sq : τ₀ ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ h0 zero_le_one).mpr hτ0
  have hτ₁sq : τ₁ ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ h1 zero_le_one).mpr hτ1
  have hMsq : M ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hM0 zero_le_one).mpr hM
  obtain ⟨hdet, hsum_transfer⟩ := block_singular_transfer L R Q M m hQ hK hm hmM
  have hFrobR : 0 ≤ frobSq R :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlow : 1 - t ≤ τ₀ ^ 2 * τ₁ ^ 2 := by
    dsimp only [t]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hτ₀sq) (sub_nonneg.mpr hτ₁sq)]
  have hle : τ₀ ^ 2 * τ₁ ^ 2 ≤ m ^ 2 := by
    rw [hdet]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hMsq (sq_nonneg m)
  refine ⟨by dsimp only [t]; linarith, by linarith only [hlow, hle], ?_, ?_⟩
  · linarith only [hsum_transfer, hFrobR]
  · intro ht
    have hsqrt : (Real.sqrt (1 - t)) ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.mpr ht)
    have hprodLow : Real.sqrt (1 - t) ≤ τ₀ * τ₁ := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg h0 h1)).mp
      rw [hsqrt, mul_pow]
      exact hlow
    have hsum : τ₀ ^ 2 + τ₁ ^ 2 = 2 - t := by dsimp only [t]; ring
    nlinarith only [hprodLow, hsqrt, hsum]

section
open scoped Matrix.Norms.Frobenius

private theorem frobeniusNorm_sq_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    ‖A‖ ^ 2 = frobSq A := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp [frobSq, Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

end
end SkewBlock

end

section

open scoped InnerProductSpace Matrix
open Submodule

namespace SkewPlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonzero finite real skew-adjoint map has an orthonormal rotation pair. -/
private theorem exists_rotation_pair [FiniteDimensional ℝ E] (K : E →ₗ[ℝ] E)
    (hK : ∀ x y, ⟪K x, y⟫_ℝ = -⟪x, K y⟫_ℝ) (hne : K ≠ 0) :
    ∃ (s : ℝ) (x y : E), 0 < s ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℝ = 0 ∧
      K x = s • y ∧ K y = (-s) • x := by
  let T : E →ₗ[ℝ] E := -(K.comp K)
  have hT : T.IsSymmetric := by
    intro x y
    change ⟪-K (K x), y⟫_ℝ = ⟪x, -K (K y)⟫_ℝ
    simp only [inner_neg_left, inner_neg_right, hK (K x) y, hK x (K y), neg_neg]
  let b := hT.eigenvectorBasis (n := Module.finrank ℝ E) rfl
  have he (i : Fin (Module.finrank ℝ E)) :
      -K (K (b i)) = hT.eigenvalues rfl i • b i :=
    hT.apply_eigenvectorBasis rfl i
  have hhit : ∃ i, K (b i) ≠ 0 := by
    by_contra! h
    apply hne
    exact b.toBasis.ext (fun i => h i)
  obtain ⟨i, hi⟩ := hhit
  let x := b i
  let s := ‖K x‖
  have hx : ‖x‖ = 1 := b.orthonormal.norm_eq_one i
  have hs : 0 < s := norm_pos_iff.mpr hi
  have hsq : hT.eigenvalues rfl i = s ^ 2 := by
    calc
      _ = ⟪x, hT.eigenvalues rfl i • x⟫_ℝ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
      _ = ⟪x, -K (K x)⟫_ℝ := by rw [he i]
      _ = s ^ 2 := by rw [inner_neg_right, ← hK, real_inner_self_eq_norm_sq]
  have hrot : K (K x) = (-(s ^ 2)) • x := by
    have h := he i
    rw [hsq] at h
    simpa only [neg_neg, neg_smul] using congrArg Neg.neg h
  let y := s⁻¹ • K x
  have horth : ⟪x, K x⟫_ℝ = 0 := by
    have h := hK x x
    have hc := real_inner_comm (K x) x
    linarith only [h, hc]
  have hunit : ‖y‖ = 1 := by
    rw [show y = s⁻¹ • K x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hs.le)]
    exact inv_mul_cancel₀ hs.ne'
  have hxy : K x = s • y := by
    simp [y, smul_smul, hs.ne']
  refine ⟨s, x, y, hs, hx, hunit, by simp [y, real_inner_smul_right, horth], hxy, ?_⟩
  rw [show y = s⁻¹ • K x from rfl, map_smul, hrot, smul_smul]
  congr 1
  field_simp

/-- The orthogonal complement of an invariant rotation pair is invariant. -/
private theorem rotation_complement_invariant (K : E →ₗ[ℝ] E)
    (hK : ∀ x y, ⟪K x, y⟫_ℝ = -⟪x, K y⟫_ℝ)
    {s : ℝ} {x y z : E} (hx : K x = s • y) (hy : K y = (-s) • x)
    (hzx : ⟪x, z⟫_ℝ = 0) (hzy : ⟪y, z⟫_ℝ = 0) :
    ⟪x, K z⟫_ℝ = 0 ∧ ⟪y, K z⟫_ℝ = 0 := by
  constructor
  · have h := hK x z
    rw [hx, real_inner_smul_left, hzy, mul_zero] at h
    simpa using h.symm
  · have h := hK y z
    rw [hy, real_inner_smul_left, hzx, mul_zero] at h
    simpa using h.symm

private theorem exists_rotation_pair_of_finrank_two [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (K : E →ₗ[ℝ] E)
    (hK : ∀ x y, ⟪K x, y⟫_ℝ = -⟪x, K y⟫_ℝ) :
    ∃ (s : ℝ) (x y : E), 0 ≤ s ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℝ = 0 ∧
      K x = s • y ∧ K y = (-s) • x := by
  by_cases h : K = 0
  · subst K
    let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
    exact ⟨0, b 0, b 1, le_rfl, b.orthonormal.norm_eq_one 0, b.orthonormal.norm_eq_one 1,
      b.orthonormal.inner_eq_zero (by decide), by simp, by simp⟩
  · obtain ⟨s, x, y, hs, hx, hy, hxy, hKx, hKy⟩ := exists_rotation_pair K hK h
    exact ⟨s, x, y, hs.le, hx, hy, hxy, hKx, hKy⟩

private theorem mem_pair_complement_iff (x y z : E) :
    z ∈ (span ℝ (Set.range (![x, y] : Fin 2 → E)))ᗮ ↔
      ⟪x, z⟫_ℝ = 0 ∧ ⟪y, z⟫_ℝ = 0 := by
  constructor
  · intro hz
    exact ⟨hz _ (subset_span ⟨0, rfl⟩), hz _ (subset_span ⟨1, rfl⟩)⟩
  · rintro ⟨hx, hy⟩
    have hle : span ℝ (Set.range (![x, y] : Fin 2 → E)) ≤ (ℝ ∙ z)ᗮ := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply mem_orthogonal_singleton_iff_inner_left.mpr
      fin_cases i
      · exact hx
      · exact hy
    exact fun u hu => mem_orthogonal_singleton_iff_inner_left.mp (hle hu)

abbrev Four := Fin 2 ⊕ Fin 2

private theorem assemble_basis [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (K : E →ₗ[ℝ] E) {x y u v : E} {M m : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hxy : ⟪x, y⟫_ℝ = 0) (huv : ⟪u, v⟫_ℝ = 0)
    (hxu : ⟪x, u⟫_ℝ = 0) (hxv : ⟪x, v⟫_ℝ = 0)
    (hyu : ⟪y, u⟫_ℝ = 0) (hyv : ⟪y, v⟫_ℝ = 0)
    (hKx : K x = M • y) (hKy : K y = (-M) • x)
    (hKu : K u = m • v) (hKv : K v = (-m) • u) :
    ∃ b : OrthonormalBasis Four ℝ E,
      (∀ i : Fin 2, K (b (.inl i)) = (![M, m] : Fin 2 → ℝ) i • b (.inr i)) ∧
      (∀ i : Fin 2, K (b (.inr i)) = (-(![M, m] : Fin 2 → ℝ) i) • b (.inl i)) := by
  let f : Four → E := Sum.elim ![x, u] ![y, v]
  have hon : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [f, hx, hy, hu, hv, hxy, huv, hxu, hxv, hyu, hyv,
        (inner_eq_zero_symm.mp hxy), (inner_eq_zero_symm.mp huv), (inner_eq_zero_symm.mp hxu),
        (inner_eq_zero_symm.mp hxv), (inner_eq_zero_symm.mp hyu), (inner_eq_zero_symm.mp hyv)]
  have hspan : ⊤ ≤ span ℝ (Set.range f) := by
    apply le_of_eq
    symm
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hon.linearIndependent, hdim]
    decide
  let b := OrthonormalBasis.mk hon hspan
  have hb : ⇑b = f := OrthonormalBasis.coe_mk _ _
  refine ⟨b, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [hb, f] using hKx
    · simpa [hb, f] using hKu
  · intro i
    fin_cases i
    · simpa [hb, f] using hKy
    · simpa [hb, f] using hKv

/-- In real dimension four the ordered rotation planes give the R187 index convention. -/
private theorem exists_rotation_basis_four [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (K : E →ₗ[ℝ] E) (hK : ∀ x y, ⟪K x, y⟫_ℝ = -⟪x, K y⟫_ℝ) :
    ∃ (M m : ℝ) (b : OrthonormalBasis Four ℝ E), 0 ≤ m ∧ m ≤ M ∧
      (∀ i : Fin 2, K (b (.inl i)) = (![M, m] : Fin 2 → ℝ) i • b (.inr i)) ∧
      (∀ i : Fin 2, K (b (.inr i)) = (-(![M, m] : Fin 2 → ℝ) i) • b (.inl i)) := by
  by_cases hzero : K = 0
  · subst K
    have hcard : Fintype.card Four = 4 := by decide
    let b := (stdOrthonormalBasis ℝ E).reindex ((finCongr hdim).trans
      ((Fintype.equivFin Four).trans (finCongr hcard)).symm)
    refine ⟨0, 0, b, le_rfl, le_rfl, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp
  obtain ⟨s, x, y, hs, hx, hy, hxy, hKx, hKy⟩ := exists_rotation_pair K hK hzero
  let P := span ℝ (Set.range (![x, y] : Fin 2 → E))
  let W := Pᗮ
  have hp : Module.finrank ℝ P = 2 := by
    have h : Orthonormal ℝ (![x, y] : Fin 2 → E) := by
      simp [orthonormal_vecCons_iff, hx, hy, hxy]
    exact finrank_span_eq_card h.linearIndependent
  have hw : Module.finrank ℝ W = 2 := by
    have h := P.finrank_add_finrank_orthogonal
    change Module.finrank ℝ P + Module.finrank ℝ W = Module.finrank ℝ E at h
    omega
  have hinv : ∀ z ∈ W, K z ∈ W := by
    intro z hz
    obtain ⟨hxz, hyz⟩ := (mem_pair_complement_iff x y z).mp hz
    exact (mem_pair_complement_iff x y (K z)).mpr
      (rotation_complement_invariant K hK hKx hKy hxz hyz)
  let A : W →ₗ[ℝ] W := K.restrict hinv
  have hA (u v : W) : ⟪A u, v⟫_ℝ = -⟪u, A v⟫_ℝ := hK u v
  obtain ⟨t, u, v, ht, hu, hv, huv, hAu, hAv⟩ := exists_rotation_pair_of_finrank_two hw A hA
  obtain ⟨hxu, hyu⟩ := (mem_pair_complement_iff x y (u : E)).mp u.property
  obtain ⟨hxv, hyv⟩ := (mem_pair_complement_iff x y (v : E)).mp v.property
  have hKu : K (u : E) = t • (v : E) := congrArg Subtype.val hAu
  have hKv : K (v : E) = (-t) • (u : E) := congrArg Subtype.val hAv
  by_cases hts : t ≤ s
  · obtain ⟨b, hb⟩ := assemble_basis hdim K hx hy hu hv hxy huv hxu hxv hyu hyv
      hKx hKy hKu hKv
    exact ⟨s, t, b, ht, hts, hb⟩
  · obtain ⟨b, hb⟩ := assemble_basis hdim K hu hv hx hy huv hxy
      (inner_eq_zero_symm.mp hxu) (inner_eq_zero_symm.mp hyu)
      (inner_eq_zero_symm.mp hxv) (inner_eq_zero_symm.mp hyv) hKu hKv hKx hKy
    exact ⟨t, s, b, hs.le, le_of_not_ge hts, hb⟩

/-- Orthogonal similarity to the two ordered skew blocks, in split coordinates. -/
theorem exists_orthogonal_canonical_four (K : Matrix Four Four ℝ)
    (hK : Kᵀ = -K) :
    ∃ (M m : ℝ) (Q : Matrix Four Four ℝ), 0 ≤ m ∧ m ≤ M ∧
      Qᵀ * Q = 1 ∧
      K = Q * (Matrix.fromBlocks 0 (-Matrix.diagonal (![M, m] : Fin 2 → ℝ))
        (Matrix.diagonal (![M, m] : Fin 2 → ℝ)) 0) * Qᵀ := by
  let A := K.toEuclideanLin
  have ha : A.adjoint = -A := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hK, map_neg]
  have hskew (x y : EuclideanSpace ℝ Four) : ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ := by
    rw [← A.adjoint_inner_right, ha]
    exact inner_neg_right _ _
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ Four) = 4 := by
    rw [finrank_euclideanSpace]
    decide
  obtain ⟨M, m, b, hm, hmM, hleft, hright⟩ := exists_rotation_basis_four hdim A hskew
  let a := EuclideanSpace.basisFun Four ℝ
  let Q := a.toBasis.toMatrix b.toBasis
  have hQ : Qᵀ * Q = 1 := by
    simpa only [Q, OrthonormalBasis.coe_toBasis, Matrix.conjTranspose_eq_transpose_of_trivial] using
      a.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  have hQt : Qᵀ = b.toBasis.toMatrix a.toBasis := by
    ext i j
    change a.toBasis.toMatrix b.toBasis j i = b.toBasis.toMatrix a.toBasis i j
    simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    exact real_inner_comm (b i) (a j)
  let D := Matrix.diagonal (![M, m] : Fin 2 → ℝ)
  have hC : LinearMap.toMatrix b.toBasis b.toBasis A = Matrix.fromBlocks 0 (-D) D 0 := by
    have hon := orthonormal_iff_ite.mp b.orthonormal
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [hleft, hright, real_inner_smul_right, hon, D, Matrix.diagonal_apply] <;> split_ifs with h <;> simp [h]
  refine ⟨M, m, Q, hm, hmM, hQ, ?_⟩
  rw [hQt, ← hC]
  change K = a.toBasis.toMatrix b.toBasis * LinearMap.toMatrix b.toBasis b.toBasis A *
    b.toBasis.toMatrix a.toBasis
  rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  exact (LinearMap.toMatrix_toLin a.toBasis a.toBasis K).symm

end SkewPlane

end

section

open scoped Matrix

namespace SkewPlane

/-- R187's paired singular-value conclusion with the frame supplied by skew symmetry. -/
private theorem paired_singular_values_four (K : Matrix Four Four ℝ) (hK : Kᵀ = -K) :
    ∃ M m : ℝ, 0 ≤ m ∧ m ≤ M ∧
      (let σ := K.toEuclideanLin.singularValues
       σ 0 = M ∧ σ 1 = M ∧ σ 2 = m ∧ σ 3 = m) := by
  obtain ⟨M, m, Q, hm, hmM, hQ, hC⟩ := exists_orthogonal_canonical_four K hK
  exact ⟨M, m, hm, hmM, SkewBlock.paired_singularValues K Q M m hQ hC hm hmM⟩

/-- R187's exact transfer with the canonical frame supplied by skew symmetry of R. -/
private theorem block_singular_transfer (L R : Matrix (Fin 2) (Fin 2) ℝ) (hR : Rᵀ = -R) :
    ∃ M m : ℝ, 0 ≤ m ∧ m ≤ M ∧
      (let σ := (Matrix.fromBlocks 0 (-Lᵀ) L R).toEuclideanLin.singularValues
       σ 0 = M ∧ σ 1 = M ∧ σ 2 = m ∧ σ 3 = m) ∧
      (let τ₀ := L.toEuclideanLin.singularValues 0
       let τ₁ := L.toEuclideanLin.singularValues 1
       τ₀ ^ 2 * τ₁ ^ 2 = m ^ 2 * M ^ 2 ∧
         (m + M) ^ 2 = (τ₀ + τ₁) ^ 2 + SkewBlock.frobSq R / 2) := by
  let K := Matrix.fromBlocks 0 (-Lᵀ) L R
  have hK : Kᵀ = -K := by
    simp [K, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hR]
  obtain ⟨M, m, Q, hm, hmM, hQ, hC⟩ := exists_orthogonal_canonical_four K hK
  exact ⟨M, m, hm, hmM, SkewBlock.paired_singularValues K Q M m hQ hC hm hmM,
    SkewBlock.block_singular_transfer L R Q M m hQ hC hm hmM⟩

end SkewPlane

end

section

open Matrix
open scoped Matrix MatrixOrder

namespace SkewPlane

private theorem abs_eq_of_posSemidef_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K P : Matrix ι ι ℝ} (hP : P.PosSemidef) (hSq : P * P = Kᵀ * K) :
    CFC.abs K = P := by
  change CFC.sqrt (star K * K) = P
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact CFC.sqrt_unique hSq hP.nonneg

/-- In the real skew canonical frame the positive polar factor has both
canonical magnitudes on each half of its diagonal. -/
private theorem abs_eq_of_skewCanonical (K Q : Matrix Four Four ℝ) (M m : ℝ)
    (hQ : Qᵀ * Q = 1) (hK : K = Q * SkewBlock.skewCanonical M m * Qᵀ)
    (hm : 0 ≤ m) (hM : 0 ≤ M) :
    CFC.abs K = Q * diagonal (Sum.elim (![M, m] : Fin 2 → ℝ) ![M, m]) * Qᵀ := by
  let d : Four → ℝ := Sum.elim ![M, m] ![M, m]
  let D := diagonal d
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    rcases i with i | i <;> fin_cases i <;> simp [d, hm, hM]
  have hD : D.PosSemidef := posSemidef_diagonal_iff.mpr hd
  have hP : (Q * D * Qᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same Q
  have hSq : D * D =
      (SkewBlock.skewCanonical M m)ᵀ * SkewBlock.skewCanonical M m := by
    change diagonal d * diagonal d = _
    rw [SkewBlock.canonical_gram, diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    rcases i with i | i <;> fin_cases i <;> simp [d, pow_two]
  apply abs_eq_of_posSemidef_square hP
  calc
    (Q * D * Qᵀ) * (Q * D * Qᵀ) = Q * D * (Qᵀ * Q) * D * Qᵀ := by
      simp only [Matrix.mul_assoc]
    _ = Kᵀ * K := by rw [hQ, mul_one, Matrix.mul_assoc Q D D, hSq,
      hK, SkewBlock.gram_conjugation _ _ hQ]

/-- One native singular value from each canonical pair gives the polar trace,
including zero and repeated blocks. -/
private theorem trace_abs_eq_two_mul_singularValues (K : Matrix Four Four ℝ) (hK : Kᵀ = -K) :
    (CFC.abs K).trace =
      2 * (K.toEuclideanLin.singularValues 0 + K.toEuclideanLin.singularValues 2) := by
  obtain ⟨M, m, Q, hm, hmM, hQ, hcanon⟩ := exists_orthogonal_canonical_four K hK
  have ⟨h₀, _, h₂, _⟩ := SkewBlock.paired_singularValues K Q M m hQ hcanon hm hmM
  rw [abs_eq_of_skewCanonical K Q M m hQ hcanon hm (hm.trans hmM),
    SkewBlock.trace_orthogonal_conjugation _ _ hQ, h₀, h₂, trace_diagonal,
    Fintype.sum_sum_type]
  simp [Fin.sum_univ_two]
  ring

private theorem trace_abs_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (K : Matrix ι ι ℝ) :
    (CFC.abs (reindex e e K)).trace = (CFC.abs K).trace := by
  let f := reindexAlgEquiv ℝ ℝ e
  have hP := (nonneg_iff_posSemidef.mp (CFC.abs_nonneg K)).submatrix e.symm
  change (f (CFC.abs K)).PosSemidef at hP
  have hSq : f (CFC.abs K) * f (CFC.abs K) = (f K)ᵀ * f K := by
    rw [← map_mul, CFC.abs_mul_abs, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, map_mul]
    rfl
  change (CFC.abs (f K)).trace = (CFC.abs K).trace
  rw [abs_eq_of_posSemidef_square hP hSq]
  change (∑ i, CFC.abs K (e.symm i) (e.symm i)) = ∑ i, CFC.abs K i i
  exact e.symm.sum_comp (fun i => CFC.abs K i i)

/-- The bordered skew block supplies the polar trace budget in any common
ordering of its four coordinates, including the retained `Fin 4` frame. -/
theorem trace_abs_block_transfer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Four ≃ ι) (L R : Matrix (Fin 2) (Fin 2) ℝ) (hR : Rᵀ = -R) :
    let K := reindex e e (fromBlocks 0 (-Lᵀ) L R)
    let τ₀ := L.toEuclideanLin.singularValues 0
    let τ₁ := L.toEuclideanLin.singularValues 1
    (CFC.abs K).trace ^ 2 / 4 = (τ₀ + τ₁) ^ 2 + SkewBlock.frobSq R / 2 := by
  let B := fromBlocks 0 (-Lᵀ) L R
  have hB : Bᵀ = -B := by
    simp [B, fromBlocks_transpose, fromBlocks_neg, hR]
  obtain ⟨M, m, _, _, ⟨h₀, _, h₂, _⟩, _, htransfer⟩ := block_singular_transfer L R hR
  change B.toEuclideanLin.singularValues 0 = M at h₀
  change B.toEuclideanLin.singularValues 2 = m at h₂
  change (CFC.abs (reindex e e B)).trace ^ 2 / 4 = _
  rw [trace_abs_reindex, trace_abs_eq_two_mul_singularValues B hB, h₀, h₂, add_comm M m]
  calc
    (2 * (m + M)) ^ 2 / 4 = (m + M) ^ 2 := by ring
    _ = _ := htransfer

end SkewPlane

end

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewCanonical
