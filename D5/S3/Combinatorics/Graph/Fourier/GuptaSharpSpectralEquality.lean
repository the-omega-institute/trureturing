/- GID: D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Spectral fourth-moment equality for cyclically labeled adjacency. -/

import D5.S3.Quantum.Dynamics.PolygonalFourierCouplings
import Mathlib.Analysis.Matrix.Order
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
The matrix equality criterion in Gupta et al., *Additive energy and Fourier
complexity of graphs*, arXiv:2610.31807v1, Theorem 3.15.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators ComplexConjugate
open Matrix Complex

namespace D5.S3.Combinatorics.Graph.Fourier.GuptaSharpSpectralEquality

/-- Two nonzero entries in the same column must have the same row. -/
def ColumnSparse {ι : Type*} (B : Matrix ι ι ℂ) : Prop :=
  ∀ i k j, B i j ≠ 0 → B k j ≠ 0 → i = k

private lemma row_norm_fourth {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) :
    (∑ j, ‖f j‖ ^ 2) ^ 2 =
      (∑ j, ‖f j‖ ^ 4) + ∑ j, ∑ k ∈ Finset.univ.erase j, ‖f j‖ ^ 2 * ‖f k‖ ^ 2 := by
  rw [pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    enter [2, j]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [Finset.sum_add_distrib]
  simp_rw [← pow_add]

private lemma trace_fourth_eq_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    (B ^ 4).trace.re = ∑ i, ∑ j, ‖(B * Bᴴ) i j‖ ^ 2 := by
  let C := B * Bᴴ
  have hC : C.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self B
  have hp : B ^ 4 = C * Cᴴ := by
    rw [hC.eq, show (4 : ℕ) = 2 + 2 by decide, pow_add, pow_two]
    simp only [C, hB.eq]
  rw [hp, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, C]

private lemma trace_fourth_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    (B ^ 4).trace.re = (∑ i, ∑ j, ‖B i j‖ ^ 4) +
      ((∑ i, ∑ j, ∑ k ∈ Finset.univ.erase j, ‖B i j‖ ^ 2 * ‖B i k‖ ^ 2) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, ‖(B * Bᴴ) i j‖ ^ 2) := by
  have hdiag (i : ι) : (B * Bᴴ) i i = ((∑ j, ‖B i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]
  rw [trace_fourth_eq_gram hB]
  conv_lhs =>
    enter [2, i]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), row_norm_fourth, add_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- The entrywise fourth moment equals the trace fourth moment exactly when the
Hermitian matrix has at most one nonzero entry per column. -/
private theorem trace_fourth_eq_iff_columnSparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    (∑ i, ∑ j, ‖B i j‖ ^ 4) = (B ^ 4).trace.re ↔ ColumnSparse B := by
  have hn (i j : ι) :
      0 ≤ ∑ k ∈ Finset.univ.erase j, ‖B i j‖ ^ 2 * ‖B i k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hswap (i j : ι) : ‖B i j‖ = ‖B j i‖ := by
    have h := congrArg (fun M : Matrix ι ι ℂ => M i j) hB.eq
    simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.norm_conj] using
      (congrArg norm h).symm
  rw [trace_fourth_decomposition hB]
  constructor
  · intro h i k j hi hk
    by_contra hik
    have hpos : 0 < ‖B j i‖ ^ 2 * ‖B j k‖ ^ 2 := by
      rw [hswap j i, hswap j k]
      exact mul_pos (pow_pos (norm_pos_iff.mpr hi) _) (pow_pos (norm_pos_iff.mpr hk) _)
    have hsum : 0 < ∑ l ∈ Finset.univ.erase i, ‖B j i‖ ^ 2 * ‖B j l‖ ^ 2 :=
      lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun l _ => mul_nonneg (sq_nonneg ‖B j i‖) (sq_nonneg ‖B j l‖))
          (Finset.mem_erase.mpr ⟨fun hki => hik hki.symm, Finset.mem_univ k⟩))
    have hrow : 0 < ∑ a, ∑ b, ∑ l ∈ Finset.univ.erase b, ‖B a b‖ ^ 2 * ‖B a l‖ ^ 2 :=
      lt_of_lt_of_le hsum ((Finset.single_le_sum (fun l _ => hn j l) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun b _ => hn l b)
          (Finset.mem_univ j)))
    have hoff : 0 ≤ ∑ a, ∑ b ∈ Finset.univ.erase a, ‖(B * Bᴴ) a b‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · intro h
    have hrow (i j k : ι) (hkj : k ≠ j) :
        ‖B i j‖ ^ 2 * ‖B i k‖ ^ 2 = 0 := by
      rw [hswap i j, hswap i k]
      by_cases hj : B j i = 0
      · simp [hj]
      · have hk : B k i = 0 := not_ne_iff.mp (fun hk => hkj (h k j i hk hj))
        simp [hk]
    have hoff (i j : ι) (hji : j ≠ i) : (B * Bᴴ) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hi : B i k = 0
      · simp [hi]
      · have hj : B j k = 0 := not_ne_iff.mp (fun hj => hji (h j i k hj hi))
        simp [hj]
    have hcross (i j : ι) :
        ∑ k ∈ Finset.univ.erase j, ‖B i j‖ ^ 2 * ‖B i k‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk => hrow i j k (Finset.mem_erase.mp hk).1
    have horth (i : ι) : ∑ j ∈ Finset.univ.erase i, ‖(B * Bᴴ) i j‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [hoff i j (Finset.mem_erase.mp hj).1]
    simp [hcross, horth]


section GraphEnergy

open scoped MatrixOrder ComplexOrder
open Unitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma trace_unitary_conj (U : Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    (conjStarAlgAut ℂ _ U M).trace = M.trace := by
  rw [conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self,
    one_mul]

private lemma trace_abs_eq_sum_abs_eigenvalues {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    (CFC.abs B).trace.re = ∑ i, |hB.eigenvalues i| := by
  rw [CFC.abs_eq_cfc_norm B hB.isSelfAdjoint, hB.cfc_eq, Matrix.IsHermitian.cfc,
    trace_unitary_conj, Matrix.trace_diagonal, Complex.re_sum]
  simp [Function.comp_apply, Real.norm_eq_abs]

private lemma sum_norm_sq_column (U : Matrix.unitaryGroup ι ℂ) (j : ι) :
    ∑ i, ‖U i j‖ ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix ι ι ℂ => (M j j).re) (Unitary.coe_star_mul_self U)
  simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Complex.re_sum,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h

private lemma unitary_sign_witness {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    ∃ Q : Matrix.unitaryGroup ι ℂ, ((Q : Matrix ι ι ℂ) * B).trace.re =
      ∑ i, |hB.eigenvalues i| := by
  let s (i : ι) : ℂ := if hB.eigenvalues i < 0 then -1 else 1
  have hsstar : star (Matrix.diagonal s) = Matrix.diagonal s := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : hB.eigenvalues i < 0 <;> simp [s, hi]
  have hss : Matrix.diagonal s * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : hB.eigenvalues i < 0 <;> simp [s, hi]
  let S : Matrix.unitaryGroup ι ℂ := ⟨diagonal s, by
    rw [Unitary.mem_iff, hsstar]
    exact ⟨hss, hss⟩⟩
  let V := hB.eigenvectorUnitary
  let C := conjStarAlgAut ℂ (Matrix ι ι ℂ) V
  let Q := V * S * star V
  have hQ : (Q : Matrix ι ι ℂ) = C (diagonal s) := rfl
  have hBD : B = C (diagonal (fun i => (hB.eigenvalues i : ℂ))) := hB.spectral_theorem
  have hprod : (Q : Matrix ι ι ℂ) * B = C (diagonal (fun i => ((|hB.eigenvalues i| : ℝ) : ℂ))) := by
    rw [hQ]
    conv_lhs => arg 2; rw [hBD]
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    congr 2
    funext i
    by_cases hi : hB.eigenvalues i < 0
    · simp [s, hi, abs_of_neg hi]
    · simp [s, hi, abs_of_nonneg (le_of_not_gt hi)]
  refine ⟨Q, ?_⟩
  change ((Q : Matrix ι ι ℂ) * B).trace.re = _
  dsimp only [C] at hprod
  rw [hprod, trace_unitary_conj, Matrix.trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma columnSparse_of_sum_norm_eq {B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    (h : (∑ i, ∑ j, ‖B i j‖) = ∑ i, |hB.eigenvalues i|) :
    ColumnSparse B := by
  obtain ⟨Q, hQ⟩ := unitary_sign_witness hB
  have hle (i j : ι) : (Q j i * B i j).re ≤ ‖B i j‖ :=
    (Complex.re_le_norm _).trans (by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (entry_norm_bound_of_unitary Q.property j i))
  have hsum : ∑ i, ∑ j, (Q j i * B i j).re = ∑ i, ∑ j, ‖B i j‖ := by
    rw [Finset.sum_comm, h, ← hQ, Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  have hgap : ∑ i, ∑ j, (‖B i j‖ - (Q j i * B i j).re) = 0 := by
    simp only [Finset.sum_sub_distrib, hsum, sub_self]
  have hsaturate (i j : ι) (hbij : B i j ≠ 0) : ‖Q j i‖ = 1 := by
    have hi : ∑ k, (‖B i k‖ - (Q k i * B i k).re) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => Finset.sum_nonneg fun k _ =>
        sub_nonneg.mpr (hle l k))).mp hgap i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => sub_nonneg.mpr (hle i k))).mp hi j (Finset.mem_univ j)
    have hprod := Complex.re_le_norm (Q j i * B i j)
    rw [norm_mul, ← sub_eq_zero.mp hij] at hprod
    have hpos := norm_pos_iff.mpr hbij
    nlinarith [entry_norm_bound_of_unitary Q.property j i,
      (le_of_lt hpos : 0 ≤ ‖B i j‖)]
  intro i k j hi hk
  by_contra hik
  have hqi := hsaturate i j hi
  have hqk := hsaturate k j hk
  have hrow := sum_norm_sq_column (star Q) j
  change ∑ x, ‖conj (Q j x)‖ ^ 2 = 1 at hrow
  simp only [Complex.norm_conj] at hrow
  have hsplit : ‖Q j i‖ ^ 2 + ∑ x ∈ Finset.univ.erase i, ‖Q j x‖ ^ 2 = 1 :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).trans hrow
  have hrest : ‖Q j k‖ ^ 2 ≤ ∑ x ∈ Finset.univ.erase i, ‖Q j x‖ ^ 2 :=
    Finset.single_le_sum (fun x _ => sq_nonneg ‖Q j x‖)
      (Finset.mem_erase.mpr ⟨fun hki => hik hki.symm, Finset.mem_univ k⟩)
  rw [hqi] at hsplit
  rw [hqk] at hrest
  norm_num at hsplit hrest
  linarith

private lemma sum_norm_eq_of_columnSparse {B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    (h : ColumnSparse B) : (∑ i, ∑ j, ‖B i j‖) = ∑ i, |hB.eigenvalues i| := by
  let d (i : ι) : ℝ := ∑ j, ‖B i j‖
  have hrow (i j k : ι) (hkj : k ≠ j) :
      ‖B i j‖ * ‖B i k‖ = 0 := by
    have hs (a b : ι) : ‖B a b‖ = ‖B b a‖ := by
      have he := congrArg (fun M : Matrix ι ι ℂ => M a b) hB.eq
      simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.norm_conj] using
        (congrArg norm he).symm
    rw [hs i j, hs i k]
    by_cases hj : B j i = 0
    · simp [hj]
    · have hk : B k i = 0 := not_ne_iff.mp (fun hk => hkj (h k j i hk hj))
      simp [hk]
  have hd (i : ι) : d i ^ 2 = ∑ j, ‖B i j‖ ^ 2 := by
    dsimp only [d]
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum, pow_two]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_eq_single j
    · exact fun k _ hk => hrow i j k hk
    · simp
  have hgram : Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => (d i : ℂ)) =
      star B * B := by
    have hprod : star B * B = B * Bᴴ := by
      rw [Matrix.star_eq_conjTranspose, hB.eq]
    rw [hprod, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, ← pow_two, Matrix.mul_apply, ← Complex.ofReal_pow, hd]
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_sum]
    · rw [Matrix.diagonal_apply_ne _ hij]
      symm
      apply Finset.sum_eq_zero
      intro k _
      by_cases hi : B i k = 0
      · simp [hi]
      · have hj : B j k = 0 := not_ne_iff.mp (fun hj => hij (h i j k hi hj))
        simp [hj]
  have hD : (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    exact RCLike.ofReal_nonneg.mpr (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [← trace_abs_eq_sum_abs_eigenvalues hB, CFC.abs, CFC.sqrt_unique hgram hD.nonneg,
    Matrix.trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re, d]

end GraphEnergy

section Cyclic

open D5.S3.Quantum.Dynamics.PolygonalFourierCouplings (transform transform_unitary)

variable {N : ℕ} [NeZero N]

private abbrev Labels (n : ℕ) := ZMod n × ZMod n

private def character (p x : Labels N) : ℂ :=
  ZMod.stdAddChar (-(p.1 * x.1 + p.2 * x.2))

private lemma character_add (p x y : Labels N) :
    character p (x + y) = character p x * character p y := by
  rw [character, character, character, ← AddChar.map_add_eq_mul]
  congr 1
  change -(p.1 * (x.1 + y.1) + p.2 * (x.2 + y.2)) = _
  ring

private lemma character_conj (p x : Labels N) :
    conj (character p x) = character p (-x) := by
  rw [character, character, ← AddChar.map_neg_eq_conj]
  congr 1
  change -(-(p.1 * x.1 + p.2 * x.2)) = -(p.1 * -x.1 + p.2 * -x.2)
  ring

private lemma sum_character (x : Labels N) :
    ∑ p : Labels N, character p x = if x = 0 then (N : ℂ) ^ 2 else 0 := by
  have h (t : ZMod N) :
      ∑ i : ZMod N, ZMod.stdAddChar (-(i * t)) = if t = 0 then (N : ℂ) else 0 := by
    simp_rw [mul_comm _ t, ← neg_mul]
    by_cases ht : t = 0
    · simp [ht, ZMod.card]
    · simpa only [ht, ite_false, AddChar.mulShift_apply] using
        (AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (neg_ne_zero.mpr ht)))
  rw [Fintype.sum_prod_type]
  simp only [character, neg_add, AddChar.map_add_eq_mul, ← Finset.mul_sum, h]
  rw [← Finset.sum_mul, h]
  rcases x with ⟨x, y⟩
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, pow_two]

private lemma character_parseval (f : Labels N → ℂ) :
    (∑ p : Labels N, ‖∑ x : Labels N, f x * character p x‖ ^ 2) =
      (N : ℝ) ^ 2 * ∑ x : Labels N, ‖f x‖ ^ 2 := by
  have horth (x y : Labels N) :
      ∑ p : Labels N, character p (x - y) = if x = y then (N : ℂ) ^ 2 else 0 := by
    simp only [sum_character, sub_eq_zero]
  have hsum (p : Labels N) :
      ((‖∑ x : Labels N, f x * character p x‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : Labels N, ∑ y : Labels N, (f x * conj (f y)) * character p (x - y) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_mul, character_conj, sub_eq_add_neg, character_add]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  simp_rw [hsum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  have hinner (x y : Labels N) :
      (∑ p : Labels N, (f x * conj (f y)) * character p (x - y)) =
        if x = y then (N : ℂ) ^ 2 * (‖f x‖ ^ 2 : ℝ) else 0 := by
    rw [← Finset.mul_sum, horth]
    by_cases hxy : x = y
    · simp [hxy, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
    · simp [hxy]
  simp_rw [hinner]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp

private def rawEdgeTransform (S : Finset (Labels N)) (p : Labels N) : ℂ :=
  ∑ x ∈ S, character p x

private def pairCount (S : Finset (Labels N)) (z : Labels N) : ℕ :=
  ((S ×ˢ S).filter fun xy => xy.1 + xy.2 = z).card

private lemma pairCount_transform (S : Finset (Labels N)) (p : Labels N) :
    (∑ z : Labels N, (pairCount S z : ℂ) * character p z) = rawEdgeTransform S p ^ 2 := by
  calc
    _ = ∑ z : Labels N, ∑ xy ∈ (S ×ˢ S).filter (fun xy => xy.1 + xy.2 = z),
          character p (xy.1 + xy.2) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [pairCount, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun xy hxy =>
        congrArg (character p) (Finset.mem_filter.mp hxy).2.symm
    _ = ∑ xy ∈ S ×ˢ S, character p (xy.1 + xy.2) :=
      Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (fun _ _ => Finset.mem_univ _) _
    _ = _ := by
      rw [Finset.sum_product, rawEdgeTransform, pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum, character_add]

private lemma addEnergy_eq_raw_fourth (S : Finset (Labels N)) :
    (∑ p : Labels N, ‖rawEdgeTransform S p‖ ^ 4) = (N : ℝ) ^ 2 * (S.addEnergy S : ℝ) := by
  have h := character_parseval (fun z => (pairCount S z : ℂ))
  simp_rw [pairCount_transform, norm_pow, ← pow_mul] at h
  simpa [Finset.addEnergy_eq_sum_sq, pairCount] using h

/-- The set of both orientations of every edge in the given cyclic labeling. -/
def directedEdges (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj] : Finset (ZMod N × ZMod N) :=
  Finset.univ.filter fun p => G.Adj p.1 p.2

/-- Gupta et al.'s ordered additive edge energy in a fixed labeling. -/
def edgeEnergy (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj] : ℕ :=
  (directedEdges G).addEnergy (directedEdges G)

/-- Fourier adjacency in the orthonormal character basis. The second factor is
the adjoint, so this matrix is Hermitian. -/
def fourierAdjacency (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj] :
    Matrix (ZMod N) (ZMod N) ℂ :=
  transform N * G.adjMatrix ℂ * (transform N)ᴴ

private lemma transform_star_apply (x j : ZMod N) :
    (transform N)ᴴ x j = transform N x (-j) := by
  change star (ZMod.stdAddChar (-(j * x)) / (Real.sqrt N : ℂ)) = _
  rw [Complex.star_def, map_div₀, ← AddChar.map_neg_eq_conj, Complex.conj_ofReal]
  change ZMod.stdAddChar (-(-(j * x))) / (Real.sqrt N : ℂ) =
    ZMod.stdAddChar (-(x * -j)) / (Real.sqrt N : ℂ)
  congr 2
  ring

private lemma fourierAdjacency_hermitian (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj] :
    (fourierAdjacency G).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose _ (G.isHermitian_adjMatrix ℂ)

private lemma raw_fourierAdjacency (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj]
    (i j : ZMod N) :
    (N : ℂ) * fourierAdjacency G i (-j) = rawEdgeTransform (directedEdges G) (i, j) := by
  have hs : (Real.sqrt N : ℂ) * Real.sqrt N = N := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hs₀ : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  rw [fourierAdjacency, Matrix.mul_apply, rawEdgeTransform, directedEdges, Finset.sum_filter,
    Fintype.sum_prod_type]
  simp_rw [transform_star_apply, neg_neg, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod N)))]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [SimpleGraph.adjMatrix_apply, transform, character, neg_add, AddChar.map_add_eq_mul]
  rw [mul_comm y j]
  split_ifs
  · rw [mul_one, ← hs]
    field_simp
  · simp

/-- Parseval with the normalization of the paper. For (B=F A F^*), the
paper's edge Fourier coefficient at ((i,j)) is (B_{i,-j}). -/
private theorem edgeEnergy_eq_fourier_fourth (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj] :
    (edgeEnergy G : ℝ) = (N : ℝ) ^ 2 * ∑ i, ∑ j, ‖fourierAdjacency G i j‖ ^ 4 := by
  have h := addEnergy_eq_raw_fourth (directedEdges G)
  rw [Fintype.sum_prod_type] at h
  simp_rw [← raw_fourierAdjacency G, norm_mul, Complex.norm_natCast, mul_pow, ← Finset.mul_sum] at h
  have hneg (i : ZMod N) : (∑ j, ‖fourierAdjacency G i (-j)‖ ^ 4) =
      ∑ j, ‖fourierAdjacency G i j‖ ^ 4 :=
    Equiv.sum_comp (Equiv.neg (ZMod N)) (fun j => ‖fourierAdjacency G i j‖ ^ 4)
  simp_rw [hneg] at h
  have hN : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  apply (mul_right_inj' hN).mp
  rw [edgeEnergy, ← h]
  ring

private def cyclicFourierUnitary (N : ℕ) [NeZero N] : Matrix.unitaryGroup (ZMod N) ℂ :=
  ⟨transform N, by
    have h := transform_unitary N
    exact Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp h, h⟩⟩

private lemma trace_fourierAdjacency_pow (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj]
    (k : ℕ) : ((fourierAdjacency G) ^ k).trace = ((G.adjMatrix ℂ) ^ k).trace := by
  let C := Unitary.conjStarAlgAut ℂ (Matrix (ZMod N) (ZMod N) ℂ) (cyclicFourierUnitary N)
  change ((C (G.adjMatrix ℂ)) ^ k).trace = _
  rw [← map_pow]
  exact trace_unitary_conj _ _

private lemma trace_adjMatrix_complex (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj] (k : ℕ) :
    ((G.adjMatrix ℂ) ^ k).trace.re = ((G.adjMatrix ℕ) ^ k).trace := by
  let f := Nat.castRingHom ℂ
  have ha : f.mapMatrix (G.adjMatrix ℕ) = G.adjMatrix ℂ := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp [f]
  have ht : f (((G.adjMatrix ℕ) ^ k).trace) = ((G.adjMatrix ℂ) ^ k).trace := by
    rw [AddMonoidHom.map_trace f]
    change (f.mapMatrix (G.adjMatrix ℕ ^ k)).trace = _
    rw [map_pow, ha]
  rw [← ht]
  simp [f]

/-- For graphs with an edge, this is the equality case of the fixed-label spectral bound
in Theorem 3.15. For edgeless graphs, the energy, adjacency, and Fourier adjacency
vanish, so both sides hold. The trace uses the natural-number adjacency matrix. -/
theorem edgeEnergy_eq_trace_fourth_iff_columnSparse
    (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj] :
    edgeEnergy G = N ^ 2 * ((G.adjMatrix ℕ) ^ 4).trace ↔
      ColumnSparse (fourierAdjacency G) := by
  have hN : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_mul, Nat.cast_pow, ← trace_adjMatrix_complex G,
    edgeEnergy_eq_fourier_fourth, mul_right_inj' hN, ← trace_fourierAdjacency_pow G,
    trace_fourth_eq_iff_columnSparse (fourierAdjacency_hermitian G)]

/-- The paper's symmetric two-dimensional Fourier matrix (F A F). -/
def edgeFourierMatrix (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj] :
    Matrix (ZMod N) (ZMod N) ℂ :=
  transform N * G.adjMatrix ℂ * transform N

private lemma edgeFourierMatrix_apply (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj]
    (i j : ZMod N) : edgeFourierMatrix G i j = fourierAdjacency G i (-j) := by
  rw [edgeFourierMatrix, fourierAdjacency, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [transform_star_apply, neg_neg]

private lemma sum_fourier_norm_sq (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj] :
    (∑ i, ∑ j, ‖fourierAdjacency G i j‖ ^ 2) = 2 * (G.edgeFinset.card : ℝ) := by
  let B := fourierAdjacency G
  have hB : B.IsHermitian := fourierAdjacency_hermitian G
  have hb : (B ^ 2).trace.re = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    rw [show B ^ 2 = B * Bᴴ by rw [hB.eq, pow_two]]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have ha : ((G.adjMatrix ℂ) ^ 2).trace.re = (directedEdges G).card := by
    rw [pow_two, Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, SimpleGraph.adjMatrix_apply]
    rw [directedEdges, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : G.Adj i j
    · simp [hij, (G.adj_comm i j).mp hij]
    · have hji : ¬ G.Adj j i := fun h => hij ((G.adj_comm i j).mpr h)
      simp [hij, hji]
  change (∑ i, ∑ j, ‖B i j‖ ^ 2) = _
  rw [← hb, trace_fourierAdjacency_pow G, ha]
  have hcard : (directedEdges G).card = 2 * G.edgeFinset.card :=
    G.two_mul_card_edgeFinset.symm
  rw [hcard, Nat.cast_mul]
  norm_num

open scoped MatrixOrder in
private lemma eigenvalue_energy_fourier (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj] :
    ∑ i, |(fourierAdjacency_hermitian G).eigenvalues i| =
      ∑ i, |(G.isHermitian_adjMatrix ℂ).eigenvalues i| := by
  rw [← trace_abs_eq_sum_abs_eigenvalues (fourierAdjacency_hermitian G),
    ← trace_abs_eq_sum_abs_eigenvalues (G.isHermitian_adjMatrix ℂ)]
  let U := cyclicFourierUnitary N
  let C := Unitary.conjStarAlgAut ℂ (Matrix (ZMod N) (ZMod N) ℂ) U
  have hB : (C (G.adjMatrix ℂ)).IsHermitian := fourierAdjacency_hermitian G
  change (CFC.abs (C (G.adjMatrix ℂ))).trace.re = _
  rw [CFC.abs_eq_cfc_norm _ hB.isSelfAdjoint,
    CFC.abs_eq_cfc_norm _ (G.isHermitian_adjMatrix ℂ).isSelfAdjoint]
  have hmap : C (cfc (fun x : ℝ => ‖x‖) (G.adjMatrix ℂ)) =
      cfc (fun x : ℝ => ‖x‖) (C (G.adjMatrix ℂ)) :=
    C.toStarAlgHom.map_cfc (fun x : ℝ => ‖x‖) (G.adjMatrix ℂ)
      (hφ := by
        change Continuous (fun M : Matrix (ZMod N) (ZMod N) ℂ =>
          (U : Matrix (ZMod N) (ZMod N) ℂ) * M * star (U : Matrix (ZMod N) (ZMod N) ℂ))
        exact (continuous_const.mul continuous_id).mul continuous_const)
      (ha := (G.isHermitian_adjMatrix ℂ).isSelfAdjoint) (hφa := hB.isSelfAdjoint)
  rw [← hmap]
  exact congrArg Complex.re (trace_unitary_conj U _)

/-- Definition 3.12 of Gupta et al. for a graph whose vertices already carry the
fixed cyclic labels. For a graph with at least one edge, the Fourier ratio is
the entrywise (ell^1/ell^2) ratio of (F A F). -/
def Sharp (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj] : Prop :=
  0 < G.edgeFinset.card ∧
    (∑ i, ∑ j, ‖edgeFourierMatrix G i j‖) /
        Real.sqrt (∑ i, ∑ j, ‖edgeFourierMatrix G i j‖ ^ 2) =
      (∑ i, |(G.isHermitian_adjMatrix ℂ).eigenvalues i|) /
        Real.sqrt (2 * G.edgeFinset.card)

/-- Definition 3.12 is equivalent to column sparsity of (F A F^*) for a
fixed cyclic labeling with at least one edge. -/
private theorem sharp_iff_columnSparse (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj]
    (hG : 0 < G.edgeFinset.card) : Sharp G ↔ ColumnSparse (fourierAdjacency G) := by
  have hreindex (f : ℂ → ℝ) (i : ZMod N) :
      (∑ j, f (edgeFourierMatrix G i j)) = ∑ j, f (fourierAdjacency G i j) := by
    simp_rw [edgeFourierMatrix_apply]
    exact Equiv.sum_comp (Equiv.neg (ZMod N)) (fun j => f (fourierAdjacency G i j))
  have hs : Real.sqrt (2 * (G.edgeFinset.card : ℝ)) ≠ 0 := by positivity
  simp only [Sharp, hG, true_and, hreindex (fun z => ‖z‖),
    hreindex (fun z => ‖z‖ ^ 2), sum_fourier_norm_sq, div_left_inj' hs,
    ← eigenvalue_energy_fourier G]
  exact ⟨columnSparse_of_sum_norm_eq (fourierAdjacency_hermitian G),
    sum_norm_eq_of_columnSparse (fourierAdjacency_hermitian G)⟩

/-- The fixed-label equality equivalence in Theorem 3.15, with sharpness
expressed by the Fourier ratio and graph energy in Definition 3.12. -/
theorem sharp_iff_spectralEquality (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj]
    (hG : 0 < G.edgeFinset.card) :
    Sharp G ↔ edgeEnergy G = N ^ 2 * ((G.adjMatrix ℕ) ^ 4).trace :=
  (sharp_iff_columnSparse G hG).trans (edgeEnergy_eq_trace_fourth_iff_columnSparse G).symm

end Cyclic

end D5.S3.Combinatorics.Graph.Fourier.GuptaSharpSpectralEquality
