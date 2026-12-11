/- GID: D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Spectral fourth-moment equality for cyclically labeled adjacency. -/

import D5.S3.Quantum.Dynamics.PolygonalFourierCouplings
import Mathlib.Combinatorics.Additive.Energy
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
theorem trace_fourth_eq_iff_columnSparse {ι : Type*} [Fintype ι] [DecidableEq ι]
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
def directedEdges (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj] : Finset (Labels N) :=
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
theorem edgeEnergy_eq_fourier_fourth (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj] :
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

private lemma trace_fourierAdjacency_fourth (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj] :
    ((fourierAdjacency G) ^ 4).trace = ((G.adjMatrix ℂ) ^ 4).trace := by
  let F := transform N
  let A := G.adjMatrix ℂ
  have hFF : F * Fᴴ = 1 := transform_unitary N
  have hF : Fᴴ * F = 1 := mul_eq_one_comm.mp hFF
  have hpow (k : ℕ) : (F * A * Fᴴ) ^ k = F * A ^ k * Fᴴ := by
    induction k with
    | zero => simpa using hFF.symm
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc]
      rw [← mul_assoc Fᴴ F, hF, one_mul]
  change ((F * A * Fᴴ) ^ 4).trace = (A ^ 4).trace
  rw [hpow, Matrix.trace_mul_comm, ← mul_assoc, hF, one_mul]

/-- The equality in the fixed-label spectral bound of Gupta et al.,
Theorem 3.15, expressed in the Hermitian character basis. -/
theorem edgeEnergy_eq_trace_fourth_iff_columnSparse
    (G : SimpleGraph (ZMod N)) [DecidableRel G.Adj] :
    (edgeEnergy G : ℝ) = (N : ℝ) ^ 2 * ((G.adjMatrix ℂ) ^ 4).trace.re ↔
      ColumnSparse (fourierAdjacency G) := by
  have hN : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [edgeEnergy_eq_fourier_fourth, mul_right_inj' hN, ← trace_fourierAdjacency_fourth,
    trace_fourth_eq_iff_columnSparse (fourierAdjacency_hermitian G)]

end Cyclic

end D5.S3.Combinatorics.Graph.Fourier.GuptaSharpSpectralEquality
