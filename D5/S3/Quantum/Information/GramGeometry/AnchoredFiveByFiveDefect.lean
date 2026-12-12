/- GID: D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefect
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveDefect
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed real five-by-five Gram perturbation has a quantitative orbit gap and an attained spectral-defect ratio. -/

import D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius
import D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose
import D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefectSpectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-!
Omega original.

# Spectral defect of a fixed five-by-five Gram perturbation

The spectral comparison comes from the fixed rational model.
The raw target orbit is obtained from the frozen proper-product classifier.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix Finset
open scoped Matrix.Norms.Frobenius Kronecker MatrixOrder
open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)

namespace D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefect

private abbrev Joint := Fin 5 × Fin 5

open R99ConcreteWeyl (Joint SQ WQ S W)

private abbrev Mat := Matrix Joint Joint ℝ

private def topQ : Matrix Joint Joint ℚ :=
  Matrix.of fun p q => R99ConcreteWeyl.omegaQ p * R99ConcreteWeyl.omegaQ q / 5

private def kernelQ : Matrix Joint Joint ℚ := Matrix.of fun p q =>
  ((if p = q ∧ p.1 < 4 ∧ p.2 < 4 then 1 else 0) -
   (if p = q.swap ∧ p.1 < 4 ∧ p.2 < 4 then 1 else 0) - R99ConcreteWeyl.D p q) / 4

private def pt {R : Type*} (X : Matrix Joint Joint R) : Matrix Joint Joint R :=
  Matrix.of fun p q => X (p.1, q.2) (q.1, p.2)

private def top : Mat := topQ.map Rat.cast
private def kernel : Mat := kernelQ.map Rat.cast

private abbrev rawFlat (X : Mat) : Prop :=
  ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (X *ᵥ productVector x y) =
    (x ⬝ᵥ x) * (y ⬝ᵥ y)

private theorem raw_flat_second_swap (R : Mat) (hR : Rᵀ = R)
    (hflat : rawFlat R) : pt R = (2 : ℝ) • (1 : Mat) - R := by
  have h := D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose.partialTranspose_ofReal_flat_gram R hR hflat
  ext ⟨i,j⟩ ⟨k,l⟩
  have he := congrArg
    (fun M : Matrix Joint Joint ℂ => (M (i, j) (k, l)).re) h
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simpa [pt, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, hi, hj] using he

private theorem flip_sum {m n : Type*} [Fintype m] [Fintype n]
    (f : (m × n) → (m × n) → ℝ) :
    (∑ (p : m × n), ∑ (q : m × n), f (p.1, q.2) (q.1, p.2)) = ∑ p, ∑ q, f p q := by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, ∑ k, ∑ l, f (i, l) (k, j)) =
        ∑ k, ∑ j, ∑ l, f (i, l) (k, j) := Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ l, f (i, j) (k, l) := by
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ l, f (i, j) (k, l) := Finset.sum_comm

private def frob (X Y : Mat) : ℝ := ∑ p, ∑ q, X p q * Y p q

private theorem frob_pt (X Y : Mat) : frob (pt X) (pt Y) = frob X Y :=
  flip_sum (fun p q => X p q * Y p q)

private theorem frob_trace (X Y : Mat) (hY : Yᵀ = Y) :
    frob X Y = (X * Y).trace := by
  simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  congr 1
  funext p
  congr 1
  funext q
  exact congrArg (X p q * ·) (congrFun (congrFun hY p) q).symm

private theorem trace_psd_mul {X Y : Mat} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace := by
  let Z := CFC.sqrt X
  have hZ : Z.IsHermitian := (CFC.sqrt_nonneg X).posSemidef.isHermitian
  have hZZ : Z * Z = X := by simpa only [pow_two] using CFC.sq_sqrt X hX.nonneg
  have h := (hY.mul_mul_conjTranspose_same Z).trace_nonneg
  rw [hZ.eq, Matrix.trace_mul_cycle, hZZ] at h
  exact h

private theorem spectral_inequalities {T : Mat} (hT : T.IsHermitian)
    (hvals : ∀ i, hT.eigenvalues i ∈ ({0, 2, 4, 5} : Set ℝ)) :
    (((5 : ℝ) • (1 : Mat) - T)^2 - ((5 : ℝ) • (1 : Mat) - T)).PosSemidef ∧
    (T^2 - (2 : ℝ) • T).PosSemidef := by
  let E := Unitary.conjStarAlgAut ℝ Mat hT.eigenvectorUnitary
  let d := diagonal hT.eigenvalues
  have hTd : T = E d := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hT.spectral_theorem
  have hmap (Z : Mat) (hZ : Z.PosSemidef) : (E Z).PosSemidef := by
    simpa only [E, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hZ.mul_mul_conjTranspose_same (hT.eigenvectorUnitary : Mat)
  rw [hTd, ← map_one E, ← map_smul E, ← map_sub E, ← map_pow, ← map_sub E,
    ← map_pow E, ← map_smul E (2 : ℝ) d, ← map_sub E]
  constructor <;> apply hmap
  · have ho : (1 : Mat) = diagonal (fun _ => (1 : ℝ)) := rfl
    rw [ho]
    dsimp only [d]
    simp only [← diagonal_smul, diagonal_sub, diagonal_pow, posSemidef_diagonal_iff]
    intro i
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    rcases hvals i with h | h | h | h
    · norm_num [h]
    · norm_num [h]
    · norm_num [h]
    · norm_num [Set.mem_singleton_iff.mp h]
  · simp only [d, ← diagonal_smul, diagonal_sub, diagonal_pow, posSemidef_diagonal_iff]
    intro i
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    rcases hvals i with h | h | h | h
    · norm_num [h]
    · norm_num [h]
    · norm_num [h]
    · norm_num [Set.mem_singleton_iff.mp h]

private theorem cast_mulQ {m n p : Type*} [Fintype n]
    (U : Matrix m n ℚ) (V : Matrix n p ℚ) :
    (U * V).map Rat.cast = U.map (Rat.cast : ℚ → ℝ) * V.map (Rat.cast : ℚ → ℝ) :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private theorem quadratic_pt (X : Mat) (x y : Fin 5 → ℝ) :
    productVector x y ⬝ᵥ (pt X *ᵥ productVector x y) =
      productVector x y ⬝ᵥ (X *ᵥ productVector x y) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  convert flip_sum (fun p q => productVector x y p * (X p q * productVector x y q)) using 1
  congr 1
  funext p
  congr 1
  funext q
  simp only [pt, Matrix.of_apply, productVector]
  ring

private theorem flat_of_pt (X : Mat) (hpt : pt X = (2 : ℝ) • (1 : Mat) - X) :
    rawFlat X := by
  intro x y
  have h := quadratic_pt X x y
  rw [hpt, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul] at h
  have hh : productVector x y ⬝ᵥ productVector x y = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simp only [dotProduct, Fintype.sum_prod_type, productVector,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change 2 * _ - _ = _ at h
  linarith only [h, hh]

private theorem pt_pt {R : Type*} (X : Matrix Joint Joint R) : pt (pt X) = X := by
  ext p q
  rfl

-- The rational partial-transpose identities are cast in reference_pt, direction_pt
-- and direction_dual for flatness and the direction comparison.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem ref_ptQ :
    (∀ r : Joint × Joint, pt SQ r.1 r.2 = ((2 : ℚ) • (1 : Matrix Joint Joint ℚ) - SQ) r.1 r.2) ∧
    (∀ r : Joint × Joint, pt WQ r.1 r.2 = (-WQ) r.1 r.2) ∧
    (∀ r : Joint × Joint, ((1 / 2 : ℚ) • (topQ - pt topQ) -
      (2 / 25 : ℚ) • (kernelQ - pt kernelQ)) r.1 r.2 = WQ r.1 r.2) := by
  let full : Matrix Joint Joint ℚ := Matrix.of fun p q =>
    R99ConcreteWeyl.omegaQ p * R99ConcreteWeyl.omegaQ q
  let four : Matrix Joint Joint ℚ := Matrix.of fun p q =>
    R99ConcreteWeyl.omegaFourQ p * R99ConcreteWeyl.omegaFourQ q
  let support : Matrix Joint Joint ℚ := Matrix.of fun p q =>
    if p = q ∧ p.1 < 4 ∧ p.2 < 4 then 1 else 0
  let form := Matrix.of R99ConcreteWeyl.D
  have hfull (p q : Joint) : pt full p q = if p = q.swap then 1 else 0 := by
    rcases p with ⟨i, j⟩
    rcases q with ⟨k, l⟩
    by_cases hil : i = l <;> by_cases hkj : k = j <;>
      simp [pt, full, R99ConcreteWeyl.omegaQ, Prod.mk.injEq, hil, hkj]
    exact fun h => (hkj h.symm).elim
  have hfour (p q : Joint) :
      pt four p q = if p = q.swap ∧ p.1 < 4 ∧ p.2 < 4 then 1 else 0 := by
    rcases p with ⟨i, j⟩
    rcases q with ⟨k, l⟩
    by_cases hil : i = l <;> by_cases hkj : k = j <;>
      by_cases hi : i < 4 <;> by_cases hj : j < 4 <;>
      simp [pt, four, R99ConcreteWeyl.omegaFourQ, Prod.mk.injEq, hil, hkj, hi, hj] <;>
        exact fun h => (hkj h.symm).elim
  have hsupport : pt support = support := by
    ext ⟨i, j⟩ ⟨k, l⟩
    by_cases h : j = l <;> simp [pt, support, Prod.mk.injEq, h, eq_comm]
  have hformEntries : ∀ r : Joint × Joint,
      R99ConcreteWeyl.D (r.1.1, r.2.2) (r.2.1, r.1.2) =
        -R99ConcreteWeyl.D r.1 r.2 := by
    decide +kernel
  have hform : pt form = -form := by
    ext p q
    exact hformEntries (p, q)
  have hSQ : SQ = 1 + (full - pt full) + form := by
    ext p q
    simp [SQ, R99ConcreteWeyl.C, full, form, hfull]
  have hWQ : WQ = (2 / 25 : ℚ) • (four - pt four) +
      (1 / 10 : ℚ) • (full - pt full - (four - pt four)) + (1 / 25 : ℚ) • form := by
    ext p q
    simp [WQ, R99ConcreteWeyl.A, R99ConcreteWeyl.C, full, four, form, hfull, hfour]
    ring
  have htop : topQ = (1 / 5 : ℚ) • full := by
    ext p q
    simp [topQ, full]
    ring
  have hkernel : kernelQ = (1 / 4 : ℚ) • (support - pt four - form) := by
    ext p q
    simp [kernelQ, support, form, hfour]
    ring
  have hOne : pt (1 : Matrix Joint Joint ℚ) = 1 := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [pt, Matrix.one_apply, Prod.mk.injEq, eq_comm]
  have hAdd (X Y : Matrix Joint Joint ℚ) : pt (X + Y) = pt X + pt Y := rfl
  have hSub (X Y : Matrix Joint Joint ℚ) : pt (X - Y) = pt X - pt Y := rfl
  have hSMul (a : ℚ) (X : Matrix Joint Joint ℚ) : pt (a • X) = a • pt X := rfl
  refine ⟨?_, ?_, ?_⟩ <;> intro ⟨p, q⟩
  · simp only [hSQ, hAdd, hSub, hOne, pt_pt, hform,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [hWQ, hAdd, hSub, hSMul, pt_pt, hform,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [htop, hkernel, hWQ, hSub, hSMul, pt_pt, hsupport, hform,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring


private theorem reference_pt : pt S = (2 : ℝ) • (1 : Mat) - S := by
  ext p q
  simpa [pt, S, Matrix.smul_apply, Matrix.one_apply, apply_ite] using
    congrArg (Rat.cast : ℚ → ℝ) (ref_ptQ.1 (p, q))

private theorem direction_pt : pt W = -W := by
  ext p q
  simpa [pt, W] using congrArg (Rat.cast : ℚ → ℝ) (ref_ptQ.2.1 (p, q))

private theorem direction_dual :
    W = (1 / 2 : ℝ) • (top - pt top) - (2 / 25 : ℝ) • (kernel - pt kernel) := by
  ext p q
  simpa [pt, W, top, kernel, Matrix.smul_apply] using
    (congrArg (Rat.cast : ℚ → ℝ) (ref_ptQ.2.2 (p, q))).symm

private theorem reference_flat : rawFlat S := flat_of_pt _ reference_pt

private theorem perturbation_flat (t : ℝ) : rawFlat (S - t • W) := by
  apply flat_of_pt
  have h : pt (S - t • W) = pt S - t • pt W := rfl
  rw [h, reference_pt, direction_pt]
  module

private theorem reference_psd : S.PosSemidef := by
  let G := R99ConcreteWeyl.factorQ.map (Rat.cast : ℚ → ℝ)
  have hg : S = Gᵀ * G := by
    rw [← Matrix.transpose_map, ← cast_mulQ]
    ext p q
    exact congrArg (Rat.cast : ℚ → ℝ) (R99ConcreteWeyl.reference_entries p q)
  rw [hg]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial]
    using Matrix.posSemidef_conjTranspose_mul_self G

-- The rational trace supplies reference_trace_sq in reference_isMaximizer.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem ref_trace_sqQ : (SQ * SQ).trace = 89 := by
  decide +kernel

private theorem reference_trace_sq : (S^2).trace = 89 := by
  rw [pow_two, S, ← cast_mulQ]
  simpa [Matrix.trace, Matrix.diag, Rat.cast_sum] using
    congrArg (Rat.cast : ℚ → ℝ) ref_trace_sqQ

private theorem reference_trace : S.trace = 25 := by
  have h (i : Joint) : S i i = 1 := by
    have hh := congrFun (congrFun reference_pt i) i
    simp only [pt, Matrix.of_apply, Prod.eta, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at hh
    linarith
  simp [Matrix.trace, Matrix.diag, h]

open AnchoredFiveByFiveFrobenius (IsMaximizer Flat Rotation isMaximizer_iff_productOrbit)

theorem reference_isMaximizer : IsMaximizer ((25 : ℝ)⁻¹ • S) := by
  have hn : (0 : ℝ) ≤ (25 : ℝ)⁻¹ := by norm_num
  refine ⟨reference_psd.smul hn, ?_, ?_, ?_⟩
  · rw [Matrix.trace_smul, reference_trace]
    norm_num
  · intro x y
    change _ ⬝ᵥ (((25 : ℝ)⁻¹ • S) *ᵥ _) = _
    rw [Matrix.smul_mulVec, dotProduct_smul, reference_flat x y]
    rfl
  · intro B hB ht hf
    have hb := (FiveByFiveFlatProductPurity.sharp_normalized_flat_five_by_five_purity.2 ⟨B, hB, ht, hf, rfl⟩)
    rw [pow_two ((25 : ℝ)⁻¹ • S), Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, ← pow_two S, reference_trace_sq]
    norm_num
    exact hb

private def complementQ : Matrix Joint Joint ℚ := 1 - topQ - kernelQ
private def complement : Mat := 1 - top - kernel

/-- The diagonal vector spanning the top eigenspace, as a one-row matrix. -/
private def topFactorQ : Matrix (Fin 1) Joint ℚ :=
  Matrix.of fun _ p => R99ConcreteWeyl.omegaQ p

/-- Three signed antisymmetric vectors spanning the range of the R102 kernel projector. -/
private def kernelFactorQ : Matrix (Fin 3) Joint ℚ := Matrix.of fun i p =>
  let delta (q : Joint) : ℚ := if p = q then 1 else 0
  ![delta (0, 1) - delta (1, 0) - delta (2, 3) + delta (3, 2),
    delta (0, 2) - delta (2, 0) + delta (1, 3) - delta (3, 1),
    delta (0, 3) - delta (3, 0) - delta (1, 2) + delta (2, 1)] i

-- The top Gram factorization supplies rational_projectors.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem top_factorQ :
    topQ = (1 / 5 : ℚ) • (topFactorQᵀ * topFactorQ) := by
  ext p q
  simp only [topQ, topFactorQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
  ring

-- The kernel Gram factorization supplies rational_projectors.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem kernel_factorQ :
    kernelQ = (1 / 4 : ℚ) • (kernelFactorQᵀ * kernelFactorQ) := by
  have h : ∀ r : Joint × Joint,
      kernelQ r.1 r.2 = ((1 / 4 : ℚ) • (kernelFactorQᵀ * kernelFactorQ)) r.1 r.2 := by
    decide +kernel
  ext p q
  exact h (p, q)

-- The top row Gram supplies idempotence in rational_projectors.
set_option maxRecDepth 8192 in
private theorem top_factor_gramQ :
    topFactorQ * topFactorQᵀ = (5 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ) := by
  have h : ∀ r : Fin 1 × Fin 1, (topFactorQ * topFactorQᵀ) r.1 r.2 =
      ((5 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ)) r.1 r.2 := by
    decide +kernel
  ext i j
  exact h (i, j)

-- The kernel row Gram supplies idempotence in rational_projectors.
set_option maxRecDepth 8192 in
private theorem kernel_factor_gramQ :
    kernelFactorQ * kernelFactorQᵀ = (4 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
  have h : ∀ r : Fin 3 × Fin 3, (kernelFactorQ * kernelFactorQᵀ) r.1 r.2 =
      ((4 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) r.1 r.2 := by
    decide +kernel
  ext i j
  exact h (i, j)

-- The mixed row Gram supplies orthogonality in rational_projectors.
set_option maxRecDepth 8192 in
private theorem top_kernel_factor_orthogonalQ :
    topFactorQ * kernelFactorQᵀ = 0 := by
  have h : ∀ r : Fin 1 × Fin 3, (topFactorQ * kernelFactorQᵀ) r.1 r.2 = 0 := by
    decide +kernel
  ext i j
  exact h (i, j)

-- The mixed row Gram supplies kernel annihilation in rational_projectors.
set_option maxRecDepth 8192 in
private theorem kernel_reference_factor_orthogonalQ :
    kernelFactorQ * R99ConcreteWeyl.factorQᵀ = 0 := by
  have h : ∀ r : Fin 3 × Fin 8,
      (kernelFactorQ * R99ConcreteWeyl.factorQᵀ) r.1 r.2 = 0 := by
    decide +kernel
  ext i j
  exact h (i, j)

private theorem rational_gram_transpose {n : Type*} [Fintype n]
    (B : Matrix n Joint ℚ) (c : ℚ) : (c • (Bᵀ * B))ᵀ = c • (Bᵀ * B) := by
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

private theorem rational_gram_projector {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n Joint ℚ) (a c : ℚ) (hca : c * a = 1)
    (hB : B * Bᵀ = a • (1 : Matrix n n ℚ)) :
    (c • (Bᵀ * B)) * (c • (Bᵀ * B)) = c • (Bᵀ * B) := by
  have hc : c • (a • (Bᵀ * B)) = Bᵀ * B := by
    rw [smul_smul, hca, one_smul]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc B,
    hB, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hc]

-- The reference Gram identity supplies top_factor_mul_referenceQ and rational_projectors.
private theorem reference_factorQ :
    SQ = R99ConcreteWeyl.factorQᵀ * R99ConcreteWeyl.factorQ := by
  ext p q
  exact R99ConcreteWeyl.reference_entries p q

-- The top row action supplies the top spectral equation in rational_projectors.
private theorem top_factor_mul_referenceQ :
    topFactorQ * SQ = (5 : ℚ) • topFactorQ := by
  have hs : SQᵀ = SQ := by
    rw [reference_factorQ, Matrix.transpose_mul, Matrix.transpose_transpose]
  ext i q
  rw [← hs]
  change (R99ConcreteWeyl.omegaQ ᵥ* SQᵀ) q = 5 * R99ConcreteWeyl.omegaQ q
  rw [Matrix.vecMul_transpose]
  exact R99ConcreteWeyl.reference_planeQ.1 q

-- These identities supply top_psd, kernel_psd, complement_psd, top_mul_reference
-- and kernel_mul_reference in the proof of direction_comparison.
private theorem rational_projectors :
    (∀ r : Joint × Joint, (topQᵀ * topQ) r.1 r.2 = topQ r.1 r.2) ∧
    (∀ r : Joint × Joint, (kernelQᵀ * kernelQ) r.1 r.2 = kernelQ r.1 r.2) ∧
    (∀ r : Joint × Joint, (complementQᵀ * complementQ) r.1 r.2 = complementQ r.1 r.2) ∧
    (∀ r : Joint × Joint, (topQ * SQ) r.1 r.2 = ((5 : ℚ) • topQ) r.1 r.2) ∧
    (∀ r : Joint × Joint, (kernelQ * SQ) r.1 r.2 = 0) := by
  have ht : topQᵀ = topQ := top_factorQ ▸ rational_gram_transpose topFactorQ (1 / 5)
  have hk : kernelQᵀ = kernelQ :=
    kernel_factorQ ▸ rational_gram_transpose kernelFactorQ (1 / 4)
  have htt : topQ * topQ = topQ := by
    rw [top_factorQ]
    exact rational_gram_projector topFactorQ 5 (1 / 5) (by norm_num) top_factor_gramQ
  have hkk : kernelQ * kernelQ = kernelQ := by
    rw [kernel_factorQ]
    exact rational_gram_projector kernelFactorQ 4 (1 / 4) (by norm_num) kernel_factor_gramQ
  have htk : topQ * kernelQ = 0 := by
    rw [top_factorQ, kernel_factorQ, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc topFactorQ, top_kernel_factor_orthogonalQ]
    simp
  have hkt : kernelQ * topQ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_zero, ht, hk] using
      congrArg Matrix.transpose htk
  have hl : complementQᵀ * complementQ = complementQ := by
    simp only [complementQ, Matrix.transpose_sub, Matrix.transpose_one, ht, hk]
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, htt, hkk, htk, hkt]
    abel
  have hs : topQ * SQ = (5 : ℚ) • topQ := by
    rw [top_factorQ, Matrix.smul_mul, Matrix.mul_assoc, top_factor_mul_referenceQ,
      Matrix.mul_smul, smul_comm]
  have hz : kernelQ * SQ = 0 := by
    rw [kernel_factorQ, reference_factorQ, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc kernelFactorQ,
      kernel_reference_factor_orthogonalQ]
    simp
  have htop : topQᵀ * topQ = topQ := by simpa only [ht] using htt
  have hkernel : kernelQᵀ * kernelQ = kernelQ := by simpa only [hk] using hkk
  exact ⟨fun r => congrFun (congrFun htop r.1) r.2,
    fun r => congrFun (congrFun hkernel r.1) r.2,
    fun r => congrFun (congrFun hl r.1) r.2,
    fun r => congrFun (congrFun hs r.1) r.2,
    fun r => congrFun (congrFun hz r.1) r.2⟩

private theorem complement_cast : complementQ.map Rat.cast = complement := by
  ext p q
  simp [complementQ, complement, top, kernel, Matrix.one_apply, apply_ite]

private theorem top_psd : top.PosSemidef := by
  have hh : topᵀ * top = top := by
    ext p q
    simpa only [top, ← Matrix.transpose_map, ← cast_mulQ, Matrix.map_apply] using
      congrArg (Rat.cast : ℚ → ℝ) (rational_projectors.1 (p, q))
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hh] using
    Matrix.posSemidef_conjTranspose_mul_self top

private theorem kernel_psd : kernel.PosSemidef := by
  have hh : kernelᵀ * kernel = kernel := by
    ext p q
    simpa only [kernel, ← Matrix.transpose_map, ← cast_mulQ, Matrix.map_apply] using
      congrArg (Rat.cast : ℚ → ℝ) (rational_projectors.2.1 (p, q))
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hh] using
    Matrix.posSemidef_conjTranspose_mul_self kernel

private theorem complement_psd : complement.PosSemidef := by
  have hh : complementᵀ * complement = complement := by
    ext p q
    simpa only [← complement_cast, ← Matrix.transpose_map, ← cast_mulQ, Matrix.map_apply] using
      congrArg (Rat.cast : ℚ → ℝ) (rational_projectors.2.2.1 (p, q))
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hh] using
    Matrix.posSemidef_conjTranspose_mul_self complement

private theorem top_mul_reference : top * S = (5 : ℝ) • top := by
  ext p q
  simpa only [top, S, ← cast_mulQ, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Rat.cast_mul, Rat.cast_ofNat] using
    congrArg (Rat.cast : ℚ → ℝ) (rational_projectors.2.2.2.1 (p, q))

private theorem kernel_mul_reference : kernel * S = 0 := by
  ext p q
  simpa [kernel, S, ← cast_mulQ] using
    congrArg (Rat.cast : ℚ → ℝ) (rational_projectors.2.2.2.2 (p, q))

private theorem frob_self (X : Mat) : frob X X = ‖X‖^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [Real.sq_sqrt (show 0 ≤ ∑ i : Joint, ∑ j : Joint, X i j ^ 2 from
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [frob, pow_two]

private theorem frob_sub (X Y Z : Mat) : frob (X - Y) Z = frob X Z - frob Y Z := by
  simp only [frob, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem frob_smul (t : ℝ) (X Y : Mat) : frob (t • X) Y = t * frob X Y := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem frob_comm (X Y : Mat) : frob X Y = frob Y X := by
  simp only [frob, mul_comm]

private theorem frob_direction (X : Mat) (hX : pt X = -X) :
    frob W X = frob top X - (4 / 25 : ℝ) * frob kernel X := by
  have H (Y : Mat) : frob (pt Y) X = -frob Y X := by
    have h := frob_pt Y X
    rw [hX] at h
    simp only [frob, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib] at h
    simpa only [neg_neg, frob] using congrArg Neg.neg h
  rw [direction_dual, frob_sub, frob_smul, frob_smul, frob_sub, frob_sub, H, H]
  ring

private theorem mul_sq_trace_eq {X Y P : Mat} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hP : P.IsHermitian) (h : P * X = P * Y) : (P * X^2).trace = (P * Y^2).trace := by
  have hh := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, hX.eq, hY.eq, hP.eq] at hh
  simp only [pow_two]
  calc
    (P * (X * X)).trace = (X * P * X).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    _ = (Y * P * Y).trace := by rw [hh, Matrix.mul_assoc, h, ← Matrix.mul_assoc]
    _ = (P * (Y * Y)).trace := by
      simpa only [Matrix.mul_assoc] using (Matrix.trace_mul_cycle P Y Y).symm

/-- The concrete direction obeys the unit-constant comparison for every raw
product-flat Hermitian target with the sharp spectrum. -/
theorem direction_comparison (T : Mat) (hT : T.IsHermitian) (hf : rawFlat T)
    (hvals : ∀ i, hT.eigenvalues i ∈ ({0, 2, 4, 5} : Set ℝ)) :
    frob W (S - T) ≤ ‖S - T‖^2 := by
  let X := S - T
  let Y := (5 : ℝ) • (1 : Mat) - T
  have hX : X.IsHermitian := R99ConcreteWeyl.reference_hermitian.sub hT
  have hY : Y.IsHermitian := (isHermitian_one.smul (by simp : star (5 : ℝ) = 5)).sub hT
  have hxpt : pt X = -X := by
    change pt S - pt T = -(S - T)
    rw [reference_pt, raw_flat_second_swap T hT.isSymm hf]
    abel
  have htop : top * X = top * Y := by
    simp only [X, Y, mul_sub, Matrix.mul_smul, Matrix.mul_one, top_mul_reference]
  have hk : kernel * X = kernel * (-T) := by
    simp only [X, mul_sub, kernel_mul_reference, zero_sub, mul_neg]
  obtain ⟨h1, h2⟩ := spectral_inequalities hT hvals
  have h1' := trace_psd_mul top_psd h1
  change 0 ≤ (top * (Y^2 - Y)).trace at h1'
  rw [mul_sub, Matrix.trace_sub, ← htop,
    ← mul_sq_trace_eq hX hY top_psd.isHermitian htop] at h1'
  have h2' := trace_psd_mul kernel_psd h2
  rw [mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul] at h2'
  have hk' := mul_sq_trace_eq hX hT.neg kernel_psd.isHermitian hk
  rw [neg_sq] at hk'
  have hkn : (kernel * X).trace = -(kernel * T).trace := by
    rw [hk, mul_neg, Matrix.trace_neg]
  have h3 := trace_psd_mul complement_psd (show (X^2).PosSemidef by
    simpa only [hX.eq, pow_two] using Matrix.posSemidef_conjTranspose_mul_self X)
  rw [complement, sub_mul, sub_mul, one_mul, Matrix.trace_sub, Matrix.trace_sub] at h3
  have h4 := trace_psd_mul kernel_psd (show (X^2).PosSemidef by
    simpa only [hX.eq, pow_two] using Matrix.posSemidef_conjTranspose_mul_self X)
  change frob W X ≤ ‖X‖^2
  rw [frob_direction X hxpt, frob_trace top X hX.isSymm, frob_trace kernel X hX.isSymm,
    ← frob_self X, frob_trace X X hX.isSymm, ← pow_two]
  simp only [smul_eq_mul] at h2'
  linarith only [h1', h2', hk', hkn, h3, h4]

private theorem norm_gap (X : Mat) (t : ℝ) :
    ‖X - t • W‖^2 = ‖X‖^2 - 2 * t * frob W X + ‖t • W‖^2 := by
  rw [← frob_self X, ← frob_self (X - t • W), ← frob_self (t • W)]
  rw [frob_sub, frob_comm X (X - t • W), frob_sub,
    frob_comm (t • W) (X - t • W), frob_sub, frob_comm X (t • W), frob_smul]
  ring

/-- For every target satisfying the sharp spectrum and raw flatness, the gap
is quadratic in its separation from the reference. -/
theorem perturbation_gap (T : Mat) (hT : T.IsHermitian) (hf : rawFlat T)
    (hvals : ∀ i, hT.eigenvalues i ∈ ({0, 2, 4, 5} : Set ℝ))
    {t : ℝ} (ht : 0 ≤ t) :
    (1 - 2*t) * ‖S - T‖^2 ≤ ‖S - t • W - T‖^2 - ‖S - t • W - S‖^2 := by
  rw [show S - t • W - T = (S - T) - t • W by abel,
    show S - t • W - S = -(t • W) by abel, norm_neg, norm_gap]
  have h := mul_le_mul_of_nonneg_left (direction_comparison T hT hf hvals)
    (show 0 ≤ 2*t by positivity)
  linarith only [h]

-- Rational diagonal Gram factorization of the endpoint S − W.
private def endpointWeightsQ : Fin 22 → ℚ := ![
  1, 1, 1, 1, 1, (96 / 625), (96 / 625), (49 / 625), (49 / 625), 1, (96 / 1225), (96 / 1225), (71 / 600), (1 / 25), 1, (188 / 1775), 1, (19 / 100), (19 / 100), (19 / 100), (19 / 100), (13 / 94)]

private def endpointFactorQ : Matrix (Fin 22) Joint ℚ := Matrix.of fun i p =>
  match i.val with
  | 0 => (if p = (0, 0) then 1 else 0) + (if p = (1, 1) then (23 / 25) else 0) + (if p = (2, 2) then (23 / 25) else 0) + (if p = (3, 3) then (23 / 25) else 0) + (if p = (4, 4) then (9 / 10) else 0)
  | 1 => (if p = (0, 1) then 1 else 0) + (if p = (1, 0) then (-23 / 25) else 0) + (if p = (2, 3) then (24 / 25) else 0) + (if p = (3, 2) then (-24 / 25) else 0)
  | 2 => (if p = (0, 2) then 1 else 0) + (if p = (1, 3) then (-24 / 25) else 0) + (if p = (2, 0) then (-23 / 25) else 0) + (if p = (3, 1) then (24 / 25) else 0)
  | 3 => (if p = (0, 3) then 1 else 0) + (if p = (1, 2) then (24 / 25) else 0) + (if p = (2, 1) then (-24 / 25) else 0) + (if p = (3, 0) then (-23 / 25) else 0)
  | 4 => (if p = (0, 4) then 1 else 0) + (if p = (4, 0) then (-9 / 10) else 0)
  | 5 => (if p = (1, 0) then 1 else 0) + (if p = (2, 3) then (-1 / 2) else 0) + (if p = (3, 2) then (1 / 2) else 0)
  | 6 => (if p = (1, 1) then 1 else 0) + (if p = (2, 2) then (23 / 48) else 0) + (if p = (3, 3) then (23 / 48) else 0) + (if p = (4, 4) then (15 / 32) else 0)
  | 7 => (if p = (1, 2) then 1 else 0) + (if p = (2, 1) then (1 / 49) else 0) + (if p = (3, 0) then (-48 / 49) else 0)
  | 8 => (if p = (1, 3) then 1 else 0) + (if p = (2, 0) then (48 / 49) else 0) + (if p = (3, 1) then (1 / 49) else 0)
  | 9 => (if p = (1, 4) then 1 else 0) + (if p = (4, 1) then (-9 / 10) else 0)
  | 10 => (if p = (2, 0) then 1 else 0) + (if p = (3, 1) then -1 else 0)
  | 11 => (if p = (2, 1) then 1 else 0) + (if p = (3, 0) then 1 else 0)
  | 12 => (if p = (2, 2) then 1 else 0) + (if p = (3, 3) then (23 / 71) else 0) + (if p = (4, 4) then (45 / 142) else 0)
  | 13 => (if p = (2, 3) then 1 else 0) + (if p = (3, 2) then 1 else 0)
  | 14 => (if p = (2, 4) then 1 else 0) + (if p = (4, 2) then (-9 / 10) else 0)
  | 15 => (if p = (3, 3) then 1 else 0) + (if p = (4, 4) then (45 / 188) else 0)
  | 16 => (if p = (3, 4) then 1 else 0) + (if p = (4, 3) then (-9 / 10) else 0)
  | 17 => (if p = (4, 0) then 1 else 0)
  | 18 => (if p = (4, 1) then 1 else 0)
  | 19 => (if p = (4, 2) then 1 else 0)
  | 20 => (if p = (4, 3) then 1 else 0)
  | _ => (if p = (4, 4) then 1 else 0)

-- The rational endpoint factorization supplies the Gram identity in endpoint_psd.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem endpoint_factorQ :
    ∀ r : Joint × Joint, (SQ - WQ) r.1 r.2 =
      (endpointFactorQᵀ * diagonal endpointWeightsQ * endpointFactorQ) r.1 r.2 := by
  have entries : ∀ r : Joint × Joint, (SQ - WQ) r.1 r.2 =
      ∑ i, (endpointFactorQ i r.1 * endpointWeightsQ i) * endpointFactorQ i r.2 := by
    decide +kernel
  intro r
  rw [Matrix.mul_apply]
  simpa only [Matrix.mul_diagonal, Matrix.transpose_apply] using entries r

-- The rational weights supply the diagonal PSD premise in endpoint_psd.
private theorem endpoint_weights_nonneg : ∀ i, 0 ≤ endpointWeightsQ i := by
  decide +kernel

private theorem endpoint_psd : (S - W).PosSemidef := by
  let F := endpointFactorQ.map (Rat.cast : ℚ → ℝ)
  let d := fun i => (endpointWeightsQ i : ℝ)
  have hd : (diagonal d).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr (by
    intro i
    have hh := endpoint_weights_nonneg
    change (0 : ℝ) ≤ (endpointWeightsQ i : ℝ)
    exact_mod_cast hh i)
  have h : S - W = Fᵀ * diagonal d * F := by
    have he : (diagonal endpointWeightsQ).map (Rat.cast : ℚ → ℝ) = diagonal d := by
      ext i j
      by_cases hij : i = j <;> simp [d, hij]
    dsimp only [F]
    rw [← Matrix.transpose_map, ← he, ← cast_mulQ, ← cast_mulQ]
    ext p q
    simpa only [Matrix.map_apply, Matrix.sub_apply, Rat.cast_sub, S, W] using
      congrArg (Rat.cast : ℚ → ℝ) (endpoint_factorQ (p, q))
  rw [h]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial]
    using hd.conjTranspose_mul_mul_same F

/-- The fixed perturbation is feasible throughout the ratio interval. -/
theorem perturbation_feasible {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (S - t • W).PosSemidef ∧ rawFlat (S - t • W) := by
  refine ⟨?_, perturbation_flat t⟩
  have he : S - t • W = (1 - t) • S + t • (S - W) := by module
  rw [he]
  exact (reference_psd.smul (sub_nonneg.mpr ht')).add (endpoint_psd.smul ht)

/-- Raw representatives of the product-rotation orbit of the concrete reference. -/
def rawOrbitPoint (P Q : Rotation) : Mat := (P ⊗ₖ Q)ᵀ * S * (P ⊗ₖ Q)

private theorem scaled_target (P Q : Rotation) :
    (25 : ℝ) • ((P ⊗ₖ Q)ᵀ * ((25 : ℝ)⁻¹ • S) * (P ⊗ₖ Q)) =
    rawOrbitPoint P Q := by
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num [rawOrbitPoint]

private theorem orbit_properties (P Q : Rotation)
    (hP : Pᵀ * P = 1) (hp : P.det = 1) (hQ : Qᵀ * Q = 1) (hq : Q.det = 1) :
    ∃ hT : (rawOrbitPoint P Q).IsHermitian, rawFlat (rawOrbitPoint P Q) ∧
      ∀ i, hT.eigenvalues i ∈ ({0, 2, 4, 5} : Set ℝ) := by
  let B := (P ⊗ₖ Q)ᵀ * ((25 : ℝ)⁻¹ • S) * (P ⊗ₖ Q)
  have hB := (isMaximizer_iff_productOrbit _ reference_isMaximizer B).2
    ⟨P, Q, hP, hp, hQ, hq, rfl⟩
  have hBpos := hB.1.smul (show (0 : ℝ) ≤ 25 by norm_num)
  have hraw : (25 : ℝ) • B = rawOrbitPoint P Q := scaled_target P Q
  have hT := hraw ▸ hBpos.isHermitian
  refine ⟨hT, ?_, ?_⟩
  · rw [← hraw]
    intro x y
    have hf := hB.2.2.1 x y
    rw [Matrix.smul_mulVec, dotProduct_smul, hf]
    simp [smul_eq_mul, ← mul_assoc]
  · let U := P ⊗ₖ Q
    have hu : Uᵀ * U = 1 := by
      dsimp only [U]
      rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hP, hQ,
        Matrix.one_kronecker_one]
    have hu' : U * Uᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl Joint)).mp hu
    have hc : (rawOrbitPoint P Q).charpoly = S.charpoly := by
      change (Uᵀ * S * U).charpoly = S.charpoly
      rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm Uᵀ, Matrix.mul_assoc, hu', Matrix.mul_one]
    have he := (hT.eigenvalues_eq_eigenvalues_iff R99ConcreteWeyl.reference_hermitian).2 hc
    rw [he]
    intro i
    unfold Matrix.IsHermitian.eigenvalues
    let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Joint))).symm i
    have hj : R99ConcreteWeyl.reference_hermitian.eigenvalues₀ j ∈
        List.ofFn R99ConcreteWeyl.reference_hermitian.eigenvalues₀ := by
      exact List.mem_ofFn.mpr ⟨j, rfl⟩
    rw [R99ConcreteWeyl.reference_spectrum] at hj
    simpa [List.mem_replicate, or_assoc, or_comm, or_left_comm] using hj

/-- The quantitative lower comparison holds for every pair of proper rotations. -/
theorem all_rotations_gap (P Q : Rotation) (hP : Pᵀ * P = 1) (hp : P.det = 1)
    (hQ : Qᵀ * Q = 1) (hq : Q.det = 1) {t : ℝ} (ht : 0 ≤ t) :
    let T := rawOrbitPoint P Q
    (1 - 2*t) * ‖S - T‖^2 ≤ ‖S - t • W - T‖^2 - ‖S - t • W - S‖^2 := by
  obtain ⟨hT, hf, hs⟩ := orbit_properties P Q hP hp hQ hq
  exact perturbation_gap _ hT hf hs ht

/-- The R101 reference is the unique nearest matrix in the full product orbit. -/
theorem concrete_nearest_orbit_point (P Q : Rotation)
    (hP : Pᵀ * P = 1) (hp : P.det = 1) (hQ : Qᵀ * Q = 1) (hq : Q.det = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1/2) (hne : rawOrbitPoint P Q ≠ S) :
    ‖S - t • W - S‖^2 < ‖S - t • W - rawOrbitPoint P Q‖^2 := by
  have h := all_rotations_gap P Q hP hp hQ hq ht
  have hpos : 0 < (1 - 2*t) * ‖S - rawOrbitPoint P Q‖^2 :=
    mul_pos (by linarith) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))) 2)
  linarith only [h, hpos]

/-- The strict R101 ratio is the attained ratio over the entire raw product orbit. -/
theorem concrete_orbit_ratio {t : ℝ} (ht : 0 < t) (ht' : t < 1/4) :
    let h := 5 - (R99ConcreteWeyl.perturbation_hermitian t).eigenvalues₀ 0
    ∃ d : ℝ, IsLeast {d' : ℝ | ∃ P Q : Rotation,
      Pᵀ * P = 1 ∧ P.det = 1 ∧ Qᵀ * Q = 1 ∧ Q.det = 1 ∧
      d' = ‖S - t • W - rawOrbitPoint P Q‖^2} d ∧
      0 < h ∧ (125 / 44 : ℝ) < d / h^2 ∧ d / h^2 ≤ 125 / 44 + t / 100 := by
  refine ⟨‖S - t • W - S‖^2, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨1, 1, by simp, Matrix.det_one, by simp, Matrix.det_one, ?_⟩
    simp [rawOrbitPoint]
  · rintro _ ⟨P, Q, hP, hp, hQ, hq, rfl⟩
    by_cases he : rawOrbitPoint P Q = S
    · rw [he]
    · exact (concrete_nearest_orbit_point P Q hP hp hQ hq ht.le (by linarith) he).le
  · simpa only [norm_sub_rev] using
      R99ConcreteWeyl.concrete_perturbation_ratio_of_pos_lt_quarter ht ht'


end D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefect
