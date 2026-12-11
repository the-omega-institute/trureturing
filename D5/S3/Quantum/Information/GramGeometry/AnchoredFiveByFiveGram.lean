/- GID: D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveGram
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveGram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The saturated five-by-five real Gram has rank eight or eleven. -/

import D5.S3.Quantum.Foundation.FlatRealCompositionGram
import D5.S3.Quantum.Information.GramGeometry.CycleGramSupport
import D5.S3.Quantum.Information.GramGeometry.AnchoredSignedSpectrum
import D5.S3.QuantumBounds.SpectralTracePrefix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Tactic

/-! Omega original. -/

set_option autoImplicit false

open Matrix Unitary
open scoped BigOperators Classical Kronecker
open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open D5.S3.Quantum.Information.GramGeometry.CycleGramSupport (rank_fromBlocks_schur)

namespace D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram

/-- Wedge pairs and four-form coordinates use lexicographic order. -/
private def wedgeOperator (a : Fin 5 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  !![0, 0, 0, 0, 0, 0, 0, a 0, a 1, a 2;
     0, 0, 0, 0, 0, -a 0, -a 1, 0, 0, a 3;
     0, 0, 0, 0, a 0, 0, -a 2, 0, -a 3, 0;
     0, 0, 0, 0, a 1, a 2, 0, a 3, 0, 0;
     0, 0, a 0, a 1, 0, 0, 0, 0, 0, a 4;
     0, -a 0, 0, a 2, 0, 0, 0, 0, -a 4, 0;
     0, -a 1, -a 2, 0, 0, 0, 0, a 4, 0, 0;
     a 0, 0, 0, a 3, 0, 0, a 4, 0, 0, 0;
     a 1, 0, -a 3, 0, 0, -a 4, 0, 0, 0, 0;
     a 2, a 3, 0, 0, a 4, 0, 0, 0, 0, 0]

private theorem wedgeOperator_sq_trace (a : Fin 5 → ℝ) :
    (wedgeOperator a * wedgeOperator a).trace = 6 * ∑ i, a i ^ 2 := by
  simp [Matrix.trace, wedgeOperator, Fin.sum_univ_succ]
  ring

private theorem wedgeOperator_trace (a : Fin 5 → ℝ) : (wedgeOperator a).trace = 0 := by
  simp [Matrix.trace, wedgeOperator, Fin.sum_univ_succ]

set_option maxHeartbeats 0 in
private theorem wedgeOperator_cubic (a : Fin 5 → ℝ) :
    (wedgeOperator a * wedgeOperator a) * wedgeOperator a =
      (∑ i, a i ^ 2) • wedgeOperator a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, wedgeOperator, Fin.sum_univ_succ] <;> ring

private theorem wedgeOperator_isHermitian (a : Fin 5 → ℝ) : (wedgeOperator a).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [wedgeOperator]

private theorem wedgeOperator_signed_spectrum (a : Fin 5 → ℝ) {q : ℝ} (hq : 0 < q)
    (hq_sq : q ^ 2 = ∑ i, a i ^ 2) :
    let vals := (wedgeOperator_isHermitian a).eigenvalues
    (∀ i, vals i = 0 ∨ vals i = q ∨ vals i = -q) ∧
      (Finset.univ.filter (fun i => vals i = q)).card = 3 ∧
      (Finset.univ.filter (fun i => vals i = -q)).card = 3 := by
  dsimp only
  let h := wedgeOperator_isHermitian a
  have hvals (i : Fin 10) : h.eigenvalues i = 0 ∨
      h.eigenvalues i = q ∨ h.eigenvalues i = -q :=
    AnchoredSignedSpectrum.eigenvalue_eq_zero_or_signed h (hq_sq.symm ▸ wedgeOperator_cubic a) i
  have ht : ∑ i, h.eigenvalues i = 0 :=
    h.trace_eq_sum_eigenvalues.symm.trans (wedgeOperator_trace a)
  have hsq : ∑ i, h.eigenvalues i ^ 2 = 6 * q ^ 2 := by
    rw [← D5.S3.QuantumBounds.SpectralTracePrefix.trace_sq_eq_sum_eigenvalue_sq h,
      pow_two, wedgeOperator_sq_trace, ← hq_sq]
  exact ⟨hvals, AnchoredSignedSpectrum.multiplicities_of_signed_spectrum h.eigenvalues hq hvals ht hsq⟩

private theorem wedgeOperator_eq_zero_of_sum_sq_eq_zero {a : Fin 5 → ℝ}
    (hzero : ∑ i, a i ^ 2 = 0) : wedgeOperator a = 0 := by
  have ha (i : Fin 5) : a i = 0 := by
    have hi : a i ^ 2 ≤ ∑ j, a j ^ 2 :=
      Finset.single_le_sum (fun j (_hj : j ∈ (Finset.univ : Finset (Fin 5))) => sq_nonneg (a j))
        (Finset.mem_univ i)
    rw [hzero] at hi
    nlinarith only [hi, sq_nonneg (a i)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wedgeOperator, ha]

variable {ρ : Type*} [Fintype ρ]

/-- The scalar coefficient matrix obtained by observing one output direction. -/
private def scalarSlice (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => (Gᵀ *ᵥ w) (i, j)

private theorem slice_pairing (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (x y : Fin 5 → ℝ) :
    x ⬝ᵥ (scalarSlice G w *ᵥ y) = w ⬝ᵥ (G *ᵥ productVector x y) := by
  simp only [scalarSlice, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, productVector,
    Finset.mul_sum, Finset.sum_mul, Matrix.transpose_apply]
  calc
    _ = ∑ i, ∑ j, ∑ k, x i * (G k (i, j) * (w k * y j)) := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, ∑ k, ∑ j, x i * (G k (i, j) * (w k * y j)) := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, x i * (G k (i, j) * (w k * y j)) := Finset.sum_comm
    _ = _ := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring

private theorem slice_trace (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ) :
    ((scalarSlice G w)ᵀ * scalarSlice G w).trace = w ⬝ᵥ ((G * Gᵀ) *ᵥ w) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    scalarSlice, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem dot_sq_le (x y : ρ → ℝ) :
    (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa only [dotProduct, pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ρ) x y

private theorem scalar_slice_contraction (G : Matrix ρ (Fin 5 × Fin 5) ℝ)
    (w : ρ → ℝ) (hw : w ⬝ᵥ w = 1)
    (h : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    ((1 : Matrix (Fin 5) (Fin 5) ℝ) - (scalarSlice G w)ᵀ * scalarSlice G w).PosSemidef := by
  let M := scalarSlice G w
  change (1 - Mᵀ * M).PosSemidef
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun y => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    let a := (M *ᵥ y) ⬝ᵥ (M *ᵥ y)
    let b := y ⬝ᵥ y
    have hb : 0 ≤ b := by
      unfold b dotProduct
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hsq := dot_sq_le w (G *ᵥ productVector (M *ᵥ y) y)
    rw [← slice_pairing, hw, one_mul, h] at hsq
    change a^2 ≤ a*b at hsq
    change a ≤ b
    by_contra! hz
    have hlt := mul_lt_mul_of_pos_left hz (hb.trans_lt hz)
    exact (not_lt_of_ge hsq) (by simpa only [pow_two] using hlt)

/-- A unit output direction with covariance eigenvalue five has an orthogonal
scalar slice. Its transpose Gram is the identity because its positive
semidefinite contraction defect has trace zero. -/
private theorem orthogonal_slice_of_covariance_five (G : Matrix ρ (Fin 5 × Fin 5) ℝ)
    (w : ρ → ℝ) (hw : w ⬝ᵥ w = 1)
    (h : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hfive : (G * Gᵀ) *ᵥ w = (5 : ℝ) • w) :
    (scalarSlice G w)ᵀ * scalarSlice G w = 1 := by
  let M := scalarSlice G w
  have hdefect := scalar_slice_contraction G w hw h
  have ht : (Mᵀ * M).trace = 5 := by
    rw [show (Mᵀ * M).trace = w ⬝ᵥ ((G * Gᵀ) *ᵥ w) from slice_trace G w,
      hfive, dotProduct_smul, smul_eq_mul, hw, mul_one]
  have hzero := hdefect.trace_eq_zero_iff.mp (by simp [Matrix.trace_sub, Matrix.trace_one, ht, M])
  exact (sub_eq_zero.mp hzero).symm

/-- The output after aligning the first input by the orthogonal scalar slice. -/
private def alignedProduct (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (x y : Fin 5 → ℝ) : ρ → ℝ :=
  G *ᵥ productVector (scalarSlice G w *ᵥ x) y

/-- The part of the aligned product orthogonal to the saturated direction. -/
private def residual (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (x y : Fin 5 → ℝ) : ρ → ℝ :=
  alignedProduct G w x y - (x ⬝ᵥ y) • w

private theorem add_left (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (x y z : Fin 5 → ℝ) :
    residual G w (x + y) z = residual G w x z + residual G w y z := by
  have hp (u v z : Fin 5 → ℝ) :
      productVector (u + v) z = productVector u z + productVector v z := by
    funext ij
    simp [productVector, add_mul]
  simp only [residual, alignedProduct, Matrix.mulVec_add, hp, add_dotProduct, add_smul]
  abel

private theorem add_right (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (x y z : Fin 5 → ℝ) :
    residual G w x (y + z) = residual G w x y + residual G w x z := by
  have hp (u v z : Fin 5 → ℝ) :
      productVector u (v + z) = productVector u v + productVector u z := by
    funext ij
    simp [productVector, mul_add]
  simp only [residual, alignedProduct, Matrix.mulVec_add, hp, dotProduct_add, add_smul]
  abel

/-- Aligning the scalar slice makes it the dot product. The orthogonal residual
then alternates and has the squared norm of the corresponding decomposable
bivector. -/
private theorem alternating_residual_of_covariance_five (G : Matrix ρ (Fin 5 × Fin 5) ℝ)
    (w : ρ → ℝ) (hw : w ⬝ᵥ w = 1)
    (h : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hfive : (G * Gᵀ) *ᵥ w = (5 : ℝ) • w) :
    (∀ x y, w ⬝ᵥ alignedProduct G w x y = x ⬝ᵥ y) ∧
    (∀ x y, w ⬝ᵥ residual G w x y = 0) ∧
    (∀ x y, (residual G w x y) ⬝ᵥ (residual G w x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y)^2) ∧
    (∀ x y, residual G w x y = -residual G w y x) := by
  have hm := orthogonal_slice_of_covariance_five G w hw h hfive
  have hp (x y : Fin 5 → ℝ) : w ⬝ᵥ alignedProduct G w x y = x ⬝ᵥ y := by
    rw [alignedProduct, ← slice_pairing, ← Matrix.dotProduct_transpose_mulVec,
      Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]
    exact dotProduct_comm _ _
  have horth (x y : Fin 5 → ℝ) : w ⬝ᵥ residual G w x y = 0 := by
    simp [residual, dotProduct_sub, dotProduct_smul, hw, hp]
  have hn (x y : Fin 5 → ℝ) : (residual G w x y) ⬝ᵥ (residual G w x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y)^2 := by
    let M := scalarSlice G w
    have hi : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ x := by
      rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]
    have ha : (alignedProduct G w x y) ⬝ᵥ (alignedProduct G w x y) =
        (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
      simpa only [alignedProduct, hi] using h (M *ᵥ x) y
    have hp' : alignedProduct G w x y ⬝ᵥ w = x ⬝ᵥ y :=
      (dotProduct_comm _ _).trans (hp x y)
    simp only [residual, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hw, hp, hp', ha]
    ring
  have hd (x : Fin 5 → ℝ) : residual G w x x = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [hn]
    ring
  refine ⟨hp, horth, hn, fun x y => ?_⟩
  have hs := hd (x + y)
  rw [add_left, add_right, add_right, hd x, hd y, zero_add, add_zero] at hs
  exact eq_neg_of_add_eq_zero_left hs

/-- Twice the difference of the exterior inner product and the residual
inner product. The factor two makes this the defect on normalized ordered
antisymmetric pairs. -/
private def exteriorDefect (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (a b c d : Fin 5 → ℝ) : ℝ :=
  2 * ((a ⬝ᵥ c) * (b ⬝ᵥ d) - (a ⬝ᵥ d) * (b ⬝ᵥ c) -
    ((residual G w a b) ⬝ᵥ (residual G w c d)))

private theorem defect_pair_exchange (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (a b c d : Fin 5 → ℝ) :
    exteriorDefect G w a b c d = exteriorDefect G w c d a b := by
  unfold exteriorDefect
  rw [dotProduct_comm a c, dotProduct_comm b d, dotProduct_comm a d, dotProduct_comm b c,
    dotProduct_comm (residual G w a b)]
  ring

private theorem defect_add_first (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (a a' b c d : Fin 5 → ℝ) :
    exteriorDefect G w (a + a') b c d =
      exteriorDefect G w a b c d + exteriorDefect G w a' b c d := by
  simp only [exteriorDefect, add_left, add_dotProduct]
  ring

private theorem defect_add_second (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (a b b' c d : Fin 5 → ℝ) :
    exteriorDefect G w a (b + b') c d =
      exteriorDefect G w a b c d + exteriorDefect G w a b' c d := by
  simp only [exteriorDefect, add_right, add_dotProduct]
  ring

/-- At saturation the actual residual Gram differs from the exterior
inner product by an alternating tensor. The three adjacent transpositions
are given explicitly for coordinate use. -/
private theorem exterior_defect_alternates_of_covariance_five (G : Matrix ρ (Fin 5 × Fin 5) ℝ)
    (w : ρ → ℝ) (hw : w ⬝ᵥ w = 1)
    (h : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hfive : (G * Gᵀ) *ᵥ w = (5 : ℝ) • w)
    (a b c d : Fin 5 → ℝ) :
    exteriorDefect G w b a c d = -exteriorDefect G w a b c d ∧
    exteriorDefect G w a c b d = -exteriorDefect G w a b c d ∧
    exteriorDefect G w a b d c = -exteriorDefect G w a b c d := by
  obtain ⟨_, _, hnorm, hskew⟩ := alternating_residual_of_covariance_five G w hw h hfive
  let Q := exteriorDefect G w
  have hswap (x y z t : Fin 5 → ℝ) : Q y x z t = -Q x y z t := by
    simp only [Q, exteriorDefect, hskew y x, neg_dotProduct]
    ring
  have hpair (x y z t : Fin 5 → ℝ) : Q x y z t = Q z t x y :=
    defect_pair_exchange G w x y z t
  have hdiag (x y : Fin 5 → ℝ) : Q x y x y = 0 := by
    simp only [Q, exteriorDefect, hnorm x y, dotProduct_comm y x]
    ring
  have hadd₁ (x x' y z t : Fin 5 → ℝ) :
      Q (x + x') y z t = Q x y z t + Q x' y z t :=
    defect_add_first G w x x' y z t
  have hadd₂ (x y y' z t : Fin 5 → ℝ) :
      Q x (y + y') z t = Q x y z t + Q x y' z t :=
    defect_add_second G w x y y' z t
  have hrepeat (x y t : Fin 5 → ℝ) : Q x y x t = 0 := by
    have hh := hdiag x (y + t)
    rw [hadd₂, hpair x y x (y + t), hpair x t x (y + t),
      hadd₂, hadd₂, hdiag x y, hdiag x t, zero_add, add_zero,
      ← hpair x y x t] at hh
    linarith only [hh]
  have hcross (x y z t : Fin 5 → ℝ) : Q z y x t = -Q x y z t := by
    have hh := hrepeat (x + z) y t
    rw [hadd₁, hpair x y (x + z) t, hpair z y (x + z) t, hadd₁, hadd₁,
      ← hpair x y x t, ← hpair z y z t, hrepeat x y t, hrepeat z y t,
      zero_add, add_zero, ← hpair x y z t, ← hpair z y x t] at hh
    linarith only [hh]
  refine ⟨hswap a b c d, ?_, ?_⟩
  · change Q a c b d = -Q a b c d
    rw [hcross b c a d, hswap c b a d, hcross a b c d]
    ring
  · change Q a b d c = -Q a b c d
    rw [hpair a b d c, hswap c d a b, hpair c d a b]

/-- First and second indices of the ten increasing pairs in lexicographic order. -/
private def wedgeFirst : Fin 10 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 3]

private def wedgeSecond : Fin 10 → Fin 5 := ![1, 2, 3, 4, 2, 3, 4, 3, 4, 4]

private def fourCoefficients (T : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![T 0 1 2 3, T 0 1 2 4, T 0 1 3 4, T 0 2 3 4, T 1 2 3 4]

set_option maxHeartbeats 4000000 in
/-- An alternating coordinate tensor agrees with the shared wedge matrix. -/
private theorem wedgeOperator_eq_coordinates
    (T : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (hs₁ : ∀ a b c d, T b a c d = -T a b c d)
    (hs₂ : ∀ a b c d, T a c b d = -T a b c d)
    (hs₃ : ∀ a b c d, T a b d c = -T a b c d)
    (i j : Fin 10) :
    T (wedgeFirst i) (wedgeSecond i) (wedgeFirst j) (wedgeSecond j) =
      wedgeOperator (fourCoefficients T) i j := by
  have swap₁ (a b c d : Fin 5) (_ : b < a) : T a b c d = -T b a c d :=
    hs₁ b a c d
  have swap₂ (a b c d : Fin 5) (_ : c < b) : T a b c d = -T a c b d :=
    hs₂ a c b d
  have swap₃ (a b c d : Fin 5) (_ : d < c) : T a b c d = -T a b d c :=
    hs₃ a b d c
  have zero₁ (a c d : Fin 5) : T a a c d = 0 := by linarith only [hs₁ a a c d]
  have zero₂ (a b d : Fin 5) : T a b b d = 0 := by linarith only [hs₂ a b b d]
  have zero₃ (a b c : Fin 5) : T a b c c = 0 := by linarith only [hs₃ a b c c]
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [wedgeFirst, wedgeSecond, wedgeOperator,
      fourCoefficients, zero₁, zero₂, zero₃, swap₁, swap₂, swap₃]

private def axis (i : Fin 5) : Fin 5 → ℝ := Pi.single i 1

private theorem axis_dot (i j : Fin 5) :
    axis i ⬝ᵥ axis j = if i = j then 1 else 0 := by
  simp [axis, Pi.single_apply, eq_comm]

private theorem wedge_pairing (i j : Fin 10) :
    (axis (wedgeFirst i) ⬝ᵥ axis (wedgeFirst j)) *
      (axis (wedgeSecond i) ⬝ᵥ axis (wedgeSecond j)) -
    (axis (wedgeFirst i) ⬝ᵥ axis (wedgeSecond j)) *
      (axis (wedgeSecond i) ⬝ᵥ axis (wedgeFirst j)) =
    (1 : Matrix (Fin 10) (Fin 10) ℝ) i j := by
  fin_cases i <;> fin_cases j <;> norm_num [axis_dot, wedgeFirst, wedgeSecond, Matrix.one_apply]

/-- In the normalized ordered antisymmetric basis, the covariance block is
two times the Gram of the increasing residual pairs. -/
private theorem alternating_block_of_covariance_five
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ) (hw : w ⬝ᵥ w = 1)
    (h : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hfive : (G * Gᵀ) *ᵥ w = (5 : ℝ) • w) :
    let a := fourCoefficients (fun i j k l => exteriorDefect G w (axis i) (axis j) (axis k) (axis l))
    let B : Matrix ρ (Fin 10) ℝ := fun k i =>
      residual G w (axis (wedgeFirst i)) (axis (wedgeSecond i)) k
    (2 : ℝ) • (Bᵀ * B) = (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) -
      wedgeOperator a := by
  let T (i j k l : Fin 5) := exteriorDefect G w (axis i) (axis j) (axis k) (axis l)
  have hswap (i j k l : Fin 5) :=
    exterior_defect_alternates_of_covariance_five G w hw h hfive (axis i) (axis j) (axis k) (axis l)
  have hfit := wedgeOperator_eq_coordinates T
    (fun i j k l => (hswap i j k l).1)
    (fun i j k l => (hswap i j k l).2.1)
    (fun i j k l => (hswap i j k l).2.2)
  dsimp only
  ext i j
  change 2 * (residual G w (axis (wedgeFirst i)) (axis (wedgeSecond i)) ⬝ᵥ
      residual G w (axis (wedgeFirst j)) (axis (wedgeSecond j))) =
    2 * (1 : Matrix (Fin 10) (Fin 10) ℝ) i j - wedgeOperator (fourCoefficients T) i j
  rw [← hfit i j]
  unfold T exteriorDefect
  rw [wedge_pairing]
  ring

private def residualColumns (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ) :
    Matrix ρ (Fin 10) ℝ :=
  fun k i => residual G w (axis (wedgeFirst i)) (axis (wedgeSecond i)) k

private def directionColumn (w : ρ → ℝ) : Matrix ρ Unit ℝ := fun k _ => w k

private theorem aligned_matrix_entry (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (k : ρ) (i j : Fin 5) :
    (G * (scalarSlice G w ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) ℝ))) k (i,j) =
      alignedProduct G w (axis i) (axis j) k := by
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker_apply, axis, productVector, alignedProduct, Matrix.one_apply,
    Pi.single_apply]
  simp [mul_ite, eq_comm]

private theorem orthogonal_kronecker (M : Matrix (Fin 5) (Fin 5) ℝ)
    (hM : Mᵀ * M = 1) :
    (M ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) ℝ)) *
      (M ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) ℝ))ᵀ = 1 := by
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 5))).mp hM,
    Matrix.one_mul, Matrix.one_kronecker_one]

private theorem aligned_covariance_entries (G : Matrix ρ (Fin 5 × Fin 5) ℝ)
    (w : ρ → ℝ) (hM : (scalarSlice G w)ᵀ * scalarSlice G w = 1) (k l : ρ) :
    (G * Gᵀ) k l =
      ∑ i : Fin 5, ∑ j : Fin 5, alignedProduct G w (axis i) (axis j) k *
        alignedProduct G w (axis i) (axis j) l := by
  let E := scalarSlice G w ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) ℝ)
  have hInvariant : (G * E) * (G * E)ᵀ = G * Gᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E Eᵀ,
      orthogonal_kronecker _ hM, Matrix.one_mul]
  rw [← hInvariant, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, E, aligned_matrix_entry]

private theorem sum_symmetric_pairs (f : Fin 5 → Fin 5 → ℝ) (t : ℝ)
    (hsym : ∀ i j, f j i = f i j) (hdiag : ∀ i, f i i = t) :
    ∑ i, ∑ j, f i j = 5 * t + 2 * ∑ k, f (wedgeFirst k) (wedgeSecond k) := by
  have orient (i j : Fin 5) (_ : j < i) : f i j = f j i := hsym j i
  simp (disch := decide) [Fin.sum_univ_succ, wedgeFirst, wedgeSecond, orient, hdiag]
  rw [hsym 0 1, hsym 0 2, hsym 1 2]
  ring

/-- The raw output covariance splits into the saturated line and the alternating
columns. These two contributions have orthogonal column ranges. -/
private theorem output_covariance_of_five (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (hw : w ⬝ᵥ w = 1)
    (h : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hfive : (G * Gᵀ) *ᵥ w = (5 : ℝ) • w) :
    let B := residualColumns G w
    let W := directionColumn w
    G * Gᵀ = (5 : ℝ) • (W * Wᵀ) + (2 : ℝ) • (B * Bᵀ) ∧ Bᵀ * W = 0 := by
  obtain ⟨_, horth, _, hskew⟩ := alternating_residual_of_covariance_five G w hw h hfive
  have hM := orthogonal_slice_of_covariance_five G w hw h hfive
  have hd (i : Fin 5) : alignedProduct G w (axis i) (axis i) = w := by
    have hz : residual G w (axis i) (axis i) = 0 := by
      ext k
      have hk := congrFun (hskew (axis i) (axis i)) k
      change residual G w (axis i) (axis i) k = -residual G w (axis i) (axis i) k at hk
      change residual G w (axis i) (axis i) k = 0
      linarith only [hk]
    have hn : axis i ⬝ᵥ axis i = 1 := by simp [axis]
    simpa [residual, hn, sub_eq_zero] using hz
  have ho (i j : Fin 5) (hne : i ≠ j) :
      alignedProduct G w (axis i) (axis j) = residual G w (axis i) (axis j) := by
    simp [residual, axis, eq_comm, hne]
  dsimp only
  constructor
  · ext k l
    rw [aligned_covariance_entries G w hM]
    let f (i j : Fin 5) := alignedProduct G w (axis i) (axis j) k *
      alignedProduct G w (axis i) (axis j) l
    have hs (i j : Fin 5) : f j i = f i j := by
      by_cases hij : i = j
      · subst j
        rfl
      · dsimp only [f]
        rw [ho i j hij, ho j i (Ne.symm hij), hskew (axis i) (axis j)]
        simp
    have hne (i : Fin 10) : wedgeFirst i ≠ wedgeSecond i := by
      fin_cases i <;> decide
    change ∑ i, ∑ j, f i j = _
    rw [sum_symmetric_pairs f (w k * w l) hs (fun i => by simp [f, hd])]
    have hreplace (i : Fin 10) : f (wedgeFirst i) (wedgeSecond i) =
        residualColumns G w k i * residualColumns G w l i := by
      simp only [f, ho _ _ (hne i), residualColumns]
    simp only [hreplace, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fintype.sum_unique, directionColumn]
  · ext i j
    cases j
    change residual G w (axis (wedgeFirst i)) (axis (wedgeSecond i)) ⬝ᵥ w = 0
    rw [dotProduct_comm]
    exact horth _ _

private theorem trace_squared_gram {κ : Type*} [Fintype κ] (A : Matrix ρ κ ℝ) :
    ((Aᵀ * A) * (Aᵀ * A)).trace = ((A * Aᵀ) * (A * Aᵀ)).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm Aᵀ]
  simp only [Matrix.mul_assoc]

private theorem rectangular_gram_blocks
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (W : Matrix ρ Unit ℝ) (B : Matrix ρ (Fin 10) ℝ)
    (hW : Wᵀ * W = 1) (hBW : Bᵀ * W = 0)
    (hCov : G * Gᵀ = (5 : ℝ) • (W * Wᵀ) + (2 : ℝ) • (B * Bᵀ)) :
    ∃ A : Matrix ρ (Unit ⊕ Fin 10) ℝ, A * Aᵀ = G * Gᵀ ∧
      Aᵀ * A = fromBlocks ((5 : ℝ) • (1 : Matrix Unit Unit ℝ)) 0 0
        ((2 : ℝ) • (Bᵀ * B)) := by
  let S := (2 : ℝ) • (Bᵀ * B)
  let W' := Real.sqrt 5 • W
  let B' := Real.sqrt 2 • B
  let A := fromCols W' B'
  have hw : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hb : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hWB : Wᵀ * B = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hBW
  have hAA : A * Aᵀ = G * Gᵀ := by
    rw [hCov]
    simp [A, W', B', Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, hw, hb]
  have hAtA : Aᵀ * A = fromBlocks ((5 : ℝ) • (1 : Matrix Unit Unit ℝ)) 0 0 S := by
    dsimp only [A]
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
    simp [W', B', S, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← pow_two, hw, hb, hW, hBW, hWB]
  exact ⟨A, hAA, hAtA⟩

private theorem rectangular_gram_moments
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (W : Matrix ρ Unit ℝ) (B : Matrix ρ (Fin 10) ℝ)
    (hW : Wᵀ * W = 1) (hBW : Bᵀ * W = 0)
    (hCov : G * Gᵀ = (5 : ℝ) • (W * Wᵀ) + (2 : ℝ) • (B * Bᵀ)) :
    (Gᵀ * G).rank = 1 + ((2 : ℝ) • (Bᵀ * B)).rank ∧
    ((Gᵀ * G) * (Gᵀ * G)).trace =
      25 + (((2 : ℝ) • (Bᵀ * B)) * ((2 : ℝ) • (Bᵀ * B))).trace := by
  let S := (2 : ℝ) • (Bᵀ * B)
  obtain ⟨A, hAA, hAtA⟩ := rectangular_gram_blocks G W B hW hBW hCov
  have hunit : IsUnit ((5 : ℝ) • (1 : Matrix Unit Unit ℝ)) := by
    refine ⟨⟨_, (5⁻¹ : ℝ) • (1 : Matrix Unit Unit ℝ), ?_, ?_⟩, rfl⟩ <;>
      simp [smul_smul]
  constructor
  · calc
      (Gᵀ * G).rank = G.rank := Matrix.rank_transpose_mul_self G
      _ = (G * Gᵀ).rank := (Matrix.rank_self_mul_transpose G).symm
      _ = (A * Aᵀ).rank := by rw [hAA]
      _ = A.rank := Matrix.rank_self_mul_transpose A
      _ = (Aᵀ * A).rank := (Matrix.rank_transpose_mul_self A).symm
      _ = _ := by
        rw [hAtA, rank_fromBlocks_schur _ _ _ _ hunit]
        simp
  · rw [trace_squared_gram, ← hAA, ← trace_squared_gram, hAtA,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    norm_num [Matrix.trace, Fintype.sum_sum_type, Matrix.fromBlocks,
      smul_smul, S, Matrix.diag_apply]

private theorem raw_gram_block_data_of_five (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (hw : w ⬝ᵥ w = 1)
    (h : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hfive : (G * Gᵀ) *ᵥ w = (5 : ℝ) • w) :
    let a := fourCoefficients (fun i j k l => exteriorDefect G w (axis i) (axis j) (axis k) (axis l))
    let S := (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - wedgeOperator a
    S.PosSemidef ∧ ∃ (W : Matrix ρ Unit ℝ) (B : Matrix ρ (Fin 10) ℝ),
      Wᵀ * W = 1 ∧ Bᵀ * W = 0 ∧
      G * Gᵀ = (5 : ℝ) • (W * Wᵀ) + (2 : ℝ) • (B * Bᵀ) ∧
      (2 : ℝ) • (Bᵀ * B) = S := by
  dsimp only
  let W := directionColumn w
  let B := residualColumns G w
  have hW : Wᵀ * W = 1 := by
    ext i j
    cases i
    cases j
    exact hw
  obtain ⟨hCov, hz⟩ := output_covariance_of_five G w hw h hfive
  have hblock := alternating_block_of_covariance_five G w hw h hfive
  change (2 : ℝ) • (Bᵀ * B) = (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) -
    wedgeOperator
      (fourCoefficients (fun i j k l => exteriorDefect G w (axis i) (axis j) (axis k) (axis l))) at hblock
  have hS : ((2 : ℝ) • (Bᵀ * B)).PosSemidef := by
    have hb : (Bᵀ * B).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self B
    exact hb.smul (by norm_num)
  exact ⟨hblock ▸ hS, W, B, hW, hz, hCov, hblock⟩

private theorem raw_gram_moments_of_five (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (hw : w ⬝ᵥ w = 1)
    (h : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hfive : (G * Gᵀ) *ᵥ w = (5 : ℝ) • w) :
    let a := fourCoefficients (fun i j k l => exteriorDefect G w (axis i) (axis j) (axis k) (axis l))
    let S := (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - wedgeOperator a
    S.PosSemidef ∧ (Gᵀ * G).rank = 1 + S.rank ∧
      ((Gᵀ * G) * (Gᵀ * G)).trace = 25 + (S * S).trace := by
  dsimp only
  obtain ⟨hS, W, B, hW, hz, hGB, hblock⟩ := raw_gram_block_data_of_five G w hw h hfive
  refine ⟨hS, ?_⟩
  rw [← hblock]
  exact rectangular_gram_moments G W B hW hz hGB

private theorem shifted_wedge (a : Fin 5 → ℝ)
    (hS : ((2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) -
      wedgeOperator a).PosSemidef) :
    let q := Real.sqrt (∑ i, a i ^ 2)
    let S := (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - wedgeOperator a
    q ≤ 2 ∧ S.rank = (if q = 2 then 7 else 10) ∧ (S * S).trace = 40 + 6 * q^2 := by
  dsimp only
  let Q := wedgeOperator a
  let q := Real.sqrt (∑ i, a i ^ 2)
  let S := (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - Q
  change q ≤ 2 ∧ S.rank = (if q = 2 then 7 else 10) ∧ (S * S).trace = 40 + 6 * q^2
  have hsq : q^2 = ∑ i, a i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (a i))
  have htr : (S * S).trace = 40 + 6 * q^2 := by
    have h0 : Q.trace = 0 := wedgeOperator_trace a
    have h2 : (Q * Q).trace = 6 * q^2 := by
      rw [hsq]
      exact wedgeOperator_sq_trace a
    simp [S, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.trace_smul, h0, h2]
    ring
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  by_cases hz : q = 0
  · have hQ : Q = 0 := wedgeOperator_eq_zero_of_sum_sq_eq_zero (by rw [← hsq, hz, zero_pow]; norm_num)
    refine ⟨by norm_num [hz], ?_, htr⟩
    rw [show S = (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) by simp [S, hQ],
      Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (by norm_num : (2 : ℝ) ≠ 0))]
    simp [hz]
  have hq : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hz)
  let hHerm := wedgeOperator_isHermitian a
  let U := hHerm.eigenvectorUnitary
  let vals := hHerm.eigenvalues
  let f := Unitary.conjStarAlgAut ℝ (Matrix (Fin 10) (Fin 10) ℝ) (star U)
  obtain ⟨hvals, hthree, _⟩ := wedgeOperator_signed_spectrum a hq hsq
  have hdQ : f Q = diagonal vals := by
    simpa [f, Q, U, vals] using hHerm.conjStarAlgAut_star_eigenvectorUnitary
  have hdS : f S = diagonal (fun i => 2 - vals i) := by
    rw [show S = (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - Q by rfl,
      map_sub, map_smul, map_one, hdQ, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
      ← Matrix.diagonal_sub]
    have hs : (2 : ℝ) • (fun _ : Fin 10 => (1 : ℝ)) = fun _ => 2 := by
      funext i
      simp
    rw [hs]
  have hPos : (f S).PosSemidef := by
    simpa [f, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      hS.conjTranspose_mul_mul_same (U : Matrix (Fin 10) (Fin 10) ℝ)
  have hdNonneg (i : Fin 10) : 0 ≤ 2 - vals i :=
    Matrix.posSemidef_diagonal_iff.mp (hdS ▸ hPos) i
  have hthree' : (Finset.univ.filter (fun i => vals i = q)).card = 3 := hthree
  have hmem := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i => vals i = q)).card)
  obtain ⟨i, hi⟩ := hmem
  have hcv : vals i = q := (Finset.mem_filter.mp hi).2
  have hq2 : q ≤ 2 := by linarith only [hdNonneg i, hcv]
  refine ⟨hq2, ?_, htr⟩
  have hRank : (f S).rank = S.rank := by
    change (Unitary.conjStarAlgAut ℝ _ (star U) S).rank = S.rank
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
    simp [-isUnit_iff_ne_zero, -Unitary.coe_star]
  rw [← hRank, hdS, Matrix.rank_diagonal]
  by_cases he : q = 2
  · have hr : Fintype.card {i // 2 - vals i = 0} = 3 := by
      rw [Fintype.card_subtype]
      have hp (i : Fin 10) : (2 - vals i = 0) ↔ vals i = q := by
        rw [he]
        exact sub_eq_zero.trans eq_comm
      exact (congrArg Finset.card (Finset.filter_congr (fun i _ => hp i))).trans hthree'
    rw [Fintype.card_subtype_compl (fun i => 2 - vals i = 0), hr]
    simp [he]
  · have hn (i : Fin 10) : 2 - vals i ≠ 0 := by
      rcases hvals i with hi | hi | hi
      · norm_num [vals, hi]
      · rw [show vals i = q from hi]
        exact sub_ne_zero.mpr (Ne.symm he)
      · rw [show vals i = -q from hi]
        linarith only [hq]
    have heq : Fintype.card {i // 2 - vals i ≠ 0} = 10 := by
      rw [Fintype.card_subtype]
      simp [hn]
    simp [he, heq]

private theorem unit_output_anchor_of_ordered_gram
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (v : Fin 5 × Fin 5 → ℝ)
    (hv : v ⬝ᵥ v = 1) (hEigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v) :
    ∃ w : ρ → ℝ, w ⬝ᵥ w = 1 ∧ (G * Gᵀ) *ᵥ w = (5 : ℝ) • w := by
  let u := G *ᵥ v
  have hnorm : u ⬝ᵥ u = 5 := by
    dsimp only [u]
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hEigen]
    simp [hv]
  have he : (G * Gᵀ) *ᵥ u = (5 : ℝ) • u := by
    dsimp only [u]
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec v Gᵀ G, hEigen, Matrix.mulVec_smul]
  let c := (Real.sqrt 5)⁻¹
  have hc : c^2 * 5 = 1 := by
    rw [show c = (Real.sqrt 5)⁻¹ by rfl, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  refine ⟨c • u, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hnorm]
    nlinarith only [hc]
  · rw [Matrix.mulVec_smul, he, smul_comm]

/-- For a real five-by-five norm composition, a unit eigenvector of the raw
ordered Gram at eigenvalue five forces rank eight or eleven and the stated
squared trace. -/
theorem ordered_gram_anchored_rank_and_trace
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (v : Fin 5 × Fin 5 → ℝ)
    (hv : v ⬝ᵥ v = 1) (hEigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    :
    let productExpectation := fun A : Matrix ρ (Fin 5 × Fin 5) ℝ => fun x y =>
      let z := A *ᵥ productVector x y
      z ⬝ᵥ z
    (∀ x y : Fin 5 → ℝ, productExpectation G x y = (x ⬝ᵥ x) * (y ⬝ᵥ y)) →
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 2 ∧
      (Gᵀ * G).rank = (if q = 2 then 8 else 11) ∧
      ((Gᵀ * G) * (Gᵀ * G)).trace = 65 + 6 * q^2 := by
  dsimp only
  intro h
  obtain ⟨w, hw, hCov⟩ := unit_output_anchor_of_ordered_gram G v hv hEigen
  let a := fourCoefficients
    (fun i j k l => exteriorDefect G w (axis i) (axis j) (axis k) (axis l))
  let S := (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - wedgeOperator a
  have hm := raw_gram_moments_of_five G w hw h hCov
  change S.PosSemidef ∧ (Gᵀ * G).rank = 1 + S.rank ∧ _ at hm
  obtain ⟨hP, hR, hT⟩ := hm
  obtain ⟨hq, hSR, hST⟩ := shifted_wedge a hP
  let q := Real.sqrt (∑ i, a i ^ 2)
  refine ⟨q, Real.sqrt_nonneg _, hq, ?_, ?_⟩
  · change S.rank = (if q = 2 then 7 else 10) at hSR
    rw [hR, hSR]
    split <;> rfl
  · change (S * S).trace = 40 + 6 * q^2 at hST
    rw [hT]
    change 25 + (S * S).trace = 65 + 6 * q^2
    rw [hST]
    ring

#print axioms ordered_gram_anchored_rank_and_trace

private abbrev InputCoordinates := Fin 5 → ℝ

private theorem residual_smul_left (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (r : ℝ) (x y : InputCoordinates) :
    residual G w (r • x) y = r • residual G w x y := by
  have h (u v : InputCoordinates) :
      productVector (r • u) v = r • productVector u v := by
    funext ij
    simp [productVector, mul_assoc]
  simp only [residual, alignedProduct, Matrix.mulVec_smul, h, smul_dotProduct,
    smul_sub, smul_smul, smul_eq_mul]

private theorem residual_smul_right (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (r : ℝ) (x y : InputCoordinates) :
    residual G w x (r • y) = r • residual G w x y := by
  have h (u v : InputCoordinates) :
      productVector u (r • v) = r • productVector u v := by
    funext ij
    simp [productVector]
    ring
  simp only [residual, alignedProduct, Matrix.mulVec_smul, h, dotProduct_smul,
    smul_sub, smul_smul, smul_eq_mul]

private theorem defect_smul_first (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (r : ℝ) (a b c d : InputCoordinates) :
    exteriorDefect G w (r • a) b c d = r * exteriorDefect G w a b c d := by
  simp only [exteriorDefect, residual_smul_left, smul_dotProduct, smul_eq_mul]
  ring

private theorem defect_smul_second (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ)
    (r : ℝ) (a b c d : InputCoordinates) :
    exteriorDefect G w a (r • b) c d = r * exteriorDefect G w a b c d := by
  simp only [exteriorDefect, residual_smul_right, smul_dotProduct, smul_eq_mul]
  ring

private def defectMultilinear (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ) :
    MultilinearMap ℝ (fun _ : Fin 4 => InputCoordinates) ℝ where
  toFun m := exteriorDefect G w (m 0) (m 1) (m 2) (m 3)
  map_update_add' := by
    intro _ m i x y
    classical
    have h₃ (a b c c' d : InputCoordinates) :
        exteriorDefect G w a b (c + c') d =
          exteriorDefect G w a b c d + exteriorDefect G w a b c' d := by
      rw [defect_pair_exchange G w a b (c+c') d, defect_add_first,
        ← defect_pair_exchange G w a b c d, ← defect_pair_exchange G w a b c' d]
    have h₄ (a b c d d' : InputCoordinates) :
        exteriorDefect G w a b c (d + d') =
          exteriorDefect G w a b c d + exteriorDefect G w a b c d' := by
      rw [defect_pair_exchange G w a b c (d+d'), defect_add_second,
        ← defect_pair_exchange G w a b c d, ← defect_pair_exchange G w a b c d']
    fin_cases i <;> simp [Function.update, Fin.ext_iff]
    · exact defect_add_first G w ..
    · exact defect_add_second G w ..
    · exact h₃ ..
    · exact h₄ ..
  map_update_smul' := by
    intro _ m i r x
    classical
    have h₃ (a b c d : InputCoordinates) :
        exteriorDefect G w a b (r • c) d = r * exteriorDefect G w a b c d := by
      rw [defect_pair_exchange G w a b (r • c) d, defect_smul_first,
        ← defect_pair_exchange G w a b c d]
    have h₄ (a b c d : InputCoordinates) :
        exteriorDefect G w a b c (r • d) = r * exteriorDefect G w a b c d := by
      rw [defect_pair_exchange G w a b c (r • d), defect_smul_second,
        ← defect_pair_exchange G w a b c d]
    fin_cases i <;> simp [Function.update, Fin.ext_iff]
    · exact defect_smul_first G w ..
    · exact defect_smul_second G w ..
    · exact h₃ ..
    · exact h₄ ..

set_option maxHeartbeats 1000000 in
private def defectAlternating
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ) (hw : w ⬝ᵥ w = 1)
    (h : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hfive : (G * Gᵀ) *ᵥ w = (5 : ℝ) • w) :
    InputCoordinates [⋀^Fin 4]→ₗ[ℝ] ℝ where
  toMultilinearMap := defectMultilinear G w
  map_eq_zero_of_eq' := by
    intro m i j he hne
    let Q := exteriorDefect G w
    have s (a b c d : InputCoordinates) :=
      exterior_defect_alternates_of_covariance_five G w hw h hfive a b c d
    have h01 (a c d : InputCoordinates) : Q a a c d = 0 := by
      have h' : Q a a c d = -Q a a c d := (s a a c d).1
      linarith only [h']
    have h12 (a b d : InputCoordinates) : Q a b b d = 0 := by
      have h' : Q a b b d = -Q a b b d := (s a b b d).2.1
      linarith only [h']
    have h23 (a b c : InputCoordinates) : Q a b c c = 0 := by
      have h' : Q a b c c = -Q a b c c := (s a b c c).2.2
      linarith only [h']
    have h02 (a b d : InputCoordinates) : Q a b a d = 0 := by
      have h' : Q a a b d = -Q a b a d := (s a b a d).2.1
      rw [h01] at h'
      linarith only [h']
    have h03 (a b c : InputCoordinates) : Q a b c a = 0 := by
      have h' : Q a b a c = -Q a b c a := (s a b c a).2.2
      rw [h02] at h'
      linarith only [h']
    have h13 (a b c : InputCoordinates) : Q a b c b = 0 := by
      have h' : Q a b b c = -Q a b c b := (s a b c b).2.2
      rw [h12] at h'
      linarith only [h']
    change Q (m 0) (m 1) (m 2) (m 3) = 0
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    all_goals
      first | exact (hne rfl).elim
            | rw [he]; solve | exact h01 .. | exact h02 .. | exact h03 .. |
                exact h12 .. | exact h13 .. | exact h23 ..

private theorem aligned_gram_pairing
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ) (hw : w ⬝ᵥ w = 1)
    (h : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hfive : (G * Gᵀ) *ᵥ w = (5 : ℝ) • w)
    (a b c d : InputCoordinates) :
    alignedProduct G w a b ⬝ᵥ alignedProduct G w c d =
      (a ⬝ᵥ b) * (c ⬝ᵥ d) + (a ⬝ᵥ c) * (b ⬝ᵥ d) -
      (a ⬝ᵥ d) * (b ⬝ᵥ c) - exteriorDefect G w a b c d / 2 := by
  obtain ⟨_, hperp, _, _⟩ := alternating_residual_of_covariance_five G w hw h hfive
  have hsplit (x y : InputCoordinates) :
      alignedProduct G w x y = residual G w x y + (x ⬝ᵥ y) • w := by
    exact (sub_add_cancel (alignedProduct G w x y) ((x ⬝ᵥ y) • w)).symm
  have hperp' (x y : InputCoordinates) : residual G w x y ⬝ᵥ w = 0 := by
    rw [dotProduct_comm, hperp]
  rw [hsplit a b, hsplit c d]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hperp, hperp', hw, mul_one, mul_zero, add_zero, zero_add, exteriorDefect]
  ring
private theorem omitted_indices (T : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) :
    (fun i : Fin 5 => (-1 : ℝ) ^ (i : ℕ) *
      T (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) (i.succAbove 3)) =
    ![T 1 2 3 4, -T 0 2 3 4, T 0 1 3 4, -T 0 1 2 4, T 0 1 2 3] := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · change (-1 : ℝ) ^ (0 : ℕ) * T 1 2 3 4 = T 1 2 3 4
    norm_num
  · change (-1 : ℝ) ^ (1 : ℕ) * T 0 2 3 4 = -T 0 2 3 4
    norm_num
  · change (-1 : ℝ) ^ (2 : ℕ) * T 0 1 3 4 = T 0 1 3 4
    norm_num
  · change (-1 : ℝ) ^ (3 : ℕ) * T 0 1 2 4 = -T 0 1 2 4
    norm_num
  · change (-1 : ℝ) ^ (4 : ℕ) * T 0 1 2 3 = T 0 1 2 3
    norm_num

private noncomputable def defectNormal
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ) (hw : w ⬝ᵥ w = 1)
    (h : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hfive : (G * Gᵀ) *ᵥ w = (5 : ℝ) • w) : InputCoordinates :=
  fun i => (-1 : ℝ) ^ (i : ℕ) *
    defectAlternating G w hw h hfive (fun j => (Pi.basisFun ℝ (Fin 5)) (i.succAbove j))

private theorem defect_normal_has_squared_norm_four
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (w : ρ → ℝ) (hw : w ⬝ᵥ w = 1)
    (h : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hfive : (G * Gᵀ) *ᵥ w = (5 : ℝ) • w)
    (hpurity : ((Gᵀ * G) * (Gᵀ * G)).trace = 89) :
    defectNormal G w hw h hfive ⬝ᵥ defectNormal G w hw h hfive = 4 := by
  let a := fourCoefficients (fun i j k l => exteriorDefect G w (axis i) (axis j) (axis k) (axis l))
  have hn : defectNormal G w hw h hfive = ![a 4, -a 3, a 2, -a 1, a 0] := by
    have hnormal (i : Fin 5) :
        defectNormal G w hw h hfive i =
          (-1 : ℝ) ^ (i : ℕ) * exteriorDefect G w
            (axis (i.succAbove 0)) (axis (i.succAbove 1)) (axis (i.succAbove 2)) (axis (i.succAbove 3)) := by
      unfold defectNormal
      change (-1 : ℝ) ^ (i : ℕ) * exteriorDefect G w
        (Pi.basisFun ℝ (Fin 5) (i.succAbove 0)) (Pi.basisFun ℝ (Fin 5) (i.succAbove 1))
        (Pi.basisFun ℝ (Fin 5) (i.succAbove 2)) (Pi.basisFun ℝ (Fin 5) (i.succAbove 3)) = _
      simp only [Pi.basisFun_apply, axis]
    have hz := omitted_indices (fun i j k l =>
      exteriorDefect G w (axis i) (axis j) (axis k) (axis l))
    funext i
    rw [hnormal, congrFun hz i]
    rfl
  have hentry : defectNormal G w hw h hfive ⬝ᵥ defectNormal G w hw h hfive =
      ∑ i, a i ^ 2 := by
    rw [hn]
    simp [dotProduct, Fin.sum_univ_succ]
    ring
  rw [hentry]
  let S := (2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - wedgeOperator a
  obtain ⟨hP, _, hT⟩ := raw_gram_moments_of_five G w hw h hfive
  change S.PosSemidef at hP
  change ((Gᵀ * G) * (Gᵀ * G)).trace = 25 + (S * S).trace at hT
  obtain ⟨_, _, hST⟩ := shifted_wedge a hP
  change (S * S).trace = 40 + 6 * (Real.sqrt (∑ i, a i ^ 2))^2 at hST
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hST
  linarith only [hpurity, hT, hST]

/-- At raw purity 89, an ordered eigenvalue-five anchor yields an orthogonal alignment
and an alternating description of the full Gram pairing with squared normal length four. -/
theorem ordered_gram_anchored_alternating_pairing
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (v : Fin 5 × Fin 5 → ℝ)
    (hv : v ⬝ᵥ v = 1) (heigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (hflat : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hpurity : ((Gᵀ * G) * (Gᵀ * G)).trace = 89) :
    ∃ (M : Matrix (Fin 5) (Fin 5) ℝ) (φ : (Fin 5 → ℝ) [⋀^Fin 4]→ₗ[ℝ] ℝ),
      Mᵀ * M = 1 ∧
      (let n : Fin 5 → ℝ := fun i => (-1 : ℝ) ^ (i : ℕ) *
        φ (fun j => (Pi.basisFun ℝ (Fin 5)) (i.succAbove j))
       n ⬝ᵥ n = 4) ∧
      ∀ a b c d : Fin 5 → ℝ,
        productVector (M *ᵥ a) b ⬝ᵥ ((Gᵀ * G) *ᵥ productVector (M *ᵥ c) d) =
          (a ⬝ᵥ b) * (c ⬝ᵥ d) + (a ⬝ᵥ c) * (b ⬝ᵥ d) -
            (a ⬝ᵥ d) * (b ⬝ᵥ c) - φ ![a, b, c, d] / 2 := by
  obtain ⟨w, hw, hcov⟩ := unit_output_anchor_of_ordered_gram G v hv heigen
  refine ⟨scalarSlice G w, defectAlternating G w hw hflat hcov,
    orthogonal_slice_of_covariance_five G w hw hflat hcov,
    defect_normal_has_squared_norm_four G w hw hflat hcov hpurity, ?_⟩
  intro a b c d
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
  exact aligned_gram_pairing G w hw hflat hcov a b c d

/-- A unit Gram eigenvector at five gives an orthogonal first-input alignment
whose full Gram pairing is the universal pairing minus half a four-form. -/
theorem ordered_gram_anchored_aligned_pairing
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (v : Fin 5 × Fin 5 → ℝ)
    (hv : v ⬝ᵥ v = 1) (heigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (hflat : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    ∃ (M : Matrix (Fin 5) (Fin 5) ℝ) (φ : (Fin 5 → ℝ) [⋀^Fin 4]→ₗ[ℝ] ℝ),
      Mᵀ * M = 1 ∧
      ∀ a b c d : Fin 5 → ℝ,
        productVector (M *ᵥ a) b ⬝ᵥ ((Gᵀ * G) *ᵥ productVector (M *ᵥ c) d) =
          (a ⬝ᵥ b) * (c ⬝ᵥ d) + (a ⬝ᵥ c) * (b ⬝ᵥ d) -
            (a ⬝ᵥ d) * (b ⬝ᵥ c) - φ ![a, b, c, d] / 2 := by
  obtain ⟨w, hw, hcov⟩ := unit_output_anchor_of_ordered_gram G v hv heigen
  refine ⟨scalarSlice G w, defectAlternating G w hw hflat hcov,
    orthogonal_slice_of_covariance_five G w hw hflat hcov, ?_⟩
  intro a b c d
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
  exact aligned_gram_pairing G w hw hflat hcov a b c d

/-- A unit eigenvector at five and real product flatness give an eleven-column
factor with the same output covariance. Its domain Gram splits off the anchor
and a shifted Hermitian wedge block with the signed multiplicities. -/
theorem ordered_gram_anchored_blocks
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (v : Fin 5 × Fin 5 → ℝ)
    (hv : v ⬝ᵥ v = 1) (hEigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (h : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    ∃ (q : ℝ) (Q : Matrix (Fin 10) (Fin 10) ℝ) (hQ : Q.IsHermitian),
      0 ≤ q ∧ q ≤ 2 ∧
      (∀ i, hQ.eigenvalues i = 0 ∨ hQ.eigenvalues i = q ∨ hQ.eigenvalues i = -q) ∧
      (0 < q → (Finset.univ.filter (fun i => hQ.eigenvalues i = q)).card = 3 ∧
        (Finset.univ.filter (fun i => hQ.eigenvalues i = -q)).card = 3) ∧
      (∃ (M : Matrix (Fin 5) (Fin 5) ℝ) (w : ρ → ℝ), Mᵀ * M = 1 ∧ w ⬝ᵥ w = 1 ∧
        ∀ x y, G *ᵥ productVector (M *ᵥ x) y + G *ᵥ productVector (M *ᵥ y) x =
          (2 * (x ⬝ᵥ y)) • w) ∧
      ∃ A : Matrix ρ (Unit ⊕ Fin 10) ℝ, A * Aᵀ = G * Gᵀ ∧
        Aᵀ * A = fromBlocks ((5 : ℝ) • (1 : Matrix Unit Unit ℝ)) 0 0
          ((2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) - Q) := by
  obtain ⟨w, hw, hCov⟩ := unit_output_anchor_of_ordered_gram G v hv hEigen
  obtain ⟨hS, W, B, hW, hz, hGB, hblock⟩ := raw_gram_block_data_of_five G w hw h hCov
  obtain ⟨A, hAA, hAtA⟩ := rectangular_gram_blocks G W B hW hz hGB
  rw [hblock] at hAtA
  let a := fourCoefficients
    (fun i j k l => exteriorDefect G w (axis i) (axis j) (axis k) (axis l))
  let q := Real.sqrt (∑ i, a i ^ 2)
  have hsq : q ^ 2 = ∑ i, a i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (a i))
  refine ⟨q, wedgeOperator a, wedgeOperator_isHermitian a, Real.sqrt_nonneg _,
    (shifted_wedge a hS).1, ?_, ?_, ?_, A, hAA, hAtA⟩
  · exact AnchoredSignedSpectrum.eigenvalue_eq_zero_or_signed _ (hsq.symm ▸ wedgeOperator_cubic a)
  · intro hq
    exact (wedgeOperator_signed_spectrum a hq hsq).2

  · refine ⟨scalarSlice G w, w, orthogonal_slice_of_covariance_five G w hw h hCov, hw, ?_⟩
    intro x y
    have hr := (alternating_residual_of_covariance_five G w hw h hCov).2.2.2 x y
    change alignedProduct G w x y + alignedProduct G w y x = _
    rw [two_mul, add_smul, ← sub_eq_zero]
    have hsum := eq_neg_iff_add_eq_zero.mp hr
    rw [residual, residual, dotProduct_comm y x] at hsum
    rw [← hsum]
    abel

end D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram
