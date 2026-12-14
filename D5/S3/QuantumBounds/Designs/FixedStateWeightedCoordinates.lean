/- GID: D5/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/FixedStateWeightedCoordinates
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Weighted real coordinates and Hermitian lifts for a fixed density state. -/

import D5.S3.Quantum.Divergence.QuantumRelativeEntropyDefectComposition
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.Prod

/-! Weighted coordinates split the fixed-state pairing into a diagonal hyperplane
and one real two-plane for each unordered pair of positive total weight. -/

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder RealInnerProductSpace InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuantumBounds.Designs.FixedStateObservableGram

open D5.S3.Quantum.Divergence.QuantumRelativeEntropyDefectComposition (DensityState)

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Ordinary matrix underlying the density state. -/
def densityMatrix (ρ : DensityState d) : Matrix d d ℂ :=
  CStarMatrix.ofMatrixStarAlgEquiv.symm ρ.1

/-- Trace centering at one fixed density state. -/
def centered (ρ : DensityState d) (A : Matrix d d ℂ) : Matrix d d ℂ :=
  A - (densityMatrix ρ * A).trace • (1 : Matrix d d ℂ)

/-- The complex trace pairing whose real and imaginary parts define the Gram forms. -/
def pairing (ρ : DensityState d) (A B : Matrix d d ℂ) : ℂ :=
  (densityMatrix ρ * (centered ρ A * centered ρ B)).trace

/-- The covariance matrix of a family at the fixed state. -/
def covariance {ι : Type*} (ρ : DensityState d) (A : ι → Matrix d d ℂ) : Matrix ι ι ℝ :=
  fun i j => (pairing ρ (A i) (A j)).re

/-- The alternating matrix of a family at the fixed state. -/
def alternating {ι : Type*} (ρ : DensityState d) (A : ι → Matrix d d ℂ) : Matrix ι ι ℝ :=
  fun i j => (pairing ρ (A i) (A j)).im

end D5.S3.QuantumBounds.Designs.FixedStateObservableGram

namespace D5.S3.QuantumBounds.Designs.FixedStateWeightedCoordinates

open FixedStateObservableGram
open D5.S3.Quantum.Divergence.QuantumRelativeEntropyDefectComposition (DensityState)

variable {d : Type*} [Fintype d] [LinearOrder d]

/-- Indices of positive diagonal weight. -/
abbrev Support (p : d → ℝ) := {i // 0 < p i}

private abbrev OrderedPair (d : Type*) [LT d] := {ij : d × d // ij.1 < ij.2}

/-- Unordered pairs of distinct indices represented in increasing order. -/
abbrev LivePair (p : d → ℝ) := {ij : OrderedPair d // 0 < p ij.1.1 + p ij.1.2}

noncomputable instance (p : d → ℝ) : Fintype (Support p) := by
  classical
  exact inferInstanceAs (Fintype {i // 0 < p i})

noncomputable instance (p : d → ℝ) : Fintype (LivePair p) := by
  classical
  exact inferInstanceAs (Fintype {ij : OrderedPair d // 0 < p ij.1.1 + p ij.1.2})

/-- The linear functional with coefficient vector given by the square roots of the weights. -/
def diagonalMean (p : d → ℝ) : EuclideanSpace ℝ (Support p) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Support p, Real.sqrt (p i.1) * x i
  map_add' x y := by
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- Diagonal mean-zero coordinates and the two real coordinates on each live pair. -/
abbrev Coordinates (p : d → ℝ) :=
  (diagonalMean p).ker × EuclideanSpace ℝ (LivePair p) × EuclideanSpace ℝ (LivePair p)

omit [LinearOrder d] in
private theorem sum_supported (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (f : d → ℝ) :
    (∑ i : Support p, p i.1 * f i.1) = ∑ i, p i * f i := by
  classical
  change (∑ i : {i // 0 < p i}, p i.1 * f i.1) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < p i) (fun i => p i * f i)]
  suffices (∑ i : {i // ¬0 < p i}, p i.1 * f i.1) = 0 by rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro i _
  rw [le_antisymm (le_of_not_gt i.2) (hp i.1), zero_mul]

private def mean (p : d → ℝ) (A : Matrix d d ℂ) : ℝ :=
  ∑ i, p i * (A i i).re

/-- A diagonal probability vector as a density state. -/
def diagonalState (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) : DensityState d := by
  let D : Matrix d d ℂ := diagonal fun i => (p i : ℂ)
  have hD : D.PosSemidef := PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hp i)
  refine ⟨CStarMatrix.ofMatrixStarAlgEquiv D, map_nonneg _ hD.nonneg, ?_⟩
  change D.trace = 1
  simpa only [D, trace_diagonal, Complex.ofReal_sum, Complex.ofReal_one] using
    congrArg Complex.ofReal ht

/-- The diagonal density matrix has rank equal to the number of positive weights. -/
theorem diagonal_support_rank (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    (densityMatrix (diagonalState p hp ht)).rank = Fintype.card (Support p) := by
  classical
  change (diagonal fun i => (p i : ℂ)).rank = _
  rw [rank_diagonal]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight fun i => by
    rw [Complex.ofReal_ne_zero]
    exact ne_comm.trans (lt_iff_le_and_ne.trans (and_iff_right (hp i))).symm

private theorem expected_diagonal (p : d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (A : Matrix d d ℂ) :
    (densityMatrix (diagonalState p hp ht) * A).trace = ∑ i, (p i : ℂ) * A i i := by
  change (diagonal (fun i => (p i : ℂ)) * A).trace = _
  simp [Matrix.trace, Matrix.diag]

private theorem expected_eq_mean (p : d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    (densityMatrix (diagonalState p hp ht) * A).trace = (mean p A : ℂ) := by
  rw [expected_diagonal, mean, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (A i i).im = 0 := by
    have h := congrArg Complex.im (hA.apply i i)
    change ((starRingEnd ℂ) (A i i)).im = _ at h
    rw [Complex.conj_im] at h
    linarith
  have hr : A i i = ((A i i).re : ℂ) := Complex.ext (by simp) (by simpa using hi)
  rw [Complex.ofReal_mul, ← hr]

/-- The real-linear coordinate map on self-adjoint matrices. -/
def coordinates (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    selfAdjoint.submodule ℝ (Matrix d d ℂ) →ₗ[ℝ] Coordinates p where
  toFun A := (
    ⟨WithLp.toLp 2 (fun i : Support p => Real.sqrt (p i.1) *
      ((A.1 i.1 i.1).re - mean p A.1)), by
        change (∑ i : Support p, Real.sqrt (p i.1) *
          (Real.sqrt (p i.1) * ((A.1 i.1 i.1).re - mean p A.1))) = 0
        rw [show (∑ i : Support p, Real.sqrt (p i.1) *
          (Real.sqrt (p i.1) * ((A.1 i.1 i.1).re - mean p A.1))) =
            ∑ i : Support p, p i.1 * ((A.1 i.1 i.1).re - mean p A.1) by
          apply Finset.sum_congr rfl
          intro i _
          rw [← mul_assoc, Real.mul_self_sqrt (hp i.1)],
          sum_supported p hp (fun j => (A.1 j j).re - mean p A.1)]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ht, one_mul, mean, sub_self]⟩,
    WithLp.toLp 2 (fun ij : LivePair p => Real.sqrt (p ij.1.1.1 + p ij.1.1.2) *
      (A.1 ij.1.1.1 ij.1.1.2).re),
    WithLp.toLp 2 (fun ij : LivePair p => Real.sqrt (p ij.1.1.1 + p ij.1.1.2) *
      (A.1 ij.1.1.1 ij.1.1.2).im))
  map_add' A B := by
    have hmean : mean p (A.1 + B.1) = mean p A.1 + mean p B.1 := by
      simp [mean, mul_add, Finset.sum_add_distrib]
    apply Prod.ext
    · apply Subtype.ext
      apply (WithLp.ext_iff 2).2
      funext i
      change Real.sqrt (p i.1) * (((A.1 + B.1) i.1 i.1).re - mean p (A.1 + B.1)) =
        Real.sqrt (p i.1) * ((A.1 i.1 i.1).re - mean p A.1) +
          Real.sqrt (p i.1) * ((B.1 i.1 i.1).re - mean p B.1)
      simp only [Matrix.add_apply, Complex.add_re, hmean]
      ring
    · apply Prod.ext <;> apply (WithLp.ext_iff 2).2 <;> funext ij <;>
        simp [mul_add, Complex.add_re, Complex.add_im]
  map_smul' c A := by
    have hmean : mean p (c • A.1) = c * mean p A.1 := by
      simp [mean, Complex.real_smul, Finset.mul_sum, mul_left_comm]
    apply Prod.ext
    · apply Subtype.ext
      apply (WithLp.ext_iff 2).2
      funext i
      change Real.sqrt (p i.1) * (((c • A.1) i.1 i.1).re - mean p (c • A.1)) =
        c * (Real.sqrt (p i.1) * ((A.1 i.1 i.1).re - mean p A.1))
      simp only [Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hmean]
      ring
    · apply Prod.ext <;> apply (WithLp.ext_iff 2).2 <;> funext ij <;>
        simp [Complex.real_smul, Complex.mul_re, Complex.mul_im, mul_left_comm]

private def diagonalLift (p : d → ℝ) (x : Coordinates p) (i : d) : ℝ :=
  if hi : 0 < p i then (x.1 : EuclideanSpace ℝ (Support p)) ⟨i, hi⟩ / Real.sqrt (p i) else 0

private def upperLift (p : d → ℝ) (x : Coordinates p) (i j : d) (hij : i < j) : ℂ :=
  if h : 0 < p i + p j then
    let ij : LivePair p := ⟨⟨(i, j), hij⟩, h⟩
    ⟨x.2.1 ij / Real.sqrt (p i + p j), x.2.2 ij / Real.sqrt (p i + p j)⟩
  else 0

private def liftMatrix (p : d → ℝ) (x : Coordinates p) : Matrix d d ℂ :=
  fun i j => if i = j then (diagonalLift p x i : ℂ)
    else if hij : i < j then upperLift p x i j hij
    else if hji : j < i then star (upperLift p x j i hji) else 0

private theorem liftMatrix_hermitian (p : d → ℝ) (x : Coordinates p) :
    (liftMatrix p x).IsHermitian := by
  apply IsHermitian.ext_iff.mpr
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [liftMatrix, hij.ne, hij.ne', hij, not_lt_of_gt hij]
  · simp [liftMatrix]
  · simp [liftMatrix, hji.ne, hji.ne', hji, not_lt_of_gt hji]

private theorem mean_lift (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (x : Coordinates p) :
    mean p (liftMatrix p x) = 0 := by
  have hx : diagonalMean p x.1 = 0 := x.1.2
  rw [mean, ← sum_supported p hp]
  convert hx using 1
  apply Finset.sum_congr rfl
  intro i _
  have hs := Real.sqrt_pos.2 i.2
  simp only [liftMatrix, eq_self, ite_true, Complex.ofReal_re, diagonalLift, dite_eq_left i.2]
  calc
    p i.1 * (_ / Real.sqrt (p i.1)) =
        (Real.sqrt (p i.1) * Real.sqrt (p i.1)) * (_ / Real.sqrt (p i.1)) := by
      rw [Real.mul_self_sqrt (hp i.1)]
    _ = _ := by rw [mul_assoc, mul_div_cancel₀ _ hs.ne']

/-- Every coordinate vector lifts to an actual Hermitian matrix of mean zero. -/
theorem coordinates_surjective (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    Function.Surjective (coordinates p hp ht) := by
  intro x
  refine ⟨⟨liftMatrix p x, isHermitian_iff_isSelfAdjoint.mp (liftMatrix_hermitian p x)⟩, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    apply (WithLp.ext_iff 2).2
    funext i
    change Real.sqrt (p i.1) * ((liftMatrix p x i.1 i.1).re - mean p (liftMatrix p x)) = _
    simp only [liftMatrix, eq_self, ite_true, Complex.ofReal_re, diagonalLift, dite_eq_left i.2,
      mean_lift p hp, sub_zero]
    exact mul_div_cancel₀ _ (Real.sqrt_pos.2 i.2).ne'
  · apply Prod.ext <;> apply (WithLp.ext_iff 2).2 <;> funext ij
    · rcases ij with ⟨⟨⟨i, j⟩, hij⟩, h⟩
      change Real.sqrt (p i + p j) * (liftMatrix p x i j).re = _
      simp only [liftMatrix, ite_eq_right hij.ne, dite_eq_left hij, upperLift, dite_eq_left h]
      exact mul_div_cancel₀ _ (Real.sqrt_pos.2 h).ne'
    · rcases ij with ⟨⟨⟨i, j⟩, hij⟩, h⟩
      change Real.sqrt (p i + p j) * (liftMatrix p x i j).im = _
      simp only [liftMatrix, ite_eq_right hij.ne, dite_eq_left hij, upperLift, dite_eq_left h]
      exact mul_div_cancel₀ _ (Real.sqrt_pos.2 h).ne'

private theorem sum_ordered_parts {M : Type*} [AddCommMonoid M] (f : d × d → M) :
    (∑ a : d × d, f a) =
      (∑ i, f (i, i)) + ∑ ij : OrderedPair d, (f ij.1 + f ij.1.swap) := by
  classical
  let e : d ⊕ OrderedPair d ⊕ OrderedPair d ≃ d × d :=
    { toFun := fun a => match a with
        | .inl i => (i, i)
        | .inr (.inl ij) => ij.1
        | .inr (.inr ij) => ij.1.swap
      invFun := fun ij => if hij : ij.1 < ij.2 then .inr (.inl ⟨ij, hij⟩)
        else if hji : ij.2 < ij.1 then .inr (.inr ⟨ij.swap, hji⟩) else .inl ij.1
      left_inv := by
        rintro (i | ij | ij)
        · simp
        · simp [ij.2]
        · simp [ij.2, not_lt_of_gt ij.2]
      right_inv := by
        rintro ⟨i, j⟩
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h]
        · simp
        · simp [h, not_lt_of_gt h] }
  rw [← e.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

private theorem centered_diagonal_entry (p : d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) {A : Matrix d d ℂ} (hA : A.IsHermitian) (i j : d) :
    centered (diagonalState p hp ht) A i j =
      if i = j then (((A i i).re - mean p A : ℝ) : ℂ) else A i j := by
  have hr : A i i = ((A i i).re : ℂ) := by
    apply Complex.ext (by simp)
    have h := congrArg Complex.im (hA.apply i i)
    change ((starRingEnd ℂ) (A i i)).im = _ at h
    rw [Complex.conj_im] at h
    simp only [Complex.ofReal_im]
    linarith
  by_cases hij : i = j
  · subst j
    simp only [centered, expected_eq_mean p hp ht hA, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, eq_self, ite_true, smul_eq_mul, mul_one, Complex.ofReal_sub]
    exact congrArg (fun z => z - (mean p A : ℂ)) hr
  · simp [centered, hij]

/-- The real part is the Euclidean dot product. The imaginary part is the sum of
oriented areas on the live pairs, each scaled by the signed spectral weight. -/
theorem pairing_coordinates (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (A B : selfAdjoint.submodule ℝ (Matrix d d ℂ)) :
    let x := coordinates p hp ht A
    let y := coordinates p hp ht B
    let z := pairing (diagonalState p hp ht) A.1 B.1
    z.re = ⟪x.1, y.1⟫_ℝ + ⟪x.2.1, y.2.1⟫_ℝ + ⟪x.2.2, y.2.2⟫_ℝ ∧
      z.im = ∑ ij : LivePair p,
        ((p ij.1.1.2 - p ij.1.1.1) / (p ij.1.1.1 + p ij.1.1.2)) *
          (x.2.1 ij * y.2.2 ij - x.2.2 ij * y.2.1 ij) := by
  classical
  let ρ := diagonalState p hp ht
  have hA : A.1.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
  have hB : B.1.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr B.2
  let f : d × d → ℂ := fun ij =>
    (p ij.1 : ℂ) * (centered ρ A.1 ij.1 ij.2 * centered ρ B.1 ij.2 ij.1)
  have hsum : pairing ρ A.1 B.1 = ∑ ij : d × d, f ij := by
    rw [pairing, expected_diagonal]
    simp only [f, Matrix.mul_apply, Finset.mul_sum, Fintype.sum_prod_type]
  have hdiag (i : d) : f (i, i) =
      ((p i * (((A.1 i i).re - mean p A.1) * ((B.1 i i).re - mean p B.1)) : ℝ) : ℂ) := by
    simp [f, ρ, centered_diagonal_entry p hp ht hA, centered_diagonal_entry p hp ht hB]
  have hoff (ij : OrderedPair d) :
      f ij.1 + f ij.1.swap =
        (p ij.1.1 : ℂ) * (A.1 ij.1.1 ij.1.2 * star (B.1 ij.1.1 ij.1.2)) +
        (p ij.1.2 : ℂ) * (star (A.1 ij.1.1 ij.1.2) * B.1 ij.1.1 ij.1.2) := by
    simp only [f, ρ, centered_diagonal_entry p hp ht hA, centered_diagonal_entry p hp ht hB,
      Prod.fst_swap, Prod.snd_swap, ite_eq_right ij.2.ne, ite_eq_right ij.2.ne']
    rw [← hA.apply ij.1.2 ij.1.1, ← hB.apply ij.1.2 ij.1.1]
  have hlive : (∑ ij : OrderedPair d, (f ij.1 + f ij.1.swap)) =
      ∑ ij : LivePair p, (f ij.1.1 + f ij.1.1.swap) := by
    change _ = ∑ ij : {ij : OrderedPair d // 0 < p ij.1.1 + p ij.1.2}, _
    rw [← Fintype.sum_subtype_add_sum_subtype (fun ij : OrderedPair d => 0 < p ij.1.1 + p ij.1.2)
      (fun ij => f ij.1 + f ij.1.swap)]
    suffices (∑ ij : {ij : OrderedPair d // ¬0 < p ij.1.1 + p ij.1.2},
      (f ij.1.1 + f ij.1.1.swap)) = 0 by rw [this, add_zero]
    apply Finset.sum_eq_zero
    intro ij _
    have h := le_of_not_gt ij.2
    have hi := hp ij.1.1.1
    have hj := hp ij.1.1.2
    rw [hoff, show p ij.1.1.1 = 0 by linarith, show p ij.1.1.2 = 0 by linarith]
    simp
  change _ ∧ _
  rw [hsum, sum_ordered_parts, hlive]
  simp_rw [hdiag, hoff]
  constructor
  · simp only [Complex.add_re, Complex.re_sum, Complex.ofReal_re, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Submodule.coe_inner]
    rw [← sum_supported p hp]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      change _ = (Real.sqrt (p i.1) * _) * (Real.sqrt (p i.1) * _)
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (hp i.1), mul_comm
        ((B.1 i.1 i.1).re - mean p B.1)]
    · apply Finset.sum_congr rfl
      intro ij _
      have hn := add_nonneg (hp ij.1.1.1) (hp ij.1.1.2)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
      change _ = (Real.sqrt (p ij.1.1.1 + p ij.1.1.2) * _) *
        (Real.sqrt (p ij.1.1.1 + p ij.1.1.2) * _) +
          (Real.sqrt (p ij.1.1.1 + p ij.1.1.2) * _) *
          (Real.sqrt (p ij.1.1.1 + p ij.1.1.2) * _)
      have hscale (a b : ℝ) : (Real.sqrt (p ij.1.1.1 + p ij.1.1.2) * a) *
          (Real.sqrt (p ij.1.1.1 + p ij.1.1.2) * b) =
            (p ij.1.1.1 + p ij.1.1.2) * (a * b) := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hn]
      simp only [hscale]
      ring
  · simp only [Complex.add_im, Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro ij _
    have hn := add_nonneg (hp ij.1.1.1) (hp ij.1.1.2)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
    change _ = _ * ((Real.sqrt (p ij.1.1.1 + p ij.1.1.2) * _) *
      (Real.sqrt (p ij.1.1.1 + p ij.1.1.2) * _) -
        (Real.sqrt (p ij.1.1.1 + p ij.1.1.2) * _) *
        (Real.sqrt (p ij.1.1.1 + p ij.1.1.2) * _))
    have hscale (a b : ℝ) : (Real.sqrt (p ij.1.1.1 + p ij.1.1.2) * a) *
        (Real.sqrt (p ij.1.1.1 + p ij.1.1.2) * b) =
          (p ij.1.1.1 + p ij.1.1.2) * (a * b) := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hn]
    simp only [hscale]
    field_simp [ij.2.ne']
    ring

/-- The kernel of the coordinate map is exactly the zero-variance observables. -/
theorem coordinates_covariance_kernel (p : d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (A : selfAdjoint.submodule ℝ (Matrix d d ℂ)) :
    A ∈ (coordinates p hp ht).ker ↔ (pairing (diagonalState p hp ht) A.1 A.1).re = 0 := by
  rw [LinearMap.mem_ker, (pairing_coordinates p hp ht A A).1]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    simp only [real_inner_self_eq_norm_sq] at h
    let x := coordinates p hp ht A
    change ‖x.1‖ ^ 2 + ‖x.2.1‖ ^ 2 + ‖x.2.2‖ ^ 2 = 0 at h
    have h₁ : ‖x.1‖ ^ 2 = 0 := by linarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2.1‖, sq_nonneg ‖x.2.2‖]
    have h₂ : ‖x.2.1‖ ^ 2 = 0 := by linarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2.1‖, sq_nonneg ‖x.2.2‖]
    have h₃ : ‖x.2.2‖ ^ 2 = 0 := by linarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2.1‖, sq_nonneg ‖x.2.2‖]
    exact Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h₁))
      (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h₂))
        (norm_eq_zero.mp (sq_eq_zero_iff.mp h₃)))


omit [LinearOrder d] in
theorem diagonal_finrank (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    Module.finrank ℝ (diagonalMean p).ker + 1 = Fintype.card (Support p) := by
  have h : diagonalMean p (WithLp.toLp 2 (fun i : Support p => Real.sqrt (p i.1))) = 1 := by
    change (∑ i : Support p, Real.sqrt (p i.1) * Real.sqrt (p i.1)) = 1
    simp_rw [Real.mul_self_sqrt (hp _)]
    simpa using (sum_supported p hp (fun _ => 1)).trans (by simpa using ht)
  have hne : diagonalMean p ≠ 0 := by
    intro he
    rw [he, LinearMap.zero_apply] at h
    exact zero_ne_one h
  have hr := (diagonalMean p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ((diagonalMean p).surjective_of_ne_zero hne),
    finrank_top, Module.finrank_self, finrank_euclideanSpace, add_comm] at hr
  exact hr

private theorem ordered_pair_count {ι : Type*} [Fintype ι] [LinearOrder ι] :
    Fintype.card (OrderedPair ι) = (Fintype.card ι).choose 2 :=
  (Fintype.card_of_subtype _ Finset.mem_filter_univ).trans
    Fintype.card_product_filter_lt

private theorem live_pair_count (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) :
    Fintype.card (LivePair p) =
      (Fintype.card d).choose 2 - (Fintype.card d - Fintype.card (Support p)).choose 2 := by
  classical
  let Z := {i // ¬0 < p i}
  let e : {ij : OrderedPair d // ¬0 < p ij.1.1 + p ij.1.2} ≃ OrderedPair Z :=
    { toFun := fun ⟨⟨(i, j), hlt⟩, h⟩ =>
        ⟨(⟨i, fun hi => h (add_pos_of_pos_of_nonneg hi (hp j))⟩,
          ⟨j, fun hj => h (add_pos_of_nonneg_of_pos (hp i) hj)⟩), hlt⟩
      invFun := fun ⟨(i, j), hlt⟩ => ⟨⟨(i.1, j.1), hlt⟩,
        not_lt.mpr (add_nonpos (not_lt.mp i.2) (not_lt.mp j.2))⟩
      left_inv := by rintro ⟨⟨⟨i, j⟩, hi⟩, h⟩; rfl
      right_inv := by rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, h⟩; rfl }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_subtype_compl, ordered_pair_count, ordered_pair_count] at hcard
  have hz : Fintype.card Z = Fintype.card d - Fintype.card (Support p) :=
    Fintype.card_subtype_compl _
  rw [hz] at hcard
  change (Fintype.card d).choose 2 - Fintype.card (LivePair p) = _ at hcard
  have hle : Fintype.card (LivePair p) ≤ (Fintype.card d).choose 2 :=
    (Fintype.card_subtype_le _).trans_eq ordered_pair_count
  omega

/-- The coordinate dimension is (r(2d-r)-1), with (r) the
rank of the diagonal state's actual density matrix. -/
theorem coordinate_finrank (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    let r := (densityMatrix (diagonalState p hp ht)).rank
    Module.finrank ℝ (Coordinates p) = r * (2 * Fintype.card d - r) - 1 := by
  classical
  have hdiag := diagonal_finrank p hp ht
  have hpair := live_pair_count p hp
  dsimp only
  rw [diagonal_support_rank p hp ht, Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace]
  let n := Fintype.card d
  let r := Fintype.card (Support p)
  let k := n - r
  have hrle : r ≤ n := Fintype.card_subtype_le _
  have hpos : 0 < r := by omega
  have hnk : r + k = n := Nat.add_sub_of_le hrle
  have hk : k ≤ n := Nat.sub_le _ _
  have hchoose (m : ℕ) : 2 * m.choose 2 + m = m * m := by
    have h := Nat.descFactorial_eq_factorial_mul_choose m 2
    rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one] at h
    cases m with
    | zero => simp
    | succ m =>
      change m * (m + 1) = 2 * (m + 1).choose 2 at h
      rw [← h]
      ring
  have hnc := hchoose n
  have hkc := hchoose k
  have hle : k.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hk
  have hprod : r * (2 * n - r) + k * k = n * n := by
    have he : 2 * n - r = n + k := by omega
    rw [he, ← hnk]
    ring
  change Module.finrank ℝ (diagonalMean p).ker + (Fintype.card (LivePair p) +
    Fintype.card (LivePair p)) = r * (2 * n - r) - 1
  change Module.finrank ℝ (diagonalMean p).ker + 1 = r at hdiag
  change Fintype.card (LivePair p) = n.choose 2 - k.choose 2 at hpair
  omega

/-- Unitary change to an eigenbasis preserves the entire complex pairing and
identifies the coordinate dimension using the rank of the original state. -/
theorem eigenbasis_transport (ρ : DensityState d) :
    ∃ (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
      (U : Matrix.unitaryGroup d ℂ),
      let φ := (Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) U).symm
      densityMatrix (diagonalState p hp ht) = φ (densityMatrix ρ) ∧
      (∀ A : Matrix d d ℂ, (φ A).IsHermitian ↔ A.IsHermitian) ∧
      (∀ A B : Matrix d d ℂ, pairing (diagonalState p hp ht) (φ A) (φ B) = pairing ρ A B) ∧
      Module.finrank ℝ (Coordinates p) =
        (densityMatrix ρ).rank * (2 * Fintype.card d - (densityMatrix ρ).rank) - 1 := by
  have hρ : (densityMatrix ρ).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]
    exact map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm ρ.2.1
  let hH := hρ.isHermitian
  let p := hH.eigenvalues
  have hp : ∀ i, 0 ≤ p i := hρ.eigenvalues_nonneg
  have htrace : (densityMatrix ρ).trace = 1 := ρ.2.2
  have ht : ∑ i, p i = 1 := by
    have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    rw [htrace] at h
    simpa only [p, Complex.re_sum, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_re, Complex.one_re] using h.symm
  let U := hH.eigenvectorUnitary
  let φ := (Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) U).symm
  have hD : densityMatrix (diagonalState p hp ht) = φ (densityMatrix ρ) := by
    change diagonal (fun i => (p i : ℂ)) = _
    simpa only [p, φ, U, Unitary.conjStarAlgAut_symm, RCLike.ofReal_eq_complex_ofReal] using! hH.conjStarAlgAut_star_eigenvectorUnitary.symm
  have htr (A : Matrix d d ℂ) : (φ A).trace = A.trace := by
    dsimp only [φ]
    rw [Unitary.conjStarAlgAut_symm_apply, Matrix.trace_mul_cycle,
      ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mul]
  have hc (A : Matrix d d ℂ) :
      centered (diagonalState p hp ht) (φ A) = φ (centered ρ A) := by
    rw [centered, centered, hD, ← map_mul, htr, map_sub, map_smul, map_one]
  refine ⟨p, hp, ht, U, hD, ?_, ?_, ?_⟩
  · intro A
    rw [isHermitian_iff_isSelfAdjoint, isHermitian_iff_isSelfAdjoint]
    change star (φ A) = φ A ↔ star A = A
    rw [← map_star]
    exact ⟨fun h => φ.injective h, congrArg φ⟩
  · intro A B
    rw [pairing, pairing, hD, hc, hc, ← map_mul, ← map_mul, htr]
  · have hd := coordinate_finrank p hp ht
    dsimp only at hd
    have hr : (densityMatrix (diagonalState p hp ht)).rank = (densityMatrix ρ).rank := by
      rw [hH.rank_eq_card_non_zero_eigs]
      change (diagonal (fun i => (p i : ℂ))).rank = _
      rw [rank_diagonal]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => Complex.ofReal_ne_zero)
    simpa only [hr] using hd

end D5.S3.QuantumBounds.Designs.FixedStateWeightedCoordinates
