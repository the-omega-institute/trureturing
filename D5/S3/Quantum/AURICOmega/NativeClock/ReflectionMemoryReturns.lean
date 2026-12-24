/- GID: D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.experiment_full_label_optimum; instance=D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.observedCertificate; result=D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.experiment_full_label_optimum
   digest: Correlated reflections give affine return gaps and an optimal preparation bit. -/

import D5.S3.TotalVariation.Equality.DataProcessingEquality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Quaternion

/-!
# Reflection memory and return tests

The finite input is the positive two-clock histogram of the first 10,000 rows
of Odlyzko's zeros1 table. The source certificate fixes the table hash and
checks both signed bin assignments by interval arithmetic. Here the histogram
is explicit input to the exact integer and rational matrix calculations.
-/

open Matrix
open D5.S3.Divergence.ClassicalDPI (channelOutput)
open D5.S3.TotalVariation.Pinsker (totalVariation)
open D5.S3.TotalVariation.Equality.DataProcessingEquality
  (total_variation_channel_eq_iff_no_sign_mixing)
open scoped BigOperators Quaternion

namespace D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns

theorem reflected_means {A : Type*} [Ring A] [Algebra ℝ A]
    (S D : A) (correlation : ℝ) :
    (1 / 2 : ℝ) • ((S + D) + (S - D)) = S ∧
    ((1 + correlation) / 4) • ((S + D) * (S + D) + (S - D) * (S - D)) +
      ((1 - correlation) / 4) • ((S + D) * (S - D) + (S - D) * (S + D)) =
      S * S + correlation • (D * D) := by
  constructor
  · module
  · simp only [add_mul, sub_mul, mul_add, mul_sub]
    module

noncomputable def partitionGain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (s : Finset ι) : ℝ :=
  |∑ j ∈ s, f j| + |∑ j ∈ sᶜ, f j|

private theorem partitionGain_eq_iff_uniform_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (s : Finset ι) :
    partitionGain f s = ∑ j, |f j| ↔
      ((∀ i ∈ s, 0 ≤ f i) ∨ (∀ i ∈ s, f i ≤ 0)) ∧
      ((∀ i ∈ sᶜ, 0 ≤ f i) ∨ (∀ i ∈ sᶜ, f i ≤ 0)) := by
  let W (i : ι) (b : Bool) : ℝ :=
    if (i ∈ s ↔ b = true) then 1 else 0
  have ws : (∀ i b, 0 ≤ W i b) ∧ ∀ i, ∑ b, W i b = 1 := by
    constructor
    · intro i b
      dsimp [W]
      split <;> norm_num
    · intro i
      by_cases hi : i ∈ s <;> simp [W, hi]
  have channels : (∀ b, (∀ i, f i < (0 : ι → ℝ) i → W i b = 0) ∨
        ∀ i, (0 : ι → ℝ) i < f i → W i b = 0) ↔
      ((∀ i ∈ s, 0 ≤ f i) ∨ (∀ i ∈ s, f i ≤ 0)) ∧
      ((∀ i ∈ sᶜ, 0 ≤ f i) ∨ (∀ i ∈ sᶜ, f i ≤ 0)) := by
    have selected (t : Finset ι) :
        ((∀ i, f i < 0 → (if i ∈ t then (1:ℝ) else 0) = 0) ∨
          (∀ i, 0 < f i → (if i ∈ t then (1:ℝ) else 0) = 0)) ↔
        (∀ i ∈ t, 0 ≤ f i) ∨ (∀ i ∈ t, f i ≤ 0) := by
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      exact or_congr
        ⟨fun h i hi => le_of_not_gt fun hn => h i hn hi,
          fun h i hn hi => (not_lt_of_ge (h i hi)) hn⟩
        ⟨fun h i hi => le_of_not_gt fun hp => h i hp hi,
          fun h i hp hi => (not_lt_of_ge (h i hi)) hp⟩
    rw [Bool.forall_bool, and_comm]
    simpa [W, Finset.mem_compl] using and_congr (selected s) (selected sᶜ)
  have wtrue : ∑ i, f i * W i true = ∑ i ∈ s, f i := by
    simp [W, mul_ite]
  have wfalse : ∑ i, f i * W i false = ∑ i ∈ sᶜ, f i := by
    simp only [W, Bool.false_eq_true, iff_false, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.compl_eq_univ_sdiff]
    congr 1
    ext i
    simp
  rw [← channels, ← total_variation_channel_eq_iff_no_sign_mixing f 0 W ws]
  unfold totalVariation
  simp only [channelOutput, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero,
    Fintype.sum_bool, wtrue, wfalse, partitionGain]
  rw [mul_right_inj' (by norm_num : (1 / 2 : ℝ) ≠ 0)]

private theorem partitionGain_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (s : Finset ι) :
    partitionGain f s ≤ ∑ j, |f j| := by
  unfold partitionGain
  apply (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans_eq
  exact Finset.sum_add_sum_compl s _

private theorem partitionGain_eq_iff_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (s : Finset ι) (nonzero : ∀ i, f i ≠ 0)
    (positive : ∃ i, 0 < f i) (negative : ∃ i, f i < 0) :
    partitionGain f s = ∑ i, |f i| ↔
      s = Finset.univ.filter (fun i => 0 < f i) ∨
      s = Finset.univ.filter (fun i => f i < 0) := by
  classical
  constructor
  · intro eq
    obtain ⟨g1, g2⟩ := (partitionGain_eq_iff_uniform_sign f s).mp eq
    rcases g1 with g1|g1 <;> rcases g2 with g2|g2
    · obtain ⟨i, neg⟩ := negative
      by_cases h : i ∈ s
      · exact (not_le_of_gt neg (g1 i h)).elim
      · exact (not_le_of_gt neg (g2 i (Finset.mem_compl.mpr h))).elim
    · left
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact lt_of_le_of_ne (g1 i h) (nonzero i).symm
      · intro h
        by_contra hm
        exact (not_le_of_gt h) (g2 i (Finset.mem_compl.mpr hm))
    · right
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact lt_of_le_of_ne (g1 i h) (nonzero i)
      · intro h
        by_contra hm
        exact (not_le_of_gt h) (g2 i (Finset.mem_compl.mpr hm))
    · obtain ⟨i, pos⟩ := positive
      by_cases h : i ∈ s
      · exact (not_le_of_gt pos (g1 i h)).elim
      · exact (not_le_of_gt pos (g2 i (Finset.mem_compl.mpr h))).elim
  · intro labels
    apply (partitionGain_eq_iff_uniform_sign f s).mpr
    rcases labels with rfl | rfl
    · refine ⟨Or.inl ?_, Or.inr ?_⟩
      · intro i hi
        exact (Finset.mem_filter.mp hi).2.le
      · intro i hi
        exact le_of_not_gt (fun h => (Finset.mem_compl.mp hi)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · refine ⟨Or.inr ?_, Or.inl ?_⟩
      · intro i hi
        exact (Finset.mem_filter.mp hi).2.le
      · intro i hi
        exact le_of_not_gt (fun h => (Finset.mem_compl.mp hi)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

/-- A rational affine return gap is recorded by its values at zero and its coefficient of the
sign correlation. -/
structure AffineGap where
  intercept : ℚ
  slope : ℚ
  deriving DecidableEq

noncomputable def AffineGap.atReal (g : AffineGap) (c : ℝ) : ℝ :=
  (g.intercept : ℝ) + c * (g.slope : ℝ)

def AffineGap.atRational (g : AffineGap) (c : ℚ) : ℚ :=
  g.intercept + c * g.slope

/-- A reported block mean, after averaging positive draws with the supplied joint counts. The
normalization is computed from the counts and applies to both steps. -/
def weightedBlock {I J n : Type} [Fintype I] [Fintype J]
    (counts : I → J → ℕ) (rotation : I → J → Matrix n n ℚ) : Matrix n n ℚ :=
  (fun i j => (∑ a, ∑ b, (counts a b : ℚ) * rotation a b i j) /
    (∑ a, ∑ b, (counts a b : ℚ)))

/-- Affine matrix coefficients of the two-minus-one block before taking a terminal readout. -/
def gapBlocks {n : Type} [Fintype n] (positive : Matrix n n ℚ) :
    Matrix n n ℚ × Matrix n n ℚ :=
  let symmetric := (1 / 2 : ℚ) • (positive + positiveᵀ)
  let skew := (1 / 2 : ℚ) • (positive - positiveᵀ)
  (symmetric * symmetric - symmetric, skew * skew)

/-- A linear readout is applied to both affine coefficients, with its physical normalization. -/
def measuredGap {n : Type} (observation : Matrix n n ℚ → ℚ)
    (normalization : ℚ) (blocks : Matrix n n ℚ × Matrix n n ℚ) : AffineGap :=
  ⟨observation blocks.1 / normalization, observation blocks.2 / normalization⟩

def bellGap {I J left right joint : Type}
    [Fintype I] [Fintype J] [Fintype left] [Fintype right] [Fintype joint]
    (counts : I → J → ℕ) (leftRotation : I → J → Matrix left left ℚ)
    (rightRotation : I → J → Matrix right right ℚ)
    (jointRotation : I → J → Matrix joint joint ℚ)
    (normalization : ℚ) : AffineGap :=
  let l := gapBlocks (weightedBlock counts leftRotation)
  let r := gapBlocks (weightedBlock counts rightRotation)
  let j := gapBlocks (weightedBlock counts jointRotation)
  ⟨(l.1.trace + r.1.trace + j.1.trace) / normalization,
    (l.2.trace + r.2.trace + j.2.trace) / normalization⟩

def rayGap {I J n : Type} [Fintype I] [Fintype J] [Fintype n]
    (counts : I → J → ℕ) (rotation : I → J → Matrix n n ℚ)
    (ray : n → ℚ) (normalization : ℚ) : AffineGap :=
  measuredGap (fun M => dotProduct ray (M *ᵥ ray)) normalization
    (gapBlocks (weightedBlock counts rotation))

/-- Both endpoint signs are checked because the interval imposes a joint sign law. -/
def checkSign (positive : Bool) (g : AffineGap) : Bool :=
  let lower := g.atRational (-1)
  let upper := g.atRational 1
  if positive then decide (0 < lower ∧ 0 < upper) else decide (lower < 0 ∧ upper < 0)

private theorem endpoint_positive (g : AffineGap) (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1)
    (lower : 0 < g.atRational (-1)) (upper : 0 < g.atRational 1) :
    0 < g.atReal c := by
  have lowerR : 0 < g.atReal (-1) := by
    have h : (0 : ℝ) < (g.atRational (-1) : ℝ) := by exact_mod_cast lower
    push_cast [AffineGap.atRational] at h
    simpa [AffineGap.atReal] using h
  have upperR : 0 < g.atReal 1 := by
    have h : (0 : ℝ) < (g.atRational 1 : ℝ) := by exact_mod_cast upper
    push_cast [AffineGap.atRational] at h
    simpa [AffineGap.atReal] using h
  by_cases pos : 0 ≤ (g.slope : ℝ)
  · exact lowerR.trans_le (by
      unfold AffineGap.atReal
      gcongr)
  · exact upperR.trans_le (by
      have scaled := mul_le_mul_of_nonpos_right hi (le_of_not_ge pos)
      dsimp [AffineGap.atReal]
      linarith)

private theorem checkSign_sound (positive : Bool) (g : AffineGap) (h : checkSign positive g = true)
    (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1) :
    (if positive then 0 < g.atReal c else g.atReal c < 0) := by
  cases positive
  · simp only [checkSign, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    change g.atReal c < 0
    let neg : AffineGap := ⟨-g.intercept, -g.slope⟩
    have low : 0 < neg.atRational (-1) := by
      unfold AffineGap.atRational at *
      dsimp [neg]
      linarith [h.1]
    have high : 0 < neg.atRational 1 := by
      unfold AffineGap.atRational at *
      dsimp [neg]
      linarith [h.2]
    have hc := endpoint_positive neg c lo hi low high
    unfold AffineGap.atReal at *
    dsimp [neg] at hc
    push_cast at hc
    linarith
  · simp only [checkSign, ↓reduceIte, decide_eq_true_eq] at h
    exact endpoint_positive g c lo hi h.1 h.2

structure ReadoutCertificate (Label : Type) where
  bell : AffineGap
  ray : Label → AffineGap
  positive : Label → Bool

/-- Validate the normalization, the rational affine coefficients and the signs at both endpoints. -/
def checkCertificate {I J left right joint Label : Type}
    [Fintype I] [Fintype J] [Fintype left] [Fintype right] [Fintype joint] [Fintype Label]
    (counts : I → J → ℕ) (leftRotation : I → J → Matrix left left ℚ)
    (rightRotation : I → J → Matrix right right ℚ)
    (jointRotation : I → J → Matrix joint joint ℚ)
    (rays : Label → joint → ℚ) (bellScale rayScale : ℚ)
    (certificate : ReadoutCertificate Label) : Bool :=
  decide (0 < ∑ a, ∑ b, counts a b) &&
    decide (bellGap counts leftRotation rightRotation jointRotation bellScale = certificate.bell) &&
    decide (∀ i, rayGap counts jointRotation (rays i) rayScale = certificate.ray i ∧
      checkSign (certificate.positive i) (certificate.ray i) = true)


private noncomputable def realMatrix {n : Type} (M : Matrix n n ℚ) : Matrix n n ℝ :=
  M.map (Rat.castHom ℝ)

private theorem realMatrix_add {n : Type} (M N : Matrix n n ℚ) :
    realMatrix (M + N) = realMatrix M + realMatrix N := by
  ext i j
  exact Rat.cast_add (M i j) (N i j)

private theorem realMatrix_sub {n : Type} (M N : Matrix n n ℚ) :
    realMatrix (M - N) = realMatrix M - realMatrix N := by
  ext i j
  exact Rat.cast_sub (M i j) (N i j)

private theorem realMatrix_smul {n : Type} (a : ℚ) (M : Matrix n n ℚ) :
    realMatrix (a • M) = (a : ℝ) • realMatrix M := by
  ext i j
  exact Rat.cast_mul a (M i j)

private theorem realMatrix_mul {n : Type} [Fintype n] (M N : Matrix n n ℚ) :
    realMatrix (M * N) = realMatrix M * realMatrix N := Matrix.map_mul

/-- The real positive-draw mean induced by a finite joint histogram and a family of rotations. -/
noncomputable def positiveMean {I J n : Type} [Fintype I] [Fintype J]
    (counts : I → J → ℕ) (rotation : I → J → Matrix n n ℚ) : Matrix n n ℝ :=
  fun i j => (∑ a, ∑ b, (counts a b : ℝ) * (rotation a b i j : ℝ)) /
    (∑ a, ∑ b, (counts a b : ℝ))

private theorem weightedBlock_cast {I J n : Type} [Fintype I] [Fintype J]
    (counts : I → J → ℕ) (rotation : I → J → Matrix n n ℚ) :
    realMatrix (weightedBlock counts rotation) = positiveMean counts rotation := by
  ext i j
  change ((show ℚ from (∑ a, ∑ b, (counts a b : ℚ) * rotation a b i j) /
    (∑ a, ∑ b, (counts a b : ℚ))) : ℝ) = _
  push_cast
  rfl

noncomputable def oneStep {n : Type} (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- The products are conditional on the ordered signs. Independence of the positive draws
gives the product of their conditional means. -/
noncomputable def twoStep {n : Type} [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  ((1+c)/4) • (A*A + Aᵀ*Aᵀ) + ((1-c)/4) • (A*Aᵀ + Aᵀ*A)

private theorem signedGap_cast {n : Type} [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix n n ℚ) :
    twoStep c (realMatrix A) - oneStep (realMatrix A) =
      realMatrix (gapBlocks A).1 + c • realMatrix (gapBlocks A).2 := by
  let R := realMatrix A
  let S := (1 / 2 : ℝ) • (R + Rᵀ)
  let D := (1 / 2 : ℝ) • (R - Rᵀ)
  have plus : S + D = R := by dsimp [S, D]; module
  have minus : S - D = Rᵀ := by dsimp [S, D]; module
  have law : twoStep c R = S*S + c • (D*D) := by
    simpa only [twoStep, plus, minus] using (reflected_means S D c).2
  change twoStep c R - S = _
  rw [law]
  have hs : realMatrix ((1 / 2 : ℚ) • (A + Aᵀ)) = S := by
    rw [realMatrix_smul, realMatrix_add]
    norm_num [S, R, realMatrix]
    rfl
  have hd : realMatrix ((1 / 2 : ℚ) • (A - Aᵀ)) = D := by
    rw [realMatrix_smul, realMatrix_sub]
    norm_num [D, R, realMatrix]
    rfl
  simp only [gapBlocks, realMatrix_sub, realMatrix_mul, hs, hd]
  module

private theorem realMatrix_trace {n : Type} [Fintype n] (A : Matrix n n ℚ) :
    (realMatrix A).trace = (A.trace : ℝ) := by
  change (∑ i, (A i i : ℝ)) = ((show ℚ from ∑ i, A i i) : ℝ)
  push_cast
  rfl

private theorem realMatrix_quadratic {n : Type} [Fintype n] (v : n → ℚ) (A : Matrix n n ℚ) :
    dotProduct (fun i => (v i : ℝ)) (realMatrix A *ᵥ (fun i => (v i : ℝ))) =
      ((dotProduct v (A *ᵥ v) : ℚ) : ℝ) := by
  change (∑ i, (v i : ℝ) * ∑ j, (A i j : ℝ) * (v j : ℝ)) = _
  simp only [dotProduct, mulVec, Rat.cast_sum, Rat.cast_mul]

/-- The constant block contributes one to each Bell projector expectation. -/
noncomputable def bellReturn {left right joint : Type}
    [Fintype left] [Fintype right] [Fintype joint] (normalization : ℚ)
    (l : Matrix left left ℝ) (r : Matrix right right ℝ) (j : Matrix joint joint ℝ) : ℝ :=
  (1 + l.trace + r.trace + j.trace) / (normalization : ℝ)

/-- Return for the pure ray with these normalized joint-block coordinates. -/
noncomputable def rayReturn {n : Type} [Fintype n] (normalization : ℚ) (v : n → ℚ)
    (A : Matrix n n ℝ) : ℝ :=
  (1 + dotProduct (fun i => (v i : ℝ)) (A *ᵥ (fun i => (v i : ℝ)))) /
    (normalization : ℝ)

private theorem rayReturn_gap {I J n : Type} [Fintype I] [Fintype J] [Fintype n] [DecidableEq n]
    (c : ℝ) (counts : I → J → ℕ) (rotation : I → J → Matrix n n ℚ)
    (v : n → ℚ) (normalization : ℚ) :
    let A := realMatrix (weightedBlock counts rotation)
    rayReturn normalization v (twoStep c A) - rayReturn normalization v (oneStep A) =
      (rayGap counts rotation v normalization).atReal c := by
  dsimp only
  unfold rayReturn
  rw [← sub_div, add_sub_add_left_eq_sub, ← dotProduct_sub, ← sub_mulVec, signedGap_cast]
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    realMatrix_quadratic, AffineGap.atReal, rayGap, measuredGap, Rat.cast_div]
  ring

private theorem bellReturn_gap {I J left right joint : Type}
    [Fintype I] [Fintype J] [Fintype left] [Fintype right] [Fintype joint]
    [DecidableEq left] [DecidableEq right] [DecidableEq joint]
    (c : ℝ) (counts : I → J → ℕ) (leftRotation : I → J → Matrix left left ℚ)
    (rightRotation : I → J → Matrix right right ℚ)
    (jointRotation : I → J → Matrix joint joint ℚ) (normalization : ℚ) :
    let L := realMatrix (weightedBlock counts leftRotation)
    let R := realMatrix (weightedBlock counts rightRotation)
    let Jt := realMatrix (weightedBlock counts jointRotation)
    bellReturn normalization (twoStep c L) (twoStep c R) (twoStep c Jt) -
        bellReturn normalization (oneStep L) (oneStep R) (oneStep Jt) =
      (bellGap counts leftRotation rightRotation jointRotation normalization).atReal c := by
  dsimp only
  unfold bellReturn
  have traceGap {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℚ) :
      (twoStep c (realMatrix A)).trace - (oneStep (realMatrix A)).trace =
        ((gapBlocks A).1.trace : ℝ) + c * ((gapBlocks A).2.trace : ℝ) := by
    rw [← trace_sub, signedGap_cast, trace_add, trace_smul, realMatrix_trace, realMatrix_trace]
    rfl
  simp only [AffineGap.atReal, bellGap, Rat.cast_add, Rat.cast_div]
  linear_combination (traceGap (weightedBlock counts leftRotation) +
    traceGap (weightedBlock counts rightRotation) +
    traceGap (weightedBlock counts jointRotation)) / (normalization : ℝ)

theorem checkCertificate_sound {I J left right joint Label : Type}
    [Fintype I] [Fintype J] [Fintype left] [Fintype right] [Fintype joint] [Fintype Label]
    [DecidableEq left] [DecidableEq right] [DecidableEq joint]
    (counts : I → J → ℕ) (leftRotation : I → J → Matrix left left ℚ)
    (rightRotation : I → J → Matrix right right ℚ)
    (jointRotation : I → J → Matrix joint joint ℚ)
    (rays : Label → joint → ℚ) (bellScale rayScale : ℚ)
    (certificate : ReadoutCertificate Label)
    (checked : checkCertificate counts leftRotation rightRotation jointRotation rays
      bellScale rayScale certificate = true)
    (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1) :
    let A := positiveMean counts leftRotation
    let B := positiveMean counts rightRotation
    let C := positiveMean counts jointRotation
    (bellReturn bellScale (twoStep c A) (twoStep c B) (twoStep c C) -
        bellReturn bellScale (oneStep A) (oneStep B) (oneStep C) =
      certificate.bell.atReal c) ∧
    ∀ i, (rayReturn rayScale (rays i) (twoStep c C) -
        rayReturn rayScale (rays i) (oneStep C) = (certificate.ray i).atReal c) ∧
      if certificate.positive i then 0 < (certificate.ray i).atReal c
      else (certificate.ray i).atReal c < 0 := by
  simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq] at checked
  refine ⟨?_, fun i => ⟨?_, checkSign_sound _ _ (checked.2 i).2 c lo hi⟩⟩
  ·
    simp only [← weightedBlock_cast]
    rw [bellReturn_gap, checked.1.2]
  ·
    simp only [← weightedBlock_cast]
    rw [rayReturn_gap, (checked.2 i).1]

private def intercept : Fin 12 → ℚ :=
  ![185647/100000000, -84623/100000000, 15307/100000000, -114563/100000000,
    -72101/50000000, 251181/200000000, 130953/200000000, -27191/50000000,
    -188951/200000000, 18593/10000000, 1559/10000000, -188951/200000000]

private def slope : Fin 12 → ℚ :=
  ![1457/100000000, 151/20000000, 1457/100000000, 151/20000000,
    521/100000000, 643/200000000, 67/40000000, 377/100000000,
    587/200000000, 351/100000000, 527/100000000, 587/200000000]

def positiveLabels : Finset (Fin 12) := {0, 2, 5, 6, 9, 10}

def counts : Fin 8 → Fin 8 → ℕ :=
  (show Matrix (Fin 8) (Fin 8) ℕ from !![82, 131, 131, 127, 143, 143, 133, 74;
    124, 168, 188, 190, 182, 172, 165, 122;
    128, 182, 180, 202, 186, 180, 182, 123;
    127, 179, 187, 183, 185, 196, 169, 127;
    128, 181, 189, 190, 190, 174, 181, 133;
    128, 171, 184, 186, 190, 184, 172, 132;
    125, 166, 189, 180, 189, 186, 163, 118;
    79, 122, 140, 147, 141, 139, 133, 79])

def rotations : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![0, 1, 0;
    0, 0, 1;
    1, 0, 0], !![0, 0, (-1);
    1, 0, 0;
    0, (-1), 0], !![0, 0, 1;
    (-1), 0, 0;
    0, (-1), 0], !![0, (-1), 0;
    0, 0, 1;
    (-1), 0, 0], !![0, 0, (-1);
    (-1), 0, 0;
    0, 1, 0], !![0, (-1), 0;
    0, 0, (-1);
    1, 0, 0], !![0, 1, 0;
    0, 0, (-1);
    (-1), 0, 0], !![0, 0, 1;
    1, 0, 0;
    0, 1, 0]]

private def major (i : Fin 9) : Fin 3 := ⟨i.val / 3, by omega⟩

private def minor (i : Fin 9) : Fin 3 := ⟨i.val % 3, by omega⟩

def leftRotation (a _b : Fin 8) : Matrix (Fin 3) (Fin 3) ℚ :=
  (rotations a).map (Int.castRingHom ℚ)

def rightRotation (_a b : Fin 8) : Matrix (Fin 3) (Fin 3) ℚ :=
  (rotations b).map (Int.castRingHom ℚ)

def jointRotation (a b : Fin 8) : Matrix (Fin 9) (Fin 9) ℚ :=
  fun i j => (rotations a (major i) (major j) : ℚ) * (rotations b (minor i) (minor j) : ℚ)

private def axis (k : Fin 3) : ℍ[ℤ] :=
  ![⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩] k

private def sign (i : Fin 8) (weight : ℕ) : ℤ :=
  if i.val / weight % 2 = 0 then -1 else 1

private def ray (i : Fin 12) : ℍ[ℤ] :=
  if small : i.val < 4 then
    ![⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩]
      ⟨i.val, small⟩
  else
    let j : Fin 8 := ⟨i.val - 4, by omega⟩
    ⟨1, sign j 4, sign j 2, sign j 1⟩

private def dot (q r : ℍ[ℤ]) : ℤ :=
  q.re*r.re + q.imI*r.imI + q.imJ*r.imJ + q.imK*r.imK

private def rays (i : Fin 12) (j : Fin 9) : ℚ :=
  (dot (ray i) (axis (major j) * ray i * star (axis (minor j))) : ℚ) /
    (dot (ray i) (ray i) : ℚ)

def observedCertificate : ReadoutCertificate (Fin 12) where
  bell := ⟨522973/400000000, -2155/400000000⟩
  ray := fun i => ⟨intercept i, -slope i⟩
  positive := fun i => decide (i ∈ positiveLabels)

set_option maxHeartbeats 2000000 in
-- The checked fixture contains 64 bins, three blocks, and twelve ray projections.
private theorem observedCertificate_passes :
    checkCertificate counts leftRotation rightRotation jointRotation rays
      16 4 observedCertificate = true := by
  decide +kernel

private theorem fixedCertificate_gaps :
    bellGap counts leftRotation rightRotation jointRotation 16 = observedCertificate.bell ∧
    ∀ i, rayGap counts jointRotation (rays i) 4 = observedCertificate.ray i := by
  have h := observedCertificate_passes
  simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2, fun i => (h.2 i).1⟩

noncomputable def difference (c : ℝ) (i : Fin 12) : ℝ :=
  (intercept i : ℝ) - c * (slope i : ℝ)

private theorem difference_sign (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1) (i : Fin 12) :
    (0 < difference c i ↔ i ∈ positiveLabels) ∧
    (difference c i < 0 ↔ i ∉ positiveLabels) := by
  have signs := ((checkCertificate_sound counts leftRotation rightRotation jointRotation
    rays 16 4 observedCertificate observedCertificate_passes c lo hi).2 i).2
  have e : (observedCertificate.ray i).atReal c = difference c i := by
    simp [observedCertificate, AffineGap.atReal, difference]
    ring
  rw [e] at signs
  by_cases selected : i ∈ positiveLabels
  · have positive : 0 < difference c i := by simpa [observedCertificate, selected] using signs
    exact ⟨by simp [selected, positive], by simp [selected, not_lt_of_ge positive.le]⟩
  · have negative : difference c i < 0 := by simpa [observedCertificate, selected] using signs
    exact ⟨by simp [selected, not_lt_of_ge negative.le], by simp [selected, negative]⟩

private theorem label_gain (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1) :
    (∑ i, |difference c i|) = (590131 - 643 * c) / 50000000 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change |difference c 0| + (|difference c 1| + (|difference c 2| +
    (|difference c 3| + (|difference c 4| + (|difference c 5| + (|difference c 6| +
    (|difference c 7| + (|difference c 8| + (|difference c 9| +
    (|difference c 10| + |difference c 11|)))))))))) = _
  rw [abs_of_pos ((difference_sign c lo hi 0).1.mpr (by decide)),
    abs_of_neg ((difference_sign c lo hi 1).2.mpr (by decide)),
    abs_of_pos ((difference_sign c lo hi 2).1.mpr (by decide)),
    abs_of_neg ((difference_sign c lo hi 3).2.mpr (by decide)),
    abs_of_neg ((difference_sign c lo hi 4).2.mpr (by decide)),
    abs_of_pos ((difference_sign c lo hi 5).1.mpr (by decide)),
    abs_of_pos ((difference_sign c lo hi 6).1.mpr (by decide)),
    abs_of_neg ((difference_sign c lo hi 7).2.mpr (by decide)),
    abs_of_neg ((difference_sign c lo hi 8).2.mpr (by decide)),
    abs_of_pos ((difference_sign c lo hi 9).1.mpr (by decide)),
    abs_of_pos ((difference_sign c lo hi 10).1.mpr (by decide)),
    abs_of_neg ((difference_sign c lo hi 11).2.mpr (by decide))]
  norm_num [difference, intercept, slope, Fin.succ, Fin.castSucc]
  ring

private theorem one_bit_optimum (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1)
    (labels : Finset (Fin 12)) :
    (1/2 : ℝ) + partitionGain (difference c) labels / 24 ≤
      1/2 + (590131 - 643*c)/1200000000 ∧
    ((1/2 : ℝ) + partitionGain (difference c) labels / 24 =
      1/2 + (590131 - 643*c)/1200000000 ↔
      labels = positiveLabels ∨ labels = positiveLabelsᶜ) := by
  have gain := label_gain c lo hi
  have upper := partitionGain_le (difference c) labels
  have exactScore : partitionGain (difference c) labels = ∑ i, |difference c i| ↔
      (1/2 : ℝ) + partitionGain (difference c) labels / 24 =
        1/2 + (590131 - 643*c)/1200000000 := by
    rw [gain]
    constructor <;> intro h <;> linarith
  have nz (i : Fin 12) : difference c i ≠ 0 := by
    by_cases member : i ∈ positiveLabels
    · exact ((difference_sign c lo hi i).1.mpr member).ne'
    · exact ((difference_sign c lo hi i).2.mpr member).ne
  have pos : ∃ i, 0 < difference c i :=
    ⟨0, (difference_sign c lo hi 0).1.mpr (by decide)⟩
  have neg : ∃ i, difference c i < 0 :=
    ⟨1, (difference_sign c lo hi 1).2.mpr (by decide)⟩
  have posSet : Finset.univ.filter (fun i => 0 < difference c i) = positiveLabels := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (difference_sign c lo hi i).1
  have negSet : Finset.univ.filter (fun i => difference c i < 0) = positiveLabelsᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    exact (difference_sign c lo hi i).2
  refine ⟨by linarith, exactScore.symm.trans ?_⟩
  simpa only [posSet, negSet] using
    partitionGain_eq_iff_sign (difference c) labels nz pos neg

noncomputable def rayReturnOneFor (histogram : Fin 8 → Fin 8 → ℕ) (i : Fin 12) : ℝ :=
  rayReturn 4 (rays i) (oneStep (positiveMean histogram jointRotation))

noncomputable def rayReturnTwoFor (histogram : Fin 8 → Fin 8 → ℕ) (c : ℝ) (i : Fin 12) : ℝ :=
  rayReturn 4 (rays i) (twoStep c (positiveMean histogram jointRotation))

noncomputable def rayReturnOne (i : Fin 12) : ℝ :=
  rayReturn 4 (rays i) (oneStep (positiveMean counts jointRotation))

noncomputable def rayReturnTwo (c : ℝ) (i : Fin 12) : ℝ :=
  rayReturn 4 (rays i) (twoStep c (positiveMean counts jointRotation))

theorem rayGap_of_table (c : ℝ) (i : Fin 12) :
    rayReturnTwo c i - rayReturnOne i = difference c i := by
  unfold rayReturnTwo rayReturnOne
  rw [← weightedBlock_cast, rayReturn_gap, fixedCertificate_gaps.2]
  simp [observedCertificate, AffineGap.atReal, difference]
  ring

noncomputable def bellReturnOneFor (histogram : Fin 8 → Fin 8 → ℕ) : ℝ :=
  bellReturn 16 (oneStep (positiveMean histogram leftRotation))
    (oneStep (positiveMean histogram rightRotation))
    (oneStep (positiveMean histogram jointRotation))

noncomputable def bellReturnTwoFor (histogram : Fin 8 → Fin 8 → ℕ) (c : ℝ) : ℝ :=
  bellReturn 16 (twoStep c (positiveMean histogram leftRotation))
    (twoStep c (positiveMean histogram rightRotation))
    (twoStep c (positiveMean histogram jointRotation))

noncomputable def bellReturnOne : ℝ :=
  bellReturn 16 (oneStep (positiveMean counts leftRotation))
    (oneStep (positiveMean counts rightRotation))
    (oneStep (positiveMean counts jointRotation))

noncomputable def bellReturnTwo (c : ℝ) : ℝ :=
  bellReturn 16 (twoStep c (positiveMean counts leftRotation))
    (twoStep c (positiveMean counts rightRotation))
    (twoStep c (positiveMean counts jointRotation))

noncomputable def bellDifference (c : ℝ) : ℝ := bellReturnTwo c - bellReturnOne

noncomputable def rayMeanDifference (c : ℝ) : ℝ :=
  (∑ i, (rayReturnTwo c i - rayReturnOne i)) / 12

theorem bell_difference (c : ℝ) :
    bellDifference c = (522973 - 2155*c)/400000000 := by
  unfold bellDifference bellReturnTwo bellReturnOne
  simp only [← weightedBlock_cast]
  rw [bellReturn_gap, fixedCertificate_gaps.1]
  norm_num [observedCertificate, AffineGap.atReal]
  ring

private theorem mean_start : (∑ i, intercept i) = (341 : ℚ) / 5000000 := by
  decide +kernel

private theorem mean_memory : (∑ i, slope i) = (1819 : ℚ) / 25000000 := by
  decide +kernel

theorem ray_mean_difference (c : ℝ) :
    rayMeanDifference c = (1705 - 1819*c)/300000000 := by
  simp only [rayMeanDifference, rayGap_of_table, difference, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Rat.cast_sum, mean_start, mean_memory]
  push_cast
  ring

theorem only_average_cancellation (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1) :
    0 < bellDifference c ∧ (rayMeanDifference c = 0 ↔ c = 1705/1819) ∧
      ∀ i, rayReturnTwo c i - rayReturnOne i ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bell_difference]
    apply div_pos
    · linarith
    · norm_num
  · rw [ray_mean_difference]
    constructor <;> intro h <;> linarith
  · intro i
    rw [rayGap_of_table]
    by_cases member : i ∈ positiveLabels
    · exact ((difference_sign c lo hi i).1.mpr member).ne'
    · exact ((difference_sign c lo hi i).2.mpr member).ne

theorem advantages_at_cancellation :
    bellDifference (1705/1819) = 236903403/181900000000 ∧
    rayReturnTwo (1705/1819) 0 - rayReturnOne 0 = 83801927/45475000000 ∧
    (590131 - 643*(1705/1819 : ℝ))/1200000000 = 178725329/363800000000 := by
  rw [bell_difference, rayGap_of_table]
  norm_num [difference, intercept, slope]

private def outcomePayoff (mass first second : ℝ) (returned absent : Bool) : ℝ :=
  (if returned then second else first) +
    (if absent then mass - second else mass - first)

private theorem payoff_le (mass first second : ℝ) (returned absent : Bool) :
    outcomePayoff mass first second returned absent ≤ mass + |second - first| := by
  cases returned <;> cases absent <;> simp only [outcomePayoff, Bool.false_eq_true,
    ↓reduceIte] <;>
    linarith [le_abs_self (second - first), neg_le_abs (second - first), abs_nonneg (second - first)]

private theorem payoff_attained (mass first second : ℝ) :
    ∃ returned absent, outcomePayoff mass first second returned absent =
      mass + |second - first| := by
  by_cases h : first ≤ second
  · refine ⟨true, false, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    simp [outcomePayoff]
    ring
  · refine ⟨false, true, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    simp [outcomePayoff]
    ring

noncomputable def twoClassSuccess (p1 p2 : Fin 12 → ℝ) (labels : Finset (Fin 12))
    (acceptDepthTwo : Bool → Bool → Bool) : ℝ :=
  (outcomePayoff labels.card (∑ i ∈ labels, p1 i) (∑ i ∈ labels, p2 i)
      (acceptDepthTwo true true) (acceptDepthTwo true false) +
    outcomePayoff labelsᶜ.card (∑ i ∈ labelsᶜ, p1 i) (∑ i ∈ labelsᶜ, p2 i)
      (acceptDepthTwo false true) (acceptDepthTwo false false)) / 24

private theorem twoClassSuccess_optimum (p1 p2 : Fin 12 → ℝ) (labels : Finset (Fin 12)) :
    let optimum := 1/2 + partitionGain (fun i => p2 i-p1 i) labels / 24
    (∀ decoder, twoClassSuccess p1 p2 labels decoder ≤ optimum) ∧
      ∃ decoder, twoClassSuccess p1 p2 labels decoder = optimum := by
  have total : (labels.card : ℝ) + labelsᶜ.card = 12 := by
    exact_mod_cast (show labels.card + labelsᶜ.card = 12 by
      simp [Finset.card_add_card_compl])
  have formula :
      ((labels.card : ℝ) + |(∑ i ∈ labels, p2 i) - ∑ i ∈ labels, p1 i| +
        (labelsᶜ.card + |(∑ i ∈ labelsᶜ, p2 i) - ∑ i ∈ labelsᶜ, p1 i|)) / 24 =
      1/2 + partitionGain (fun i => p2 i-p1 i) labels / 24 := by
    unfold partitionGain
    simp_rw [Finset.sum_sub_distrib]
    linarith
  constructor
  · intro decoder
    unfold twoClassSuccess
    rw [← formula]
    exact div_le_div_of_nonneg_right (add_le_add (payoff_le ..) (payoff_le ..)) (by norm_num)
  · obtain ⟨a,b,ab⟩ := payoff_attained labels.card (∑ i ∈ labels, p1 i) (∑ i ∈ labels, p2 i)
    obtain ⟨c, d, cd⟩ :=
      payoff_attained labelsᶜ.card (∑ i ∈ labelsᶜ, p1 i) (∑ i ∈ labelsᶜ, p2 i)
    refine ⟨fun label outcome =>
      if label then (if outcome then a else b) else (if outcome then c else d), ?_⟩
    simp only [twoClassSuccess, Bool.false_eq_true, ↓reduceIte, ab, cd, formula]

private theorem two_class_optimum_of_gap (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1)
    (p1 p2 : Fin 12 → ℝ) (observed : ∀ i, p2 i - p1 i = difference c i)
    (labels : Finset (Fin 12)) :
    (∀ decoder, twoClassSuccess p1 p2 labels decoder ≤ 1/2 + (590131 - 643 * c)/1200000000) ∧
    ((∃ decoder, twoClassSuccess p1 p2 labels decoder = 1/2 + (590131 - 643 * c)/1200000000) ↔
      labels = positiveLabels ∨ labels = positiveLabelsᶜ) := by
  have eq : (fun i => p2 i-p1 i) = difference c := funext observed
  have split := twoClassSuccess_optimum p1 p2 labels
  dsimp only at split
  rw [eq] at split
  obtain ⟨upper, classify⟩ := one_bit_optimum c lo hi labels
  refine ⟨fun decoder => (split.1 decoder).trans upper, ?_⟩
  constructor
  · rintro ⟨decoder, reaches⟩
    exact classify.mp (le_antisymm upper (reaches ▸ split.1 decoder))
  · intro optimal
    obtain ⟨decoder, attainment⟩ := split.2
    exact ⟨decoder, attainment.trans (classify.mpr optimal)⟩

noncomputable def fullLabelSuccess (p1 p2 : Fin 12 → ℝ)
    (acceptDepthTwo : Fin 12 → Bool → Bool) : ℝ :=
  (∑ i, outcomePayoff 1 (p1 i) (p2 i) (acceptDepthTwo i true) (acceptDepthTwo i false)) / 24

private theorem full_label_optimum_of_gap (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1)
    (p1 p2 : Fin 12 → ℝ) (observed : ∀ i, p2 i - p1 i = difference c i) :
    let optimum := 1/2 + (590131 - 643*c)/1200000000
    (∀ decoder, fullLabelSuccess p1 p2 decoder ≤ optimum) ∧
      ∃ decoder, fullLabelSuccess p1 p2 decoder = optimum := by
  have formula : (∑ i : Fin 12, (1 + |p2 i - p1 i|)) / 24 =
      1/2 + (590131 - 643*c)/1200000000 := by
    simp_rw [observed]
    rw [Finset.sum_add_distrib, label_gain c lo hi]
    norm_num
    ring
  constructor
  · intro decoder
    unfold fullLabelSuccess
    rw [← formula]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => payoff_le 1 (p1 i) (p2 i)
        (decoder i true) (decoder i false)) (by norm_num)
  · classical
    choose r a h using fun i : Fin 12 => payoff_attained 1 (p1 i) (p2 i)
    refine ⟨fun label outcome => if outcome then r label else a label, ?_⟩
    unfold fullLabelSuccess
    simp only [Bool.false_eq_true, ↓reduceIte, h]
    exact formula

theorem experiment_two_class_optimum (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1)
    (labels : Finset (Fin 12)) :
    let optimum := 1/2 + (590131 - 643 * c)/1200000000
    (∀ decoder, twoClassSuccess rayReturnOne (rayReturnTwo c) labels decoder ≤ optimum) ∧
    ((∃ decoder, twoClassSuccess rayReturnOne (rayReturnTwo c) labels decoder = optimum) ↔
      labels = positiveLabels ∨ labels = positiveLabelsᶜ) :=
  two_class_optimum_of_gap c lo hi rayReturnOne (rayReturnTwo c) (rayGap_of_table c) labels

theorem experiment_full_label_optimum (c : ℝ) (lo : -1 ≤ c) (hi : c ≤ 1) :
    let optimum := 1/2 + (590131 - 643*c)/1200000000
    (∀ decoder, fullLabelSuccess rayReturnOne (rayReturnTwo c) decoder ≤ optimum) ∧
      ∃ decoder, fullLabelSuccess rayReturnOne (rayReturnTwo c) decoder = optimum :=
  full_label_optimum_of_gap c lo hi rayReturnOne (rayReturnTwo c) (rayGap_of_table c)

end D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns
