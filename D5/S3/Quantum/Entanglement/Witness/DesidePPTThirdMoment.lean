/- GID: D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.claim; result=D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.result; claim=D5/S3/Quantum/Entanglement/Witness/DesidePPTThirdMoment.claim
   digest: A dimension-four PPT state violates the third-order realignment bound. -/

import D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite
import D5.S3.Quantum.Entanglement.Witness.RealignmentSchurBound
import D5.S3.Quantum.Information.PartialTraceMutualInformation

/-!
# Third-order realignment separates a PPT state

A rational Gram certificate and an explicit row-Gram eigenbasis give a violation
of Deside–Kala–Cerf (D17) in equal local dimension four.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Matrix Polynomial
open scoped ComplexOrder

namespace D5.S3.Quantum.Entanglement.Witness.DesidePPTThirdMoment

open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open D5.S3.Quantum.Entanglement.Witness.RealignmentSchurBound
  (realign singularVector singularVector_eq_sqrt_rowGram)
open D5.S3.Quantum.Information.PartialTraceMutualInformation (spectral_sum_eq_of_charpoly_prod)

noncomputable section

/-- The order-`n` moment of the singular values of the realigned matrix. -/
def singularMoment {d : ℕ} (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (n : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card (Fin d × Fin d)), singularVector (realign ρ) i ^ n

/-- The real reading of the trace of the order-`n` realignment power. -/
def weakMoment {d : ℕ} (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (n : ℕ) : ℝ :=
  Matrix.trace (realign ρ ^ n) |>.re

/-- The left-hand side of Deside–Kala–Cerf (D17). -/
def criterion {d : ℕ} (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  3 * singularMoment ρ 1 * singularMoment ρ 2 - 2 * singularMoment ρ 3 +
    |weakMoment ρ 1 ^ 3 - 3 * weakMoment ρ 1 * weakMoment ρ 2 + 2 * weakMoment ρ 3|

/-- The universal PPT implication for (D17) on finite equal local factors. -/
def claim : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
    ρ.PosSemidef → ρ.trace = 1 → (partialTranspose ρ).PosSemidef → criterion ρ ≤ 1

private def cycleEdge (i : Fin 3) : Fin 4 × Fin 4 := ![(1, 2), (2, 3), (3, 1)] i

private def numerator : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := fun x y =>
  (if x = (0, 0) ∧ y = (0, 0) then 189 else 0) +
  (if x.1 = x.2 ∧ y.1 = y.2 ∧ x.1 ≠ 0 ∧ y.1 ≠ 0 then 2 else 0) +
  (if x = y ∧ x ∈ [cycleEdge 0, cycleEdge 1, cycleEdge 2] then 4 else 0) +
  (if x = y ∧ x.swap ∈ [cycleEdge 0, cycleEdge 1, cycleEdge 2] then 1 else 0)

private def pptNumerator : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := fun x y =>
  numerator (x.1, y.2) (y.1, x.2)

private def witnessQ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := fun x y => numerator x y / 210

private def witness : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ := witnessQ.map (Rat.castHom ℂ)

private def flagColumn (a : ℚ) (x : Fin 4 × Fin 4) : ℚ := if x = (0, 0) then a else 0

private def coherentColumn (x : Fin 4 × Fin 4) : ℚ := if x.1 = x.2 ∧ x.1 ≠ 0 then 1 else 0

private def edgeColumn (a : ℚ) (x e : Fin 4 × Fin 4) : ℚ := if x = e then a else 0

private def pptEdgeColumn (x : Fin 4 × Fin 4) (i : Fin 3) : ℚ :=
  edgeColumn 2 x (cycleEdge i) + edgeColumn 1 x (cycleEdge i).swap

private def physicalFactor : Matrix (Fin 4 × Fin 4) (Fin 11) ℚ := fun x j =>
  ![flagColumn 13 x, flagColumn 4 x, flagColumn 2 x, coherentColumn x, coherentColumn x,
    edgeColumn 2 x (cycleEdge 0), edgeColumn 2 x (cycleEdge 1), edgeColumn 2 x (cycleEdge 2),
    edgeColumn 1 x (cycleEdge 0).swap, edgeColumn 1 x (cycleEdge 1).swap,
    edgeColumn 1 x (cycleEdge 2).swap] j

private def pptFactor : Matrix (Fin 4 × Fin 4) (Fin 12) ℚ := fun x j =>
  ![flagColumn 13 x, flagColumn 4 x, flagColumn 2 x,
    edgeColumn 1 x (1, 1), edgeColumn 1 x (2, 2), edgeColumn 1 x (3, 3),
    edgeColumn 1 x (1, 1), edgeColumn 1 x (2, 2), edgeColumn 1 x (3, 3),
    pptEdgeColumn x 0, pptEdgeColumn x 1, pptEdgeColumn x 2] j

private theorem cast_transpose {m n : Type*} (A : Matrix m n ℚ) :
    (A.map (Rat.castHom ℂ))ᴴ = Aᵀ.map (Rat.castHom ℂ) := by
  apply Matrix.ext
  intro i j
  change star (A j i : ℂ) = (A j i : ℂ)
  rw [← Complex.ofReal_ratCast]
  simp

private theorem scaled_gram_posSemidef {m : Type*} [Fintype m]
    (B : Matrix (Fin 4 × Fin 4) m ℚ) (M : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ)
    (hM : M = B * Bᵀ) :
    (Matrix.map (fun x y => M x y / 210) (Rat.castHom ℂ)).PosSemidef := by
  have hscale : Matrix.map (fun x y => M x y / 210) (Rat.castHom ℂ) =
      (1 / 210 : ℝ) • (M.map (Rat.castHom ℂ)) := by
    apply Matrix.ext
    intro i j
    change ((M i j / 210 : ℚ) : ℂ) = ((1 / 210 : ℝ) : ℂ) * (M i j : ℂ)
    push_cast
    ring
  rw [hscale, hM, Matrix.map_mul, ← cast_transpose]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by norm_num)

private theorem trace_map_rat (M : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ) :
    (M.map (Rat.castHom ℂ)).trace = (M.trace : ℂ) :=
  (AddMonoidHom.map_trace (Rat.castHom ℂ).toAddMonoidHom M).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks both rectangular Gram products entrywise.
private theorem witness_ppt :
    witness.PosSemidef ∧ witness.trace = 1 ∧ (partialTranspose witness).PosSemidef := by
  have hPhysical : numerator = physicalFactor * physicalFactorᵀ := by decide +kernel
  have hPpt : pptNumerator = pptFactor * pptFactorᵀ := by decide +kernel
  have hTrace : witnessQ.trace = 1 := by decide +kernel
  refine ⟨scaled_gram_posSemidef physicalFactor numerator hPhysical, ?_,
    scaled_gram_posSemidef pptFactor pptNumerator hPpt⟩
  rw [witness, trace_map_rat, hTrace, Rat.cast_one]

private def realignQ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := fun x y =>
  witnessQ (x.1, y.1) (x.2, y.2)

private theorem realign_witness : realign witness = realignQ.map (Rat.castHom ℂ) := by
  apply Matrix.ext
  rintro ⟨i, k⟩ ⟨j, l⟩
  rfl

private theorem weakMoment_witness (n : ℕ) :
    weakMoment witness n = ((realignQ ^ n).trace : ℝ) := by
  unfold weakMoment
  rw [realign_witness]
  change ((RingHom.mapMatrix (Rat.castHom ℂ) realignQ ^ n).trace).re = _
  rw [← map_pow]
  change ((realignQ ^ n).map (Rat.castHom ℂ)).trace.re = _
  rw [trace_map_rat, Complex.ratCast_re]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction evaluates the 16-dimensional rational matrix powers.
private theorem weakMoments :
    weakMoment witness 1 = 69 / 70 ∧ weakMoment witness 2 = 11927 / 14700 ∧
      weakMoment witness 3 = 56264 / 77175 := by
  have h₁ : realignQ.trace = 69 / 70 := by decide +kernel
  have h₂ : (realignQ ^ 2).trace = 11927 / 14700 := by decide +kernel
  have h₃ : (realignQ ^ 3).trace = 56264 / 77175 := by decide +kernel
  simp [weakMoment_witness, h₁, h₂, h₃]

-- The qutrit diagonal sector has Gram numerator 7 I + 14 J.
private def gramQ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := fun x y =>
  let a : ℚ :=
    if x = y then
      if x = (0, 0) then 189 ^ 2
      else if x.1 = 0 ∨ x.2 = 0 then 0
      else if x.1 = x.2 then 21 else 4
    else if x.1 = x.2 ∧ y.1 = y.2 ∧ x.1 ≠ 0 ∧ y.1 ≠ 0 then 14 else 0
  a / 210 ^ 2

private def eigenQ (x : Fin 4 × Fin 4) : ℚ :=
  let a : ℚ :=
    if x = (0, 0) then 189 ^ 2
    else if x.1 = 0 ∨ x.2 = 0 then 0
    else if x = (1, 1) then 49
    else if x.1 = x.2 then 7 else 4
  a / 210 ^ 2

-- The three non-coordinate columns are (1,1,1), (1,-1,0), (1,1,-2).
private def eigenbasis : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := fun x y =>
  if y = (1, 1) then if x.1 = x.2 ∧ x.1 ≠ 0 then 1 else 0
  else if y = (2, 2) then if x = (1, 1) then 1 else if x = (2, 2) then -1 else 0
  else if y = (3, 3) then
    if x = (1, 1) ∨ x = (2, 2) then 1 else if x = (3, 3) then -2 else 0
  else if x = y then 1 else 0

private def eigenbasisInverse : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := fun x y =>
  eigenbasis y x / (if x = (1, 1) then 3 else if x = (2, 2) then 2
    else if x = (3, 3) then 6 else 1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks the rational Gram product and the change of basis.
private theorem gram_charpoly :
    (realign witness * (realign witness)ᴴ).charpoly =
      ∏ x : Fin 4 × Fin 4, (X - C ((eigenQ x : ℝ) : ℂ)) := by
  have hGram : realignQ * realignQᵀ = gramQ := by decide +kernel
  have hRightInverse : eigenbasis * eigenbasisInverse = 1 := by decide +kernel
  have hLeftInverse : eigenbasisInverse * eigenbasis = 1 := by decide +kernel
  have hEigen : gramQ * eigenbasis = eigenbasis * diagonal eigenQ := by decide +kernel
  have hSimilarity : gramQ = eigenbasis * (diagonal eigenQ * eigenbasisInverse) := by
    rw [← Matrix.mul_assoc, ← hEigen, Matrix.mul_assoc _ eigenbasis eigenbasisInverse,
      hRightInverse, Matrix.mul_one]
  have hPoly : gramQ.charpoly = ∏ x : Fin 4 × Fin 4, (X - C (eigenQ x)) := by
    rw [hSimilarity, charpoly_mul_comm, Matrix.mul_assoc, hLeftInverse,
      Matrix.mul_one, charpoly_diagonal]
  rw [realign_witness, cast_transpose, ← Matrix.map_mul, hGram, Matrix.charpoly_map, hPoly,
    Polynomial.map_prod]
  simp

private theorem singularMoment_witness (n : ℕ) :
    singularMoment witness n = ∑ x : Fin 4 × Fin 4, Real.sqrt (eigenQ x : ℝ) ^ n := by
  unfold singularMoment
  simp only [singularVector_eq_sqrt_rowGram]
  let h := (Matrix.posSemidef_self_mul_conjTranspose (realign witness)).isHermitian
  let e : Fin (Fintype.card (Fin 4 × Fin 4)) ≃ (Fin 4 × Fin 4) :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  calc
    (∑ i, Real.sqrt (h.eigenvalues₀ i) ^ n) =
        ∑ x, Real.sqrt (h.eigenvalues x) ^ n := by
      change _ = ∑ x : Fin 4 × Fin 4, Real.sqrt (h.eigenvalues₀ (e.symm x)) ^ n
      exact (e.symm.sum_comp (fun i => Real.sqrt (h.eigenvalues₀ i) ^ n)).symm
    _ = _ := spectral_sum_eq_of_charpoly_prod h (fun x => (eigenQ x : ℝ))
      (fun t => Real.sqrt t ^ n) gram_charpoly

private theorem singularMoments :
    singularMoment witness 1 = (104 + Real.sqrt 7) / 105 ∧
    singularMoment witness 2 = 2984 / 3675 ∧
    singularMoment witness 3 = 337583 / 463050 + Real.sqrt 7 / 661500 := by
  have h₁₈₉ : Real.sqrt (189 ^ 2 / 210 ^ 2) = 189 / 210 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num : 0 ≤ (189 : ℝ)),
      Real.sqrt_sq (by norm_num : 0 ≤ (210 : ℝ))]
  have h₄₉ : Real.sqrt (49 / 210 ^ 2) = 7 / 210 := by
    rw [Real.sqrt_div (by positivity), show (49 : ℝ) = 7 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (7 : ℝ)), Real.sqrt_sq (by norm_num : 0 ≤ (210 : ℝ))]
  have h₇ : Real.sqrt (7 / 210 ^ 2) = Real.sqrt 7 / 210 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num : 0 ≤ (210 : ℝ))]
  have h₄ : Real.sqrt (4 / 210 ^ 2) = 2 / 210 := by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_sq (by norm_num : 0 ≤ (210 : ℝ))]
  have hs : ∀ x : Fin 4 × Fin 4, Real.sqrt (eigenQ x : ℝ) =
      if x = (0, 0) then 189 / 210
      else if x.1 = 0 ∨ x.2 = 0 then 0
      else if x = (1, 1) then 7 / 210
      else if x.1 = x.2 then Real.sqrt 7 / 210 else 2 / 210 := by
    intro x
    unfold eigenQ
    split_ifs <;> push_cast <;> simp [h₁₈₉, h₄₉, h₇, h₄]
  have hsq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 7 ^ 3 = 7 * Real.sqrt 7 := by rw [pow_succ, hsq]
  have hsum (n : ℕ) : singularMoment witness n =
      (189 / 210 : ℝ) ^ n + (7 / 210 : ℝ) ^ n +
        2 * (Real.sqrt 7 / 210) ^ n + 6 * (2 / 210 : ℝ) ^ n + 6 * (0 : ℝ) ^ n := by
    rw [singularMoment_witness]
    simp only [hs, Fintype.sum_prod_type, Fin.sum_univ_four]
    -- Each conditional has closed Fin indices after the two finite sums expand.
    simp (config := { decide := true })
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum]
    ring
  · rw [hsum]
    simp only [div_pow, hsq]
    ring
  · rw [hsum]
    simp only [div_pow, hcube]
    ring

private theorem violation : 1 < criterion witness := by
  obtain ⟨hr₁, hr₂, hr₃⟩ := singularMoments
  obtain ⟨hw₁, hw₂, hw₃⟩ := weakMoments
  have hs : (5 : ℝ) / 2 < Real.sqrt 7 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 5 / 2 by norm_num)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by norm_num)
  have hweak : (69 / 70 : ℝ) ^ 3 - 3 * (69 / 70) * (11927 / 14700) +
      2 * (56264 / 77175) = 25517 / 1543500 := by norm_num
  rw [criterion, hr₁, hr₂, hr₃, hw₁, hw₂, hw₃, hweak, abs_of_nonneg (by norm_num)]
  linarith only [hs]

/-- A PPT density matrix on two four-dimensional factors strictly violates (D17). -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨hρ, htrace, hppt⟩ := witness_ppt
  exact (not_lt_of_ge (h 4 (by decide) witness hρ htrace hppt)) violation

end

end D5.S3.Quantum.Entanglement.Witness.DesidePPTThirdMoment
