/- GID: D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/ThreeLabels
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/HellingerReadout/ThreeLabels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A target supported on three labels has a phase-free squared Hellinger optimum. -/

import D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum
import D5.S3.Quantum.Divergence.ThreeByThreeModulusEntropy

/-! Entrywise modulus preserves positivity for three labels, yielding the phase-free optimum. -/

open Matrix Unitary
open scoped ComplexOrder ComplexConjugate MatrixOrder Norms.Frobenius

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.ThreeLabels

open RHLinalg

open Optimum

open D5.S3.Quantum.Divergence.ThreeByThreeModulusEntropy (entryModulus entryModulus_posSemidef)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def inclusion (e : Fin 3 ↪ ι) : Matrix ι (Fin 3) ℂ :=
  fun i a => if i = e a then 1 else 0

private def onThree (e : Fin 3 ↪ ι) (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  inclusion e * entryModulus (Y.submatrix e e) * (inclusion e)ᴴ

private theorem onThree_psd (e : Fin 3 ↪ ι) (X : Matrix ι ι ℂ) (hx : X.PosSemidef) :
    (onThree e X).PosSemidef :=
  (entryModulus_posSemidef (hx.submatrix e)).mul_mul_conjTranspose_same _

omit [Fintype ι] in
private theorem onThree_entry (e : Fin 3 ↪ ι) (X : Matrix ι ι ℂ) (a b : Fin 3) :
    onThree e X (e a) (e b) = (‖X (e a) (e b)‖ : ℂ) := by
  simp [onThree, Matrix.mul_apply, Matrix.conjTranspose_apply, inclusion,
    e.injective.eq_iff, entryModulus]

omit [Fintype ι] in
private theorem onThree_off_left (e : Fin 3 ↪ ι) (X : Matrix ι ι ℂ) (i j : ι)
    (hi : i ∉ Set.range e) : onThree e X i j = 0 := by
  have zero (a : Fin 3) : inclusion e i a = 0 := by
    simp only [inclusion]
    exact ite_eq_right (fun eq => hi ⟨a, eq.symm⟩)
  simp [onThree, Matrix.mul_apply, zero]

omit [Fintype ι] in
private theorem onThree_off_right (e : Fin 3 ↪ ι) (X : Matrix ι ι ℂ) (i j : ι)
    (hj : j ∉ Set.range e) : onThree e X i j = 0 := by
  have zero (a : Fin 3) : inclusion e j a = 0 := by
    simp only [inclusion]
    exact ite_eq_right (fun eq => hj ⟨a, eq.symm⟩)
  simp [onThree, Matrix.mul_apply, Matrix.conjTranspose_apply, zero]

private theorem onThree_norm (e : Fin 3 ↪ ι) (X : Matrix ι ι ℂ) :
    ‖onThree e X‖ ≤ ‖X‖ := by
  have entry (i j : ι) : ‖onThree e X i j‖ ≤ ‖X i j‖ := by
    by_cases hi : i ∈ Set.range e
    · by_cases hj : j ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hi
        obtain ⟨b, rfl⟩ := hj
        rw [onThree_entry, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      · rw [onThree_off_right e X i j hj, norm_zero]
        exact norm_nonneg _
    · rw [onThree_off_left e X i j hi, norm_zero]
      exact norm_nonneg _
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [frobenius_sq, frobenius_sq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (entry i j) 2


omit [Fintype ι] [DecidableEq ι] in
private theorem zero_phase (s : Matrix ι ι ℝ) (hs : ∀ i j, 0 ≤ s i j)
    (sym : sᵀ = s) : PhaseLift s (s.map Complex.ofReal) := by
  refine ⟨?_, fun i j => ?_, fun _ => rfl⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    change conj (↑(s j i) : ℂ) = ↑(s i j)
    rw [Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun sym i) j)
  · change ‖(↑(s i j) : ℂ)‖ = s i j
    exact (Complex.norm_real _).trans (Real.norm_of_nonneg (hs i j))

private theorem onThree_affinity (e : Fin 3 ↪ ι) (s : Matrix ι ι ℝ)
    (h : ∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e → s i j = 0)
    (Y : Matrix ι ι ℂ) (hy : Y.IsHermitian) :
    tracePair (s.map Complex.ofReal) (onThree e Y) = affinity s Y := by
  rw [trace_pair_entry, affinity]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ((↑(s i j) : ℂ) * onThree e Y j i).re = s i j * ‖Y i j‖
  by_cases hi : i ∈ Set.range e
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      have eq : Y (e b) (e a) = conj (Y (e a) (e b)) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hy.eq (e b)) (e a)).symm
      rw [onThree_entry, eq, Complex.norm_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    · simp [h i j (Or.inr hj)]
  · simp [h i j (Or.inl hi)]

theorem hellinger_minimum_three (e : Fin 3 ↪ ι) (p : Matrix ι ι ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (total : ∑ i, ∑ j, p i j = 1)
    (supported : ∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e → p i j = 0) :
    ∃ (h : ((symmetricRoots p).map Complex.ofReal).IsHermitian) (Y : Matrix ι ι ℂ),
      Density Y ∧ hellingerSq p (physicalReadout Y) = 1 - ‖hermPosPart h‖ ∧
      ∀ Z : Matrix ι ι ℂ, Density Z →
        hellingerSq p (physicalReadout Y) ≤ hellingerSq p (physicalReadout Z) := by
  let s := symmetricRoots p
  let A := s.map Complex.ofReal
  have lift : PhaseLift s A := zero_phase s (symmetricRoots_nonneg p) (symmetricRoots_sym p)
  have rootSupport (i j : ι) (h : i ∉ Set.range e ∨ j ∉ Set.range e) : s i j = 0 := by
    change (Real.sqrt (p i j) + Real.sqrt (p j i)) / 2 = 0
    rw [supported i j h, supported j i h.symm]
    simp
  obtain ⟨nonzero, tr⟩ := phase_has_support (symmetricRoots_nonneg p)
    (symmetricRoots_ne_zero p hp total) lift
  obtain ⟨Y, yp, yn, value, _⟩ := spectral_support lift.1 nonzero tr
  have allBound (Z : Matrix ι ι ℂ) (hz : Z ∈ psdSphere) :
      affinity s Z ≤ ‖hermPosPart lift.1‖ := by
    rw [← onThree_affinity e s rootSupport Z hz.1.isHermitian]
    calc
      tracePair A (onThree e Z) ≤ ‖hermPosPart lift.1‖ * ‖onThree e Z‖ :=
        spectral_bound_all lift.1 _ (onThree_psd e Z hz.1)
      _ ≤ ‖hermPosPart lift.1‖ * ‖Z‖ :=
        mul_le_mul_of_nonneg_left (onThree_norm e Z) (norm_nonneg _)
      _ = ‖hermPosPart lift.1‖ := by rw [hz.2, mul_one]
  have exactValue : affinity s Y = ‖hermPosPart lift.1‖ := by
    apply le_antisymm (allBound Y ⟨yp, yn⟩)
    rw [← value]
    exact phase_upper s A Y lift yp.isHermitian
  obtain ⟨R, hr, same⟩ := psd_to_density Y ⟨yp, yn⟩
  refine ⟨lift.1, R, hr, ?_, fun Z hz => ?_⟩
  · rw [same, normal_affinity p hp Y ⟨yp, yn⟩, exactValue]
  · obtain ⟨Q, hq, equal⟩ := density_to_psd_sphere Z hz
    rw [same, ← equal, normal_affinity p hp Y ⟨yp, yn⟩, normal_affinity p hp Q hq]
    linarith [allBound Q hq]

end D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.ThreeLabels
