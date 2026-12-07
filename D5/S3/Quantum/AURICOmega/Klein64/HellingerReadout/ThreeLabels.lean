/- GID: D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/ThreeLabels
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/HellingerReadout/ThreeLabels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [gid:D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/Optimum]
   utility: none
   digest: A target supported on three labels has a phase-free squared Hellinger optimum. -/

import D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Entrywise modulus preserves positivity for three labels, yielding the phase-free optimum. -/

open Matrix Unitary
open scoped ComplexOrder ComplexConjugate MatrixOrder Norms.Frobenius

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.ThreeLabels

open Optimum

noncomputable section

abbrev CM3 := Matrix (Fin 3) (Fin 3) ℂ

private def pairMinor (A : CM3) (i j : Fin 3) : ℂ :=
  A i i * A j j - A i j * A j i

private theorem det_add_scalar (A : CM3) (s : ℂ) :
    (A + s • (1 : CM3)).det =
      s ^ 3 + A.trace * s ^ 2 +
        (pairMinor A 0 1 + pairMinor A 0 2 + pairMinor A 1 2) * s + A.det := by
  simp [Matrix.det_fin_three, Matrix.trace_fin_three, pairMinor]
  ring

private theorem posSemidef_of_nonneg_minors (A : CM3) (h : A.IsHermitian)
    (diag : ∀ i, 0 ≤ (A i i).re)
    (pairs : 0 ≤ (pairMinor A 0 1).re ∧ 0 ≤ (pairMinor A 0 2).re ∧ 0 ≤ (pairMinor A 1 2).re)
    (det : 0 ≤ A.det.re) : A.PosSemidef := by
  apply h.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  by_contra! neg
  let t := -h.eigenvalues i
  have ht : 0 < t := neg_pos.mpr neg
  have td : 0 ≤ A.trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun j _ => diag j
  have detpos : 0 < (A + (t : ℂ) • (1 : CM3)).det.re := by
    rw [det_add_scalar]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      ← Complex.ofReal_pow, mul_zero, sub_zero]
    have h3 : 0 < t ^ 3 := pow_pos ht 3
    have h2 : 0 ≤ A.trace.re * t ^ 2 := mul_nonneg td (sq_nonneg t)
    have h1 : 0 ≤ (pairMinor A 0 1).re * t + (pairMinor A 0 2).re * t + (pairMinor A 1 2).re * t :=
      add_nonneg (add_nonneg (mul_nonneg pairs.1 ht.le) (mul_nonneg pairs.2.1 ht.le))
        (mul_nonneg pairs.2.2 ht.le)
    simp only [add_mul]
    linarith
  have nz : (A + (t : ℂ) • (1 : CM3)).det ≠ 0 := by
    intro z
    rw [z, Complex.zero_re] at detpos
    exact (lt_irrefl _ detpos)
  have un : IsUnit (A + (t : ℂ) • (1 : CM3)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr nz)
  have inj := Matrix.mulVec_injective_of_isUnit un
  have zero : (A + (t : ℂ) • (1 : CM3)) *ᵥ ⇑(h.eigenvectorBasis i) = 0 := by
    rw [Matrix.add_mulVec, h.mulVec_eigenvectorBasis, Matrix.smul_mulVec, Matrix.one_mulVec,
      ]
    funext j
    simp [Pi.add_apply, Pi.smul_apply, Complex.real_smul, t]
  have contrad := inj (zero.trans (Matrix.mulVec_zero _).symm)
  have basisZero : h.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 (by simpa using contrad)
  have n := h.eigenvectorBasis.norm_eq_one i
  simp [basisZero] at n


def entryAbs (A : CM3) : CM3 := A.map fun z => (‖z‖ : ℂ)

private theorem entry_conj {A : CM3} (h : A.IsHermitian) (i j : Fin 3) :
    A j i = conj (A i j) := by
  simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.eq j) i).symm

private theorem diag_real {A : CM3} (h : A.IsHermitian) (i : Fin 3) :
    A i i = ((A i i).re : ℂ) := by
  have hi := congrArg Complex.im (entry_conj h i i)
  simp only [Complex.conj_im] at hi
  exact Complex.ext (by simp) (by simpa using (show (A i i).im = 0 by linarith))

private theorem det_entries (A : CM3) (h : A.IsHermitian) :
    A.det.re =
      (A 0 0).re * (A 1 1).re * (A 2 2).re -
      (A 0 0).re * ‖A 1 2‖ ^ 2 -
      (A 1 1).re * ‖A 0 2‖ ^ 2 -
      (A 2 2).re * ‖A 0 1‖ ^ 2 +
      2 * ((A 0 1) * (A 1 2) * conj (A 0 2)).re := by
  rw [Matrix.det_fin_three, entry_conj h 0 1, entry_conj h 0 2, entry_conj h 1 2]
  have d (i : Fin 3) : (A i i).im = 0 := by
    have eq := congrArg Complex.im (entry_conj h i i)
    simp only [Complex.conj_im] at eq
    linarith
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, d, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem entryAbs_psd (A : CM3) (h : A.PosSemidef) : (entryAbs A).PosSemidef := by
  let C := entryAbs A
  have hc : C.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    change conj ((‖A j i‖ : ℝ) : ℂ) = (‖A i j‖ : ℝ)
    rw [entry_conj h.isHermitian i j, Complex.norm_conj, Complex.conj_ofReal]
  have diagonal (i : Fin 3) : C i i = A i i := by
    have d := Complex.nonneg_iff.mp (h.diag_nonneg (i := i))
    change ((‖A i i‖ : ℝ) : ℂ) = A i i
    rw [diag_real h.isHermitian i, Complex.norm_real, Real.norm_of_nonneg d.1]
  have pair (i j : Fin 3) : 0 ≤ (pairMinor C i j).re := by
    have P := h.submatrix ![i, j]
    have dp := (Complex.nonneg_iff.mp P.det_nonneg).1
    have e : (A.submatrix ![i, j] ![i, j]).det = pairMinor A i j := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, pairMinor]
    rw [e] at dp
    have equal : pairMinor C i j = pairMinor A i j := by
      rw [pairMinor, pairMinor, diagonal, diagonal]
      congr 1
      change (↑‖A i j‖ : ℂ) * ↑‖A j i‖ = A i j * A j i
      rw [entry_conj h.isHermitian i j, Complex.norm_conj, mul_comm (A i j),
        ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm]
      push_cast
      ring
    rwa [equal]
  have normSame (i j : Fin 3) : ‖C i j‖ = ‖A i j‖ := by
    change ‖(↑‖A i j‖ : ℂ)‖ = ‖A i j‖
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have detMon : A.det.re ≤ C.det.re := by
    have tri := Complex.re_le_norm (A 0 1 * A 1 2 * conj (A 0 2))
    rw [norm_mul, norm_mul, Complex.norm_conj] at tri
    rw [det_entries C hc, det_entries A h.isHermitian, diagonal, diagonal, diagonal,
      normSame, normSame, normSame]
    have realTerm :
        ((C 0 1) * (C 1 2) * conj (C 0 2)).re = ‖A 0 1‖ * ‖A 1 2‖ * ‖A 0 2‖ := by
      change ((↑‖A 0 1‖ : ℂ) * ↑‖A 1 2‖ * conj (↑‖A 0 2‖ : ℂ)).re = _
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [realTerm]
    linarith
  refine posSemidef_of_nonneg_minors C hc (fun i => ?_) ⟨pair 0 1, pair 0 2, pair 1 2⟩
    ((Complex.nonneg_iff.mp h.det_nonneg).1.trans detMon)
  rw [diagonal]
  exact (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1

end

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def inclusion (e : Fin 3 ↪ ι) : Matrix ι (Fin 3) ℂ :=
  fun i a => if i = e a then 1 else 0

private def onThree (e : Fin 3 ↪ ι) (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  inclusion e * entryAbs (Y.submatrix e e) * (inclusion e)ᴴ

private theorem onThree_psd (e : Fin 3 ↪ ι) (X : Matrix ι ι ℂ) (hx : X.PosSemidef) :
    (onThree e X).PosSemidef :=
  (entryAbs_psd _ (hx.submatrix e)).mul_mul_conjTranspose_same _

omit [Fintype ι] in
private theorem onThree_entry (e : Fin 3 ↪ ι) (X : Matrix ι ι ℂ) (a b : Fin 3) :
    onThree e X (e a) (e b) = (‖X (e a) (e b)‖ : ℂ) := by
  simp [onThree, Matrix.mul_apply, Matrix.conjTranspose_apply, inclusion,
    e.injective.eq_iff, entryAbs]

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
      Density Y ∧ hellingerSq p (physicalReadout Y) = 1 - ‖matrixPos h‖ ∧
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
      affinity s Z ≤ ‖matrixPos lift.1‖ := by
    rw [← onThree_affinity e s rootSupport Z hz.1.isHermitian]
    calc
      tracePair A (onThree e Z) ≤ ‖matrixPos lift.1‖ * ‖onThree e Z‖ :=
        spectral_bound_all lift.1 _ (onThree_psd e Z hz.1)
      _ ≤ ‖matrixPos lift.1‖ * ‖Z‖ :=
        mul_le_mul_of_nonneg_left (onThree_norm e Z) (norm_nonneg _)
      _ = ‖matrixPos lift.1‖ := by rw [hz.2, mul_one]
  have exactValue : affinity s Y = ‖matrixPos lift.1‖ := by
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
