/- GID: D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/Optimum
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/HellingerReadout/Optimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Squared Hellinger distance to physical density-matrix readouts has an attained spectral formula. -/

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Real.Sqrt

/-! Squared Hellinger distance to physical readouts of a finite density matrix. -/

open Matrix Unitary
open scoped ComplexOrder ComplexConjugate MatrixOrder Norms.Frobenius

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum


variable {ι : Type} [Fintype ι] [DecidableEq ι]

def tracePair (A B : Matrix ι ι ℂ) : ℝ := (A * B).trace.re

def spectralPart {A : Matrix ι ι ℂ} (h : A.IsHermitian) (part : ℝ → ℝ) : Matrix ι ι ℂ :=
  conjStarAlgAut ℂ _ h.eigenvectorUnitary (diagonal fun i => (part (h.eigenvalues i) : ℂ))

def matrixPos {A : Matrix ι ι ℂ} (h : A.IsHermitian) := spectralPart h (fun x => max x 0)

def matrixNeg {A : Matrix ι ι ℂ} (h : A.IsHermitian) := spectralPart h (fun x => max (-x) 0)

private theorem spectralPart_psd {A : Matrix ι ι ℂ} (h : A.IsHermitian) (part : ℝ → ℝ)
    (partNonneg : ∀ x, 0 ≤ part x) : (spectralPart h part).PosSemidef := by
  rw [spectralPart, conjStarAlgAut_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  exact Matrix.posSemidef_diagonal_iff.mpr (fun i => by exact_mod_cast partNonneg (h.eigenvalues i))

theorem matrixPos_psd {A : Matrix ι ι ℂ} (h : A.IsHermitian) : (matrixPos h).PosSemidef :=
  spectralPart_psd h _ (fun _ => le_max_right _ _)

theorem matrixNeg_psd {A : Matrix ι ι ℂ} (h : A.IsHermitian) : (matrixNeg h).PosSemidef :=
  spectralPart_psd h _ (fun _ => le_max_right _ _)

theorem pos_sub_neg {A : Matrix ι ι ℂ} (h : A.IsHermitian) : matrixPos h - matrixNeg h = A := by
  rw [matrixPos, matrixNeg, spectralPart, spectralPart, ← map_sub]
  conv_rhs => rw [h.spectral_theorem]
  congr 1
  rw [diagonal_sub]
  congr 1
  funext i
  change (↑(max (h.eigenvalues i) 0) : ℂ) - ↑(max (-h.eigenvalues i) 0) = ↑(h.eigenvalues i)
  exact_mod_cast (posPart_sub_negPart (h.eigenvalues i))

theorem neg_mul_pos_zero {A : Matrix ι ι ℂ} (h : A.IsHermitian) : matrixNeg h * matrixPos h = 0 := by
  rw [matrixPos, matrixNeg, spectralPart, spectralPart, ← map_mul, ← map_zero (conjStarAlgAut ℂ _ h.eigenvectorUnitary)]
  congr 1
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases eq : i = j
  · subst j
    simp only [diagonal_apply_eq, Matrix.zero_apply]
    let x := h.eigenvalues i
    change (↑(max (-x) 0) : ℂ) * ↑(max x 0) = 0
    by_cases hx : 0 ≤ x
    · simp [max_eq_right (neg_nonpos.mpr hx)]
    · simp [max_eq_right (le_of_not_ge hx)]
  · simp [diagonal_apply_ne _ eq]

theorem trace_pair_psd (A B : Matrix ι ι ℂ) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ tracePair A B := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  have hp := hb.mul_mul_conjTranspose_same C
  rw [tracePair, star_eq_conjTranspose, ← Matrix.trace_mul_cycle C B Cᴴ]
  exact (Complex.nonneg_iff.mp hp.trace_nonneg).1

theorem positive_part_ne_zero {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (hn : A ≠ 0)
    (trace : 0 ≤ A.trace.re) : matrixPos ha ≠ 0 := by
  intro zero
  have e := pos_sub_neg ha
  rw [zero, zero_sub] at e
  have hp := matrixNeg_psd ha
  have nonneg := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  have realZero : (matrixNeg ha).trace.re = 0 := by
    rw [← e, Matrix.trace_neg, Complex.neg_re] at trace
    linarith
  have cz : (matrixNeg ha).trace = 0 := by
    apply Complex.ext
    · simpa using realZero
    · simpa using (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  rw [hp.trace_eq_zero_iff.mp cz, neg_zero] at e
  exact hn e.symm


omit [DecidableEq ι] in
theorem trace_pair_entry (A B : Matrix ι ι ℂ) :
    tracePair A B = ∑ i, ∑ j, (A i j * B j i).re := by
  simp only [tracePair, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]

theorem frobenius_sq (A : Matrix ι ι ℂ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖A i j‖)

theorem norm_diagonal_sum (A : Matrix ι ι ℂ) (h : A.IsHermitian) :
    tracePair A A = ‖A‖ ^ 2 := by
  rw [trace_pair_entry, frobenius_sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : A j i = conj (A i j) := by
    have hij := congrFun (congrFun h.eq j) i
    simpa [Matrix.conjTranspose_apply] using hij.symm
  rw [e, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

private theorem frobenius_cauchy (A B : Matrix ι ι ℂ) :
    tracePair A B ≤ ‖A‖ * ‖B‖ := by
  rw [trace_pair_entry]
  calc
    (∑ i, ∑ j, (A i j * B j i).re) ≤ ∑ i, ∑ j, ‖A i j‖ * ‖B j i‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [← norm_mul]
      exact Complex.re_le_norm _
    _ ≤ ‖A‖ * ‖B‖ := by
      have cs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι × ι))
        (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at cs
      rw [Finset.sum_comm (f := fun i j => ‖B j i‖ ^ 2)] at cs
      simpa only [← frobenius_sq A, ← frobenius_sq B, Real.sqrt_sq (norm_nonneg _)] using cs

theorem spectral_support {A : Matrix ι ι ℂ} (h : A.IsHermitian)
    (nonzero : A ≠ 0) (trace : 0 ≤ A.trace.re) :
    ∃ Y : Matrix ι ι ℂ, Y.PosSemidef ∧ ‖Y‖ = 1 ∧ tracePair A Y = ‖matrixPos h‖ ∧
      ∀ Z : Matrix ι ι ℂ, Z.PosSemidef → ‖Z‖ = 1 → tracePair A Z ≤ ‖matrixPos h‖ := by
  let P := matrixPos h
  let N := matrixNeg h
  have hp : P.PosSemidef := matrixPos_psd h
  have hn : N.PosSemidef := matrixNeg_psd h
  have d : A = P - N := (pos_sub_neg h).symm
  have pn : 0 < ‖P‖ := norm_pos_iff.mpr (positive_part_ne_zero h nonzero trace)
  refine ⟨(‖P‖⁻¹ : ℝ) • P, ?_, ?_, ?_, fun Z hz normZ => ?_⟩
  · exact hp.smul (by positivity)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ pn.ne']
  · have pair : tracePair A P = ‖P‖ ^ 2 := by
      rw [d, tracePair, sub_mul, neg_mul_pos_zero h, sub_zero]
      exact norm_diagonal_sum P hp.isHermitian
    rw [tracePair, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (‖P‖⁻¹ : ℝ) * tracePair A P = _
    rw [pair]
    field_simp
    rfl
  · have bound := frobenius_cauchy P Z
    rw [normZ, mul_one] at bound
    have minus := trace_pair_psd N Z hn hz
    have pair : tracePair A Z = tracePair P Z - tracePair N Z := by
      rw [d]
      simp [tracePair, sub_mul, Matrix.trace_sub, Complex.sub_re]
    rw [pair]
    linarith


def psdSphere : Set (Matrix ι ι ℂ) := {Y | Y.PosSemidef ∧ ‖Y‖ = 1}

theorem psdSphere_compact : IsCompact (psdSphere : Set (Matrix ι ι ℂ)) := by
  have pclosed : IsClosed {Y : Matrix ι ι ℂ | Y.PosSemidef} := by
    simpa only [← Matrix.nonneg_iff_posSemidef] using
      (isClosed_le continuous_const continuous_id :
        IsClosed {Y : Matrix ι ι ℂ | 0 ≤ Y})
  have e : (psdSphere : Set (Matrix ι ι ℂ)) =
      Metric.sphere (0 : Matrix ι ι ℂ) 1 ∩ {Y | Y.PosSemidef} := by
    apply Set.ext
    intro Y
    change (Y.PosSemidef ∧ ‖Y‖ = 1) ↔ Y ∈ Metric.sphere 0 1 ∧ Y.PosSemidef
    rw [Metric.mem_sphere, dist_zero_right, and_comm]
  rw [e]
  exact (isCompact_sphere (0 : Matrix ι ι ℂ) 1).inter_right pclosed

theorem psdSphere_nonempty [Nonempty ι] : Set.Nonempty (psdSphere : Set (Matrix ι ι ℂ)) := by
  have h : 0 < ‖(1 : Matrix ι ι ℂ)‖ := norm_pos_iff.mpr one_ne_zero
  refine ⟨(‖(1 : Matrix ι ι ℂ)‖⁻¹ : ℝ) • (1 : Matrix ι ι ℂ), PosSemidef.one.smul (by positivity), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ h.ne']

def affinity (s : Matrix ι ι ℝ) (Y : Matrix ι ι ℂ) : ℝ :=
  ∑ i, ∑ j, s i j * ‖Y i j‖

omit [DecidableEq ι] in
private theorem continuous_affinity (s : Matrix ι ι ℝ) :
    Continuous (affinity s) := by
  unfold affinity
  fun_prop

theorem affinity_max [Nonempty ι] (s : Matrix ι ι ℝ) :
    ∃ Y : Matrix ι ι ℂ, Y ∈ psdSphere ∧
      ∀ Z : Matrix ι ι ℂ, Z ∈ psdSphere → affinity s Z ≤ affinity s Y := by
  obtain ⟨Y, hy, order⟩ := psdSphere_compact.exists_isMaxOn psdSphere_nonempty
    (continuous_affinity s).continuousOn
  exact ⟨Y, hy, fun Z hz => order hz⟩


def phaseOf (z : ℂ) : ℂ :=
  if z = 0 then 1 else (‖z‖⁻¹ : ℝ) • z

theorem norm_phase (z : ℂ) : ‖phaseOf z‖ = 1 := by
  by_cases hz : z = 0
  · simp [phaseOf, hz]
  · rw [phaseOf, ite_eq_right hz, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private theorem phase_conj (z : ℂ) : phaseOf (conj z) = conj (phaseOf z) := by
  by_cases hz : z = 0
  · simp [phaseOf, hz]
  · have hc : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hz
    simp only [phaseOf, ite_eq_right hc, ite_eq_right hz, Complex.norm_conj, Complex.real_smul,
      map_mul, Complex.conj_ofReal]

theorem phase_alignment (z : ℂ) : phaseOf z * conj z = ‖z‖ := by
  by_cases hz : z = 0
  · simp [phaseOf, hz]
  · rw [phaseOf, ite_eq_right hz, Complex.real_smul, mul_assoc, mul_comm z,
      ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm]
    exact_mod_cast (show ‖z‖⁻¹ * ‖z‖ ^ 2 = ‖z‖ by
      field_simp [norm_ne_zero_iff.mpr hz])

private theorem real_phase_of_nonneg (r : ℝ) (hr : 0 ≤ r) :
    phaseOf (r : ℂ) = 1 := by
  rcases hr.eq_or_lt with h | h
  · simp [phaseOf, ← h]
  · rw [phaseOf, ite_eq_right (Complex.ofReal_ne_zero.mpr h.ne'), Complex.norm_real,
      Real.norm_of_nonneg h.le, Complex.real_smul]
    exact_mod_cast inv_mul_cancel₀ h.ne'

def PhaseLift (s : Matrix ι ι ℝ) (M : Matrix ι ι ℂ) : Prop :=
  M.IsHermitian ∧ (∀ i j, ‖M i j‖ = s i j) ∧ (∀ i, M i i = (s i i : ℂ))

omit [DecidableEq ι] in
theorem phase_upper (s : Matrix ι ι ℝ) (M Y : Matrix ι ι ℂ)
    (hm : PhaseLift s M) (hy : Y.IsHermitian) :
    tracePair M Y ≤ affinity s Y := by
  rw [trace_pair_entry, affinity]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have eq : Y j i = conj (Y i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hy.eq j) i).symm
  rw [eq, ← Complex.norm_conj (Y i j), ← hm.2.1 i j, ← norm_mul]
  exact Complex.re_le_norm _

omit [DecidableEq ι] in
theorem matching_phase (s : Matrix ι ι ℝ) (hs : ∀ i j, 0 ≤ s i j) (sym : sᵀ = s)
    (Y : Matrix ι ι ℂ) (hy : Y.PosSemidef) :
    ∃ M : Matrix ι ι ℂ, PhaseLift s M ∧ tracePair M Y = affinity s Y := by
  let M : Matrix ι ι ℂ := fun i j => (s i j : ℂ) * phaseOf (Y i j)
  have eq (i j : ι) : Y j i = conj (Y i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hy.isHermitian.eq j) i).symm
  have symm (i j : ι) : s j i = s i j := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun sym i) j
  refine ⟨M, ⟨?_, ?_, ?_⟩, ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    change conj ((s j i : ℂ) * phaseOf (Y j i)) = (s i j : ℂ) * phaseOf (Y i j)
    rw [symm, map_mul, Complex.conj_ofReal, eq, phase_conj, Complex.conj_conj]
  · intro i j
    change ‖(s i j : ℂ) * phaseOf (Y i j)‖ = s i j
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg (hs i j)]
  · intro i
    have d := Complex.nonneg_iff.mp (hy.diag_nonneg (i := i))
    have reCast : (Y i i : ℂ) = ((Y i i).re : ℂ) := Complex.ext (by simp) (by simpa using d.2.symm)
    change (s i i : ℂ) * phaseOf (Y i i) = ↑(s i i)
    rw [reCast, real_phase_of_nonneg _ d.1, mul_one]
  · rw [trace_pair_entry, affinity]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change ((s i j : ℂ) * phaseOf (Y i j) * Y j i).re = s i j * ‖Y i j‖
    rw [eq i j, mul_assoc, phase_alignment]
    simp [Complex.mul_re]


omit [DecidableEq ι] in
theorem phase_has_support {s : Matrix ι ι ℝ} (hs : ∀ i j, 0 ≤ s i j)
    (nonzero : s ≠ 0) {M : Matrix ι ι ℂ} (lift : PhaseLift s M) :
    M ≠ 0 ∧ 0 ≤ M.trace.re := by
  constructor
  · intro zero
    apply nonzero
    ext i j
    have e := lift.2.1 i j
    simpa [zero] using e.symm
  · rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by
      rw [Matrix.diag_apply, lift.2.2 i, Complex.ofReal_re]
      exact hs i i

theorem spectral_affinity_max [Nonempty ι] (s : Matrix ι ι ℝ)
    (hs : ∀ i j, 0 ≤ s i j) (sym : sᵀ = s) (nonzero : s ≠ 0) :
    ∃ (M : Matrix ι ι ℂ) (lift : PhaseLift s M) (Y : Matrix ι ι ℂ),
      Y ∈ psdSphere ∧ affinity s Y = ‖matrixPos lift.1‖ ∧
      (∀ Z : Matrix ι ι ℂ, Z ∈ psdSphere → affinity s Z ≤ affinity s Y) ∧
      ∀ (N : Matrix ι ι ℂ) (other : PhaseLift s N), ‖matrixPos other.1‖ ≤ ‖matrixPos lift.1‖ := by
  obtain ⟨Y, hy, maxY⟩ := affinity_max s
  obtain ⟨M, lift, align⟩ := matching_phase s hs sym Y hy.1
  obtain ⟨mn, mt⟩ := phase_has_support hs nonzero lift
  obtain ⟨W, wp, wn, pair, bound⟩ := spectral_support lift.1 mn mt
  have fromY : affinity s Y ≤ ‖matrixPos lift.1‖ := align ▸ bound Y hy.1 hy.2
  have toY : ‖matrixPos lift.1‖ ≤ affinity s Y :=
    pair ▸ (phase_upper s M W lift wp.isHermitian).trans (maxY W ⟨wp, wn⟩)
  have exactValue := le_antisymm fromY toY
  refine ⟨M, lift, Y, hy, exactValue, maxY, fun N other => ?_⟩
  obtain ⟨nn, nt⟩ := phase_has_support hs nonzero other
  obtain ⟨Z, zp, zn, zpair, _⟩ := spectral_support other.1 nn nt
  rw [← zpair, ← exactValue]
  exact (phase_upper s N Z other zp.isHermitian).trans (maxY Z ⟨zp, zn⟩)


def symmetricRoots (p : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => (Real.sqrt (p i j) + Real.sqrt (p j i)) / 2

omit [Fintype ι] [DecidableEq ι] in
theorem symmetricRoots_nonneg (p : Matrix ι ι ℝ) (i j : ι) : 0 ≤ symmetricRoots p i j :=
  div_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)

omit [Fintype ι] [DecidableEq ι] in
theorem symmetricRoots_sym (p : Matrix ι ι ℝ) : (symmetricRoots p)ᵀ = symmetricRoots p := by
  ext i j
  simp only [Matrix.transpose_apply, symmetricRoots]
  rw [add_comm]

omit [DecidableEq ι] in
theorem symmetricRoots_ne_zero (p : Matrix ι ι ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (total : ∑ i, ∑ j, p i j = 1) : symmetricRoots p ≠ 0 := by
  intro zero
  have entries (i j : ι) : p i j = 0 := by
    have a := congrFun (congrFun zero i) j
    change (Real.sqrt (p i j) + Real.sqrt (p j i)) / 2 = 0 at a
    have ha : Real.sqrt (p i j) = 0 :=
      le_antisymm (by linarith [Real.sqrt_nonneg (p j i)]) (Real.sqrt_nonneg _)
    simpa [ha] using (Real.sq_sqrt (hp i j)).symm
  simp [entries] at total

def physicalReadout (Y : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  fun i j => ‖Y i j‖ ^ 2 / (Y * Y).trace.re

def hellingerSq (p q : Matrix ι ι ℝ) : ℝ := 1 - ∑ i, ∑ j, Real.sqrt (p i j * q i j)

theorem normal_affinity (p : Matrix ι ι ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (Y : Matrix ι ι ℂ) (hy : Y ∈ psdSphere) :
    hellingerSq p (physicalReadout Y) = 1 - affinity (symmetricRoots p) Y := by
  have s : (Y * Y).trace.re = 1 := by
    change tracePair Y Y = 1
    rw [norm_diagonal_sum Y hy.1.isHermitian, hy.2, one_pow]
  have normSym (i j : ι) : ‖Y j i‖ = ‖Y i j‖ := by
    have eq : Y j i = conj (Y i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hy.1.isHermitian.eq j) i).symm
    rw [eq, Complex.norm_conj]
  have eq (i j : ι) : Real.sqrt (p i j * physicalReadout Y i j) =
      Real.sqrt (p i j) * ‖Y i j‖ := by
    rw [physicalReadout, s, div_one, Real.sqrt_mul (hp i j), Real.sqrt_sq (norm_nonneg _)]
  have reverseSum : (∑ i, ∑ j, Real.sqrt (p j i) * ‖Y i j‖) =
      ∑ i, ∑ j, Real.sqrt (p i j) * ‖Y i j‖ := by
    rw [Finset.sum_comm]
    simp_rw [normSym]
  unfold hellingerSq affinity
  simp_rw [eq, symmetricRoots, add_div, add_mul, div_mul_eq_mul_div, Finset.sum_add_distrib, ← Finset.sum_div,
    reverseSum]
  ring


def Density (Y : Matrix ι ι ℂ) : Prop := Y.PosSemidef ∧ Y.trace = 1

private theorem psd_readout_scale (Y : Matrix ι ι ℂ) (hy : Y.PosSemidef)
    (c : ℝ) (hc : 0 < c) : physicalReadout (c • Y) = physicalReadout Y := by
  have denA : (Y * Y).trace.re = ‖Y‖ ^ 2 := norm_diagonal_sum Y hy.isHermitian
  have denB : ((c • Y) * (c • Y)).trace.re = ‖c • Y‖ ^ 2 :=
    norm_diagonal_sum _ (hy.smul hc.le).isHermitian
  ext i j
  simp only [physicalReadout, denA, denB, Matrix.smul_apply, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]

theorem psd_to_density (Y : Matrix ι ι ℂ) (hy : Y ∈ psdSphere) :
    ∃ R : Matrix ι ι ℂ, Density R ∧ physicalReadout R = physicalReadout Y := by
  have ny : Y ≠ 0 := by
    intro z
    have normOne := hy.2
    simp [z] at normOne
  have tracePos : 0 < Y.trace.re := by
    have traceNonneg := Complex.nonneg_iff.mp hy.1.trace_nonneg
    refine lt_of_le_of_ne traceNonneg.1 ?_
    intro reZero
    have z : Y.trace = 0 := Complex.ext (by simpa using reZero.symm)
      (by simpa using traceNonneg.2.symm)
    exact ny (hy.1.trace_eq_zero_iff.mp z)
  let c := (Y.trace.re)⁻¹
  refine ⟨c • Y, ⟨hy.1.smul (inv_nonneg.mpr tracePos.le), ?_⟩,
    psd_readout_scale Y hy.1 c (inv_pos.mpr tracePos)⟩
  have hreal : Y.trace = (Y.trace.re : ℂ) := Complex.ext (by simp)
    (by simpa using (Complex.nonneg_iff.mp hy.1.trace_nonneg).2.symm)
  rw [Matrix.trace_smul, Complex.real_smul, hreal]
  exact_mod_cast inv_mul_cancel₀ tracePos.ne'

theorem density_to_psd_sphere (Y : Matrix ι ι ℂ) (hy : Density Y) :
    ∃ R : Matrix ι ι ℂ, R ∈ psdSphere ∧ physicalReadout R = physicalReadout Y := by
  have hn : 0 < ‖Y‖ := norm_pos_iff.mpr (by
    intro z
    have e := hy.2
    simp [z] at e)
  let c := ‖Y‖⁻¹
  refine ⟨c • Y, ⟨hy.1.smul (inv_nonneg.mpr hn.le), ?_⟩,
    psd_readout_scale Y hy.1 c (inv_pos.mpr hn)⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']

theorem hellinger_minimum [Nonempty ι] (p : Matrix ι ι ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (total : ∑ i, ∑ j, p i j = 1) :
    ∃ (M : Matrix ι ι ℂ) (lift : PhaseLift (symmetricRoots p) M) (Y : Matrix ι ι ℂ),
      Density Y ∧ hellingerSq p (physicalReadout Y) = 1 - ‖matrixPos lift.1‖ ∧
      (∀ Z : Matrix ι ι ℂ, Density Z →
        hellingerSq p (physicalReadout Y) ≤ hellingerSq p (physicalReadout Z)) ∧
      ∀ (N : Matrix ι ι ℂ) (other : PhaseLift (symmetricRoots p) N),
        ‖matrixPos other.1‖ ≤ ‖matrixPos lift.1‖ := by
  obtain ⟨M, lift, Y, hy, value, best, maxM⟩ := spectral_affinity_max (symmetricRoots p)
    (symmetricRoots_nonneg p) (symmetricRoots_sym p) (symmetricRoots_ne_zero p hp total)
  obtain ⟨R, hr, same⟩ := psd_to_density Y hy
  refine ⟨M, lift, R, hr, ?_, fun Z hz => ?_, maxM⟩
  · rw [same, normal_affinity p hp Y hy, value]
  · obtain ⟨W, hw, equal⟩ := density_to_psd_sphere Z hz
    rw [same, ← equal, normal_affinity p hp Y hy, normal_affinity p hp W hw]
    linarith [best W hw]

theorem spectral_bound_all {A : Matrix ι ι ℂ} (h : A.IsHermitian)
    (Z : Matrix ι ι ℂ) (hz : Z.PosSemidef) :
    tracePair A Z ≤ ‖matrixPos h‖ * ‖Z‖ := by
  have b := frobenius_cauchy (matrixPos h) Z
  have n := trace_pair_psd (matrixNeg h) Z (matrixNeg_psd h) hz
  have eq : tracePair A Z = tracePair (matrixPos h) Z - tracePair (matrixNeg h) Z := by
    change (A * Z).trace.re = _
    conv_lhs => rw [← pos_sub_neg h, sub_mul, Matrix.trace_sub, Complex.sub_re]
    rfl
  rw [eq]
  linarith

theorem frobenius_spectral_part {A : Matrix ι ι ℂ} (h : A.IsHermitian)
    (part : ℝ → ℝ) (nonneg : ∀ r, 0 ≤ part r) :
    ‖spectralPart h part‖ ^ 2 = ∑ i, (part (h.eigenvalues i)) ^ 2 := by
  let d : ι → ℂ := fun i => part (h.eigenvalues i)
  rw [← norm_diagonal_sum _ (spectralPart_psd h part nonneg).isHermitian, tracePair]
  change (conjStarAlgAut ℂ _ h.eigenvectorUnitary (diagonal d) *
    conjStarAlgAut ℂ _ h.eigenvectorUnitary (diagonal d)).trace.re = _
  rw [← map_mul, diagonal_mul_diagonal, conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal,
    Complex.re_sum]
  simp [d, ← Complex.ofReal_mul, sq]

end D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum
