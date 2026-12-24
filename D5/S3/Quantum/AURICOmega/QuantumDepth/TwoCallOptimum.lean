/- GID: D5/S3/Quantum/AURICOmega/QuantumDepth/TwoCallOptimum
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Optimal physical measurements for two ordinary calls. -/

import D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallDensities

/-! Optimal two-outcome measurements for the physical tensor-square reuse channel. -/

open Matrix Finset
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.QuantumDepth.AxisDephasing
open D5.S3.Quantum.AURICOmega.QuantumDepth.ResidueLaw
open D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall (Residues sideClass)
open scoped ComplexOrder
open D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallDensities

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallOptimum

private theorem transpose_conjTranspose_basis : (complexBasisᵀ)ᴴ = complexBasis := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, complexBasis, Matrix.map_apply]

private theorem coefficient_norm (ψ : Cell → ℂ) :
    ∑ a : Cell, Complex.normSq (amplitudes ψ a) = ∑ a : Cell, Complex.normSq (ψ a) := by
  have dot (x : Cell → ℂ) : ((∑ a : Cell, Complex.normSq (x a) : ℝ) : ℂ) = star x ⬝ᵥ x := by
    simp only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.star_def, dotProduct,
      Pi.star_apply]
  have orth : complexBasis * complexBasisᵀ = 1 := by
    have h := congrArg (fun M : Matrix Cell Cell ℚ => M.map (Rat.castHom ℂ))
      axisBasisMatrix_right_inverse
    simpa only [complexBasis, Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_one _ (map_zero _) (map_one _)] using h
  apply Complex.ofReal_injective
  rw [dot, dot, amplitudes, Matrix.star_mulVec, transpose_conjTranspose_basis]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, orth, Matrix.one_mulVec]

/-- The exact no-reference pure two-register optimum of the diagonal physical
experiment is attained precisely on the nine normalized bilateral axis lines. -/

private theorem classical_effect_optimal_lines (ψ : Cell → ℂ)
    (normalized : ∑ x : Cell, Complex.normSq (ψ x) = 1) (n : ℕ) :
    let p := zeroResidueMass (n+2)
    let law (ρ : ℝ) (t : Residues × Cell) :=
      pairLaw ρ t.1 * Complex.normSq (amplitudes ψ t.2)
    (∃ effect : Cell → ℝ, (∀ j, 0 ≤ effect j ∧ effect j ≤ 1) ∧
      mixedSuccess (law 0) (law p) (fun t => move t.1 t.2) effect = 1-(1-p)^2/2) ↔
      ∃ i : Cell, nonidentity i = true ∧ ∃ z : ℂ, z ≠ 0 ∧
        ψ = z • (fun x : Cell => (axisPairInput i x : ℂ)) := by
  have hsum : ∑ x : Cell, Complex.normSq (amplitudes ψ x) = 1 :=
    (coefficient_norm ψ).trans normalized
  have h := residue_experiment_optimal_probe n (fun x => Complex.normSq (amplitudes ψ x))
    (fun _ => Complex.normSq_nonneg _) hsum
  dsimp only at h ⊢
  rw [h]
  constructor
  · rintro ⟨i, support, axis⟩
    exact ⟨i, axis, (support_singleton_iff_axis_line ψ i).mp support⟩
  · rintro ⟨i, axis, ray⟩
    exact ⟨i, (support_singleton_iff_axis_line ψ i).mpr ray, axis⟩

/-- Every physical effect gives bounded probabilities on the axis basis. -/
private theorem effect_diagonal_bounds {ι : Type*} [DecidableEq ι] (E : Matrix ι ι ℂ)
    (hE : E.PosSemidef) (hcap : ((1 : Matrix ι ι ℂ)-E).PosSemidef) (i : ι) :
    0 ≤ (E i i).re ∧ (E i i).re ≤ 1 := by
  have h0 := (Complex.nonneg_iff.mp (hE.diag_nonneg (i := i))).1
  have h1 := (Complex.nonneg_iff.mp (hcap.diag_nonneg (i := i))).1
  have h' : 0 ≤ 1 - (E i i).re := by
    simpa only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] using h1
  exact ⟨h0, sub_nonneg.mp h'⟩

/-- Conversely a bounded decision rule is a positive two-outcome measurement. -/
private theorem diagonal_effect_realizes {ι : Type*} [DecidableEq ι] (f : ι → ℝ)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    (diagonal (fun i => (f i : ℂ))).PosSemidef ∧
      ((1 : Matrix ι ι ℂ) - diagonal (fun i => (f i : ℂ))).PosSemidef := by
  constructor
  · exact Matrix.PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr (by simpa using (h i).1)
  · have hD : (1 : Matrix ι ι ℂ) - diagonal (fun i => (f i : ℂ)) =
        diagonal (fun i => ((1-f i : ℝ) : ℂ)) := by
      ext i j
      by_cases he : i = j
      · subst j
        simp
      · simp [Matrix.one_apply, Matrix.diagonal_apply, he]
    rw [hD]
    exact Matrix.PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr
      (by simpa using sub_nonneg.mpr (h i).2)

/-- For two coherent queries, arbitrary physical effects have the exact full
Bayes value on a pure input precisely for the nine axis-pair rays. -/
private theorem pure_two_call_quantum_effect_optimal (ψ : Cell → ℂ)
    (normalized : ∑ x : Cell, Complex.normSq (ψ x) = 1) (n : ℕ) :
    let p := zeroResidueMass (n+2)
    let law (ρ : ℝ) (t : Residues × Cell) :=
      pairLaw ρ t.1 * Complex.normSq (amplitudes ψ t.2)
    (∃ E : Matrix Cell Cell ℂ, E.PosSemidef ∧ ((1 : Matrix Cell Cell ℂ)-E).PosSemidef ∧
      mixedSuccess (law 0) (law p) (fun t => move t.1 t.2) (fun i => (E i i).re) =
        1-(1-p)^2/2) ↔
      ∃ i : Cell, nonidentity i = true ∧ ∃ z : ℂ, z ≠ 0 ∧ ψ = z • (fun x : Cell => (axisPairInput i x : ℂ)) := by
  have hv := classical_effect_optimal_lines ψ normalized n
  dsimp only at hv ⊢
  rw [← hv]
  constructor
  · rintro ⟨E, hE, hcap, hprob⟩
    exact ⟨fun i => (E i i).re, effect_diagonal_bounds E hE hcap, hprob⟩
  · rintro ⟨f, bounds, hprob⟩
    obtain ⟨hE, hcap⟩ := diagonal_effect_realizes f bounds
    refine ⟨diagonal (fun i => (f i : ℂ)), hE, hcap, ?_⟩
    simpa only [diagonal_apply_eq, Complex.ofReal_re] using hprob

/-- Success of a two-outcome measurement for comparison of actual positive
depths 1 and n+2 with equal priors. -/
def physicalSuccess (n : ℕ) (ψ : Cell → ℂ) (E : Matrix Cell Cell ℂ) : ℝ :=
  (1 - physicalLongDecision 0 ψ E + physicalLongDecision (n+1) ψ E)/2

private theorem pureWordMass_normalized (ψ : Cell → ℂ)
    (h : ∑ i : Cell, Complex.normSq (ψ i) = 1) (p : ℝ) :
    ∑ t : Residues × Cell, pureWordMass ψ p t = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pureWordMass, ← Finset.mul_sum, coefficient_norm, h, mul_one, pair_normalized]

private theorem physicalSuccess_eq (n : ℕ) (ψ : Cell → ℂ)
    (h : ∑ i : Cell, Complex.normSq (ψ i) = 1) (E : Matrix Cell Cell ℂ) :
    physicalSuccess n ψ E =
      mixedSuccess (pureWordMass ψ 0) (pureWordMass ψ (zeroResidueMass (n+2)))
        (fun t => move t.1 t.2) (fun i => (E i i).re) := by
  unfold physicalSuccess
  rw [physicalLongDecision_eq, physicalLongDecision_eq]
  rw [show zeroResidueMass (0 + 1) = 0 by norm_num [zeroResidueMass]]
  change (1 -
    (∑ t : Residues × Cell, (E (move t.1 t.2) (move t.1 t.2)).re * pureWordMass ψ 0 t) +
    (∑ t : Residues × Cell,
      (E (move t.1 t.2) (move t.1 t.2)).re * pureWordMass ψ (zeroResidueMass (n+2)) t))/2 = _
  unfold mixedSuccess
  simp only [sub_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, pureWordMass_normalized ψ h]

/-- Arbitrary physical measurements attain the full endpoint optimum on a pure
two-register input exactly on the nine bilateral axis lines. -/
theorem physical_two_call_optimal_lines (n : ℕ) (ψ : Cell → ℂ)
    (h : ∑ i : Cell, Complex.normSq (ψ i) = 1) :
    (∃ E : Matrix Cell Cell ℂ, E.PosSemidef ∧ ((1 : Matrix Cell Cell ℂ)-E).PosSemidef ∧
      physicalSuccess n ψ E = 1-(1-zeroResidueMass (n+2))^2/2) ↔
      ∃ i : Cell, nonidentity i = true ∧
        ∃ z : ℂ, z ≠ 0 ∧ ψ = z • (fun x : Cell => (axisPairInput i x : ℂ)) := by
  simp only [physicalSuccess_eq n ψ h]
  exact pure_two_call_quantum_effect_optimal ψ h n

private theorem marginal_decision (ψ : Cell → ℂ)
    (h : ∑ i : Cell, Complex.normSq (ψ i) = 1) (p q : ℝ) (f : Cell → ℝ) :
    mixedSuccess (pureWordMass ψ p) (pureWordMass ψ q) (fun t => move t.1 t.2) f =
      mixedSuccess (pairLaw p) (pairLaw q) id
        (fun r => ∑ i : Cell, f (move r i) * Complex.normSq (amplitudes ψ i)) := by
  unfold mixedSuccess
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  simp only [pureWordMass, sub_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, id_eq]
  have fac (x : ℝ) (i : Cell) :
      f (move r i) * (x * Complex.normSq (amplitudes ψ i)) =
        (f (move r i) * Complex.normSq (amplitudes ψ i)) * x := by ring
  simp only [fac, ← Finset.sum_mul, ← Finset.mul_sum, coefficient_norm, h, mul_one]

/-- A measurement on any normalized pure input and without a reference
cannot exceed the full endpoint success probability. -/
theorem physical_two_call_upper (n : ℕ) (ψ : Cell → ℂ)
    (h : ∑ i : Cell, Complex.normSq (ψ i) = 1) (E : Matrix Cell Cell ℂ)
    (hE : E.PosSemidef) (hcap : ((1 : Matrix Cell Cell ℂ)-E).PosSemidef) :
    physicalSuccess n ψ E ≤ 1-(1-zeroResidueMass (n+2))^2/2 := by
  rw [physicalSuccess_eq n ψ h, marginal_decision ψ h]
  apply endpoint_strategy_upper
  intro r
  have bounds := effect_diagonal_bounds E hE hcap
  constructor
  · exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (bounds (move r i)).1 (Complex.normSq_nonneg _))
  · calc
      _ ≤ ∑ i : Cell, Complex.normSq (amplitudes ψ i) :=
        Finset.sum_le_sum (fun i _ => mul_le_of_le_one_left (Complex.normSq_nonneg _)
          (bounds (move r i)).2)
      _ = 1 := (coefficient_norm ψ).trans h

end D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallOptimum
