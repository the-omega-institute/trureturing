/- GID: D5/S3/Quantum/TensorNetworks/PeriodicMPS/Reflection/HardCoreMovingAxis
   generality: I
   mirror-B: D5/B/S3/Quantum/TensorNetworks/PeriodicMPS/Reflection/HardCoreMovingAxis
   mirror-E: none(waiver:static-algebraic-identifiability)
   anchors: [lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection.HardCoreConstructiveAmbiguity]
   utility: none
   digest: The reflection plane is visible near the independent-set state. -/
import D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection.HardCoreConstructiveAmbiguity

/-! The witness minor and local reconstruction of a moving reflection plane. -/

set_option autoImplicit false

namespace D5.S3.Quantum.TensorNetworks.HardCoreConstructiveAmbiguity

open Matrix Filter Set
open scoped Matrix Kronecker Topology ComplexConjugate
open PeriodicMPSUniformHardCoreFirstJet (Coord cores witness entry regularReadout)
open PeriodicMPSUniformHardCoreQuarticSign (F G Z G_pos fib_bounds denominator_factors)
open PeriodicMPSUniformHardCoreLocalization
open PeriodicMPSTwoSiteAmbiguity (rawTwo)
open PeriodicMPSProjectiveCoordinates (projector)
open PeriodicMPSParentIntersection (Bond Word)
open UniformMPSExpectedDimensionRefutation (traceWord)
open PeriodicMPSUniformChirality (blochVector blochCorrelation pauli)
open PeriodicMPSAmbiguityDensity (changePhysical pairBasis)
open QubitBlochReflection
open TwoQubitMarginalReflection

open private raw raw_zero raw_eval mass_eval mass_zero twoMass from
  D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSUniformHardCoreFirstJet
open private pauli_explicit from D5.S3.Quantum.TensorNetworks.PeriodicMPS.Reflection.TwoQubitMarginalReflection

noncomputable section

/-- The minor of the first and third rows of the two columns `[r, Cr]`. -/
def planeMinor (ρ : Density) : ℝ :=
  let r := blochVector ρ
  let u := blochCorrelation ρ *ᵥ r
  r 0 * u 2 - r 2 * u 0

private def witnessEntries (f g : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![↑f, ↑g, ↑g, 0; ↑g, ↑g, ↑(f - g), 0; ↑g, ↑(f - g), ↑g, 0; 0, 0, 0, 0]

private def bitsIndex (p : Fin 2 × Fin 2) : Fin 4 :=
  ⟨2 * p.1.val + p.2.val, by omega⟩

set_option maxHeartbeats 1200000 in
private theorem raw_witness_entries (s : ℕ) (hs : 3 ≤ s) :
    rawTwo (cores witness) s = Matrix.of (fun p q =>
      witnessEntries (F (s + 4)) (G (s + 4)) (bitsIndex p) (bitsIndex q)) := by
  let M := rawTwo (cores witness) s
  let n := s + 4
  have hn : 7 ≤ n := by dsimp [n]; omega
  have hdata (i : Fin 8) : M (entry i).1 (entry i).2 =
      (↑(![F n, G n, F n - G n, G n, 0, 0, 0, G n] i) : ℂ) := by
    have h := raw_eval (0 : Coord) i s 0
    rw [Complex.ofReal_zero, ← Polynomial.coeff_zero_eq_eval_zero,
      raw_zero (0 : Coord) i (s + 4) hn, zero_smul, add_zero] at h
    exact h.symm
  have hM : M.IsHermitian := by
    change (rawTwo (cores witness) s)ᴴ = rawTwo (cores witness) s
    simp [rawTwo, Matrix.conjTranspose_mul]
  have hrev (p q : Fin 2 × Fin 2) : M p q = conj (M q p) :=
    (congrFun (congrFun hM.eq p) q).symm
  have hS (p q : Fin 2 × Fin 2) : M p.swap q.swap = M p q := by
    have hmass : M.trace.re = Z n := by
      have h := mass_eval (0 : Coord) s 0
      rw [Complex.ofReal_zero, mass_zero (0 : Coord) (s + 4) hn, zero_smul, add_zero] at h
      exact h.symm
    have hm : (M.trace.re : ℝ) ≠ 0 := hmass.symm ▸ (denominator_factors hn).2.1.ne'
    have h := PeriodicMPSExchangeSymmetry.normalizedMarginal_exchangeSymmetric (cores witness) (s + 2) p q
    rw [normalizedMarginal_eq_rawTwo] at h
    change (↑(M.trace.re⁻¹) : ℂ) * M p.swap q.swap =
      (↑(M.trace.re⁻¹) : ℂ) * M p q at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hm)) h
  have h0 := hdata 0
  have h1 := hdata 1
  have h2 := hdata 2
  have h3 := hdata 3
  have h4 := hdata 4
  have h5 := hdata 5
  have h6 := hdata 6
  have h7 := hdata 7
  simp [entry] at h0 h1 h2 h3 h4 h5 h6 h7
  have h3' : M (0, 0) (1, 0) = ↑(G n) := (hS (0, 0) (0, 1)).trans h3
  have h5' : M (1, 1) (1, 0) = 0 := (hS (1, 1) (0, 1)).trans h5
  have h10 : M (0, 1) (0, 0) = ↑(G n) := by rw [hrev (0, 1) (0, 0), h3]; simp
  have h20 : M (1, 0) (0, 0) = ↑(G n) := by rw [hrev (1, 0) (0, 0), h3']; simp
  have h21 : M (1, 0) (0, 1) = ↑(F n - G n) := by rw [hrev (1, 0) (0, 1), h2]; simp
  have h03 : M (0, 0) (1, 1) = 0 := by rw [hrev (0, 0) (1, 1), h4]; simp
  have h13 : M (0, 1) (1, 1) = 0 := by rw [hrev (0, 1) (1, 1), h5]; simp
  have h23 : M (1, 0) (1, 1) = 0 := by rw [hrev (1, 0) (1, 1), h5']; simp
  ext ⟨i, j⟩ ⟨k, l⟩
  change M (i, j) (k, l) = _
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  · exact h0
  · exact h3
  · exact h3'
  · exact h03
  · exact h10
  · exact h1
  · simpa [bitsIndex, witnessEntries] using h2
  · exact h13
  · exact h20
  · exact h21
  · exact h7
  · exact h23
  · exact h4
  · exact h5
  · exact h5'
  · exact h6

set_option maxHeartbeats 2000000 in
private theorem raw_witness_bloch (s : ℕ) (hs : 3 ≤ s) :
    let f := F (s + 4)
    let g := G (s + 4)
    let ρ := rawTwo (cores witness) s
    blochVector ρ = ![2 * g, 0, f] ∧
      blochCorrelation ρ = !![2 * (f - g), 0, 2 * g;
        0, 2 * (f - g), 0; 2 * g, 0, f - 2 * g] := by
  dsimp only
  rw [raw_witness_entries s hs]
  constructor
  · funext i
    fin_cases i <;>
      simp [blochVector, pauli_explicit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, bitsIndex,
        witnessEntries]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochCorrelation, pauli_explicit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, bitsIndex,
        witnessEntries] <;> ring

private theorem blochVector_smul (a : ℝ) (ρ : Density) :
    blochVector (a • ρ) = a • blochVector ρ := by
  ext i
  simp [blochVector, Matrix.trace_smul, Complex.real_smul]

private theorem blochCorrelation_smul (a : ℝ) (ρ : Density) :
    blochCorrelation (a • ρ) = a • blochCorrelation ρ := by
  ext i j
  simp [blochCorrelation, Matrix.trace_smul, Complex.real_smul]

/-- The exact `xz` minor of the normalized witness. The cubic power of the
positive mass comes from taking the minor of a first-order and a second-order column. -/
theorem witness_planeMinor (s : ℕ) (hs : 3 ≤ s) :
    planeMinor (normalizedMarginal (s + 2) (cores witness)) =
      4 * G (s + 4) * (2 * G (s + 4)^2 - F (s + 4)^2) / Z (s + 4)^3 := by
  have hn : 7 ≤ s + 4 := by omega
  have hmass : (rawTwo (cores witness) s).trace.re = Z (s + 4) := by
    have h := mass_eval (0 : Coord) s 0
    rw [Complex.ofReal_zero, mass_zero (0 : Coord) (s + 4) hn, zero_smul, add_zero] at h
    exact h.symm
  obtain ⟨hr, hC⟩ := raw_witness_bloch s hs
  rw [planeMinor, normalizedMarginal_eq_rawTwo, hmass, blochVector_smul, blochCorrelation_smul,
    hr, hC]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, div_eq_mul_inv]
  ring

theorem witness_planeMinor_neg (s : ℕ) (hs : 3 ≤ s) :
    planeMinor (normalizedMarginal (s + 2) (cores witness)) < 0 := by
  have hn : 7 ≤ s + 4 := by omega
  have hg := G_pos hn
  have hbound : 3 * G (s + 4) ≤ 2 * F (s + 4) := by
    linarith [(fib_bounds hn).1]
  have hsq := mul_self_le_mul_self (show 0 ≤ 3 * G (s + 4) by positivity) hbound
  have hneg : 2 * G (s + 4)^2 - F (s + 4)^2 < 0 := by
    nlinarith [mul_pos hg hg]
  rw [witness_planeMinor s hs]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg)
    (pow_pos (denominator_factors hn).2.1 _)

/-- The ratios of the horizontal and vertical components of a reflection normal
to its middle component, determined by the two columns of `[r, Cr]`. -/
def planeRatios (ρ : Density) : ℝ × ℝ :=
  let r := blochVector ρ
  let u := blochCorrelation ρ *ᵥ r
  ((r 2 * u 1 - r 1 * u 2) / planeMinor ρ,
    (r 1 * u 0 - r 0 * u 1) / planeMinor ρ)

/-- Cramer's rule recovers the reflection line from the literal marginal as
soon as the indicated minor is nonzero. -/
theorem planeRatios_eq (ρ : Density) (v : BlochVector)
    (hm : planeMinor ρ ≠ 0) (hv : v 1 ≠ 0)
    (hr : v ⬝ᵥ blochVector ρ = 0)
    (hu : v ⬝ᵥ (blochCorrelation ρ *ᵥ blochVector ρ) = 0) :
    planeRatios ρ = (v 0 / v 1, v 2 / v 1) := by
  let r := blochVector ρ
  let u := blochCorrelation ρ *ᵥ r
  change v ⬝ᵥ r = 0 at hr
  change v ⬝ᵥ u = 0 at hu
  simp only [dotProduct, Fin.sum_univ_three] at hr hu
  change r 0 * u 2 - r 2 * u 0 ≠ 0 at hm
  apply Prod.ext
  · change (r 2 * u 1 - r 1 * u 2) / (r 0 * u 2 - r 2 * u 0) = v 0 / v 1
    apply (div_eq_div_iff hm hv).2
    linear_combination r 2 * hu - u 2 * hr
  · change (r 1 * u 0 - r 0 * u 1) / (r 0 * u 2 - r 2 * u 0) = v 2 / v 1
    apply (div_eq_div_iff hm hv).2
    linear_combination u 0 * hr - r 0 * hu

theorem orthogonal_of_reflectMarginal_eq (ρ : Density) (v : BlochVector)
    (hv : v ⬝ᵥ v = 1) (hv1 : v 1 ≠ 0) (h : reflectMarginal v ρ = ρ) :
    v ⬝ᵥ blochVector ρ = 0 ∧ v ⬝ᵥ (blochCorrelation ρ *ᵥ blochVector ρ) = 0 := by
  let R := reflection v
  let r := blochVector ρ
  let C := blochCorrelation ρ
  have hr : R *ᵥ r = r := (reflectMarginal_blochVector v hv ρ).symm.trans (congrArg blochVector h)
  have hC : R * C * R = C := by
    simpa only [reflection_transpose] using
      (reflectMarginal_blochCorrelation v hv ρ).symm.trans (congrArg blochCorrelation h)
  have hRC : R * C = C * R := by
    have h' := congrArg (· * R) hC
    rwa [Matrix.mul_assoc (R * C), reflection_square v hv, mul_one] at h'
  have hu : R *ᵥ (C *ᵥ r) = C *ᵥ r := by
    rw [mulVec_mulVec, hRC, ← mulVec_mulVec, hr]
  have horth (x : BlochVector) (hx : R *ᵥ x = x) : v ⬝ᵥ x = 0 := by
    have hh := congrFun ((reflection_apply v x).symm.trans hx) 1
    change x 1 - (2 * (v ⬝ᵥ x)) * v 1 = x 1 at hh
    have hh' := (mul_eq_zero.mp (sub_eq_self.mp hh)).resolve_right hv1
    exact (mul_eq_zero.mp hh').resolve_left (by norm_num)
  exact ⟨horth r hr, horth (C *ᵥ r) hu⟩

theorem planeRatios_of_reflectMarginal_eq (ρ : Density) (v : BlochVector)
    (hv : v ⬝ᵥ v = 1) (hv1 : v 1 ≠ 0) (hm : planeMinor ρ ≠ 0)
    (h : reflectMarginal v ρ = ρ) :
    planeRatios ρ = (v 0 / v 1, v 2 / v 1) :=
  let h' := orthogonal_of_reflectMarginal_eq ρ v hv hv1 h
  planeRatios_eq ρ v hm hv1 h'.1 h'.2

#print axioms witness_planeMinor_neg
#print axioms planeRatios_of_reflectMarginal_eq

end

end D5.S3.Quantum.TensorNetworks.HardCoreConstructiveAmbiguity
