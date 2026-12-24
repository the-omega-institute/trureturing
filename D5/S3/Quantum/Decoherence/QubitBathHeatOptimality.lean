/- GID: D5/S3/Quantum/Decoherence/QubitBathHeatOptimality
   generality: G
   mirror-B: D5/B/S3/Quantum/Decoherence/QubitBathHeatOptimality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact unitary heat interval, minimum-heat outputs and their separability boundary. -/

import D5.S3.Quantum.Decoherence.ExactQubitBathErasure
import D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite
import D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose
import D5.S3.Resource.CompositeCones

/-! Exact heat and equality states on the doubled-spectrum qubit-bath orbit. -/

namespace QubitBathHeatOptimality

open Matrix Complex Unitary ExactQubitBathErasure
open scoped ComplexOrder Kronecker
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open D5.S3.Resource.CompositeCones
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open D5.S3.Quantum.Entanglement.AbsolutePPT.SeparablePartialTranspose
  (separableCone_partialTranspose_posSemidef)

noncomputable section

private abbrev e00 : Qubit × Qubit := (0, 0)
private abbrev e01 : Qubit × Qubit := (0, 1)
private abbrev e10 : Qubit × Qubit := (1, 0)
private abbrev e11 : Qubit × Qubit := (1, 1)

private def parityMatrix (a b c d z w : ℂ) : TwoQubits :=
  fun i j => (![![a, 0, 0, z], ![0, b, w, 0], ![0, star w, c, 0], ![star z, 0, 0, d]] :
    Fin 4 → Fin 4 → ℂ) (finProdFinEquiv i) (finProdFinEquiv j)

private lemma parity_projection (u v : ℝ) (z w : ℂ)
    (hz : normSq z = u * (1 - u)) (hw : normSq w = v * (1 - v)) :
    IsRankTwoProjection (parityMatrix u v (1 - (v : ℂ)) (1 - (u : ℂ)) z w) := by
  have hz' : (starRingEnd ℂ) z * z = (u : ℂ) * (1 - u) := by
    rw [← normSq_eq_conj_mul_self, hz]
    push_cast
    rfl
  have hw' : (starRingEnd ℂ) w * w = (v : ℂ) * (1 - v) := by
    rw [← normSq_eq_conj_mul_self, hw]
    push_cast
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change _ᴴ = _
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [conjTranspose_apply, parityMatrix, finProdFinEquiv]
  · ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [Matrix.mul_apply, parityMatrix, finProdFinEquiv,
        Fintype.sum_prod_type, Fin.sum_univ_two, hz', hw', mul_comm z ((starRingEnd ℂ) z),
        mul_comm w ((starRingEnd ℂ) w)] <;> ring
  · norm_num [Matrix.trace, parityMatrix, finProdFinEquiv, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    ring

private lemma parity_marginals (u v r : ℝ) (z w : ℂ) :
    let ρ := thermalSpectrumState r (parityMatrix u v (1 - (v : ℂ)) (1 - (u : ℂ)) z w)
    partialTraceRight ρ = biasedQubit (r * (u + v - 1)) ∧
      partialTraceLeft ρ = biasedQubit (r * (u - v)) := by
  dsimp
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [thermalSpectrumState, parityMatrix, finProdFinEquiv, partialTraceRight,
      partialTraceLeft, biasedQubit, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply] <;> ring

private lemma projection_complement {P : TwoQubits} (hP : IsRankTwoProjection P) :
    IsRankTwoProjection (1 - P) := by
  refine ⟨?_, ?_, ?_⟩
  · change (1 - P)ᴴ = 1 - P
    rw [conjTranspose_sub, conjTranspose_one, hP.1.eq]
  · simp [sub_mul, mul_sub, hP.2.1]
  · norm_num [trace_sub, trace_one, Fintype.card_prod, hP.2.2]

private lemma projection_row_norm {P : TwoQubits} (hP : IsRankTwoProjection P)
    (i : Qubit × Qubit) :
    normSq (P i e00) + normSq (P i e01) + normSq (P i e10) + normSq (P i e11) =
      (P i i).re := by
  have hstar (j : Qubit × Qubit) : P j i = star (P i j) :=
    (congrFun (congrFun hP.1.eq j) i).symm
  have h := congrArg (fun A : TwoQubits => (A i i).re) hP.2.1
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h
  change ((P i e00 * P e00 i + P i e01 * P e01 i) +
    (P i e10 * P e10 i + P i e11 * P e11 i)).re = _ at h
  rw [hstar e00, hstar e01, hstar e10, hstar e11] at h
  simp only [Complex.star_def, mul_comm (P i e00) ((starRingEnd ℂ) (P i e00)),
    mul_comm (P i e01) ((starRingEnd ℂ) (P i e01)), mul_comm (P i e10) ((starRingEnd ℂ) (P i e10)),
    mul_comm (P i e11) ((starRingEnd ℂ) (P i e11)), ← normSq_eq_conj_mul_self,
    Complex.add_re, Complex.ofReal_re, add_assoc] at h ⊢
  exact h

private lemma projection_trace {P : TwoQubits} (hP : IsRankTwoProjection P) :
    (P e00 e00).re + (P e01 e01).re + (P e10 e10).re + (P e11 e11).re = 2 := by
  have h := congrArg Complex.re hP.2.2
  simpa [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, add_re, add_assoc] using h

private lemma record_bias {r s : ℝ} {P : TwoQubits}
    (hs : partialTraceRight (thermalSpectrumState r P) = biasedQubit s) :
    s = r * ((P e00 e00).re + (P e01 e01).re - 1) := by
  have h := congrArg (fun M : Matrix Qubit Qubit ℂ => (M 0 0).re) hs
  norm_num [partialTraceRight, thermalSpectrumState, Fin.sum_univ_two, biasedQubit,
    Matrix.add_apply, Matrix.smul_apply, add_re, mul_re] at h
  linarith

private lemma heat_projection (Δ r : ℝ) (P : TwoQubits) :
    bathHeat Δ r (thermalSpectrumState r P) =
      Δ * r / 2 * ((P e01 e01).re + (P e11 e11).re) := by
  norm_num [bathHeat, partialTraceLeft, thermalSpectrumState, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.smul_apply, add_re, mul_re]
  ring

/-- Diagonal system and bath marginals with signed biases in the compatibility range. -/
lemma signed_bias_witness {r s y : ℝ} (hr : 0 ≤ r) (h : |s| + |y| ≤ r) :
    ∃ P, IsRankTwoProjection P ∧
      partialTraceRight (thermalSpectrumState r P) = biasedQubit s ∧
      partialTraceLeft (thermalSpectrumState r P) = biasedQubit y := by
  by_cases he : r = 0
  · have hs : s = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg y]) (abs_nonneg s))
    have hy : y = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg s]) (abs_nonneg y))
    subst r
    subst s
    subst y
    obtain ⟨P, hP, hS, hB, _⟩ := projection_heat_attained (r := 0) (s := 0) le_rfl le_rfl 0
    exact ⟨P, hP, hS, by simpa using hB⟩
  have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm he)
  let u := (1 + (s + y) / r) / 2
  let v := (1 + (s - y) / r) / 2
  have hsum := abs_le.mp ((abs_add_le s y).trans h)
  have hdiff := abs_le.mp ((abs_sub s y).trans h)
  have hb {t : ℝ} (ht : -r ≤ t ∧ t ≤ r) :
      0 ≤ (1 + t / r) / 2 ∧ (1 + t / r) / 2 ≤ 1 := by
    have h₁ : -1 ≤ t / r := (le_div_iff₀ hr').2 (by linarith)
    have h₂ : t / r ≤ 1 := (div_le_iff₀ hr').2 (by simpa using ht.2)
    constructor <;> linarith
  obtain ⟨hu, hu'⟩ := hb hsum
  obtain ⟨hv, hv'⟩ := hb hdiff
  let z : ℂ := Real.sqrt (u * (1 - u))
  let w : ℂ := Real.sqrt (v * (1 - v))
  have hz : normSq z = u * (1 - u) := by
    change normSq (↑(Real.sqrt (u * (1 - u))) : ℂ) = _
    rw [normSq_ofReal, Real.mul_self_sqrt (mul_nonneg hu (sub_nonneg.mpr hu'))]
  have hw : normSq w = v * (1 - v) := by
    change normSq (↑(Real.sqrt (v * (1 - v))) : ℂ) = _
    rw [normSq_ofReal, Real.mul_self_sqrt (mul_nonneg hv (sub_nonneg.mpr hv'))]
  have hs : r * (u + v - 1) = s := by dsimp [u, v]; field_simp; ring
  have hy : r * (u - v) = y := by dsimp [u, v]; field_simp; ring
  obtain ⟨hS, hB⟩ := parity_marginals u v r z w
  exact ⟨_, parity_projection u v z w hz hw, hs ▸ hS, hy ▸ hB⟩

/-- The heat range at a prescribed diagonal system marginal, including signed biases. -/
theorem unitary_heat_iff {r s Δ : ℝ} (hr : 0 ≤ r) (hΔ : 0 < Δ) (Q : ℝ) :
    (∃ U : unitary TwoQubits,
      partialTraceRight (conjStarAlgAut ℂ _ U (supportedInput r)) = biasedQubit s ∧
      bathHeat Δ r (conjStarAlgAut ℂ _ U (supportedInput r)) = Q) ↔
    Δ * |s| / 2 ≤ Q ∧ Q ≤ Δ * (r - |s| / 2) := by
  constructor
  · rintro ⟨U, hS, hQ⟩
    obtain ⟨P, hP, hp⟩ := (supported_unitary_orbit_iff r _).mp ⟨U, rfl⟩
    rw [← hp] at hS hQ
    have ht := projection_trace hP
    have hs := record_bias hS
    rw [heat_projection] at hQ
    have hb {a b : Qubit × Qubit} :
        -r ≤ r * ((P a a).re - (P b b).re) ∧
          r * ((P a a).re - (P b b).re) ≤ r := by
      have ha := projection_diagonal_bounds hP.1 hP.2.1 a
      have hd := projection_diagonal_bounds hP.1 hP.2.1 b
      constructor
      · have h : -1 ≤ (P a a).re - (P b b).re := by linarith [ha.1, hd.2]
        simpa using mul_le_mul_of_nonneg_left h hr
      · have h : (P a a).re - (P b b).re ≤ 1 := by linarith [ha.2, hd.1]
        simpa using mul_le_mul_of_nonneg_left h hr
    have h₁ := hb (a := e00) (b := e11)
    have h₂ := hb (a := e01) (b := e10)
    have hlo (t : ℝ) (h : t ≤ r) := mul_le_mul_of_nonneg_left h hΔ.le
    have hhi (t : ℝ) (h : -r ≤ t) := mul_le_mul_of_nonneg_left h hΔ.le
    rcases le_total 0 s with hsign | hsign
    · rw [abs_of_nonneg hsign]
      constructor
      · nlinarith [hlo _ h₁.2, congrArg (fun x : ℝ => Δ * x) hs]
      · nlinarith [hlo _ h₂.2, congrArg (fun x : ℝ => Δ * r * x) ht,
          congrArg (fun x : ℝ => Δ * x) hs]
    · rw [abs_of_nonpos hsign]
      constructor
      · nlinarith [hhi _ h₂.1, congrArg (fun x : ℝ => Δ * r * x) ht,
          congrArg (fun x : ℝ => Δ * x) hs]
      · nlinarith [hhi _ h₁.1, congrArg (fun x : ℝ => Δ * r * x) ht,
          congrArg (fun x : ℝ => Δ * x) hs]
  · rintro ⟨h₁, h₂⟩
    let y := r - 2 * Q / Δ
    have hy : Δ * y = Δ * r - 2 * Q := by dsimp [y]; field_simp
    have h : |s| + |y| ≤ r := by
      have hy₁ : -(r - |s|) ≤ y := by
        apply (mul_le_mul_iff_right₀ hΔ).mp
        nlinarith
      have hy₂ : y ≤ r - |s| := by
        apply (mul_le_mul_iff_right₀ hΔ).mp
        nlinarith
      linarith [(abs_le.mpr ⟨hy₁, hy₂⟩ : |y| ≤ r - |s|)]
    obtain ⟨P, hP, hS, hB⟩ := signed_bias_witness hr h
    obtain ⟨U, hU⟩ := (supported_unitary_orbit_iff r _).mpr ⟨P, hP, rfl⟩
    refine ⟨U, hU.symm ▸ hS, ?_⟩
    rw [hU, bathHeat, hB]
    simp [biasedQubit]
    nlinarith

private lemma projection_adjoint_entry {P : TwoQubits} (hP : P.IsHermitian)
    (i j : Qubit × Qubit) : P j i = star (P i j) :=
  (congrFun (congrFun hP.eq j) i).symm

private lemma projection_real_diagonal {P : TwoQubits} (hP : P.IsHermitian)
    (i : Qubit × Qubit) : P i i = ((P i i).re : ℂ) := by
  have h := congrArg Complex.im (projection_adjoint_entry hP i i)
  change (P i i).im = -(P i i).im at h
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    linarith

private lemma projection_zero_row {P : TwoQubits} (hP : IsRankTwoProjection P)
    (i : Qubit × Qubit) (h : (P i i).re = 0) (j : Qubit × Qubit) : P i j = 0 := by
  have hh := (projection_row_norm hP i).trans h
  have h00 := normSq_nonneg (P i e00)
  have h01 := normSq_nonneg (P i e01)
  have h10 := normSq_nonneg (P i e10)
  have h11 := normSq_nonneg (P i e11)
  obtain ⟨j, k⟩ := j
  fin_cases j <;> fin_cases k
  · change P i e00 = 0
    exact normSq_eq_zero.mp (by linarith)
  · change P i e01 = 0
    exact normSq_eq_zero.mp (by linarith)
  · change P i e10 = 0
    exact normSq_eq_zero.mp (by linarith)
  · change P i e11 = 0
    exact normSq_eq_zero.mp (by linarith)

private lemma optimal_projection {r s Δ : ℝ} (hr : r ≠ 0) (hΔ : Δ ≠ 0)
    {P : TwoQubits} (hP : IsRankTwoProjection P)
    (hS : partialTraceRight (thermalSpectrumState r P) = biasedQubit s)
    (hQ : bathHeat Δ r (thermalSpectrumState r P) = Δ * s / 2) :
    ∃ w : ℂ, normSq w = (s / r) * (1 - s / r) ∧
      P = parityMatrix 1 (↑(s / r : ℝ)) (1 - ↑(s / r : ℝ)) 0 0 w := by
  have hdeficit : bathHeat Δ r (thermalSpectrumState r P) - Δ * s / 2 =
      Δ * r / 2 * ((1 - (P e00 e00).re) + (P e11 e11).re) := by
    rw [heat_projection, record_bias hS]
    ring
  rw [hQ, sub_self] at hdeficit
  have hsum := (mul_eq_zero.mp hdeficit.symm).resolve_left
    (div_ne_zero (mul_ne_zero hΔ hr) (by norm_num))
  have ha : (P e00 e00).re = 1 := by
    linarith [(projection_diagonal_bounds hP.1 hP.2.1 e00).2,
      (projection_diagonal_bounds hP.1 hP.2.1 e11).1]
  have hd : (P e11 e11).re = 0 := by linarith
  have hb : (P e01 e01).re = s / r := by
    have hs := record_bias hS
    rw [ha] at hs
    apply (eq_div_iff hr).2
    linarith
  have hc : (P e10 e10).re = 1 - s / r := by linarith [projection_trace hP]
  have hfix (j : Qubit × Qubit) : P e00 j = (1 : TwoQubits) e00 j := by
    have h := projection_zero_row (projection_complement hP) e00
      (by simp [Matrix.sub_apply, ha]) j
    exact (sub_eq_zero.mp h).symm
  have hkill := projection_zero_row hP e11 hd
  have hflip := projection_adjoint_entry hP.1
  have hb' : P e01 e01 = ↑(s / r : ℝ) := by rw [projection_real_diagonal hP.1 e01, hb]
  have hc' : P e10 e10 = 1 - ↑(s / r : ℝ) := by
    rw [projection_real_diagonal hP.1 e10, hc]
    push_cast
    rfl
  have hleft : P e01 e00 = 0 := by rw [hflip e00 e01, hfix]; simp [e00, e01]
  have hright : P e01 e11 = 0 := by rw [hflip e11 e01, hkill, star_zero]
  have hw := projection_row_norm hP e01
  rw [hleft, hright, hb'] at hw
  simp only [normSq_zero, zero_add, add_zero, normSq_ofReal, ofReal_re] at hw
  refine ⟨P e01 e10, by nlinarith only [hw], ?_⟩
  have h00 : P e00 e00 = 1 := by rw [hfix, one_apply_eq]
  have h00off (j : Qubit × Qubit) (hj : e00 ≠ j) : P e00 j = 0 := by
    simp [hfix, hj]
  have hcol00 (i : Qubit × Qubit) (hi : e00 ≠ i) : P i e00 = 0 := by
    rw [hflip e00 i, h00off i hi, star_zero]
  have hcol11 (i : Qubit × Qubit) : P i e11 = 0 := by
    rw [hflip e11 i, hkill, star_zero]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  · exact h00
  · exact h00off e01 (by decide)
  · exact h00off e10 (by decide)
  · exact h00off e11 (by decide)
  · exact hcol00 e01 (by decide)
  · exact hb'
  · rfl
  · exact hcol11 e01
  · exact hcol00 e10 (by decide)
  · exact hflip e01 e10
  · exact hc'
  · exact hcol11 e10
  · simpa [parityMatrix, finProdFinEquiv] using hkill e00
  · exact hkill e01
  · exact hkill e10
  · exact hkill e11

/-- Minimum-heat output in the system-first energy basis, with middle coherence `w`. -/
def minimumHeatState (r s : ℝ) (w : ℂ) : TwoQubits :=
  parityMatrix (↑((1 + r) / 4 : ℝ)) (↑((1 - r) / 4 + s / 2 : ℝ))
    (↑((1 - r) / 4 + (r - s) / 2 : ℝ)) (↑((1 - r) / 4 : ℝ)) 0 w

private lemma thermal_parity (r v : ℝ) (w : ℂ) :
    thermalSpectrumState r (parityMatrix 1 v (1 - (v : ℂ)) 0 0 w) =
      minimumHeatState r (r * v) ((r : ℂ) / 2 * w) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [minimumHeatState, parityMatrix, finProdFinEquiv, thermalSpectrumState,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] <;> ring

private lemma scaled_coherence (r : ℝ) (w : ℂ) :
    normSq ((r : ℂ) / 2 * w) = (r / 2) ^ 2 * normSq w := by
  rw [normSq_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, normSq_ofReal, pow_two]

/-- The heat equality at `Δ * s / 2` on the orbit is equivalent to membership in the
middle-coherence family. For `Δ > 0` and `0 ≤ s ≤ r ≤ 1` this is the minimum heat. -/
theorem minimum_heat_output_iff {r s Δ : ℝ} (hΔ : Δ ≠ 0) (ρ : TwoQubits) :
    ((∃ U : unitary TwoQubits, conjStarAlgAut ℂ _ U (supportedInput r) = ρ) ∧
      partialTraceRight ρ = biasedQubit s ∧ bathHeat Δ r ρ = Δ * s / 2) ↔
    ∃ w : ℂ, normSq w = s * (r - s) / 4 ∧ ρ = minimumHeatState r s w := by
  by_cases hr : r = 0
  · subst r
    have hzero : minimumHeatState 0 0 0 = (1 / 4 : ℂ) • (1 : TwoQubits) := by
      ext ⟨i, j⟩ ⟨k, l⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        norm_num [minimumHeatState, parityMatrix, finProdFinEquiv,
          Matrix.smul_apply, Matrix.one_apply]
    constructor
    · rintro ⟨hU, hS, _⟩
      obtain ⟨P, _, rfl⟩ := (supported_unitary_orbit_iff 0 ρ).mp hU
      have hs := record_bias hS
      simp at hs
      subst s
      exact ⟨0, by simp, by simp [thermalSpectrumState, hzero]⟩
    · rintro ⟨w, hw, rfl⟩
      have hs : s = 0 := by nlinarith [normSq_nonneg w, sq_nonneg s]
      subst s
      have hw0 : w = 0 := normSq_eq_zero.mp (by simpa using hw)
      subst w
      obtain ⟨P, hP, hS, _, hQ⟩ := projection_heat_attained (r := 0) (s := 0) le_rfl le_rfl Δ
      have hρ : thermalSpectrumState 0 P = minimumHeatState 0 0 0 := by
        simp [thermalSpectrumState, hzero]
      rw [← hρ]
      exact ⟨(supported_unitary_orbit_iff 0 _).mpr ⟨P, hP, rfl⟩, hS, hQ⟩
  have hrv : r * (s / r) = s := by field_simp
  constructor
  · rintro ⟨hU, hS, hQ⟩
    obtain ⟨P, hP, rfl⟩ := (supported_unitary_orbit_iff r ρ).mp hU
    obtain ⟨w, hw, hp⟩ := optimal_projection hr hΔ hP hS hQ
    refine ⟨(r : ℂ) / 2 * w, ?_, ?_⟩
    · rw [scaled_coherence, hw]
      field_simp
      ring
    · rw [hp, thermal_parity, hrv]
  · rintro ⟨w, hw, rfl⟩
    let z : ℂ := ((2 / r : ℝ) : ℂ) * w
    have hz : normSq z = (s / r) * (1 - s / r) := by
      dsimp [z]
      rw [normSq_mul, normSq_ofReal, hw]
      field_simp
      ring
    have hzw : (r : ℂ) / 2 * z = w := by
      have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
      dsimp [z]
      push_cast
      field_simp
    let P := parityMatrix 1 (↑(s / r : ℝ)) (1 - ↑(s / r : ℝ)) 0 0 z
    have hP : IsRankTwoProjection P := by
      simpa [P] using parity_projection 1 (s / r) 0 z (by simp) hz
    have hρ : thermalSpectrumState r P = minimumHeatState r s w := by
      dsimp [P]
      rw [thermal_parity, hrv, hzw]
    obtain ⟨hS, hB⟩ := parity_marginals 1 (s / r) r 0 z
    rw [show 1 + s / r - 1 = s / r by ring, hrv] at hS
    rw [mul_sub, mul_one, hrv] at hB
    simp only [ofReal_one, sub_self] at hS hB
    rw [← hρ]
    refine ⟨(supported_unitary_orbit_iff r _).mpr ⟨P, hP, rfl⟩, hS, ?_⟩
    rw [bathHeat, show partialTraceLeft (thermalSpectrumState r P) = biasedQubit (r - s) from hB]
    simp [biasedQubit]
    ring

private lemma ppt_corner {a b c d : ℝ} {w : ℂ}
    (h : (partialTranspose (parityMatrix a b c d 0 w)).PosSemidef) :
    normSq w ≤ a * d := by
  have he := (h.submatrix (fun i : Qubit => (i, i))).det_nonneg
  have he' := (Complex.nonneg_iff.mp he).1
  simp [Matrix.det_fin_two, partialTranspose,
    parityMatrix,
    finProdFinEquiv, Matrix.submatrix_apply,
    Complex.sub_re, Complex.mul_re] at he'
  simpa [Complex.normSq_apply] using he'

private def phase (k : Fin 4) : ℂ := ![1, I, -1, -I] k

private lemma phase_average (A B : ℝ) (g : ℂ) (c d : ℝ)
    (hc : 0 ≤ c - normSq g * A ^ 2) (hd : 0 ≤ d - normSq g * B ^ 2) :
    separableCone (parityMatrix (↑(A ^ 2 : ℝ)) (↑(B ^ 2 : ℝ)) c d 0
      ((B : ℂ) * (A : ℂ) * star g)) := by
  let x (k : Fin 4) : Qubit → ℂ := ![1 / 2, phase k * g / 2]
  let y (k : Fin 4) : Qubit → ℂ := ![(A : ℂ), phase k * (B : ℂ)]
  let xx (k : Fin 4) := vecMulVec (x k) (star (x k))
  let yy (k : Fin 4) := vecMulVec (y k) (star (y k))
  let diagA : Matrix Qubit Qubit ℂ := diagonal ![0, 1]
  let diagB : Matrix Qubit Qubit ℂ :=
    diagonal ![↑(c - normSq g * A ^ 2 : ℝ), ↑(d - normSq g * B ^ 2 : ℝ)]
  let X : Fin 5 → Matrix Qubit Qubit ℂ := ![diagA, xx 0, xx 1, xx 2, xx 3]
  let Y : Fin 5 → Matrix Qubit Qubit ℂ := ![diagB, yy 0, yy 1, yy 2, yy 3]
  have hdiagA : diagA.PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> simp
  have hdiagB : diagB.PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i
    · exact (Complex.nonneg_iff.mpr ⟨hc, rfl⟩)
    · exact (Complex.nonneg_iff.mpr ⟨hd, rfl⟩)
  refine ⟨5, X, Y, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact ⟨hdiagA, hdiagB⟩
    all_goals exact ⟨posSemidef_vecMulVec_self_star _, posSemidef_vecMulVec_self_star _⟩
  · have hg : (normSq g : ℂ) = (starRingEnd ℂ) g * g := normSq_eq_conj_mul_self
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [Matrix.sum_apply, Fin.sum_univ_succ, X, Y, diagA, diagB, xx, yy,
        x, y, phase, parityMatrix, finProdFinEquiv, Matrix.kronecker_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, hg, Complex.I_mul_I] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma separable_middle {a b c d : ℝ} {w : ℂ} (ha : 0 < a) (hb : 0 < b)
    (hc : normSq w ≤ b * c) (hd : normSq w ≤ a * d) :
    separableCone (parityMatrix a b c d 0 w) := by
  let A := Real.sqrt a
  let B := Real.sqrt b
  have hA : A ^ 2 = a := Real.sq_sqrt ha.le
  have hB : B ^ 2 = b := Real.sq_sqrt hb.le
  have haB : A * B ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.2 ha).ne' (Real.sqrt_pos.2 hb).ne'
  have haC : ((A * B : ℝ) : ℂ) ≠ 0 := by exact_mod_cast haB
  let g : ℂ := star w / ((A * B : ℝ) : ℂ)
  have hw : (B : ℂ) * (A : ℂ) * star g = w := by
    simp only [g, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    rw [mul_comm (B : ℂ) (A : ℂ), ← Complex.ofReal_mul]
    field_simp [haC]
  have hnorm : normSq g * (a * b) = normSq w := by
    rw [← hA, ← hB, ← hw]
    simp only [normSq_mul, normSq_ofReal, Complex.normSq_conj, Complex.star_def]
    ring
  have h₁ : 0 ≤ c - normSq g * A ^ 2 := by
    rw [hA, sub_nonneg]
    apply (mul_le_mul_iff_right₀ hb).1
    nlinarith only [hnorm, hc]
  have h₂ : 0 ≤ d - normSq g * B ^ 2 := by
    rw [hB, sub_nonneg]
    apply (mul_le_mul_iff_right₀ ha).1
    nlinarith only [hnorm, hd]
  simpa only [hA, hB, hw] using phase_average A B g c d h₁ h₂

/-- For every minimum-heat coherence, separability and positivity after bath transposition
are equivalent, with a sharp real threshold independent of phase. -/
theorem minimum_heat_separable_iff {r s : ℝ}
    {w : ℂ} (hw : normSq w = s * (r - s) / 4) :
    (separableCone (minimumHeatState r s w) ↔
      (partialTranspose (minimumHeatState r s w)).PosSemidef) ∧
    ((partialTranspose (minimumHeatState r s w)).PosSemidef ↔ 4 * s * (r - s) ≤ 1 - r ^ 2) := by
  let a := (1 + r) / 4
  let b := (1 - r) / 4 + s / 2
  let c := (1 - r) / 4 + (r - s) / 2
  let d := (1 - r) / 4
  have hsep (hρ : separableCone (minimumHeatState r s w)) :
      (partialTranspose (minimumHeatState r s w)).PosSemidef :=
    separableCone_partialTranspose_posSemidef (m := 2) (n := 2) hρ
  have hpt (h : (partialTranspose (minimumHeatState r s w)).PosSemidef) :
      4 * s * (r - s) ≤ 1 - r ^ 2 := by
    have hdet := ppt_corner (a := a) (b := b) (c := c) (d := d) h
    dsimp [a, d] at hdet
    nlinarith only [hdet, hw]
  have ht (h : 4 * s * (r - s) ≤ 1 - r ^ 2) :
      separableCone (minimumHeatState r s w) := by
    have hprod : 0 ≤ s * (r - s) := by linarith [normSq_nonneg w]
    have hr : |r| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (r + 1), sq_nonneg (r - 1)]
    have ha : 0 ≤ a := by dsimp [a]; linarith [(abs_le.mp hr).1]
    have hd : 0 ≤ d := by dsimp [d]; linarith [(abs_le.mp hr).2]
    have hsegment : (0 ≤ s ∧ s ≤ r) ∨ (r ≤ s ∧ s ≤ 0) := by
      rcases mul_nonneg_iff.mp hprod with ⟨hs, hrs⟩ | ⟨hs, hrs⟩
      · exact Or.inl ⟨hs, sub_nonneg.mp hrs⟩
      · exact Or.inr ⟨sub_nonpos.mp hrs, hs⟩
    have hb : 0 ≤ b := by
      rcases hsegment with ⟨hs, _⟩ | ⟨hrs, _⟩ <;> dsimp [a, b, d] at * <;> linarith
    have hc : 0 ≤ c := by
      rcases hsegment with ⟨_, hsr⟩ | ⟨_, hs⟩ <;> dsimp [a, c, d] at * <;> linarith
    have hbc : b * c = a * d + normSq w := by dsimp [a, b, c, d]; nlinarith only [hw]
    have hodd : normSq w ≤ b * c := by linarith [mul_nonneg ha hd]
    have heven : normSq w ≤ a * d := by dsimp [a, d]; nlinarith only [hw, h]
    by_cases hpivot : a * b = 0
    · have hz : w = 0 := normSq_eq_zero.mp (le_antisymm (by
        rcases mul_eq_zero.mp hpivot with ha' | hb'
        · simpa [ha'] using heven
        · simpa [hb'] using hodd) (normSq_nonneg w))
      subst w
      refine ⟨2, ![diagonal ![1, 0], diagonal ![0, 1]], ![diagonal ![(a : ℂ), b],
        diagonal ![(c : ℂ), d]], ?_, ?_⟩
      · intro i
        fin_cases i <;> constructor <;> apply posSemidef_diagonal_iff.mpr <;>
          intro j <;> fin_cases j <;> simp [Complex.zero_le_real, ha, hb, hc, hd]
      · ext ⟨i, j⟩ ⟨k, l⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
          norm_num [minimumHeatState, a, b, c, d, parityMatrix, finProdFinEquiv,
            Matrix.sum_apply, Fin.sum_univ_two, Matrix.kronecker_apply]
    · have hp : 0 < a * b := lt_of_le_of_ne (mul_nonneg ha hb) (Ne.symm hpivot)
      exact separable_middle (pos_of_mul_pos_left hp hb) (pos_of_mul_pos_right hp ha) hodd heven
  exact ⟨⟨hsep, ht ∘ hpt⟩, ⟨hpt, hsep ∘ ht⟩⟩

end

end QubitBathHeatOptimality
