/- GID: D5/S3/Quantum/Measurement/UniformCertification/ZeroPadding
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/UniformCertification/ZeroPadding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Zero padding preserves the indistinguishable pair while providing a uniform fidelity separation. -/

import D5.S3.Quantum.Measurement.UniformCertification.CompactGap
import Mathlib.LinearAlgebra.Matrix.Kronecker

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.UniformCertification
open Matrix BigOperators
open scoped Matrix ComplexOrder Kronecker
noncomputable section

private abbrev join (k : ℕ) : Bits 6 × Bits k ≃ Bits (6 + k) := Fin.appendEquiv 6 k

private def zeroKet (k : ℕ) : Bits k → ℂ := Pi.single 0 1

private lemma zeroKet_mass (k : ℕ) : mass (zeroKet k) = 1 := by
  classical
  simp [mass, zeroKet, Pi.single_apply, apply_ite Complex.normSq]

/-- Append k qubits in the all-zero computational state. -/
def pad (k : ℕ) (v : Bits 6 → ℂ) : Bits (6 + k) → ℂ :=
  fun b => v ((join k).symm b).1 * zeroKet k ((join k).symm b).2

/-- Append the pure zero ancillary density. -/
def padState (k : ℕ) (ρ : Matrix (Bits 6) (Bits 6) ℂ) :
    Matrix (Bits (6+k)) (Bits (6+k)) ℂ :=
  (ρ ⊗ₖ pureMatrix (zeroKet k)).submatrix (join k).symm (join k).symm

lemma pad_pure (k : ℕ) (v : Bits 6 → ℂ) : padState k (pureMatrix v) = pureMatrix (pad k v) := by
  ext i j
  simp [padState, pad, vecMulVec_apply, star_mul]
  ring

private lemma trace_pad (k : ℕ) (ρ : Matrix (Bits 6) (Bits 6) ℂ) :
    trace (padState k ρ) = trace ρ := by
  unfold padState
  change (∑ i, (ρ ⊗ₖ pureMatrix (zeroKet k)) ((join k).symm i) ((join k).symm i)) = _
  have he := Equiv.sum_comp (join k).symm
    (fun i => (ρ ⊗ₖ pureMatrix (zeroKet k)) i i)
  rw [he]
  change trace (ρ ⊗ₖ pureMatrix (zeroKet k)) = _
  rw [trace_kronecker, trace_vecMulVec, dotProduct_comm, ← mass_eq_normSq, zeroKet_mass]
  simp

lemma pad_mass (k : ℕ) (v : Bits 6 → ℂ) : mass (pad k v) = mass v := by
  unfold mass
  rw [← Equiv.sum_comp (join k)]
  simp only [pad, Equiv.symm_apply_apply, Complex.normSq_mul, Fintype.sum_prod_type,
    ← Finset.mul_sum]
  change ∑ b : Bits 6, Complex.normSq (v b) * mass (zeroKet k) = _
  rw [zeroKet_mass]
  simp

private lemma pad_pos (k : ℕ) (ρ : Matrix (Bits 6) (Bits 6) ℂ) (hρ : ρ.PosSemidef) :
    (padState k ρ).PosSemidef := by
  let J : Matrix (Bits (6+k)) (Bits 6) ℂ :=
    of fun i j => if ((join k).symm i).1 = j then zeroKet k ((join k).symm i).2 else 0
  have h := hρ.mul_mul_conjTranspose_same J
  convert h using 1
  ext i j
  simp [padState, J, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, apply_ite star,
    Finset.sum_ite_eq, mul_ite, ite_mul]
  ring

private lemma parallel_split (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    parallel (6+k) U =
      (parallel 6 U ⊗ₖ parallel k U).submatrix (join k).symm (join k).symm := by
  ext i j
  simp [parallel, Fin.prod_univ_add, join, Fin.appendEquiv]

private lemma pad_born (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Bits 6) (Bits 6) ℂ) (b : Bits 6) (a : Bits k) :
    (parallel (6+k) U * padState k ρ * (parallel (6+k) U)ᴴ)
      (join k (b,a)) (join k (b,a)) =
      (parallel 6 U * ρ * (parallel 6 U)ᴴ) b b *
        (parallel k U * pureMatrix (zeroKet k) * (parallel k U)ᴴ) a a := by
  rw [parallel_split, padState]
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

private lemma overlap_pad (k : ℕ) (v : Bits 6 → ℂ) (w : Bits (6+k) → ℂ) :
    star (pad k v) ⬝ᵥ w =
      star v ⬝ᵥ (fun b => w (join k (b,0))) := by
  classical
  unfold dotProduct
  rw [← Equiv.sum_comp (join k)]
  simp [pad, zeroKet, Pi.single_apply, apply_ite star, Fintype.sum_prod_type,
    mul_ite, ite_mul, Finset.sum_ite_eq']

private lemma padded_fidelity (k : ℕ) (target : Bits 6 → ℂ)
    (competitor : Matrix (Bits 6) (Bits 6) ℂ) :
    fidelity (pad k target) (padState k competitor) = fidelity target competitor := by
  unfold fidelity
  rw [← pad_pure, padState, padState, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul]
  change (∑ i, ((pureMatrix target * competitor) ⊗ₖ
    (pureMatrix (zeroKet k) * pureMatrix (zeroKet k))) ((join k).symm i)
      ((join k).symm i)).re = _
  have he := Equiv.sum_comp (join k).symm (fun i =>
    ((pureMatrix target * competitor) ⊗ₖ
      (pureMatrix (zeroKet k) * pureMatrix (zeroKet k))) i i)
  rw [he]
  change (trace ((pureMatrix target * competitor) ⊗ₖ
    (pureMatrix (zeroKet k) * pureMatrix (zeroKet k)))).re = _
  rw [trace_kronecker]
  have hp : pureMatrix (zeroKet k) * pureMatrix (zeroKet k) = pureMatrix (zeroKet k) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, ← mass_eq_normSq, zeroKet_mass]
    simp
  rw [hp, trace_vecMulVec, dotProduct_comm, ← mass_eq_normSq, zeroKet_mass]
  simp only [Complex.ofReal_one, mul_one]

/-- The padded density is positive and normalized. Its full uniform data agree with
the padded pure target whenever the original laws agree. Padding preserves their fidelity. -/
theorem padded_ambiguity (k : ℕ) (target : Bits 6 → ℂ) (competitor : Matrix (Bits 6) (Bits 6) ℂ)
    (ht : mass target = 1) (hpos : competitor.PosSemidef) (htrace : trace competitor = 1)
    (heq : ∀ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      ∀ b, born U (pureMatrix target) b = born U competitor b) :
    mass (pad k target) = 1 ∧ (padState k competitor).PosSemidef ∧
    trace (padState k competitor) = 1 ∧
    (∀ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      ∀ b, born U (pureMatrix (pad k target)) b = born U (padState k competitor) b) ∧
    fidelity (pad k target) (padState k competitor) = fidelity target competitor := by
  refine ⟨(pad_mass k target).trans ht, pad_pos k _ hpos,
    (trace_pad k _).trans htrace, ?_, padded_fidelity k target competitor⟩
  intro U hU b
  obtain ⟨⟨x,a⟩, rfl⟩ := (join k).surjective b
  rw [← pad_pure]
  unfold born
  rw [pad_born, pad_born]
  have h := heq U hU x
  unfold born at h
  have herm (ρ : Matrix (Bits 6) (Bits 6) ℂ) (hρ : ρ.PosSemidef) :
      ((parallel 6 U * ρ * (parallel 6 U)ᴴ) x x).im = 0 := by
    have hh := (hρ.mul_mul_conjTranspose_same (parallel 6 U)).isHermitian
    have hd := congrArg (fun M => M x x) hh.eq
    simp only [Matrix.conjTranspose_apply] at hd
    have hh' := congrArg Complex.im hd
    simp only [Complex.star_def, Complex.conj_im] at hh'
    linarith
  have he : (parallel 6 U * pureMatrix target * (parallel 6 U)ᴴ) x x =
    (parallel 6 U * competitor * (parallel 6 U)ᴴ) x x :=
    Complex.ext h (by rw [herm _ (Matrix.posSemidef_vecMulVec_self_star target),
      herm _ hpos])
  rw [he]

/-- The additional event checks that all ancillary computational bits are zero. -/
def ancillaZero (k : ℕ) : Finset (Bits (6+k)) :=
  Finset.univ.filter fun b => ((join k).symm b).2 = 0

/-- A labelled first-six outcome event, with the added outcomes ignored. -/
def marginalEvent (k : ℕ) (b : Bits 6) : Finset (Bits (6+k)) :=
  Finset.univ.filter fun c => ((join k).symm c).1 = b

/-- The two marginal settings and one ancilla-zero event. -/
abbrev SummaryIndex := (Fin 2 × Bits 6) ⊕ Unit

variable (U : Matrix (Fin 2) (Fin 2) ℂ)

def summarySetting (i : SummaryIndex) : Matrix (Fin 2) (Fin 2) ℂ :=
  match i with
  | .inl j => if j.1 = 0 then 1 else U
  | .inr _ => 1

def summaryEvent (k : ℕ) : SummaryIndex → Finset (Bits (6+k))
  | .inl i => marginalEvent k i.2
  | .inr _ => ancillaZero k

def paddedSummary (k : ℕ) (v : Bits (6+k) → ℂ) (i : SummaryIndex) : ℝ :=
  eventProb (summarySetting U i) v (summaryEvent k i)

lemma summarySetting_unitary (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (i : SummaryIndex) :
    summarySetting U i ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  cases i with
  | inl i =>
    change (if i.1 = 0 then 1 else U) ∈ Matrix.unitaryGroup (Fin 2) ℂ
    split
    · exact (Matrix.unitaryGroup (Fin 2) ℂ).one_mem
    · exact hU
  | inr i => simp [summarySetting]

private lemma ancilla_mass (k : ℕ) (v : Bits (6+k) → ℂ) :
    paddedSummary U k v (.inr ()) = mass (fun b : Bits 6 => v (join k (b, 0))) := by
  classical
  simp only [paddedSummary, summarySetting, summaryEvent, eventProb, born_pure, parallel_one,
    Matrix.one_mulVec, ancillaZero, Finset.sum_filter]
  rw [← Equiv.sum_comp (join k)]
  simp [Fintype.sum_prod_type, Finset.sum_ite_eq', mass]

private lemma padded_marginal (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (k : ℕ) (v : Bits 6 → ℂ) (i : Fin 2 × Bits 6) :
    paddedSummary U k (pad k v) (.inl i) = summary U v i := by
  classical
  let V := summarySetting U (.inl i)
  have hV := summarySetting_unitary U hU (.inl i)
  simp only [paddedSummary, summaryEvent, eventProb, marginalEvent, Finset.sum_filter]
  rw [← Equiv.sum_comp (join k)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  simp only [← pad_pure, born, pad_born]
  simp only [Complex.mul_re]
  have hsum : ∑ a : Bits k,
      ((parallel k V * pureMatrix (zeroKet k) * (parallel k V)ᴴ) a a).re = 1 := by
    change ∑ a, born V (pureMatrix (zeroKet k)) a = 1
    simp only [born_pure]
    change mass (parallel k V *ᵥ zeroKet k) = 1
    rw [unitary_mass _ (parallel_unitary _ hV), zeroKet_mass]
  have him (a : Bits k) :
      ((parallel k V * pureMatrix (zeroKet k) * (parallel k V)ᴴ) a a).im = 0 := by
    have hh := ((Matrix.posSemidef_vecMulVec_self_star (zeroKet k)).mul_mul_conjTranspose_same
      (parallel k V)).isHermitian
    have he := congrArg (fun M => M a a) hh.eq
    simp only [Matrix.conjTranspose_apply] at he
    have hh' := congrArg Complex.im he
    simp only [Complex.star_def, Complex.conj_im] at hh'
    linarith
  change (∑ b : Bits 6, ∑ a : Bits k, if b = i.2 then
    ((parallel 6 V * pureMatrix v * (parallel 6 V)ᴴ) b b).re *
      ((parallel k V * pureMatrix (zeroKet k) * (parallel k V)ᴴ) a a).re -
    ((parallel 6 V * pureMatrix v * (parallel 6 V)ᴴ) b b).im *
      ((parallel k V * pureMatrix (zeroKet k) * (parallel k V)ᴴ) a a).im else 0) = _
  simp only [him, mul_zero, sub_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum, hsum, mul_one]
  rfl

private lemma slice_pad (k : ℕ) (v : Bits 6 → ℂ) (b : Bits 6) :
    pad k v (join k (b,0)) = v b := by
  simp [pad, zeroKet]

private lemma ancilla_target (k : ℕ) (target : Bits 6 → ℂ) (ht : mass target = 1) :
    paddedSummary U k (pad k target) (.inr ()) = 1 := by
  rw [ancilla_mass]
  simp only [slice_pad, ht]

private lemma slice_mass_le (k : ℕ) (v : Bits (6+k) → ℂ) :
    mass (fun b : Bits 6 => v (join k (b,0))) ≤ mass v := by
  classical
  unfold mass
  rw [← Equiv.sum_comp (join k)]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun b _ =>
    Finset.single_le_sum (fun a _ => Complex.normSq_nonneg (v (join k (b,a))))
      (Finset.mem_univ 0)

private lemma normalized_slice (k : ℕ) (target : Bits 6 → ℂ) (v : Bits (6+k) → ℂ)
    (r : ℝ) (hr : 0 < r) (hr_eq : mass (fun b : Bits 6 => v (join k (b,0))) = r) :
    let w : Bits 6 → ℂ := (↑(Real.sqrt r) : ℂ)⁻¹ • (fun b => v (join k (b,0)))
    mass w = 1 ∧
      fidelity (pad k w) (pureMatrix v) = r ∧
      fidelity (pad k target) (pureMatrix v) = r * fidelity target (pureMatrix w) := by
  dsimp only
  let z : Bits 6 → ℂ := fun b => v (join k (b,0))
  let c : ℂ := ↑(Real.sqrt r)
  let w := c⁻¹ • z
  have hc : c ≠ 0 := by
    change (↑(Real.sqrt r) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_ne_zero'.mpr hr)
  have hnorm : Complex.normSq c = r := by
    simp [c, Complex.normSq_apply, ← pow_two, Real.sq_sqrt hr.le]
  have hstar : star c = c := by simp [c]
  have hw : mass w = 1 := by
    rw [show w = c⁻¹ • z from rfl, mass_smul, map_inv₀, hnorm]
    change r⁻¹ * mass z = 1
    rw [hr_eq, inv_mul_cancel₀ hr.ne']
  have hz : z = c • w := by
    simp [w, smul_smul, hc]
  have hf : fidelity (pad k w) (pureMatrix v) = r := by
    rw [pure_fidelity, overlap_pad]
    change Complex.normSq (star w ⬝ᵥ z) = r
    rw [hz, dotProduct_smul, ← mass_eq_normSq, hw]
    simp [hnorm]
  refine ⟨hw, hf, ?_⟩
  rw [pure_fidelity, overlap_pad, pure_fidelity]
  change Complex.normSq (star target ⬝ᵥ z) = _
  rw [hz, dotProduct_smul, smul_eq_mul, Complex.normSq_mul, hnorm]

/-- A single positive separation bound works for every number of added zero qubits. -/
theorem padded_gap (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (target : Bits 6 → ℂ) (ht : mass target = 1)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ w : Bits 6 → ℂ, mass w = 1 →
      fidelity target (pureMatrix w) ≤ 1 - 1/20 → δ ≤ ‖summary U w - summary U target‖) :
    ∃ d : ℝ, 0 < d ∧ ∀ k (v : Bits (6+k) → ℂ), mass v = 1 →
      fidelity (pad k target) (pureMatrix v) ≤ 9/10 →
      d ≤ ‖paddedSummary U k v - paddedSummary U k (pad k target)‖ := by
  let d := min (1/100 : ℝ) (min (δ/4) (δ^2/128))
  have hd : 0 < d := by positivity
  have hd₁ : d ≤ 1/100 := min_le_left _ _
  have hd₂ : d ≤ δ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : d ≤ δ^2/128 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d, hd, ?_⟩
  intro k v hv hf
  by_contra h
  have hlt := lt_of_not_ge h
  have hcoord (i : SummaryIndex) :
      |paddedSummary U k v i - paddedSummary U k (pad k target) i| < d := by
    have hle := norm_le_pi_norm (paddedSummary U k v - paddedSummary U k (pad k target)) i
    exact hle.trans_lt hlt
  let r := mass (fun b : Bits 6 => v (join k (b,0)))
  have hrle : r ≤ 1 := (slice_mass_le k v).trans_eq hv
  have h1r : 1-r < d := by
    have hh := hcoord (.inr ())
    rw [ancilla_mass, ancilla_target U k target ht] at hh
    have hh' := (abs_lt.mp hh).1
    change 1 - r < d
    change -d < r - 1 at hh'
    linarith
  have hr : 0 < r := by linarith
  let w : Bits 6 → ℂ := (↑(Real.sqrt r) : ℂ)⁻¹ • (fun b => v (join k (b,0)))
  obtain ⟨hw, hwr, hrf⟩ := normalized_slice k target v r hr rfl
  change mass w = 1 at hw
  change fidelity (pad k w) (pureMatrix v) = r at hwr
  change fidelity (pad k target) (pureMatrix v) = r * fidelity target (pureMatrix w) at hrf
  have hlow : fidelity target (pureMatrix w) ≤ 1 - 1/20 := by
    rw [hrf] at hf
    by_contra hh
    have hm := mul_lt_mul_of_pos_left (lt_of_not_ge hh) hr
    linarith
  have hsep := hgap w hw hlow
  have hclose : ‖summary U w - summary U target‖ ≤ δ/2 := by
    apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ δ/2)).2
    intro i
    have hA := event_fidelity_bound (summarySetting U (.inl i)) (summarySetting_unitary U hU (.inl i))
      v (pad k w) (summaryEvent k (.inl i)) hv ((pad_mass k w).trans hw)
    change |paddedSummary U k v (.inl i) - paddedSummary U k (pad k w) (.inl i)| ≤ _ at hA
    rw [hwr, padded_marginal U hU] at hA
    have hB := hcoord (.inl i)
    rw [padded_marginal U hU] at hB
    have hroot : 2 * Real.sqrt (2 * (1-r)) ≤ δ/4 := by
      have hs := Real.sq_sqrt (show 0 ≤ 2 * (1-r) by linarith)
      nlinarith [Real.sqrt_nonneg (2*(1-r))]
    change |summary U w i - summary U target i| ≤ δ/2
    have ht := abs_add_le (summary U w i - paddedSummary U k v (.inl i))
      (paddedSummary U k v (.inl i) - summary U target i)
    rw [show summary U w i - paddedSummary U k v (.inl i) +
      (paddedSummary U k v (.inl i) - summary U target i) =
      summary U w i - summary U target i by ring] at ht
    rw [abs_sub_comm (summary U w i) (paddedSummary U k v (.inl i))] at ht
    linarith
  linarith

end
end D5.S3.Quantum.Measurement.UniformCertification
