/- GID: D5/S3/Quantum/AURICOmega/QuantumDepth/OptimalEntanglement
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Entanglement and exact success at depth two. -/

import D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallOptimum
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The nine optimal input lines and the entanglement of their normalized states. -/

open Matrix Finset
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.QuantumDepth.AxisDephasing
open D5.S3.Quantum.AURICOmega.QuantumDepth.ResidueLaw
open D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall (Residues sideClass)
open scoped ComplexOrder
open D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallDensities D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallOptimum

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.QuantumDepth.OptimalEntanglement

/-- The reduced state of the first query register for a pure two-register input. -/
def reducedFirst (ψ : Cell → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun a b => ∑ k : Fin 4, ψ (a,k) * star (ψ (b,k))

private theorem axis_reduced_rat :
    ∀ (i : Cell) (a b : Fin 4),
      (∑ k : Fin 4, axisPairInput i (a,k) * axisPairInput i (b,k)) =
      if a = b then (1/4 : ℚ) else 0 := by
  decide +kernel

/-- Every normalized bilateral axis vector has a maximally mixed reduced state. -/
private theorem axis_pair_reduced (i : Cell) :
    reducedFirst (fun x : Cell => (axisPairInput i x : ℂ)) =
      (1/4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext a b
  have h := axis_reduced_rat i a b
  by_cases hab : a = b
  · rw [ite_eq_left hab] at h
    have hh : (∑ k : Fin 4,
      (axisPairInput i (a,k) : ℂ) * (axisPairInput i (b,k) : ℂ)) = 1/4 := by
      have hc := congrArg ((↑) : ℚ → ℂ) h
      push_cast at hc
      exact hc
    simpa [reducedFirst, Matrix.one_apply, hab] using hh
  · rw [ite_eq_right hab] at h
    have hh : (∑ k : Fin 4,
      (axisPairInput i (a,k) : ℂ) * (axisPairInput i (b,k) : ℂ)) = 0 := by
      exact_mod_cast h
    simpa [reducedFirst, Matrix.one_apply, hab] using hh

private theorem reduced_smul (z : ℂ) (ψ : Cell → ℂ) :
    reducedFirst (z • ψ) = (Complex.normSq z : ℂ) • reducedFirst ψ := by
  ext a b
  simp only [reducedFirst, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    star_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem axis_pair_unit (i : Cell) :
    ∑ x : Cell, Complex.normSq (axisPairInput i x : ℂ) = 1 := by
  have h := axisPairInput_inner i i
  simp only [ite_true] at h
  have hcast : ∑ x : Cell, ((axisPairInput i x * axisPairInput i x : ℚ) : ℝ) = 1 := by
    exact_mod_cast h
  simpa [Complex.normSq_apply, Rat.cast_mul] using hcast

private theorem axis_pair_class_count :
    (univ.filter (fun i : Cell => nonidentity i = true)).card = 9 := by decide +kernel

/-- The optimal pure no-reference inputs have maximally mixed reductions and
full Schmidt rank. They are exactly the nine bilateral axis-pair rays. -/
theorem optimal_pure_input_entanglement (n : ℕ) (ψ : Cell → ℂ)
    (hnorm : ∑ x : Cell, Complex.normSq (ψ x) = 1)
    (hopt : ∃ E : Matrix Cell Cell ℂ, E.PosSemidef ∧ ((1 : Matrix Cell Cell ℂ)-E).PosSemidef ∧
      physicalSuccess n ψ E = 1-(1-zeroResidueMass (n+2))^2/2) :
    reducedFirst ψ = (1/4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧ (reducedFirst ψ).rank = 4 := by
  obtain ⟨i, _, z, _, hi⟩ := (physical_two_call_optimal_lines n ψ hnorm).mp hopt
  have hz : Complex.normSq z = 1 := by
    rw [hi] at hnorm
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum, axis_pair_unit, mul_one] at hnorm
    exact hnorm
  have hR : reducedFirst ψ = (1/4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [hi, reduced_smul, hz, Complex.ofReal_one, one_smul, axis_pair_reduced]
  refine ⟨hR, ?_⟩
  rw [hR]
  apply (Matrix.mulVec_surjective_iff_rank_eq_card).mp
  intro v
  refine ⟨(4 : ℂ) • v, ?_⟩
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  norm_num

/-- A physical two-query measurement has success seven eighths at depth two,
and every admissible strategy on a normalized pure two-register input obeys
the same bound. The optimal rays are indexed by precisely nine cells. -/
theorem exact_depth_two :
    (univ.filter (fun i : Cell => nonidentity i = true)).card = 9 ∧
    (∀ (ψ : Cell → ℂ) (E : Matrix Cell Cell ℂ),
      (∑ x, Complex.normSq (ψ x) = 1) → E.PosSemidef →
      ((1 : Matrix Cell Cell ℂ)-E).PosSemidef → physicalSuccess 0 ψ E ≤ 7/8) ∧
    ∃ (ψ : Cell → ℂ) (E : Matrix Cell Cell ℂ),
      (∑ x, Complex.normSq (ψ x) = 1) ∧ E.PosSemidef ∧
      ((1 : Matrix Cell Cell ℂ)-E).PosSemidef ∧ physicalSuccess 0 ψ E = 7/8 := by
  have hp : zeroResidueMass (0+2) = 1/2 := by norm_num [zeroResidueMass]
  refine ⟨axis_pair_class_count, ?_, ?_⟩
  · intro ψ E hn hE hcap
    have h := physical_two_call_upper 0 ψ hn E hE hcap
    rw [hp] at h
    norm_num at h
    exact h
  · let i : Cell := (1,1)
    let ψ : Cell → ℂ := fun x => (axisPairInput i x : ℂ)
    have hn : ∑ x, Complex.normSq (ψ x) = 1 := axis_pair_unit i
    obtain ⟨E, hE, hcap, h⟩ :=
      (physical_two_call_optimal_lines 0 ψ hn).mpr ⟨i, by decide, 1, one_ne_zero, by simp [ψ]⟩
    rw [hp] at h
    norm_num at h
    exact ⟨ψ,E,hn,hE,hcap,h⟩

end D5.S3.Quantum.AURICOmega.QuantumDepth.OptimalEntanglement
