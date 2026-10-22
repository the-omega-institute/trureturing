/- GID: D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedOnePhotonMinimumEntropy
   generality: I
   mirror-B: D5/B/S3/Quantum/QuantumChannels/FockAttenuator/BalancedOnePhotonMinimumEntropy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Same-operator spectral interface for unrestricted Fock density operators. -/
/-
The balanced one-photon operator cap and its attainment are not supplied here.
The conditional entropy statement below does not settle that physical channel.
admission_basis: none
-/

import D5.S3.Quantum.Analysis.TraceClass.SpectralEntropyCap
import D5.S3.Quantum.QuantumChannels.FockAttenuator.Attenuator

noncomputable section
open scoped ComplexOrder InnerProductSpace ENNReal
open QuantumLogEnergy

namespace D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedOnePhotonMinimumEntropy

open Attenuator
open BeamSplitter
open scoped BigOperators

private abbrev H := lp (fun _ : ℕ => ℂ) 2

private instance : Nontrivial H := ⟨⟨lp.single 2 0 1, 0, by
  intro h
  have hc := congrArg (fun v : H => v 0) h
  simpa [lp.single_apply] using hc⟩⟩

private def fockIndex : ℕ ≃ Set.range (default : HilbertBasis ℕ ℂ H) :=
  Equiv.ofInjective (default : HilbertBasis ℕ ℂ H)
    (default : HilbertBasis ℕ ℂ H).orthonormal.linearIndependent.injective

private def fockBasis : HilbertBasis (Set.range (default : HilbertBasis ℕ ℂ H)) ℂ H := by
  classical
  let b : HilbertBasis ℕ ℂ H := default
  have ho := b.orthonormal.comp fockIndex.symm fockIndex.symm.injective
  have hd : ⊤ ≤ (Submodule.span ℂ (Set.range ((b : ℕ → H) ∘ fockIndex.symm))).topologicalClosure := by
    rw [fockIndex.symm.surjective.range_comp b]
    exact b.dense_span.ge
  exact HilbertBasis.mk ho hd

private theorem fockBasis_apply (i : Set.range (default : HilbertBasis ℕ ℂ H)) :
    fockBasis i = lp.single 2 (fockIndex.symm i) (1 : ℂ) := by
  simpa only [fockBasis, HilbertBasis.coe_mk, Function.comp_apply] using
    (show (default : HilbertBasis ℕ ℂ H) (fockIndex.symm i) =
      lp.single 2 (fockIndex.symm i) (1 : ℂ) from
        (HilbertBasis.repr_symm_single
          (default : HilbertBasis ℕ ℂ H) (fockIndex.symm i)).symm)

private theorem density_trace_class (rho : DensityOperator) : IsTraceClass rho.operator := by
  have htc {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      {w : Set E} (b : HilbertBasis w ℂ E) (T : E →L[ℂ] E) (hT : 0 ≤ T)
      (hs : Summable (fun i => (inner ℂ (b i) (T (b i))).re)) : IsTraceClass T := by
    refine ⟨w, b, ?_⟩
    rwa [CFC.abs_of_nonneg T hT]
  have hp : 0 ≤ rho.operator := (rho.operator.nonneg_iff_isPositive).mpr rho.positive
  apply htc fockBasis rho.operator hp
  simp only [fockBasis_apply]
  exact fockIndex.symm.summable_iff.mpr rho.trace_one.summable

private theorem density_trace_one (rho : DensityOperator) :
    (trace rho.operator (density_trace_class rho)).re = 1 := by
  rw [trace_eq_of_hilbertBasis (density_trace_class rho) fockBasis]
  change Complex.reCLM (∑' i, inner ℂ (fockBasis i) (rho.operator (fockBasis i))) = 1
  rw [Complex.reCLM.map_tsum
    (summable_trace_diagonal_of_isTraceClass (density_trace_class rho) fockBasis)]
  change (∑' i, (inner ℂ (fockBasis i) (rho.operator (fockBasis i))).re) = 1
  simp only [fockBasis_apply]
  exact (fockIndex.symm.hasSum_iff.mpr rho.trace_one).tsum_eq

/-- A native positive trace-class contraction with exactly the original density operator.
This construction imposes no support, moment, energy, rank or entropy restriction. -/
def densityReference (rho : DensityOperator) : Reference H := by
  let T : TraceClass H := ⟨rho.operator, density_trace_class rho⟩
  have hp : 0 ≤ T.1 := (rho.operator.nonneg_iff_isPositive).mpr rho.positive
  exact ⟨T, hp, density_le_one T hp (density_trace_one rho)⟩

/-- Conditional spectral consequence of a same-operator half-identity bound.
The operator bound is an explicit hypothesis, not a characterization of physical channels. -/
theorem density_entropy_lower_of_half_bound (rho : DensityOperator)
    (hcap : rho.operator ≤ ((1 / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) :
    ENNReal.ofReal (Real.log 2) ≤ spectralEntropy (densityReference rho) := by
  have h := operator_cap_entropy_lower (densityReference rho) (density_trace_one rho)
    (1 / 2) (by norm_num) (by norm_num) hcap
  simpa only [one_div, Real.log_inv, neg_neg] using h

#print axioms densityReference
#print axioms density_entropy_lower_of_half_bound

end D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedOnePhotonMinimumEntropy
