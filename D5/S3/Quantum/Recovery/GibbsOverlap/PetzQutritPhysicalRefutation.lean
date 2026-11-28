/- GID: D5/S3/Quantum/Recovery/GibbsOverlap/PetzQutritPhysicalRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/GibbsOverlap/PetzQutritPhysicalRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Recovery/GibbsOverlap/PetzQutritPhysicalRefutation.claim; result=D5/S3/Quantum/Recovery/GibbsOverlap/PetzQutritPhysicalRefutation.result; claim=D5/S3/Quantum/Recovery/GibbsOverlap/PetzQutritPhysicalRefutation.claim
   digest: A faithful two-flag qutrit refutes the conditional Gibbs root-fidelity bound. -/

import D5.S3.Quantum.Recovery.GibbsOverlap.PetzFlagPhysicalOverlap
import D5.S3.Quantum.Recovery.GibbsOverlap.PetzQutritFirstFlag

/-! A faithful two-flag qutrit counterexample to the ordinary-Petz root-fidelity
lower bound for the normalized conditional Gibbs state. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Recovery.GibbsOverlap.PetzQutritPhysicalRefutation

open scoped BigOperators CStarAlgebra ComplexOrder _root_.Matrix MatrixOrder
  Matrix.Norms.L2Operator
open NormedSpace (exp)
open D5.S3.Quantum.CommutingMidpoint (rootFidelity)
open D5.S3.Quantum.Divergence.GibbsVariationalIdentity
  (partitionFunction posDef_of_strictly_positive)
open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm)
open D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceRight)
open D5.S3.Quantum.Recovery.BKMFlagRefinement (partialTracePetz)
open D5.S3.Quantum.Recovery.GibbsOverlap.PetzFlagPhysicalOverlap
open D5.S3.Quantum.Recovery.GibbsOverlap.PetzQutritSecondFlag (mat_log)
open D5.S3.Quantum.Recovery.GibbsOverlap.PetzQutritFirstFlag
  (D₁ D₂ L₁ L₂ Q Q_posDef D1_strictlyPositive D2_strictlyPositive effects_sum mat_exp
    two_flag_overlap_lt_partition)

local notation "mat" => CStarMatrix.ofMatrix.symm
local notation "CQ" => CStarMatrix (Fin 3) (Fin 3) ℂ
local notation "Qutrit" => Matrix (Fin 3) (Fin 3) ℂ

local instance : NonUnitalContinuousFunctionalCalculus ℝ CQ IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus

local instance : NonnegSpectrumClass ℝ CQ := CStarAlgebra.instNonnegSpectrumClass'

private theorem mat_sqrt {X : CQ} (hX : 0 ≤ X) :
    mat (CFC.sqrt X) = CFC.sqrt (mat X) := by
  symm
  exact CFC.sqrt_unique (congrArg (fun Y : CQ => mat Y) (CFC.sqrt_mul_sqrt_self X hX))
    (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm (CFC.sqrt_nonneg X))

/-- The input has two equal blocks `Q/2`. The reference has blocks `D₁/3`
and `D₂/3`. Both states and both retained marginals are faithful. -/
theorem exists_faithful_qutrit_two_flag_petz_fidelity_failure :
    ∃ ρ σ : Joint,
      ρ = inputJoint (mat Q.1) ∧
      σ = referenceJoint (fun i => mat (![D₁, D₂] i)) ∧
      ρ.PosDef ∧ ρ.trace = 1 ∧ σ.PosDef ∧ σ.trace = 1 ∧
      partialTraceRight ρ = mat Q.1 ∧ partialTraceRight σ = mixedQutrit ∧
      (partialTraceRight ρ).PosDef ∧ (partialTraceRight σ).PosDef ∧
      (normalizedGibbs ρ σ).PosDef ∧ (normalizedGibbs ρ σ).trace = 1 ∧
      (partialTracePetz σ (partialTraceRight ρ)).PosDef ∧
      (partialTracePetz σ (partialTraceRight ρ)).trace = 1 ∧
      rootFidelity (normalizedGibbs ρ σ) (partialTracePetz σ (partialTraceRight ρ)) <
        Real.sqrt (gibbsOperator ρ σ).trace.re := by
  let effects : Fin 2 → CQ := ![D₁, D₂]
  let D : Fin 2 → Qutrit := fun i => mat (effects i)
  let q : Qutrit := mat Q.1
  let L : Fin 2 → CQ := fun i => CFC.log Q.1 + CFC.log (effects i)
  let : NormedAlgebra ℚ CQ := .restrictScalars ℚ ℂ _
  have hEffects (i : Fin 2) : IsStrictlyPositive (effects i) := by
    fin_cases i
    · simpa [effects] using D1_strictlyPositive
    · simpa [effects] using D2_strictlyPositive
  have hD (i : Fin 2) : (D i).PosDef := posDef_of_strictly_positive (hEffects i)
  have hsum : ∑ i, D i = 1 := by
    rw [Fin.sum_univ_two]
    change mat (D₁ + D₂) = mat (1 : CQ)
    rw [effects_sum]
  have hQ : 0 ≤ Q.1 := Q.2.1
  have hblock (i : Fin 2) : gibbsBlocks D q i = mat (exp (L i)) := by
    rw [mat_exp]
    change exp (CFC.log (mat (effects i)) + CFC.log (mat Q.1)) =
      exp (mat (CFC.log Q.1) + mat (CFC.log (effects i)))
    rw [mat_log hQ.isSelfAdjoint, mat_log (hEffects i).isSelfAdjoint, add_comm]
  have hword (i : Fin 2) :
      polarBlocks D q i =
        mat (CFC.sqrt (exp (L i)) * CFC.sqrt (effects i) * CFC.sqrt Q.1) := by
    have hL : IsSelfAdjoint (L i) :=
      (IsSelfAdjoint.log (a := Q.1)).add (IsSelfAdjoint.log (a := effects i))
    rw [polarBlocks, hblock i]
    change CFC.sqrt (mat (exp (L i))) * CFC.sqrt (mat (effects i)) * CFC.sqrt (mat Q.1) =
      mat (CFC.sqrt (exp (L i))) * mat (CFC.sqrt (effects i)) * mat (CFC.sqrt Q.1)
    rw [mat_sqrt hL.exp_nonneg, mat_sqrt (hEffects i).nonneg, mat_sqrt hQ]
  have htrace (i : Fin 2) : (gibbsBlocks D q i).trace.re = partitionFunction (L i) := by
    rw [hblock i, partitionFunction]
  have hgap : (∑ i, traceNorm (polarBlocks D q i)) < partition D q := by
    rw [partition, Fin.sum_univ_two, Fin.sum_univ_two, hword 0, hword 1, htrace 0, htrace 1]
    simpa only [L, effects, Matrix.cons_val_zero, Matrix.cons_val_one, L₁, L₂] using
      two_flag_overlap_lt_partition
  obtain ⟨hρ, hρtrace⟩ := input_faithful_density q Q_posDef Q.2.2
  obtain ⟨hσ, hσtrace⟩ := reference_faithful_density D hD hsum
  obtain ⟨hG, hGtrace⟩ := normalizedGibbs_faithful_density D q hD hsum
  obtain ⟨hP, hPtrace⟩ := recovered_faithful_density D q hD hsum Q_posDef Q.2.2
  have hρm := input_marginal q
  have hσm := reference_marginal D hsum
  have hOne : (1 : Qutrit).PosDef := Matrix.PosDef.one
  have hMixed : mixedQutrit.PosDef := hOne.smul (by norm_num : (0 : ℝ) < 1 / 3)
  refine ⟨inputJoint q, referenceJoint D, rfl, rfl, hρ, hρtrace, hσ, hσtrace,
    hρm, hσm, hρm.symm ▸ Q_posDef, hσm.symm ▸ hMixed, hG, hGtrace, hP, hPtrace, ?_⟩
  rw [gibbsOperator_trace D q hD hsum]
  apply (rootFidelity_lt_sqrt_partition_iff D q hD hsum Q_posDef).2
  rw [Finset.sum_sub_distrib]
  exact sub_neg.mpr hgap

/-- The proposed lower bound for faithful states on a qutrit and a two-valued flag. -/
def claim : Prop :=
  ∀ ρ σ : Joint,
    ρ.PosDef → ρ.trace = 1 → σ.PosDef → σ.trace = 1 →
    (partialTraceRight ρ).PosDef → (partialTraceRight σ).PosDef →
    Real.sqrt (gibbsOperator ρ σ).trace.re ≤
      rootFidelity (normalizedGibbs ρ σ) (partialTracePetz σ (partialTraceRight ρ))

theorem result : ¬ claim := by
  intro h
  obtain ⟨ρ, σ, _, _, hρ, hρtrace, hσ, hσtrace, _, _, hρm, hσm, _, _, _, _, hlt⟩ :=
    exists_faithful_qutrit_two_flag_petz_fidelity_failure
  exact (not_lt_of_ge (h ρ σ hρ hρtrace hσ hσtrace hρm hσm)) hlt

end D5.S3.Quantum.Recovery.GibbsOverlap.PetzQutritPhysicalRefutation
