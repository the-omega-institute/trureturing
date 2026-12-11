/- GID: D5/S3/Quantum/Analysis/Hankel/CellSymbol
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The continuous phase symbol of the off-diagonal cell operators. -/

import D5.S3.Quantum.Analysis.Hankel.FiniteCellKernel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The continuous phase symbol of the off-diagonal cell operators. -/

section

open Real

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

def distantCellDecayConstant : ℝ :=
  let t := exp (-(1/2 : ℝ))
  cellDecayConstant * (1 / (1 - t) + t / (1 - t) ^ 2)

theorem distantCellTraces_summable (ell : ℝ) (he : 1 ≤ ell) :
    let h₀ : 0 ≤ ell := by linarith
    Summable (fun m => ‖forwardCellTrace ell h₀ (m + 1)‖) ∧
      (∑' m, ‖forwardCellTrace ell h₀ (m + 1)‖) ≤
        distantCellDecayConstant * (1 + ell) * exp (-ell / 2) := by
  let h₀ : 0 ≤ ell := by linarith
  let t : ℝ := exp (-(1/2))
  let K := cellDecayConstant
  let B : ℝ := K * (1 + ell) * exp (-ell/2)
  have hK : 0 ≤ K := cellDecayConstant_nonneg
  have ht0 : 0 ≤ t := (exp_pos _).le
  have ht1 : t < 1 := exp_lt_one_iff.mpr (by norm_num)
  have htNorm : ‖t‖ < 1 := by rwa [Real.norm_of_nonneg ht0]
  have geo : HasSum (fun m : ℕ => t ^ m) (1 - t)⁻¹ := hasSum_geometric_of_lt_one ht0 ht1
  have arith := hasSum_coe_mul_geometric_of_norm_lt_one htNorm
  have hsum : HasSum (fun m : ℕ => B * ((m + 1 : ℝ) * t ^ m))
      (B * (1 / (1 - t) + t / (1 - t) ^ 2)) := by
    convert (arith.add geo).mul_left B using 1
    · ext m
      ring
    · rw [one_div, add_comm]
  have hpoint (m : ℕ) : ‖forwardCellTrace ell h₀ (m+1)‖ ≤ B * ((m + 1 : ℝ) * t ^ m) := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hfar : 1/2 ≤ (m + 1 : ℝ) * ell := by nlinarith [mul_nonneg hm h₀]
    have hlin : 1 + (m + 1 : ℝ) * ell ≤ (1 + ell) * (m + 1) := by nlinarith
    have he' : exp (-(m + 1 : ℝ) * ell / 2) ≤ exp (-ell / 2) * t ^ m := by
      rw [show -(m + 1 : ℝ) * ell / 2 = -ell/2 + m * (-ell/2) by ring, exp_add, exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (by linarith)) _
    calc
      _ ≤ K * (1 + (m + 1 : ℝ) * ell) * exp (-(m + 1 : ℝ) * ell / 2) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          forwardCellTrace_norm_le ell h₀ (m+1) (by simpa only [Nat.cast_add, Nat.cast_one] using hfar)
      _ ≤ (K * ((1 + ell) * (m + 1))) * (exp (-ell/2) * t ^ m) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlin hK) he' (exp_pos _).le
          (mul_nonneg hK (mul_nonneg (by linarith) (by linarith)))
      _ = _ := by unfold B; ring
  change Summable (fun m => ‖forwardCellTrace ell h₀ (m + 1)‖) ∧ _
  have habs := hsum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨habs, (habs.tsum_le_tsum hpoint hsum.summable).trans_eq ?_⟩
  rw [hsum.tsum_eq]
  unfold B distantCellDecayConstant K t
  ring

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem traceNorm_star_le {Y : E →L[ℂ] E} (hY : IsTraceClass Y) :
    traceNorm (star Y) (isTraceClass_star hY) ≤ traceNorm Y hY := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ E
  let A := CFC.abs Y
  have hpos : 0 ≤ A := CFC.abs_nonneg Y
  have hA : IsTraceClass A := by
    exact ⟨w, b, by
      simpa only [CFC.abs_of_nonneg A hpos] using summable_inner_abs_of_hilbertBasis hY b⟩
  have hnorm : traceNorm A hA = traceNorm Y hY := by
    simp only [traceNorm_eq_of_hilbertBasis hA b, traceNorm_eq_of_hilbertBasis hY b,
      CFC.abs_of_nonneg A hpos, A]
  let U := Polar.polarFactor Y
  have heq : 1 * A * star U = star Y := by
    rw [one_mul, ← Polar.polarFactor_mul_absOperator Y, star_mul]
    exact congrArg (· * star U) hpos.isSelfAdjoint.star_eq.symm
  have hAU : IsTraceClass (1 * A * star U) := isTraceClass_mul_mul hA
  have hU : ‖star U‖ ≤ 1 := by simpa only [norm_star] using Polar.polarFactor_opNorm_le Y
  rw [← traceNorm_transport heq hAU]
  calc
    _ ≤ ‖(1 : E →L[ℂ] E)‖ * traceNorm A hA * ‖star U‖ :=
      traceNorm_mul_mul_le hA hAU
    _ ≤ 1 * traceNorm A hA * 1 := by
      have h₁ : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := norm_id_le
      have hn := traceNorm_nonneg A hA
      exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ hn) hU (norm_nonneg _) (by simpa using hn)
    _ = traceNorm Y hY := by rw [one_mul, mul_one, hnorm]

private theorem cell_traceNorm_star_eq {T : E →L[ℂ] E} (hT : IsTraceClass T) :
    traceNorm (star T) (isTraceClass_star hT) = traceNorm T hT := by
  apply le_antisymm (traceNorm_star_le hT)
  simpa only [star_star] using traceNorm_star_le (isTraceClass_star hT)

private def traceClassStar (T : TraceClass E) : TraceClass E :=
  TraceClass.ofOperator (star T.val) (isTraceClass_star (TraceClass.isTraceClass_coe T))

@[simp] private theorem traceClassStar_norm (T : TraceClass E) :
    ‖traceClassStar T‖ = ‖T‖ := by
  exact cell_traceNorm_star_eq (TraceClass.isTraceClass_coe T)

def phasePair (z : ℂ) (T : TraceClass E) : TraceClass E :=
  z • T + star z • traceClassStar T

private theorem traceClassStar_sub (S T : TraceClass E) :
    traceClassStar (S - T) = traceClassStar S - traceClassStar T := by
  apply Subtype.ext
  change star (S.val - T.val) = star S.val - star T.val
  exact star_sub _ _

theorem phasePair_difference_norm_le (z : ℂ) (hz : ‖z‖ = 1) (S T : TraceClass E) :
    ‖phasePair z S - phasePair z T‖ ≤ 2 * ‖S - T‖ := by
  have hstar : ‖star z‖ = 1 := by rw [norm_star, hz]
  have heq : phasePair z S - phasePair z T = phasePair z (S - T) := by
    unfold phasePair
    rw [traceClassStar_sub, smul_sub, smul_sub]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, hz, hstar, traceClassStar_norm, one_mul, two_mul])

def phasedCrossingPair (ell : ℝ) (he : 0 ≤ ell) (θ : ℝ) (m : ℕ) : TraceClass (Cell ell) :=
  let z := Complex.exp (((m + 1 : ℝ) * θ : ℝ) * Complex.I)
  phasePair z (forwardCellTrace ell he m)

private theorem phasedCrossingPair_norm_le (ell : ℝ) (he : 0 ≤ ell) (θ : ℝ) (m : ℕ) :
    ‖phasedCrossingPair ell he θ m‖ ≤ 2 * ‖forwardCellTrace ell he m‖ := by
  let z := Complex.exp (((m + 1 : ℝ) * θ : ℝ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hstar : ‖star z‖ = 1 := by rw [norm_star, hz]
  let T := forwardCellTrace ell he m
  change ‖z • T + star z • traceClassStar T‖ ≤ _
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, hz, hstar, traceClassStar_norm,
    one_mul, two_mul])

def finiteCellSymbol (ell : ℝ) (he : 1 ≤ ell) (θ : ℝ) : TraceClass (Cell ell) :=
  let hn : 0 ≤ ell := by linarith
  phasedCrossingPair ell hn θ 0 + ∑' m : ℕ, phasedCrossingPair ell hn θ (m + 1)

theorem finiteCellSymbol_distant_error (ell : ℝ) (he : 1 ≤ ell) (θ : ℝ) :
    let hn : 0 ≤ ell := by linarith
    Summable (fun m : ℕ => ‖phasedCrossingPair ell hn θ (m + 1)‖) ∧
      ‖finiteCellSymbol ell he θ - phasedCrossingPair ell hn θ 0‖ ≤
        (2 * distantCellDecayConstant) * (1 + ell) * Real.exp (-ell / 2) := by
  let hn : 0 ≤ ell := by linarith
  obtain ⟨hs, hb⟩ := distantCellTraces_summable ell he
  have hp : ∀ m : ℕ, ‖phasedCrossingPair ell hn θ (m+1)‖ ≤
      2 * ‖forwardCellTrace ell hn (m+1)‖ :=
    fun m => phasedCrossingPair_norm_le ell hn θ (m+1)
  have h2s := hs.mul_left (2 : ℝ)
  have hnorm := h2s.of_nonneg_of_le (fun _ => norm_nonneg _) hp
  refine ⟨hnorm, ?_⟩
  unfold finiteCellSymbol
  rw [add_sub_cancel_left]
  calc
    _ ≤ ∑' m : ℕ, ‖phasedCrossingPair ell hn θ (m+1)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' m : ℕ, 2 * ‖forwardCellTrace ell hn (m+1)‖ := hnorm.tsum_le_tsum hp h2s
    _ = 2 * (∑' m : ℕ, ‖forwardCellTrace ell hn (m+1)‖) := by rw [tsum_mul_left]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)
      convert h using 1
      ring

theorem finiteCellSymbol_continuous (ell : ℝ) (he : 1 ≤ ell) :
    Continuous (finiteCellSymbol ell he) := by
  let hn : 0 ≤ ell := by linarith
  have hpair (m : ℕ) : Continuous fun θ => phasedCrossingPair ell hn θ m := by
    have hz : Continuous fun θ : ℝ => Complex.exp (((m + 1 : ℝ) * θ : ℝ) * Complex.I) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    unfold phasedCrossingPair phasePair
    exact (hz.smul continuous_const).add (hz.star.smul continuous_const)
  obtain ⟨hs, _⟩ := distantCellTraces_summable ell he
  exact (hpair 0).add
    (continuous_tsum (fun m => hpair (m+1)) (hs.mul_left (2 : ℝ))
      (fun m θ => phasedCrossingPair_norm_le ell hn θ (m+1)))

end
end D5.S3.Quantum.Analysis.Hankel

end
