/- GID: D5/S3/Quantum/Analysis/Hankel/FiniteSections/CyclicApproximation
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/FiniteSections/CyclicApproximation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cyclic approximation gives the finite Hankel section trace norm up to a bounded phase error. -/

import D5.S3.Quantum.Analysis.Hankel.FiniteSections.CyclicDiagonalization
import D5.S3.Quantum.Analysis.Hankel.FiniteSections.PhaseQuadrature

/-! Cyclic approximation gives the finite Hankel section trace norm up to a bounded phase error. -/

section

open TraceClassFiniteBlocks
open scoped BigOperators

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

variable (N : ℕ) [NeZero N]

private theorem cyclicCrossing_norm_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : TraceClass E) (m : ℕ) :
    ‖cyclicCellCrossing T N m‖ = (N : ℝ) * ‖T‖ := by
  rw [cyclicCellCrossing_norm]
  simp only [norm_smul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul]

private theorem phasePair_one_norm_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : TraceClass E) :
    ‖phasePair (1 : ℂ) T‖ ≤ 2 * ‖T‖ := by
  have h := phasePair_difference_norm_le (1 : ℂ) (by simp) T 0
  have hz : phasePair (1 : ℂ) (0 : TraceClass E) = 0 := by
    apply Subtype.ext
    change (phasePair (1 : ℂ) (0 : TraceClass E)).val = (0 : E →L[ℂ] E)
    rw [phasePair_value]
    change 1 • (0 : E →L[ℂ] E) + star (1 : ℂ) • star (0 : E →L[ℂ] E) = 0
    simp
  simpa only [hz, sub_zero] using h

variable (ell : ℝ) (he : 1 ≤ ell)

private def cyclicSymbolTerm (m : ℕ) : TraceClass (Blocks (Fin N) (Cell ell)) :=
  phasePair 1 (cyclicCellCrossing (forwardCellTrace ell (by linarith) m) N (m+1))

private def truncatedSymbolTerm (m : ℕ) : TraceClass (Blocks (Fin N) (Cell ell)) :=
  phasePair 1 (truncatedCellCrossing (forwardCellTrace ell (by linarith) m) N (m+1))

private theorem phaseSeries_comparison :
    (Summable (fun m : ℕ => ‖cyclicSymbolTerm N ell he m‖)) ∧
    (Summable (fun m : ℕ => ‖truncatedSymbolTerm N ell he m‖)) ∧
    ‖(∑' m : ℕ, cyclicSymbolTerm N ell he m) -
      (∑' m : ℕ, truncatedSymbolTerm N ell he m)‖ ≤ phaseFirstMoment ell he := by
  let h₀ : 0 ≤ ell := by linarith
  let f (m : ℕ) := cyclicSymbolTerm N ell he m
  let g (m : ℕ) := truncatedSymbolTerm N ell he m
  let b (m : ℕ) : ℝ := (m+1 : ℝ) * ‖forwardCellTrace ell h₀ m‖
  obtain ⟨_, hb⟩ := phaseFirstMoment_bounded
  have hb0 : Summable b := (hb ell he).2.1
  have ht : Summable (fun m : ℕ => ‖forwardCellTrace ell h₀ m‖) := by
    refine hb0.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro m
    unfold b
    nth_rw 1 [← one_mul ‖forwardCellTrace ell h₀ m‖]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) m]) (norm_nonneg _)
  have hfn (m : ℕ) : ‖f m‖ ≤ (2*(N : ℝ))*‖forwardCellTrace ell h₀ m‖ := by
    unfold f cyclicSymbolTerm
    refine (phasePair_one_norm_bound _).trans_eq ?_
    rw [cyclicCrossing_norm_bound, mul_assoc]
  have hfnS : Summable (fun m => ‖f m‖) :=
    (ht.mul_left (2*(N : ℝ))).of_nonneg_of_le (fun _ => norm_nonneg _) hfn
  have hd (m : ℕ) : ‖f m-g m‖ ≤ 2*b m := by
    let T := forwardCellTrace ell h₀ m
    unfold f g cyclicSymbolTerm truncatedSymbolTerm b
    apply (phasePair_difference_norm_le (1 : ℂ) (by simp) _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (cyclicCellCrossing_sub_truncated_norm_le T N (m+1)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right N (m+1)) (norm_nonneg _)
  have hds : Summable (fun m => ‖f m-g m‖) :=
    (hb0.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) hd
  have hgs : Summable (fun m => ‖g m‖) := by
    refine (hfnS.add hds).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro m
    have heq : g m = f m + -(f m-g m) := by abel
    have bound := norm_add_le (f m) (-(f m-g m))
    rw [norm_neg] at bound
    simpa only [← heq] using bound
  refine ⟨hfnS, hgs, ?_⟩
  change ‖(∑' m, f m) - (∑' m, g m)‖ ≤ phaseFirstMoment ell he
  rw [← hfnS.of_norm.tsum_sub hgs.of_norm]
  calc
    _ ≤ ∑' m, ‖f m-g m‖ := norm_tsum_le_tsum_norm hds
    _ ≤ ∑' m, 2*b m := hds.tsum_le_tsum hd (hb0.mul_left 2)
    _ = _ := by rw [tsum_mul_left]; rfl

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open TraceClassFiniteBlocks D5.S3.Quantum.Analysis.TraceClass
open ContinuousLinearMap
open scoped BigOperators

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

variable (N : ℕ) [NeZero N]
variable (ell : ℝ) (he : 1 ≤ ell)

private def cyclicPhaseBlock (m : ℕ) : TraceClass (Blocks (Fin N) (Cell ell)) :=
  phasePair 1 (cyclicCellCrossing (forwardCellTrace ell (by linarith) m) N (m+1))

private theorem phaseTerm_cyclic_fourier (m : ℕ) (x : Blocks (ZMod N) (Cell ell)) (j : ZMod N) :
    D5.S3.Quantum.Analysis.TraceClass.isometricSandwich (cyclicCellFourier N).toLinearIsometry (cyclicPhaseBlock N ell he m).val x j =
      (phasedCrossingPair ell (by linarith) (j.val * ((2*Real.pi)/N)) m).val (x j) := by
  let T := forwardCellTrace ell (by linarith) m
  unfold cyclicPhaseBlock
  rw [cyclicPhasePair_fourier_diagonal N T (m+1), cellDiagonal_apply]
  unfold phasedCrossingPair
  rw [sample_phase_char, Nat.cast_add, Nat.cast_one]

private theorem cyclicPhaseSeries_traceNorm :
    ‖∑' m : ℕ, cyclicPhaseBlock N ell he m‖ =
      ∑ j : ZMod N, ‖finiteCellSymbol ell he (j.val * ((2*Real.pi)/N))‖ := by
  let X := Blocks (Fin N) (Cell ell)
  let Y := Blocks (ZMod N) (Cell ell)
  let U : X ≃ₗᵢ[ℂ] Y := cyclicCellFourier N
  let A : TraceClass X := ∑' m : ℕ, cyclicPhaseBlock N ell he m
  let θ (j : ZMod N) : ℝ := j.val * ((2*Real.pi)/N)
  let B : TraceClass Y := cellDiagonal (fun j => finiteCellSymbol ell he (θ j))
  have hf : Summable (cyclicPhaseBlock N ell he) := (phaseSeries_comparison N ell he).1.of_norm
  have heq : D5.S3.Quantum.Analysis.TraceClass.isometricSandwich U.toLinearIsometry A.val = B.val := by
    ext1 x
    ext1 j
    let J := U.toLinearIsometry.toContinuousLinearMap
    let D : TraceClass X →L[ℂ] (Cell ell) := (coordinate j).comp
      (J.comp ((ContinuousLinearMap.apply ℂ X (J.adjoint x)).comp
        QuantumLogEnergy.operatorCLM))
    change D A = B.val x j
    unfold A
    rw [D.map_tsum hf]
    have hterm (m : ℕ) : D (cyclicPhaseBlock N ell he m) =
        (phasedCrossingPair ell (by linarith) (θ j) m).val (x j) :=
      phaseTerm_cyclic_fourier N ell he m x j
    simp_rw [hterm]
    unfold B
    rw [cellDiagonal_apply]
    let e (m : ℕ) := phasedCrossingPair ell (by linarith) (θ j) m
    have hs : Summable e := (summable_nat_add_iff 1).mp
      ((finiteCellSymbol_distant_error ell he (θ j)).1.of_norm)
    have hB : finiteCellSymbol ell he (θ j) = ∑' m, e m := by
      rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one]
      rfl
    rw [hB]
    let F : TraceClass (Cell ell) →L[ℂ] Cell ell :=
      (ContinuousLinearMap.apply ℂ (Cell ell) (x j)).comp
        QuantumLogEnergy.operatorCLM
    exact (F.map_tsum hs).symm
  obtain ⟨hU, hn⟩ := isometricSandwich_traceNorm U.toLinearIsometry A.val
    (TraceClass.isTraceClass_coe A)
  have h : ‖B‖ = ‖A‖ := (traceNorm_transport heq hU).symm.trans hn
  exact h.symm.trans (cellDiagonal_norm _)


def finiteOffDiagonal (N : ℕ) (ell : ℝ) (he : 1 ≤ ell) :
    TraceClass (Blocks (Fin N) (Cell ell)) :=
  ∑' m : ℕ, phasePair 1 (truncatedCellCrossing (forwardCellTrace ell (by linarith) m) N (m+1))

theorem finiteOffDiagonal_phaseMean_error :
    |‖finiteOffDiagonal N ell he‖ - (N : ℝ) * phaseMean ell he| ≤
      (1 + Real.pi) * phaseFirstMoment ell he := by
  let C := (∑' m : ℕ, cyclicPhaseBlock N ell he m)
  let T := finiteOffDiagonal N ell he
  let M := phaseFirstMoment ell he
  let a (k : ℕ) := ‖finiteCellSymbol ell he (k * ((2*Real.pi)/N))‖
  have hd : ‖C - T‖ ≤ M := (phaseSeries_comparison N ell he).2.2
  have hC : ‖C‖ = ∑ j ∈ Finset.range N, a j := by
    rw [cyclicPhaseSeries_traceNorm]
    change (∑ j : ZMod N, a j.val) = _
    rw [← Fin.sum_univ_eq_sum_range]
    symm
    apply Fintype.sum_equiv (ZMod.finEquiv N).toEquiv
    intro i
    have hval : ((ZMod.finEquiv N) i).val = i.val := by
      cases N with
      | zero => exact i.elim0
      | succ n => rfl
    exact congrArg a hval.symm
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hc : |‖C‖ - (N : ℝ) * phaseMean ell he| ≤ Real.pi * M := by
    rw [hC]
    exact phaseMean_equispaced_sampling_error ell he N hN
  have ht : |‖T‖ - ‖C‖| ≤ M := by
    simpa only [abs_sub_comm] using (abs_norm_sub_norm_le C T).trans hd
  change |‖T‖ - (N : ℝ) * phaseMean ell he| ≤ (1 + Real.pi) * M
  calc
    _ = |(‖T‖ - ‖C‖) + (‖C‖ - (N : ℝ) * phaseMean ell he)| := by congr 1; ring
    _ ≤ |‖T‖ - ‖C‖| + |‖C‖ - (N : ℝ) * phaseMean ell he| := abs_add_le _ _
    _ ≤ M + Real.pi * M := add_le_add ht hc
    _ = _ := by ring


end
end D5.S3.Quantum.Analysis.Hankel

end
