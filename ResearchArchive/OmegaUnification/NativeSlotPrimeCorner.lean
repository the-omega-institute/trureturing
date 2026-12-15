import NativeSlotFinitePrime
namespace NativeSlotPrimeCorner
open Real Filter Set ArithmeticFunction
open D5.S3.Arith.Robin.CompleteMertensPeak (U)
open scoped Topology
noncomputable section

def branch (n : ℕ) (t : ℝ) :=
  t * (∑ k ∈ Finset.Ioc 0 n, vonMangoldt k / (k : ℝ)) -
    (∑ k ∈ Finset.Ioc 0 n, vonMangoldt k) - t * log t + (1+eulerMascheroniConstant)*t

theorem step (n : ℕ) (t : ℝ) :
    branch (n+1) t = branch n t + (t-((n:ℝ)+1))*(vonMangoldt (n+1)/((n:ℝ)+1)) := by
  unfold branch
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le n),Finset.sum_Ioc_succ_top (Nat.zero_le n)]
  push_cast
  field_simp
  ring

theorem atFloor (n : ℕ) (t : ℝ) (e : ⌊t⌋₊ = n) : U t = branch n t := by
  unfold U Chebyshev.psi
  rw [e]
  rfl

theorem sides (n : ℕ) :
    let t := (n:ℝ)+1
    U =ᶠ[𝓝[≤] t] branch n ∧ U =ᶠ[𝓝[≥] t] branch (n+1) := by
  intro t
  constructor
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (n:ℝ) < t by unfold t; linarith))] with u hu lo
    change u ≤ t at hu
    rcases hu.eq_or_lt with rfl|r
    · rw [atFloor (n+1) _ (by unfold t; rw [← Nat.cast_add_one,Nat.floor_natCast]),step]
      simp [t]
    exact atFloor _ _ (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans (le_of_lt lo)) |>.mpr ⟨le_of_lt lo,r⟩)
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show t < t+1 by linarith))] with u hu hi
    change t ≤ u at hu
    have pos : 0 ≤ u := le_trans (by unfold t; positivity) hu
    apply atFloor
    rw [Nat.floor_eq_iff pos,Nat.cast_add_one]
    exact ⟨hu,hi⟩

theorem slopes (n : ℕ) :
    let t := (n:ℝ)+1
    ∃ l : ℝ, HasDerivWithinAt U l (Iic t) t ∧
      HasDerivWithinAt U (l + vonMangoldt (n+1)/t) (Ici t) t := by
  intro t
  have pos : 0 < t := by unfold t; positivity
  have d : DifferentiableAt ℝ (branch n) t := by
    unfold branch
    fun_prop (disch := exact pos.ne')
  refine ⟨_,d.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq_of_mem (sides n).1 (by simp),?_⟩
  have r : HasDerivAt (branch (n+1)) (deriv (branch n) t + vonMangoldt (n+1)/t) t := by
    rw [show branch (n+1) = fun u => branch n u + (u-t)*(vonMangoldt (n+1)/t) from
      funext (step n)]
    simpa [Pi.add_def] using d.hasDerivAt.add (((hasDerivAt_id' t).sub_const t).mul_const (vonMangoldt (n+1)/t))
  exact r.hasDerivWithinAt.congr_of_eventuallyEq_of_mem (sides n).2 (by simp)

theorem corner (n : ℕ) (p : IsPrimePow (n+1)) :
    ¬ DifferentiableAt ℝ U ((n:ℝ)+1) := by
  obtain ⟨l,a,b⟩ := slopes n
  intro h
  have e := (a.derivWithin (uniqueDiffWithinAt_Iic _)).symm.trans (h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _))
  have f := (b.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans (h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _))
  have nz := div_ne_zero (vonMangoldt_ne_zero_iff.mpr p) (by positivity : (n:ℝ)+1 ≠ 0)
  exact nz (by linarith)

theorem continuous (n : ℕ) : ContinuousAt U ((n:ℝ)+1) := by
  obtain ⟨l,a,b⟩ := slopes n
  exact continuousAt_iff_continuous_left_right.mpr ⟨a.continuousWithinAt,b.continuousWithinAt⟩

#print axioms continuous
#print axioms slopes
#print axioms corner
end
end NativeSlotPrimeCorner
