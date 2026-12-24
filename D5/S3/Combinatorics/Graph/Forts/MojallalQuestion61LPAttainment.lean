/- GID: D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61LPAttainment
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Forts/MojallalQuestion61LPAttainment
   mirror-E: none(waiver:compactness-proof)
   anchors: [mathlib/module/Mathlib.Topology.Order.Compact]
   utility: none
   digest: A feasible weighting attains the fractional fort-cover infimum of every finite simple graph. -/

import D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61Apex
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61

open scoped BigOperators
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite

/-- The all-fort fractional zero forcing infimum is attained by a feasible weighting. -/
theorem fractionalZeroForcing_attained {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ w : V → ℝ, FeasibleWeight G w ∧ (∑ v : V, w v) = fractionalZeroForcing G := by
  classical
  let cost : (V → ℝ) → ℝ := fun w => ∑ v : V, w v
  let n : ℝ := Fintype.card V
  let K : Set (V → ℝ) := {w | FeasibleWeight G w ∧ cost w ≤ n}
  have hsum (F : Finset V) : Continuous (fun w : V → ℝ => ∑ v ∈ F, w v) := by
    fun_prop
  have hcost : Continuous cost := hsum Finset.univ
  have hunit : FeasibleWeight G (fun _ => 1) := by
    refine ⟨fun _ => zero_le_one, ?_⟩
    intro F hF
    simpa using (Nat.one_le_cast (α := ℝ)).mpr (Finset.card_pos.mpr hF.1)
  have hunitK : (fun _ : V => (1 : ℝ)) ∈ K :=
    ⟨hunit, by simp [cost, n]⟩
  have hfeasibleClosed : IsClosed {w : V → ℝ | FeasibleWeight G w} := by
    have hfeasible :
        {w : V → ℝ | FeasibleWeight G w} =
          (⋂ v : V, {w : V → ℝ | 0 ≤ w v}) ∩
            (⋂ (F : Finset V) (_ : IsFort G F), {w : V → ℝ | 1 ≤ ∑ v ∈ F, w v}) := by
      ext w
      simp only [FeasibleWeight, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hfeasible]
    apply IsClosed.inter
    · exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    · exact isClosed_iInter fun F => isClosed_iInter fun _ =>
        isClosed_le continuous_const (hsum F)
  have hKclosed : IsClosed K := by
    change IsClosed ({w : V → ℝ | FeasibleWeight G w} ∩ {w : V → ℝ | cost w ≤ n})
    exact hfeasibleClosed.inter (isClosed_le hcost continuous_const)
  have hboxCompact : IsCompact (Set.univ.pi (fun _ : V => Set.Icc (0 : ℝ) n)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hKbox : K ⊆ Set.univ.pi (fun _ : V => Set.Icc (0 : ℝ) n) := by
    intro w hw
    have hwK : FeasibleWeight G w ∧ cost w ≤ n := hw
    apply Set.mem_pi.mpr
    intro v _
    refine ⟨hwK.1.1 v, le_trans ?_ hwK.2⟩
    exact Finset.single_le_sum (fun u _ => hwK.1.1 u) (Finset.mem_univ v)
  have hKcompact : IsCompact K := hboxCompact.of_isClosed_subset hKclosed hKbox
  obtain ⟨w, hw, hmin⟩ := hKcompact.exists_isMinOn ⟨_, hunitK⟩ hcost.continuousOn
  have hwK : FeasibleWeight G w ∧ cost w ≤ n := hw
  have hglobal (u : V → ℝ) (hu : FeasibleWeight G u) : cost w ≤ cost u := by
    by_cases hsublevel : cost u ≤ n
    · exact hmin (show u ∈ K from ⟨hu, hsublevel⟩)
    · exact hwK.2.trans (le_of_lt (lt_of_not_ge hsublevel))
  refine ⟨w, hwK.1, ?_⟩
  unfold fractionalZeroForcing
  apply le_antisymm
  · apply le_csInf
    · exact ⟨_, fun _ => 1, hunit, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact hglobal u hu
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact Finset.sum_nonneg fun v _ => hu.1 v
    · exact ⟨w, hwK.1, rfl⟩

end D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61
