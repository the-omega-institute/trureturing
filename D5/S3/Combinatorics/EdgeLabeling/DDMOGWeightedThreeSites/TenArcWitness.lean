/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/TenArcWitness
   generality: I
   mirror-B: none(waiver:covered-by-three-site-minimum-blueprint)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: none
   digest: A ten-arc ornament on eleven vertices attaches at three sites of the edgeless base. -/

import Mathlib.Tactic.FinCases
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments

/-! The attaining construction for the eleven-vertex weighted three-site minimum. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites

open Finset AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment unshiftedAttachment_iff)

/-- The attaining ornament on eleven vertices over the consecutive edgeless base of order three. -/
private theorem ten_arc_witness :
    ∃ H : Digraph (Fin 11),
      UnshiftedAttachment 3 (⊥ : Digraph (Fin 3)) (fun v => (v.val : ℤ) + 1)
        H (fun v => (v.val : ℤ) + 4) ∧ edgeCount H = 10 := by
  let witnessArcs : Finset (Fin 11 × Fin 11) :=
    {(0, 1), (0, 4), (1, 2), (2, 4), (3, 10), (4, 9), (5, 8), (8, 3), (9, 5), (10, 0)}
  let witness : Digraph (Fin 11) := ⟨fun v u => (v, u) ∈ witnessArcs⟩
  let witnessLabel (v : Fin 11) : ℤ := v.val + 4
  let baseLabel (v : Fin 3) : ℤ := v.val + 1
  let weights : Fin 11 → ℤ := ![1, -2, -3, -2, -3, 1, 0, 0, 2, -1, 3]
  let siteSums : Fin 3 → ℤ := ![13, 12, 14]
  have hcount : edgeCount witness = 10 := by
    classical
    unfold edgeCount
    dsimp only [witness]
    rw [Fintype.card_subtype]
    decide +kernel
  have hbase : IsDDMLabeling (⊥ : Digraph (Fin 3)) baseLabel :=
    DDMOGThreeNodeOrnaments.edgeless_ddm 3
  have horiented : Std.Asymm (⊥ : Digraph (Fin 3)).Adj := asymm_def.mpr (by simp)
  have hwitnessOriented : Std.Asymm witness.Adj := by
    apply asymm_def.mpr
    dsimp only [witness]
    decide +kernel
  have hinternal (v : Fin 11) : weight witness witnessLabel v = weights v := by
    fin_cases v <;>
      norm_num [weight, witness, witnessArcs, witnessLabel, weights, Fin.sum_univ_succ]
  have hlabels : Set.BijOn witnessLabel Set.univ
      (Set.Icc ((Fintype.card (Fin 3) : ℤ) + 1)
        ((Fintype.card (Fin 3) : ℤ) + Fintype.card (Fin 11))) := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    refine ⟨?_, ?_, ?_⟩
    · intro x _
      have := x.isLt
      simp only [Set.mem_Icc, witnessLabel]
      omega
    · intro x _ y _ he
      apply Fin.ext
      simp only [witnessLabel] at he
      omega
    · intro y hy
      simp only [Set.mem_Icc] at hy
      refine ⟨⟨(y - 4).toNat, by omega⟩, Set.mem_univ _, ?_⟩
      simp only [witnessLabel]
      omega
  have hweights : ∀ x, weight witness witnessLabel x = 0 ∨
      ∃ v, |weight witness witnessLabel x| = baseLabel v := by
    simp only [hinternal]
    decide +kernel
  have hbalance : ∀ a : Fin 3,
      (∑ v : Fin 11, if weight witness witnessLabel v = baseLabel a then witnessLabel v else 0)
        = siteSums a ∧
      (∑ v : Fin 11, if weight witness witnessLabel v = -baseLabel a then witnessLabel v else 0)
        = siteSums a := by
    simp only [hinternal]
    decide +kernel
  refine ⟨witness, (unshiftedAttachment_iff hbase).mpr ?_, hcount⟩
  refine ⟨hlabels, horiented, hwitnessOriented, hweights, ?_, ?_⟩
  · intro a
    exact (hbalance a).1.trans (hbalance a).2.symm
  · change ((univ.image fun v => |weight witness witnessLabel v|).erase 0).card = 3
    simp only [hinternal]
    decide +kernel

namespace Witness

export DDMOGWeightedThreeSites (ten_arc_witness)

end Witness

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites
