/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/TenArcWitness
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/TenArcWitness
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites.minimum_ten; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/TenArcWitness.tenArcWitness
   digest: A kernel-checked ten-arc attachment with three occupied base sites. -/

import Mathlib.Tactic
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments

/-! An attaining ten-arc unshifted weighted join on eleven ornament labels. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.TenArcWitness

open Finset
open D5.S3.Combinatorics.EdgeLabeling
open AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment unshiftedAttachment_iff)

private def witnessArcs : Finset (Fin 11 × Fin 11) :=
  {(0, 1), (0, 4), (1, 2), (2, 4), (3, 10), (4, 9), (5, 8), (8, 3), (9, 5), (10, 0)}

def witness : Digraph (Fin 11) := ⟨fun v u => (v, u) ∈ witnessArcs⟩

def witnessLabel (v : Fin 11) : ℤ := v.val + 4
def baseLabel (v : Fin 3) : ℤ := v.val + 1

private def witnessWeights : Fin 11 → ℤ := ![1, -2, -3, -2, -3, 1, 0, 0, 2, -1, 3]
private def witnessSiteSums : Fin 3 → ℤ := ![13, 12, 14]

private instance : DecidableRel witness.Adj :=
  inferInstanceAs (DecidableRel (fun v u : Fin 11 => (v, u) ∈ witnessArcs))

private theorem witness_oriented : Std.Asymm witness.Adj := asymm_def.mpr (by decide +kernel)

private theorem witnessInternalWeight (v : Fin 11) : weight witness witnessLabel v = witnessWeights v := by
  fin_cases v <;>
    norm_num [weight, witness, witnessArcs, witnessLabel, witnessWeights, Fin.sum_univ_succ]

private theorem witnessCount : edgeCount witness = 10 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  decide +kernel

private theorem witnessSiteBalance :
    ∀ a : Fin 3,
      (∑ v : Fin 11, if weight witness witnessLabel v = baseLabel a then witnessLabel v else 0)
        = witnessSiteSums a ∧
      (∑ v : Fin 11, if weight witness witnessLabel v = -baseLabel a then witnessLabel v else 0)
        = witnessSiteSums a := by
  simp only [witnessInternalWeight]
  decide +kernel

theorem tenArcWitness : UnshiftedAttachment 3 (⊥ : Digraph (Fin 3)) baseLabel witness witnessLabel ∧
    edgeCount witness = 10 := by
  classical
  refine ⟨?_, witnessCount⟩
  have hbase : IsDDMLabeling (⊥ : Digraph (Fin 3)) baseLabel := DDMOGThreeNodeOrnaments.edgeless_ddm 3
  have horiented : Std.Asymm (⊥ : Digraph (Fin 3)).Adj := asymm_def.mpr (by simp)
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
    simp only [witnessInternalWeight]
    decide +kernel
  apply (unshiftedAttachment_iff hbase).mpr
  refine ⟨hlabels, horiented, witness_oriented, hweights, ?_, ?_⟩
  · intro a
    exact (witnessSiteBalance a).1.trans (witnessSiteBalance a).2.symm
  · simp only [witnessInternalWeight]
    decide +kernel

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.TenArcWitness
