/- GID: D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.SuccessorColourSymmetry
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/Potts/CrossedStripDefectsWide/P5a/SuccessorColourSymmetry
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Normalizing the first colour preserves finite successor lists up to permutation. -/

/-
admission_basis: open-problem-resolution (#32224; Proved)
escape_witness: none (consumed by the settlement results)
swapFirst: proof_shape=definition; consumers=swap_preserves_bond_defects, eq_filter_of_swap
swap_preserves_bond_defects: proof_shape=content; consumers=HardinA229538Strip.moves_one_filter, HardinA229641Strip.normalization_preserves_cost
eq_filter_of_swap: proof_shape=content; consumers=HardinA229538Strip.moves_one_filter, HardinA229641Strip.moves_two_filter
-/

import D5.S3.Combinatorics.TraceAvoidingArrays.FiveRow.HardinA233178Recurrence
import D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
import Mathlib.Data.List.Sort
import Mathlib.Logic.Equiv.Fin.Basic

namespace D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.SuccessorColourSymmetry

open D5.S3.Combinatorics.TraceAvoidingArrays
open HardinA233178Chromatic (Column)
open HardinA233178Recurrence (columnEquiv)
open D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer (bondDefects)

/-- Swap the source's first colour with zero throughout a column. -/
def swapFirst (source : Column) : Column ≃ Column :=
  (columnEquiv.trans (Equiv.piCongrRight fun _ => Equiv.swap (columnEquiv source 0) 0)).trans
    columnEquiv.symm

theorem swap_preserves_bond_defects (edges : Finset (Fin 5 × Fin 5)) (source a b : Column) :
    bondDefects edges (columnEquiv (swapFirst source a)) (columnEquiv (swapFirst source b)) =
      bondDefects edges (columnEquiv a) (columnEquiv b) := by
  simp only [bondDefects, swapFirst, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.piCongrRight_apply, Pi.map_apply, (Equiv.swap (columnEquiv source 0) 0).injective.eq_iff]

/-- Checking the expensive filter on normalized inputs suffices for a sorted table
whose rows are preserved up to permutation by the colour swap. -/
theorem eq_filter_of_swap {cost : Column → Column → ℕ} {next : Column → List Column} (d : ℕ)
    (preserves : ∀ source a b, cost (swapFirst source a) (swapFirst source b) = cost a b)
    (checked : ∀ a : Column,
      (columnEquiv a 0 = 0 → next a = (List.finRange 243).filter (fun b => decide (cost a b = d))) ∧
      ((next a).map (swapFirst a)).insertionSort (· ≤ ·) = next (swapFirst a a) ∧
      (next a).insertionSort (· ≤ ·) = next a)
    (p : Column) : next p = (List.finRange 243).filter (fun q => decide (cost p q = d)) := by
  let e := swapFirst p
  have first_zero : columnEquiv (e p) 0 = 0 := by
    simp [e, swapFirst, Equiv.piCongrRight_apply]
  have filter_perm : (((List.finRange 243).filter (fun q => decide (cost p q = d))).map e).Perm
      ((List.finRange 243).filter (fun q => decide (cost (e p) q = d))) := by
    simpa only [List.filter_map, Function.comp_def, e, preserves] using
      ((Equiv.Perm.map_finRange_perm e).filter (fun q => decide (cost (e p) q = d)))
  obtain ⟨_, transport, sorted⟩ := checked p
  have next_perm : ((next p).map e).Perm (next (e p)) := by
    simpa only [e, transport] using (List.perm_insertionSort (· ≤ ·) ((next p).map e)).symm
  rw [(checked (e p)).1 first_zero] at next_perm
  have original := (next_perm.trans filter_perm.symm).map e.symm
  simp only [List.map_map, e.symm_comp_self, List.map_id] at original
  apply original.eq_of_pairwise' (r := fun a b : Column => a ≤ b)
  · rw [← sorted]
    exact List.pairwise_insertionSort _ _
  · exact (List.pairwise_le_finRange _).filter _

end D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.SuccessorColourSymmetry
