import D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
/-! Successor lists depend on the source row at each residual budget. -/
namespace Reg.D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
open _root_.D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
open _root_.D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer (bondDefects)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233166KingStrip (offsetChoices)

/-- Count admitted offsets or rows, with one contribution per occurrence of a class label. -/
private def successorCount (p : Row) (d : ℕ) : ℕ :=
  if d = 0 ∧ bondDefects horizontal p p = 0 then
    (List.finRange 4).countP (fun v => decide (v ∈ offsetChoices (fun j => p 0 ^^^ p j)))
  else
    (List.ofFn (fun i : Fin (4^6) => finFunctionFinEquiv.symm i)).countP
      (fun r => decide (bondDefects between p r + bondDefects horizontal r r ≤ d))

private theorem length_successors (p : Row) (d : ℕ) :
    (successors p d).length = successorCount p d := by
  unfold successors successorCount
  split
  · simp only [properSuccessors, List.length_insertionSort, List.length_map,
      List.countP_eq_length_filter]
  · rw [List.length_insertionSort, List.length_filterMap_eq_countP]
    congr 1
    funext r
    dsimp only
    split <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem successor_lengths : ∀ d : Fin 3,
    ((successors (fun _ => 0) d.val).length, (successors ![0,1,0,1,0,1] d.val).length) =
      ![(96, 2), (336, 36), (672, 248)] d := by
  simp only [length_successors]
  decide +kernel

theorem successors_vary : ∀ d : Fin 3,
    successors (fun _ => 0) d.val ≠ successors ![0,1,0,1,0,1] d.val := by
  intro d h
  have lengths := successor_lengths d
  rw [congrArg List.length h] at lengths
  fin_cases d <;> simp at lengths <;> omega
end Reg.D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
