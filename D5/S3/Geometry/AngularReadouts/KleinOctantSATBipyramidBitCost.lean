/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidBitCost
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidBitCost
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the physical bit cost of a numbered bipyramid file, including all private vertex names. Bound the existing writer's stack time linearly in the actual output, uniformly over every input graph. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidFileWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidBitCost
open Complexity StackProgram
open KleinOctantSATAxisTableWords (Table file file_bounds)
open KleinOctantSATBipyramidBlockWriter (segment block_length segment_succ file_layout)
open KleinOctantSATBipyramidFiles (table)
set_option autoImplicit false

private def endpointSum {v n : ℕ} (r : Fin n → Fin 2 → Fin v) :=
  (List.ofFn fun i => (r i 0).val+(r i 1).val).sum

private theorem segment_length {v n : ℕ} (r : Fin n → Fin 2 → Fin v) (k : ℕ) :
    (segment r k).length=84*n^2+(28*k+30)*n+4*endpointSum r := by
  induction n generalizing k with
  | zero => simp [KleinOctantSATBipyramidBlockWriter.segment,KleinOctantSATAxisGraphWriter.blocks,endpointSum]
  | succ n ih =>
    have sum : endpointSum r=(r 0 0).val+(r 0 1).val+endpointSum (Fin.tail r) := by
      simp [endpointSum,List.ofFn_succ,Fin.tail_def]
    rw [segment_succ,List.length_append,block_length,ih,sum]
    ring

theorem bits (A : Table 2) :
    (file (table A)).length=84*A.rows^2+(28*A.vertices+48)*A.rows+A.vertices+2+
      4*(List.ofFn fun i => (A.atIndex i 0).val+(A.atIndex i 1).val).sum := by
  rw [file_layout]
  simp only [List.length_append,SATBounds.writeNat_length,segment_length,endpointSum]
  ring

theorem quadratic_floor (A : Table 2) : 84*A.rows^2≤(file (table A)).length := by rw [bits]; omega

/-- This bound uses the actual output length, including the two count headers. -/
theorem output_time (A : Table 2) : ∃ t≤14*(file (table A)).length+14, ∃ r,
    Exec KleinOctantSATBipyramidFileWriter.writer KleinOctantSATBipyramidFileWriter.writer.start
      (KleinOctantSATBipyramidFileWriter.initial (file A)) t (true,r) ∧ r 0=file (table A) := by
  obtain ⟨t,ht,r,ex,out⟩ := KleinOctantSATBipyramidFileWriter.writer_bound A
  refine ⟨t,ht.trans ?_,r,ex,out⟩
  rw [bits,segment_length]
  dsimp only [endpointSum]
  nlinarith only [Nat.zero_le A.vertices,Nat.zero_le A.rows,Nat.zero_le (A.rows^2),
    Nat.zero_le (A.vertices*A.rows),Nat.zero_le (List.ofFn fun i => (A.atIndex i 0).val+(A.atIndex i 1).val).sum]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidBitCost
