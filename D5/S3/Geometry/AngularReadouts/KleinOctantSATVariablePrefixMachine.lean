/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATVariablePrefixMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATVariablePrefixMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Produce the whole ordered variable prefix from a raw encoded formula, paying both directory generation and repeated scans in one cubic stack time bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectoryRowOrder
import D5.S3.Geometry.AngularReadouts.KleinOctantSATDirectoryRowInput

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATVariablePrefixMachine
open Complexity StackProgram
open SAT (CNF encode)
open KleinOctantSATDirectoryRowFrame (bank)
open KleinOctantSATFirstTrueVertexNumbers (nameList)
open KleinOctantSATFirstTrueConflictSuffix (cut variableRows)
open KleinOctantSATDirectoryRowSweep (width)
open KleinOctantSATFormulaGraphWords (edgeBits)
set_option autoImplicit false

private theorem sizes (f : CNF) : let L := (encode f).length
    (nameList f).length≤L ∧ cut f≤2*L ∧ width f≤3*L := by
  have h := KleinOctantSATClauseQuotaReduction.counts f
  rw [KleinOctantSATFirstTrueVertexNumbers.flatten_count] at h
  have n : (nameList f).length≤(encode f).length := (List.length_filter_le ..).trans_eq List.length_range
  unfold width cut
  omega

private theorem sweep_bound (f : CNF) (vs : List ℕ) (x j : ℕ) (hj : j≤width f)
    (valid : x+2*vs.length≤cut f) (small : ∀ v∈vs,v≤(encode f).length) :
    let L := (encode f).length
    KleinOctantSATDirectoryRowSweep.ticks f x j vs≤120*(L+1)^2*vs.length+2 := by
  induction vs generalizing x j with
  | nil => simp [KleinOctantSATDirectoryRowSweep.ticks]
  | cons v vs ih =>
    let L := (encode f).length
    have ⟨_,hk,hw⟩ := sizes f
    have h₀ : x<cut f := by simp only [List.length_cons] at valid; omega
    have h₁ : x+1<cut f := by simp only [List.length_cons] at valid; omega
    have hv := small v (List.mem_cons_self ..)
    have a := KleinOctantSATVariableRowCost.source_bound f x v false h₀
    have b := KleinOctantSATVariableRowCost.source_bound f (x+1) v true h₁
    have tail := ih (x+2) (width f) le_rfl (by simp only [List.length_cons] at valid; omega)
      (fun z hz => small z (List.mem_cons_of_mem _ hz))
    simp only [KleinOctantSATDirectoryRowSweep.ticks,KleinOctantSATDirectoryRowSweep.entryTime,
      KleinOctantSATDirectoryRowFrame.ticks,List.length_cons,Nat.mul_add,Nat.mul_one]
    nlinarith only [a,b,tail,hv,hj,hk,hw,Nat.zero_le ((encode f).length^2)]

def writer := seq KleinOctantSATDirectoryRowInput.writer KleinOctantSATDirectoryRowSweep.writer
def encoding := KleinOctantSATDirectoryRowInput.encoding.sum KleinOctantSATDirectoryRowSweep.encoding
def cursor (f : CNF) := if (nameList f).isEmpty then 0 else width f

theorem run (f : CNF) : let w := encode f; let L := w.length
    ∃ t≤182*(L+1)^3, Exec writer writer.start (bank w [] [] [] 0 0 0 0 0) t
      (true,bank [] (((variableRows f).flatMap edgeBits).reverse) [] w (cut f) (cursor f) 0 (cut f) 0) := by
  let vs := nameList f
  let L := (encode f).length
  obtain ⟨a,ha,prep⟩ := KleinOctantSATDirectoryRowInput.run f
  have go := KleinOctantSATDirectoryRowSweep.run f vs 0 0 [] []
  simp only [List.append_nil,Nat.zero_add,KleinOctantSATDirectoryRowOrder.canonical,vs] at go
  have b := sweep_bound f vs 0 0 (Nat.zero_le _) (by simp [vs,cut]) (fun v hv =>
    (List.mem_range.mp (List.mem_filter.mp hv).1).le)
  have h := (sizes f).1
  refine ⟨_,?_,exec_seq _ _ prep go⟩
  change a≤60*(L+1)^2 at ha
  change _≤120*(L+1)^2*vs.length+2 at b
  change vs.length≤L at h
  have prod := Nat.mul_le_mul_left (120*(L+1)^2) h
  nlinarith only [ha,b,prod,Nat.zero_le L,Nat.zero_le (L^2),Nat.zero_le (L^3)]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATVariablePrefixMachine
