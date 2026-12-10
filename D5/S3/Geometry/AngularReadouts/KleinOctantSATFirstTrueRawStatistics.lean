/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueRawStatistics
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueRawStatistics
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the exact unary summary for the rational projection writer on a single stack program from the original CNF. The name scan saves the source for the graph count, and the three counts prefix the sorted name directory. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueCNFCounter
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameDirectoryMachine
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueStatisticWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRawStatistics
open Complexity StackProgram StackTableauArithmetic
open SAT (CNF encode writeNat)
open StackMachine (Registers set)
open KleinOctantSATFirstTrueLiteralProbe (unary)
open KleinOctantSATFirstTrueVertexNumbers (nameList)
open KleinOctantSATFirstTrueCNFCounter (edgeSum)
open KleinOctantSATFirstTrueStatisticWriter (statistics)
set_option autoImplicit false

def bank (w saved : Word) (d b m c : ℕ) : Registers 15 :=
  fun i => if i=0 then w else if i=6 then saved else if i=8 then unary d
    else if i=11 then unary m else if i=13 then unary c else if i=15 then unary b else []
private def namesSlot (i : Fin 10) : Fin 16 := ⟨i.val,by omega⟩
private def countSlot : Fin 14 → Fin 16 := ![6,1,2,3,4,5,7,9,14,15,10,11,12,13]
private def names := StackFrame.lift namesSlot KleinOctantSATFirstTrueNameDirectoryMachine.program
private def count := StackFrame.lift countSlot KleinOctantSATFirstTrueCNFCounter.program
private def emit := seq (prependNat (k:=15) 15 0 1) (seq (prependNat 13 0 1) (prependNat 11 0 1))
def program := seq names (seq count emit)

private theorem lift_to {a k : ℕ} {S : Type} (slot : Fin (a+1) → Fin (k+1)) (inj : Function.Injective slot)
    (p : Program a S) {q t localIn localOut} (h : Exec p q localIn t (true,localOut)) (before after : Registers k)
    (inp : StackFrame.pull slot before=localIn) (out : StackFrame.pull slot after=localOut)
    (keep : ∀ i, (∀ j, i≠slot j) → before i=after i) :
    Exec (StackFrame.lift slot p) q before t (true,after) := by
  obtain ⟨r,run,projection,frame⟩ := StackFrame.exec_lift slot inj p h before inp
  have eq : r=after := by
    funext i
    by_cases hit : ∃ j, i=slot j
    · obtain ⟨j,rfl⟩ := hit
      exact congrFun (projection.trans out.symm) j
    · have miss : ∀ j, i≠slot j := by simpa using hit
      exact (frame i miss).trans (keep i miss)
  rwa [eq] at run

private theorem names_view (w v : Word) (d : ℕ) :
    StackFrame.pull namesSlot (bank w v d 0 0 0)=KleinOctantSATFirstTrueNameDirectory.bank w v [] 0 0 0 d := by
  funext i; fin_cases i <;> rfl

private theorem names_keep (w v : Word) (d : ℕ) (i : Fin 16) (miss : ∀ j, i≠namesSlot j) :
    bank w [] 0 0 0 0 i=bank v w d 0 0 0 i := by
  have h0 : i≠0 := miss 0
  have h6 : i≠6 := miss 6
  have h8 : i≠8 := miss 8
  simp only [bank,h0,h6,h8,ite_false]

private theorem names_run (f : CNF) : let w := encode f
    ∃ t ≤ 40*(w.length+1)^2, Exec names names.start (bank w [] 0 0 0 0) t
      (true,bank (KleinOctantSATFirstTrueNameDirectoryMachine.directory f) w (nameList f).length 0 0 0) := by
  obtain ⟨t,ht,h⟩ := KleinOctantSATFirstTrueNameDirectoryMachine.program_run f
  exact ⟨t,ht,lift_to namesSlot (fun _ _ eq => Fin.ext (congrArg (fun x : Fin 16 => x.val) eq)) _ h _ _
    (names_view ..) (names_view ..) (fun i miss => names_keep _ _ _ i miss)⟩

private theorem count_inj : Function.Injective countSlot := by decide
private theorem count_view (w v : Word) (d b m c : ℕ) :
    StackFrame.pull countSlot (bank w v d b m c)=KleinOctantSATFirstTrueCNFCounter.bank v 0 b m 0 c := by
  funext i; fin_cases i <;> rfl

private theorem count_keep (w v : Word) (d b m c : ℕ) (i : Fin 16) (miss : ∀ j, i≠countSlot j) :
    bank w v d 0 0 0 i=bank w [] d b m c i := by
  have h6 : i≠6 := miss 0
  have h11 : i≠11 := miss 11
  have h13 : i≠13 := miss 13
  have h15 : i≠15 := miss 9
  simp only [bank,h6,h11,h13,h15,ite_false]

private theorem count_run (f : CNF) (w : Word) (d : ℕ) :
    ∃ t ≤ 110*((encode f).length+1)^2, Exec count count.start (bank w (encode f) d 0 0 0) t
      (true,bank w [] d (edgeSum f) f.flatten.length f.length) := by
  obtain ⟨t,ht,h⟩ := KleinOctantSATFirstTrueCNFCounter.cnf_run f []
  simp only [List.append_nil] at h
  exact ⟨t,ht,lift_to countSlot count_inj _ h _ _ (count_view ..) (count_view ..) (fun i miss => count_keep _ _ _ _ _ _ i miss)⟩

private theorem prefix_run (w : Word) (d b m c : ℕ) :
    Exec emit emit.start (bank w [] d b m c) (5*b+6+(5*c+6+(5*m+6)))
      (true,bank (writeNat m++(writeNat c++(writeNat b++w))) [] d b m c) := by
  let bb := writeNat b++w
  let r15 := bank w [] d b m c
  have h15 := exec_prependNat (k:=15) 15 0 1 (by decide) (by decide) (by decide) r15 rfl
  have eq15 : set r15 0 (writeNat b++r15 0)=bank bb [] d b m c := by funext i; fin_cases i <;> rfl
  rw [show (r15 15).length=b from List.length_replicate,eq15] at h15
  let cc := writeNat c++bb
  let r13 := bank bb [] d b m c
  have h13 := exec_prependNat (k:=15) 13 0 1 (by decide) (by decide) (by decide) r13 rfl
  have eq13 : set r13 0 (writeNat c++r13 0)=bank cc [] d b m c := by funext i; fin_cases i <;> rfl
  rw [show (r13 13).length=c from List.length_replicate,eq13] at h13
  let mm := writeNat m++cc
  let r11 := bank cc [] d b m c
  have h11 := exec_prependNat (k:=15) 11 0 1 (by decide) (by decide) (by decide) r11 rfl
  have eq11 : set r11 0 (writeNat m++r11 0)=bank mm [] d b m c := by funext i; fin_cases i <;> rfl
  rw [show (r11 11).length=m from List.length_replicate,eq11] at h11
  exact exec_seq _ _ h15 (exec_seq _ _ h13 h11)

/-- The first two passes cost at most 150(L+1)^2. Each unary count contributes five more steps per bit. -/
theorem source_run (f : CNF) : let w := encode f; let b := edgeSum f; let m := f.flatten.length; let c := f.length
    ∃ t ≤ 150*(w.length+1)^2+5*(m+c+b)+18, Exec program program.start (bank w [] 0 0 0 0) t
      (true,bank (statistics f) [] (nameList f).length b m c) := by
  let ns := KleinOctantSATFirstTrueNameDirectoryMachine.directory f
  let d := (nameList f).length
  obtain ⟨t,ht,h⟩ := names_run f
  obtain ⟨u,hu,k⟩ := count_run f ns d
  have wr := prefix_run ns d (edgeSum f) f.flatten.length f.length
  have eq : writeNat f.flatten.length++(writeNat f.length++(writeNat (edgeSum f)++ns))=statistics f := by
    simp only [statistics,KleinOctantSATFirstTrueStatisticWriter.input,KleinOctantSATFirstTrueProjectionLength.bits,
      SAT.writeValues,List.append_assoc,List.nil_append,ns,KleinOctantSATFirstTrueNameDirectoryMachine.directory,edgeSum]
  rw [eq] at wr
  exact ⟨_,by omega,exec_seq _ _ h (exec_seq _ _ k wr)⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRawStatistics
