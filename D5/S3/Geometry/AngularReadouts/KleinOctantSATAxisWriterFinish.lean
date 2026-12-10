/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisWriterFinish
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisWriterFinish
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Initialize all vertex-cycle counters from a completed edge sweep and transfer the complete file to the output register in forward order. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisHeaderWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisWriterFinish
open Complexity StackProgram
open KleinOctantSATAxisCycleWriter (unary counters bank steps suffix_run)
open KleinOctantSATAxisGraphWriter (suffix)
open KleinOctantSATAxisEdgeSweep (state)
open StackMachine (Registers set)
set_option autoImplicit false

private def prep := seq (StackWords.clear (k:=8) 3) (seq (StackWords.copy 7 4 2) (StackWords.copy 7 6 2))
def writer := seq prep (seq KleinOctantSATAxisCycleWriter.writer (StackWords.transfer 1 0))
private def prepEncoding := Encoding.bool.sum (StackWords.copyMapEncoding.sum StackWords.copyMapEncoding)
def encoding := prepEncoding.sum (KleinOctantSATAxisCycleWriter.encoding.sum (Encoding.fin 3))

private theorem prepare (v n x y z : ℕ) (out : Word) :
    Exec prep prep.start (state [] out (3*v+n) x y z 0 v) (x+y+10*v+14)
      (true,bank (counters v n 0) v out (state [] out (3*v+n) x y z 0 v)) := by
  let r := state [] out (3*v+n) x y z 0 v
  let a := set r 3 []
  let b := set a 4 (unary v)
  have h₁ := StackWords.exec_clear (k:=8) 3 r
  have h₂ := StackWords.exec_copy (k:=8) 7 4 2 (by decide) (by decide) (by decide) a rfl
  have h₃ := StackWords.exec_copy (k:=8) 7 6 2 (by decide) (by decide) (by decide) b rfl
  have all := exec_seq _ _ h₁ (exec_seq _ _ h₂ h₃)
  have final : set b 6 (b 7)=bank (counters v n 0) v out r := by
    funext j; fin_cases j <;> simp [b,a,r,state,KleinOctantSATAxisEdgeRowWriter.state,bank,counters,StackMachine.set,unary]
  rw [final,show (r 3).length=x from List.length_replicate,show (a 4).length=y from List.length_replicate,
    show (a 7).length=v from List.length_replicate,show (b 6).length=0 by rfl,
    show (b 7).length=v from List.length_replicate,
    show x+2+(y+5*v+6+(0+5*v+6))=x+y+10*v+14 by omega] at all
  exact all

theorem finish_run (v n x y z : ℕ) (out : Word) :
    ∃ regs, Exec writer writer.start (state [] out (3*v+n) x y z 0 v)
      (x+y+10*v+14+(steps v n+(2*((suffix v n).length+out.length)+2))) (true,regs) ∧
      regs 0=out.reverse++suffix v n := by
  let r := state [] out (3*v+n) x y z 0 v
  let bits := (suffix v n).reverse++out
  let last := bank (counters v n v) 0 bits r
  have a := prepare v n x y z out
  have b := suffix_run v n out r
  have c := StackWords.exec_transfer (k:=8) 1 0 (by decide) last
  have h : last 1=bits := rfl
  have z₀ : last 0=[] := rfl
  rw [h,z₀,List.append_nil,show bits.length=(suffix v n).length+out.length by simp [bits]] at c
  refine ⟨_,exec_seq _ _ a (exec_seq _ _ b c),?_⟩
  simp [bits]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisWriterFinish
