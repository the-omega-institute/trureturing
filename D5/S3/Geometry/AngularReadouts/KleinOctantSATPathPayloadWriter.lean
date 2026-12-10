/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathPayloadWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathPayloadWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Write the entire numbered path graph edge list in the specified order. Count all nine-stack instructions for input paths, synchronization paths, forbidden axes and the final palette. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathBanLayout

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathPayloadWriter
open Complexity StackProgram
open KleinOctantSATLiteralGraphWriter (state)
open KleinOctantSATLiteralGraphFields (nums)
open KleinOctantSATAxisCycleWriter (bank unary)
open KleinOctantSATFormulaGraphWords (edgeBits)
open KleinOctantSATPathBanLayout (palette)
open KleinOctantSATPathBanSweep (batchRows stride elapsed sweep)
open KleinOctantSATPathPassLayout (suffixRows)
open KleinOctantSATPathStreamWriter (cycle)
open StackMachine (Registers set)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem copy_run (src dst : Fin 9) {a b : ℕ} {r s : Registers 8} (hsd : src≠dst)
    (hs : src≠2) (hd : dst≠2) (empty : r 2=[]) (read : r src=unary a)
    (old : r dst=unary b) (write : set r dst (unary a)=s) :
    Exec (StackWords.copy src dst 2) (StackWords.copy src dst 2).start r (b+5*a+6) (true,s) := by
  have h := StackWords.exec_copy src dst 2 hsd hs hd r empty
  rw [read,old,write] at h
  simp only [unary,List.length_replicate] at h
  exact h

private def prepare := seq (StackWords.copy (k:=8) 5 3 2) (StackWords.copy 8 6 2)
private def reset := StackWords.copy (k:=8) 7 6 2
def suffix := seq prepare (seq (sweep .source) (seq reset (seq (sweep .sync) (KleinOctantSATPathStreamWriter.writer .cycle))))
def suffixEncoding := (StackWords.copyMapEncoding.sum StackWords.copyMapEncoding).sum
  ((KleinOctantSATPathBanSweep.encoding .source).sum (StackWords.copyMapEncoding.sum
    ((KleinOctantSATPathBanSweep.encoding .sync).sum (KleinOctantSATPathStreamWriter.encoding .cycle))))

private theorem prepare_run (v m : ℕ) (w out : Word) :
    let p := palette v m
    Exec prepare prepare.start (state w out v p (v+v) 0 v m) (11*v+5*m+12)
      (true,state w out (2*v) p (v+v) m v m) := by
  let p := palette v m
  let r := state w out v p (v+v) 0 v m
  let s := state w out (v+v) p (v+v) 0 v m
  let t := state w out (v+v) p (v+v) m v m
  have a := copy_run 5 3 (a:=v+v) (b:=v) (r:=r) (s:=s) (by decide) (by decide) (by decide)
    rfl rfl rfl (by funext q; fin_cases q <;> rfl)
  have b := copy_run 8 6 (a:=m) (b:=0) (r:=s) (s:=t) (by decide) (by decide) (by decide)
    rfl rfl rfl (by funext q; fin_cases q <;> rfl)
  rw [show 2*v=v+v by omega,show 11*v+5*m+12=v+5*(v+v)+6+(0+5*m+6) by omega]
  exact exec_seq _ _ a b

def suffixTime (v m : ℕ) := let p := palette v m
  (11*v+5*m+12)+(elapsed .source (2*v) p m+((0+5*v+6)+(elapsed .sync (2*v+2*m) p v+(30*p+53))))

theorem suffix_run (v m : ℕ) (w out : Word) : let p := palette v m
    Exec suffix suffix.start (state w out v p (v+v) 0 v m) (suffixTime v m)
      (true,state w (((suffixRows v m).flatMap edgeBits).reverse++out) p p (v+v) 0 v m) := by
  let p := palette v m
  let x := 2*v+2*m
  let buf := ((batchRows .source (2*v) p m).flatMap edgeBits).reverse++out
  let buf' := ((batchRows .sync x p v).flatMap edgeBits).reverse++buf
  let r := state w buf x p (v+v) 0 v m
  let s := state w buf x p (v+v) v v m
  let t := state w buf' p p (v+v) 0 v m
  have reset' := copy_run 7 6 (a:=v) (b:=0) (r:=r) (s:=s) (by decide) (by decide) (by decide)
    rfl rfl rfl (by funext q; fin_cases q <;> rfl)
  have c := KleinOctantSATPathStreamWriter.block_run .cycle p p (v+v) 0 buf' t
  have frame (o : Word) : bank (nums p p (v+v)) 0 o t=state w o p p (v+v) 0 v m := by
    funext q; fin_cases q <;> rfl
  rw [frame,frame] at c
  have a := KleinOctantSATPathBanSweep.sweep_run .source w out (2*v) p (v+v) m v m
  have b := KleinOctantSATPathBanSweep.sweep_run .sync w buf x p (v+v) v v m
  have h := exec_seq _ _ (prepare_run v m w out) (exec_seq _ _ a
    (exec_seq _ _ reset' (exec_seq _ _ b c)))
  simp only [KleinOctantSATPathBanLayout.ordered,List.flatMap_append,List.reverse_append,List.append_assoc]
  exact h

def writer := seq KleinOctantSATPathSyncSweep.pass suffix
def encoding := KleinOctantSATPathSyncSweep.passEncoding.sum suffixEncoding
def ticks (v : ℕ) (es : List (ℕ × ℕ)) := KleinOctantSATPathSyncSweep.passTime v es+suffixTime v es.length
def rows (v : ℕ) (es : List (ℕ × ℕ)) := KleinOctantSATPathNumberedRows.rows v es.length (fun i => es[i]?.getD (0,0))

theorem payload_run (v : ℕ) (es : List (ℕ × ℕ)) (tail out : Word) : let m := es.length; let p := palette v m
    Exec writer writer.start (state (es.flatMap edgeBits++tail) out 0 (2*v) 0 m v m) (ticks v es)
      (true,state tail (((rows v es).flatMap edgeBits).reverse++out) p p (v+v) 0 v m) := by
  have a := KleinOctantSATPathSyncSweep.pass_run es v es.length tail out
  have h := exec_seq _ _ a (suffix_run ..)
  simp only [rows,KleinOctantSATPathPassLayout.ordered,List.reverse_append,List.append_assoc]
  exact h

theorem exact_time (v : ℕ) (es : List (ℕ × ℕ)) : let m := es.length
    ticks v es = 8*(es.map (fun e => e.1+e.2)).sum + 50*m^2+291*v*m+380*v^2+
      139*m+306*v+91 := by
  simp only [ticks,KleinOctantSATPathPassLayout.exact_time,suffixTime,KleinOctantSATPathBanSweep.exact_time,palette]
  ring

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathPayloadWriter
