/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFairPrefixFrame
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFairPrefixFrame
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prepare the inputs of the face checker and the signed directory scan. Move the directory aside, extract the vertex prefix from the coins, and give each consumer a separate, correctly ordered certificate. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFairPrefixScan

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFairPrefixFrame
open Complexity StackProgram
open StackMachine (Registers set)
open KleinOctantSATFairPrefixScan (bank reader)
set_option autoImplicit false

def frame (f cs coins weights : Word) := StackFrame.extend (StackPair.unpacked f cs) coins weights

private def park := StackControl.moveWord (k:=8) 1 8 3
private def copyHeader := StackWords.copy (k:=8) 0 2 3
private def resetHeader := StackWords.clear (k:=8) 2
private def resetCoins := StackWords.clear (k:=8) 7
private def restore := StackWords.transfer (k:=8) 1 7
private def duplicate := StackWords.copy (k:=8) 7 1 2
private def finish := seq resetHeader (seq resetCoins (seq restore duplicate))
def prepare := seq park (seq copyHeader (seq reader finish))
def encoding := StackControl.moveEncoding.sum (StackWords.copyMapEncoding.sum
  ((Encoding.fin 8).sum (Encoding.bool.sum (Encoding.bool.sum ((Encoding.fin 3).sum StackWords.copyMapEncoding)))))

private theorem finish_run (f cs h r w : Word) : ∃ n,n≤h.length+r.length+7*cs.length+12 ∧
    Exec finish finish.start (bank f cs.reverse h r w) n (true,frame f cs cs w) := by
  let R := bank f cs.reverse h r w
  let A := set R 2 []
  let B := set A 7 []
  let C := set (set B 1 []) 7 cs
  have ha := StackWords.exec_clear (k:=8) 2 R
  have hb := StackWords.exec_clear (k:=8) 7 A
  have hc := StackWords.exec_transfer (k:=8) 1 7 (by decide) B
  change Exec restore _ B (2*cs.reverse.length+2) (true,set (set B 1 []) 7 (cs.reverse.reverse++[])) at hc
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at hc
  have hd := StackWords.exec_copy (k:=8) 7 1 2 (by decide) (by decide) (by decide) C (by rfl)
  have eq : set C 1 (C 7)=frame f cs cs w := by funext i; fin_cases i <;> rfl
  rw [eq] at hd
  have run := exec_seq resetHeader _ ha (exec_seq resetCoins _ hb (exec_seq restore duplicate hc hd))
  refine ⟨_,?_,run⟩
  change h.length+2+(r.length+2+(2*cs.length+2+(0+5*cs.length+6)))≤_
  omega

theorem runs (f r w : Word) : ∃ n R,n≤12*f.length+8*r.length+4*w.length+30 ∧
    Exec prepare prepare.start (frame f w r []) n ((SAT.readNat f).isSome,R) ∧
    ∀ v h,SAT.readNat f=some (v,h) → R=frame f (r.take (2*v)) (r.take (2*v)) w := by
  let start := frame f w r []
  let A := set (set start 1 []) 8 w
  have parkRun := StackControl.exec_moveWord (k:=8) 1 8 3 (by decide) (by decide) (by decide) start (by rfl)
  have copyRun := StackWords.exec_copy (k:=8) 0 2 3 (by decide) (by decide) (by decide) A (by rfl)
  have ready : set A 2 (A 0)=bank f [] f r w := by funext i; fin_cases i <;> rfl
  rw [ready] at copyRun
  obtain ⟨n,R,lim,read,post⟩ := KleinOctantSATFairPrefixScan.runs f r w
  cases parse : SAT.readNat f with
  | none =>
    rw [parse] at read
    have allRun := exec_seq park _ parkRun (exec_seq copyHeader _ copyRun (exec_seq_failure reader finish read))
    refine ⟨_,_,?_,allRun,by simp⟩
    change 0+4*w.length+6+(0+5*f.length+6+n)≤_
    omega
  | some p =>
    obtain ⟨v,h⟩ := p
    rw [parse] at read
    have form := post v h parse
    rw [form] at read
    obtain ⟨k,bound,done'⟩ := finish_run f (r.take (2*v)) h (r.drop (2*v)) w
    have allRun := exec_seq park _ parkRun (exec_seq copyHeader _ copyRun (exec_seq reader finish read done'))
    refine ⟨_,_,?_,allRun,?_⟩
    · have len := congrArg List.length (SAT.readNat_eq_some parse)
      simp only [List.length_append,SATBounds.writeNat_length] at len
      simp only [List.length_drop,List.length_take] at bound
      change 0+4*w.length+6+(0+5*f.length+6+(n+k))≤_
      omega
    · intro x y eq; obtain ⟨rfl,rfl⟩ := Option.some.inj eq; rfl

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFairPrefixFrame
