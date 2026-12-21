/- GID: D5/S3/Combinatorics/Graph/UniDomination/RX3C/RX3CSmall
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/UniDomination/RX3C/RX3CMachine.run_reduceProgram; instance=D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveRX3CWord.noWord_outside
   digest: RX3 C Small for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.RX3C.RX3CParser

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace Foucaud45946.Machine
open Complexity StackProgram GraphDomination45946 GraphDomination45946.MachinePadding CellBlock
open Complexity.StackMachine (set)

def smallAnswer (word : Word) : Bool :=
  match Instance.decode word with
  | none => false
  | some ⟨p,I⟩ => if p ≤ 7 then exhaustiveCheck (triples I.bits) else false

private def discardHead : CellBlock := ⟨StackProgram.pop 0, Encoding.bool⟩

private def peekWord (done zero one : CellBlock) : CellBlock :=
  ⟨peekCase 0 done.program zero.program one.program,
    Encoding.unit.sum (done.encoding.sum (zero.encoding.sum one.encoding))⟩

/-- Bounded decision tree. Its leaf labels use exactly the supplied small-case
cover check. The remaining payload is consumed one bit at a time. -/
def smallReader (fuel : Nat) : Word → CellBlock :=
  Nat.rec (fun rev => peekWord (CellBlock.halt (smallAnswer rev.reverse))
      (CellBlock.halt false) (CellBlock.halt false))
    (fun _ prev rev => peekWord (CellBlock.halt (smallAnswer rev.reverse))
      (discardHead >>>₁ prev (false::rev)) (discardHead >>>₁ prev (true::rev))) fuel

private theorem smallReader_zero (rev : Word) :
    smallReader 0 rev = peekWord (CellBlock.halt (smallAnswer rev.reverse))
      (CellBlock.halt false) (CellBlock.halt false) := rfl

private theorem smallReader_succ (fuel : Nat) (rev : Word) :
    smallReader (fuel+1) rev = peekWord (CellBlock.halt (smallAnswer rev.reverse))
      (discardHead >>>₁ smallReader fuel (false::rev))
      (discardHead >>>₁ smallReader fuel (true::rev)) := rfl

attribute [irreducible] smallReader

theorem run_smallReader (fuel : Nat) (rev : Word) (r : CellRegisters) (tail : Word)
    (hr : r 0 = tail) (hf : tail.length ≤ fuel) :
    Run (smallReader fuel rev) r (smallAnswer (rev.reverse ++ tail)) (set r 0 []) (3*fuel+2) := by
  induction fuel generalizing rev r tail with
  | zero =>
    have ht : tail = [] := List.length_eq_zero_iff.mp (by omega)
    have hzero : r 0 = [] := hr.trans ht
    have he : set r 0 [] = r := by rw [← hzero]; exact StackWords.set_unchanged _ _
    have e : Run (peekWord (CellBlock.halt (smallAnswer rev.reverse))
        (CellBlock.halt false) (CellBlock.halt false)) r
        (smallAnswer rev.reverse) r 2 :=
      ⟨2,le_rfl,exec_peekCase_empty _ _ _ _ hzero (exec_stop _ _ _)⟩
    rw [smallReader_zero,he,ht,List.append_nil]
    exact e
  | succ fuel ih =>
    cases tail with
    | nil =>
      have he : set r 0 [] = r := by rw [← hr]; exact StackWords.set_unchanged _ _
      rw [smallReader_succ,he,List.append_nil]
      exact ⟨2,by omega,exec_peekCase_empty _ _ _ _ hr (exec_stop _ _ _)⟩
    | cons b tail =>
      let s := set r 0 tail
      have htail : tail.length ≤ fuel := by simpa using hf
      have hpop : Run discardHead r true s 2 := by
        refine ⟨2,le_rfl,?_⟩
        change Exec (StackProgram.pop 0) false r 2 _
        simpa [hr,s] using exec_pop 0 r
      have h := hpop.then (ih (b::rev) s tail (by simp [s]) htail)
      have he : set s 0 [] = set r 0 [] := by simp [s]
      have hx : (b::rev).reverse ++ tail = rev.reverse ++ b::tail := by
        simp [List.reverse_cons,List.append_assoc]
      rw [he,hx] at h
      obtain ⟨t,ht,et⟩ := h
      rw [smallReader_succ]
      refine ⟨t+1, by omega, ?_⟩
      cases b
      · exact exec_peekCase_zero _ _ _ _ hr et
      · exact exec_peekCase_one _ _ _ _ hr et

def constantOutput (word : Word) : CellBlock := clear 0 >>>₁ writeWord 0 word

theorem run_constantOutput (r : CellRegisters) (word : Word) :
    Run (constantOutput word) r true (set r 0 word) ((r 0).length+2*word.length+3) := by
  have e := (run_clear 0 r).then (run_writeWord (set r 0 []) 0 word)
  rw [show (r 0).length+2+(2*word.length+1) = (r 0).length+2*word.length+3 by omega] at e
  simpa [constantOutput] using e

private def reconstructSmall : CellBlock :=
  copy 11 0 5 >>>₁ push 0 false >>>₁ copy 6 1 5 >>>₁ transfer 1 0

theorem run_reconstructSmall (p : Nat) (data : Word) :
    Run reconstructSmall (sourceFrame p data) true
      (set (sourceFrame p data) 0 (Unary p ++ false :: data)) (5*data.length+7*p+16) := by
  let r := sourceFrame p data
  let s := set r 0 data
  let u := set r 0 (false::data)
  let v := set u 1 (Unary p)
  have e₁ : Run (copy 11 0 5) r true s (5*data.length+6) := by
    simpa [r,s,sourceFrame,initial] using run_copy 11 0 5 (by decide) (by decide) (by decide) r
      (by simp [r,sourceFrame,initial])
  have e₂ : Run (push 0 false) s true u 2 := by simpa [s,u] using run_push 0 false s
  have e₃ : Run (copy 6 1 5) u true v (5*p+6) := by
    simpa [v,u,r,sourceFrame,initial] using run_copy 6 1 5 (by decide) (by decide) (by decide) u
      (by simp [u,r,sourceFrame,initial])
  have e₄ : Run (transfer 1 0) v true (set r 0 (Unary p ++ false::data)) (2*p+2) := by
    have he : set (set v 1 []) 0 (Unary p ++ false::data) = set r 0 (Unary p ++ false::data) := by
      funext j
      fin_cases j <;> simp [v,u,r,sourceFrame,initial]
    have e := run_transfer 1 0 (by decide) v
    have h₁ : v 1 = Unary p := by simp [v]
    have h₀ : v 0 = false::data := by simp [v,u]
    rw [h₁,h₀,List.length_replicate,List.reverse_replicate,he] at e
    exact e
  exact (e₁.then (e₂.then (e₃.then e₄))).weaken (by omega)

def smallOutput : CellBlock :=
  reconstructSmall >>>₁
    choose (smallReader 449 []) (constantOutput yesWord) (constantOutput noWord)

theorem run_smallOutput (word : Word) (p : Nat) (data : Word)
    (h : parsedLayout word = some (p,data)) (hp : p ≤ 7) :
    ∃ out, Run smallOutput (sourceFrame p data) true out 4180 ∧ out 0 = rx3cToPacking word := by
  have hl : readOrder word = some (p,data) ∧ data.length = (3*p)*(3*p) := by
    unfold parsedLayout at h
    cases ho : readOrder word with
    | none => simp [ho] at h
    | some pair =>
      obtain ⟨q,body⟩ := pair
      by_cases hb : body.length = (3*q)*(3*q)
      · have he : (q,body) = (p,data) := by simpa [ho,hb] using h
        cases he
        exact ⟨rfl,hb⟩
      · simp [ho,hb] at h
  have hword := readOrder_spec hl.1
  have hdata : data.length ≤ 441 := by
    rw [hl.2]
    exact Nat.mul_le_mul (show 3*p ≤ 21 by omega) (show 3*p ≤ 21 by omega)
  have hlen : word.length ≤ 449 := by
    rw [hword]
    simp only [List.length_append,List.length_cons,List.length_replicate]
    omega
  let r := sourceFrame p data
  let s := set r 0 word
  let u := set s 0 []
  let b := smallAnswer word
  have e₁ : Run reconstructSmall r true s (5*data.length+7*p+16) := by
    simpa only [r,s,hword] using run_reconstructSmall p data
  have e₂ : Run (smallReader 449 []) s b u (3*449+2) := by
    have e := run_smallReader 449 [] s word (by simp [s]) hlen
    simpa only [List.reverse_nil,List.nil_append,b,u] using e
  let output := if b then yesWord else noWord
  have houtput : output = rx3cToPacking word := by
    cases hd : Instance.decode word with
    | none => simp [output,b,smallAnswer,rx3cToPacking,hd]
    | some entry =>
      obtain ⟨q,I⟩ := entry
      obtain ⟨body, hb, _⟩ := decode_layout hd
      rw [h] at hb
      have he := (Prod.mk.inj (Option.some.inj hb)).1
      subst q
      have hlarge : ¬8 ≤ p := by omega
      simp [output,b,smallAnswer,rx3cToPacking,hd,hp,hlarge]
  have hlenO : output.length ≤ 273 := by
    have hy : yesWord.length = 273 := by
      unfold yesWord edgelessWord
      rw [AdjacencyMatrix.encode_length]
    have hn : noWord.length = 3 := by
      unfold noWord edgelessWord
      rw [AdjacencyMatrix.encode_length]
    dsimp only [output]
    split
    · rw [hy]
    · rw [hn]; decide
  have e₃ : Run (if b then constantOutput yesWord else constantOutput noWord) u true
      (set u 0 output) (2*output.length+3) := by
    have e := run_constantOutput u output
    have hzero : (u 0).length = 0 := rfl
    rw [hzero,Nat.zero_add] at e
    dsimp only [output] at e ⊢
    split
    · rename_i h
      simpa [h] using e
    · rename_i h
      simpa [h] using e
  refine ⟨_, (e₁.then (e₂.branch e₃)).weaken (by omega), ?_⟩
  simpa using houtput

end Foucaud45946.Machine
