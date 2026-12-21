import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingCutoffPrefix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace GraphDomination45946.MachinePadding

open Complexity StackProgram
open Complexity.StackMachine (Registers set)

def finishCutoff :=
  seq (StackControl.moveWord (k := 14) 11 0 6) <|
  seq (push 0 false) <|
  seq (StackWords.transfer 7 0) <|
  seq (push 0 false) (StackWords.transfer 9 0)

def finishCutoffEncoding :=
  StackControl.moveEncoding.sum <|
  Encoding.bool.sum <|
  (Encoding.fin 3).sum (Encoding.bool.sum (Encoding.fin 3))

theorem exec_finishCutoff (m : Nat) (data : Word) :
    ∃ out, Exec finishCutoff finishCutoff.start (cutoffOutput m data)
      (4*data.length+2*m+2*sourceCutoffNat m+14) (true,out) ∧
      out 0 = SAT.writeNat (sourceCutoffNat m) ++ SAT.writeNat m ++ data := by
  let r := cutoffOutput m data
  let s := set (set r 11 []) 0 data
  let u := set s 0 (false :: data)
  let v := set (set u 7 []) 0 (Unary m ++ false :: data)
  let w := set v 0 (false :: Unary m ++ false :: data)
  have hr₀ : r 0 = [] := rfl
  have hr₁₁ : r 11 = data := rfl
  have h₁ := StackControl.exec_moveWord (k := 14) 11 0 6 (by decide) (by decide)
    (by decide) r rfl
  rw [hr₀,hr₁₁] at h₁
  simp only [List.length_nil, Nat.zero_add] at h₁
  have h₂ : Exec (push 0 false) false s 2 (true,u) := exec_push _ _ _
  have h₃ := StackWords.exec_transfer (k := 14) 7 0 (by decide) u
  have hu₇ : u 7 = Unary m := rfl
  have hu₀ : u 0 = false :: data := rfl
  rw [hu₇,hu₀,List.reverse_replicate,List.length_replicate] at h₃
  have h₄ : Exec (push 0 false) false v 2 (true,w) := exec_push _ _ _
  have h₅ := StackWords.exec_transfer (k := 14) 9 0 (by decide) w
  have hw₉ : w 9 = Unary (sourceCutoffNat m) := rfl
  rw [hw₉,List.reverse_replicate,List.length_replicate] at h₅
  have h := exec_seq _ _ h₁ (exec_seq _ _ h₂ (exec_seq _ _ h₃ (exec_seq _ _ h₄ h₅)))
  have ht : 4*data.length+6+(2+(2*m+2+(2+(2*sourceCutoffNat m+2)))) =
      4*data.length+2*m+2*sourceCutoffNat m+14 := by omega
  rw [ht] at h
  refine ⟨_,h,?_⟩
  simp [w, StackParse.writeNat_eq, List.append_assoc]

private def emptyFor {L : Type} (_ : Program 14 L) :=
  StackControl.widenRight (A := L) (StackWords.clear (k := 14) 0)

def cutoffTransducer :=
  let valid := StackFrame.lift inputRegister validatedInput
  let annotate := fromCutoff finishCutoff
  StackControl.choose valid (StackControl.widenLeft (B := Bool) annotate) (emptyFor annotate)

def cutoffTransducerEncoding :=
  StackControl.chooseEncoding validatedInputEncoding
    ((fromCutoffEncoding finishCutoffEncoding).sum Encoding.bool)

/-- Store the cutoff before the original graph word and emit the empty word
on every malformed input. This is a total function on the raw padding input. -/
def cutoffWord (word : Word) : Word :=
  match AdjacencyMatrix.decode word with
  | none => []
  | some ⟨m,_⟩ => SAT.writeNat (sourceCutoffNat m) ++ word

theorem cutoffWord_polyTime : PolyTime cutoffWord := by
  obtain ⟨bound,hpoly,hex⟩ := exec_validatedInput
  obtain ⟨c,k,hck⟩ := computeCutoffBound_polynomial
  let total := fun n => 2*bound n + powerBound c k n + 38*n + 16
  have hb : PolynomialBound total :=
    ((((PolynomialBound.constant 2).mul hpoly).add (PolynomialBound.power c k)).add
      ((PolynomialBound.constant 38).mul PolynomialBound.identity)).add
      (PolynomialBound.constant 16)
  apply StackCompile.polyTime_of_stack (compile cutoffTransducer cutoffTransducerEncoding) total hb
  intro word
  obtain ⟨u,regs,hu,hv,ho⟩ := hex word
  let valid := StackFrame.lift inputRegister validatedInput
  let annotate := fromCutoff finishCutoff
  let yes := StackControl.widenLeft (B := Bool) annotate
  let no := emptyFor annotate
  have hin := exec_inputLift validatedInput hv
  rw [inputRegisters_initial] at hin
  change Exec valid valid.start (fun j => if j = 0 then word else []) u
    ((AdjacencyMatrix.decode word).isSome,inputRegisters regs) at hin
  cases hp : AdjacencyMatrix.decode word with
  | none =>
    let r := inputRegisters regs
    have hneg : Exec valid valid.start (fun j => if j = 0 then word else []) u (false,r) :=
      by simpa only [hp,Option.isSome_none] using hin
    have hc : Exec no no.start r ((r 0).length+2) (true,set r 0 []) :=
      StackControl.exec_widenRight _ (StackWords.exec_clear 0 r)
    have h := StackControl.exec_choose valid yes no hneg hc
    have hh := compile_exec cutoffTransducerEncoding h
    have hlen := StackMachine.runInput_length_le (compile valid validatedInputEncoding)
      u word (false,r) (compile_exec validatedInputEncoding hneg) 0
    change (r 0).length ≤ word.length+u at hlen
    exact ⟨u+((r 0).length+2), set r 0 [], by dsimp [total]; omega, hh, by simp [cutoffWord,hp]⟩
  | some entry =>
    obtain ⟨m,A⟩ := entry
    let data := List.ofFn A.bits
    rw [ho m A hp] at hin
    have hpos : Exec valid valid.start (fun j => if j = 0 then word else []) u
        (true,parsedInput m data) := by simpa only [hp,Option.isSome_some,parsedInput,data] using hin
    obtain ⟨v,hv,hc⟩ := exec_computeCutoff m data (by simp [data])
    obtain ⟨out,hf,hout⟩ := exec_finishCutoff m data
    have hf' := StackControl.exec_widenRight (A := Unit) _ hf
    have hx : Exec annotate annotate.start (parsedInput m data)
        (v+(4*data.length+2*m+2*sourceCutoffNat m+14)) (true,out) :=
      StackControl.exec_choose computeCutoff (exhaustionBranch finishCutoff)
        (StackControl.widenRight (A := Unit) finishCutoff) hc hf'
    have h := StackControl.exec_choose valid yes no hpos
      (StackControl.exec_widenLeft (B := Bool) annotate hx)
    have hh := compile_exec cutoffTransducerEncoding h
    have hw := AdjacencyMatrix.encode_of_decode hp
    have hlen := congrArg List.length hw
    simp only [AdjacencyMatrix.encode_length] at hlen
    have hdata : data.length = m*m := by simp [data]
    have hm : m ≤ word.length := by omega
    have ht := (hv.trans (hck m)).trans (powerBound_mono c k hm)
    have hcut := sourceCutoffNat_le m
    refine ⟨u+(v+(4*data.length+2*m+2*sourceCutoffNat m+14)), out, ?_, hh, ?_⟩
    · dsimp [total]
      omega
    · rw [cutoffWord,hp,hout,← hw,AdjacencyMatrix.encode]
      simp [StackParse.writeNat_eq,List.append_assoc,data]

#print axioms cutoffWord_polyTime

end GraphDomination45946.MachinePadding
