/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPrefixStack
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPrefixStack
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed five-stack transducer replaces two unary CNF dimensions by the geometric dimensions and denominator, preserving any following permission payload. -/
import D5.S0.Computability.BinaryMachine.StackParse
import D5.S0.Computability.BinaryMachine.StackCompile
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPrefixStack
set_option autoImplicit false

open Complexity StackProgram
open StackMachine (Registers)
abbrev Cmd := Fin 5 × Bool
private def Labels : List Cmd → Type
  | [] => Unit
  | _::xs => Bool ⊕ Labels xs

private def pushes : (xs : List Cmd) → Program 4 (Labels xs)
  | [] => stop 4 true
  | (j,b)::xs => seq (push j b) (pushes xs)

private def applyPush (r : Registers 4) (p : Cmd) := StackMachine.set r p.1 (p.2 :: r p.1)
private theorem putExec (xs : List Cmd) (r : Registers 4) :
    Exec (pushes xs) (pushes xs).start r (2*xs.length+1) (true,xs.foldl applyPush r) := by
  induction xs generalizing r with
  | nil => exact exec_stop ..
  | cons x xs ih =>
    rcases x with ⟨j,b⟩
    have e := exec_seq _ _ (exec_push j b r) (ih (applyPush r (j,b)))
    change Exec (seq (push j b) (pushes xs)) _ _ (2*(xs.length+1)+1) _
    rw [show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega]
    exact e

private def reg (xs : List Bool) (u m z o : ℕ) : Registers 4 := fun j =>
  if j=0 then xs else if j=1 then List.replicate u true else if j=2 then List.replicate m true
  else if j=3 then List.replicate z false else List.replicate o true

private def rowGain (var : Bool) := if var then 2 else 1
private def bitGain (var : Bool) := if var then 6 else 2
private def marks (var : Bool) : List Cmd :=
  List.replicate (rowGain var) (2,true) ++ List.replicate (bitGain var) (3,false) ++
  List.replicate (bitGain var) (4,true)

private theorem markEffect (var : Bool) (xs : List Bool) (u m z o : ℕ) :
    (marks var).foldl applyPush (reg xs u m z o)=
    reg xs u (m+rowGain var) (z+bitGain var) (o+bitGain var) := by
  cases var <;> funext j <;> fin_cases j <;> rfl

private def spread (var : Bool) := whileCounter 1 (pushes (marks var))
private def rate (var : Bool) := 2*(marks var).length+2

private theorem spreadExec (var : Bool) (xs : List Bool) (u m z o : ℕ) :
    Exec (spread var) (spread var).start (reg xs u m z o) (rate var*u+2)
      (true,reg xs 0 (m+rowGain var*u) (z+bitGain var*u) (o+bitGain var*u)) := by
  induction u generalizing m z o with
  | zero => simpa [spread,whileCounter] using exec_whileCounter_done 1 (pushes (marks var)) (reg xs 0 m z o) rfl
  | succ u ih =>
    have pop : StackMachine.set (reg xs (u+1) m z o) 1 (List.replicate u true)=reg xs u m z o := by
      funext j; fin_cases j <;> rfl
    have body := putExec (marks var) (reg xs u m z o)
    rw [markEffect,←pop] at body
    have e := exec_whileCounter_next 1 (pushes (marks var))
      (r:=reg xs (u+1) m z o) (b:=true) (tail:=List.replicate u true) rfl body (ih _ _ _)
    simp only [Nat.mul_succ] at *
    convert e using 1 <;> first | rfl | (unfold rate; omega) | (congr 2 <;> omega)

private def scan (var : Bool) := seq (StackParse.readUnary (k:=4) 0 1) (spread var)

private theorem scanExec (var : Bool) (v : ℕ) (xs : List Bool) (m z o : ℕ) :
    Exec (scan var) (scan var).start (reg (SAT.writeNat v ++ xs) 0 m z o)
      (2*v+4+(rate var*v+2))
      (true,reg xs 0 (m+rowGain var*v) (z+bitGain var*v) (o+bitGain var*v)) := by
  have e := StackParse.exec_readUnary_encoded (k:=4) 0 1 (by decide) v xs
    (reg (SAT.writeNat v ++ xs) 0 m z o) rfl
  have mid : StackMachine.set (StackMachine.set (reg (SAT.writeNat v ++ xs) 0 m z o) 0 xs) 1
      (List.replicate v true)=reg xs v m z o := by funext j; fin_cases j <;> rfl
  rw [mid] at e
  simpa [scan,seq,StackParse.readUnary,StackWords.clear,reg] using exec_seq _ _ e (spreadExec var xs v m z o)

private def output (bits : List Bool) := pushes (bits.reverse.map fun b => (0,b))
private theorem outputExec (bits xs : List Bool) (m z o : ℕ) :
    Exec (output bits) (output bits).start (reg xs 0 m z o) (2*bits.length+1)
      (true,reg (bits++xs) 0 m z o) := by
  have effect (ys : List Bool) (w : List Bool) :
      ((ys.map fun b => ((0 : Fin 5),b))).foldl applyPush (reg w 0 m z o) =
        reg (ys.reverse++w) 0 m z o := by
    induction ys generalizing w with
    | nil => rfl
    | cons b ys ih =>
      have one : applyPush (reg w 0 m z o) (0,b)=reg (b::w) 0 m z o := by funext j; fin_cases j <;> rfl
      simp only [List.map_cons,List.foldl_cons,one,ih,List.reverse_cons,List.append_assoc,List.singleton_append]
  simpa only [output,effect,List.length_map,List.length_reverse,List.reverse_reverse] using putExec (bits.reverse.map fun b => ((0 : Fin 5),b)) (reg xs 0 m z o)

def filePrefix (c n : ℕ) : List Bool :=
  SAT.writeNat (c+2*n) ++ (SAT.writeNat (2*c+6*n+8) ++
    (List.replicate (2*c+6*n+6) false ++ [true,true]))

private def denEnd := List.replicate 6 false ++ [true,true]
private def widthEnd := List.replicate 8 true ++ [false]

private def finish := seq (output denEnd) (seq (StackWords.transfer 3 0)
  (seq (output widthEnd) (seq (StackWords.transfer 4 0) (seq (output [false]) (StackWords.transfer 2 0)))))

private theorem drain (j : Fin 5) (m z o : ℕ) (xs : List Bool) (h : j=2 ∨ j=3 ∨ j=4) :
    Exec (StackWords.transfer j 0) (StackWords.transfer j 0).start (reg xs 0 m z o)
      (2*((reg xs 0 m z o) j).length+2)
      (true,reg (((reg xs 0 m z o) j) ++ xs) 0 (if j=2 then 0 else m)
        (if j=3 then 0 else z) (if j=4 then 0 else o)) := by
  have ne : j≠0 := by rcases h with rfl|rfl|rfl <;> decide
  have e := StackWords.exec_transfer (k:=4) j 0 ne (reg xs 0 m z o)
  convert e using 2
  · rfl
  funext i
  rcases h with rfl|rfl|rfl <;> fin_cases i <;> simp [reg,StackMachine.set]

private theorem finishExec (m d : ℕ) (xs : List Bool) :
    Exec finish finish.start (reg xs 0 m d d) (2*m+4*d+45)
      (true,reg (SAT.writeNat m ++ (SAT.writeNat (d+8) ++ (List.replicate (d+6) false ++ [true,true] ++ xs))) 0 0 0 0) := by
  have a := outputExec denEnd xs m d d
  have b := drain 3 m d d (denEnd++xs) (by decide)
  have c := outputExec widthEnd (List.replicate d false ++ (denEnd++xs)) m 0 d
  have f := drain 4 m 0 d (widthEnd ++ (List.replicate d false ++ (denEnd++xs))) (by decide)
  have g := outputExec [false] (List.replicate d true ++ (widthEnd ++ (List.replicate d false ++ (denEnd++xs)))) m 0 0
  have h := drain 2 m 0 0 ([false] ++ (List.replicate d true ++ (widthEnd ++ (List.replicate d false ++ (denEnd++xs))))) (by decide)
  have e := exec_seq _ _ a (exec_seq _ _ b (exec_seq _ _ c (exec_seq _ _ f (exec_seq _ _ g h))))
  convert e using 1
  all_goals first | rfl | (simp [reg,denEnd,widthEnd]; omega) |
    (congr 2; simp [reg,denEnd,widthEnd,StackParse.writeNat_eq,List.replicate_add,List.append_assoc])

def program := seq (scan false) (seq (scan true) finish)

theorem exec_prefix (c n : ℕ) (xs : List Bool) :
    Exec program program.start (reg (SAT.writeNat c ++ (SAT.writeNat n ++ xs)) 0 0 0 0)
      (24*c+60*n+57) (true,reg (filePrefix c n ++ xs) 0 0 0 0) := by
  have a := scanExec false c (SAT.writeNat n ++ xs) 0 0 0
  have b := scanExec true n xs (rowGain false*c) (bitGain false*c) (bitGain false*c)
  simp only [Nat.zero_add] at a
  have e := exec_seq _ _ a (exec_seq _ _ b (finishExec _ _ xs))
  convert e using 1 <;> simp [program,seq,scan,finish,rate,marks,rowGain,bitGain,filePrefix,List.append_assoc]
  omega

private def pushEncoding : (xs : List Cmd) → Encoding (Labels xs)
  | [] => Encoding.unit
  | _::xs => Encoding.bool.sum (pushEncoding xs)

private def scanEncoding (var : Bool) := StackParse.readUnaryEncoding.sum
  (Encoding.bool.sum (pushEncoding (marks var)))

private def outEncoding (bits : List Bool) := pushEncoding (bits.reverse.map fun b => (0,b))

private def encoding := (scanEncoding false).sum ((scanEncoding true).sum
  ((outEncoding denEnd).sum ((Encoding.fin 3).sum ((outEncoding widthEnd).sum
    ((Encoding.fin 3).sum ((outEncoding [false]).sum (Encoding.fin 3)))))))

/-- A truncated header consumes the remaining ones and leaves register zero empty. -/
def replacePrefix (xs : List Bool) : List Bool := Id.run do
  let some (c,ys) := SAT.readNat xs | return []
  let some (n,tail) := SAT.readNat ys | return []
  return filePrefix c n ++ tail

private theorem scanBad (var : Bool) (xs : List Bool) (m z o : ℕ) (h : SAT.readNat xs=none) :
    Exec (scan var) (scan var).start (reg xs 0 m z o) (2*xs.length+4) (false,reg [] xs.length m z o) := by
  have e := StackParse.exec_readUnary_malformed (k:=4) 0 1 (by decide) xs.length (reg xs 0 m z o)
    (StackParse.readNat_none_eq h)
  have endReg : StackMachine.set (StackMachine.set (reg xs 0 m z o) 0 []) 1 (List.replicate xs.length true)=
      reg [] xs.length m z o := by funext j; fin_cases j <;> rfl
  rw [endReg] at e
  simpa [scan,seq,StackParse.readUnary,StackWords.clear,reg] using exec_seq_failure _ (spread var) e

private theorem totalExec (xs : List Bool) :
    ∃ t b r, t≤60*(xs.length+1) ∧ Exec program program.start (reg xs 0 0 0 0) t (b,r) ∧ r 0=replacePrefix xs := by
  cases hc : SAT.readNat xs with
  | none =>
    have e := exec_seq_failure _ (seq (scan true) finish) (scanBad false xs 0 0 0 hc)
    exact ⟨_,_,_,by omega,e,by simp [replacePrefix,hc,reg]⟩
  | some p =>
    obtain ⟨c,ys⟩ := p
    have ex := SAT.readNat_eq_some hc
    have len := congrArg List.length ex
    simp only [List.length_append,SATBounds.writeNat_length] at len
    cases hn : SAT.readNat ys with
    | none =>
      have a := scanExec false c ys 0 0 0
      rw [←ex] at a
      simp only [Nat.zero_add] at a
      have e := exec_seq _ _ a (exec_seq_failure _ finish (scanBad true ys _ _ _ hn))
      refine ⟨_,_,_,?_,e,by simp [replacePrefix,hc,hn,reg]⟩
      change 2*c+4+(12*c+2)+(2*ys.length+4)≤_
      omega
    | some p =>
      obtain ⟨n,tail⟩ := p
      have ey := SAT.readNat_eq_some hn
      have ly := congrArg List.length ey
      simp only [List.length_append,SATBounds.writeNat_length] at ly
      have e := exec_prefix c n tail
      rw [←ey,←ex] at e
      exact ⟨_,_,_,by omega,e,by simp [replacePrefix,hc,hn,reg]⟩

private def writeProgram := {program with code := fun q => mapOp id (fun _ => .halt true) (program.code q)}

private theorem written {q r t b out} (h : Exec program q r t (b,out)) :
    Exec writeProgram q r t (true,out) := by
  have sim (a s) : step writeProgram a s=match step program a s with
      | .inl (_,z) => .inl (true,z) | .inr z => .inr z := by
    simp only [StackProgram.step,writeProgram]
    generalize program.code a=op
    cases op <;> rfl
  exact exec_link program writeProgram id (s:=0) h (by
    intro a s a' s' hs; simp only [id_eq,sim,hs]) (by
    intro a s hs; exact .halt (by simp only [id_eq,sim,hs]))

def stack := StackProgram.compile writeProgram encoding

theorem run_stack (xs : List Bool) : ∃ t out, t≤60*(xs.length+1) ∧
    StackMachine.runInput stack t xs=some (true,out) ∧ out 0=replacePrefix xs := by
  obtain ⟨t,b,r,lim,h,he⟩ := totalExec xs
  refine ⟨t,r,lim,?_,he⟩
  have start : (StackMachine.initial stack xs).registers=reg xs 0 0 0 0 := by funext j; fin_cases j <;> rfl
  change StackMachine.run stack t ⟨stack.start,(StackMachine.initial stack xs).registers⟩=_
  rw [start]
  exact compile_exec _ (written h)

theorem polytime : PolyTime replacePrefix := by
  refine ⟨StackCompile.compile stack,74237,2,fun xs => ?_⟩
  obtain ⟨t,out,lim,h,he⟩ := run_stack xs
  obtain ⟨s,tape,hs,hr,ho⟩ := StackCompile.simulate stack t xs (true,out) h
  refine ⟨s,tape,hs.trans ((StackCompile.budget_mono stack xs.length lim).trans ?_),hr,ho.trans he⟩
  change 2*xs.length+2*4+9+60*(xs.length+1)*(4*((4+1)*(xs.length+60*(xs.length+1)+1)+1)+13)≤74237*(xs.length+1)^2
  ring_nf
  omega


end D5.S3.Geometry.AngularReadouts.KleinOctantPrefixStack
