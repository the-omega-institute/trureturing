/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantScheduleHeader
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantScheduleHeader
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two unary parses followed by an end-of-input test recognize the dimension headers, exposing both counters and charging bounded work on malformed input as well. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantScheduleInit

namespace D5.S3.Geometry.AngularReadouts.KleinOctantScheduleHeader
set_option autoImplicit false
open Complexity StackProgram KleinOctantScheduleInit KleinOctantLinearCounters KleinOctantDimensionSchedule
open StackMachine (Registers set)

def raw (xs : Word) (c n : ℕ) := set (idle c n 0 0 0 0 []) 0 xs
theorem raw_empty (c n : ℕ) : raw [] c n=idle c n 0 0 0 0 [] := by funext j; fin_cases j <;> rfl

private def slot (first : Bool) : Fin 13 := if first then 12 else 7
private def fieldCode (first : Bool) : Code := ⟨_,StackParse.readUnary 0 (slot first),StackParse.readUnaryEncoding⟩

private theorem field {xs tail : Word} {v : ℕ} (first : Bool) (c : ℕ) (ok : Bool)
    (h : SAT.readNat xs = if ok then some (v,tail) else none)
    (bad : ok=false → v=xs.length ∧ tail=[]) :
    Exec (fieldCode first).prog (fieldCode first).prog.start (raw xs (if first then 0 else c) 0)
      (2*v+4) (ok,raw tail (if first then v else c) (if first then 0 else v)) := by
  let r := raw xs (if first then 0 else c) 0
  have dst : r (slot first)=[] := by cases first <;> rfl
  have src : r 0=xs := rfl
  have e := StackParse.exec_readUnary (k:=12) 0 (slot first) (by cases first <;> decide) r
  cases ok with
  | false =>
    obtain ⟨rfl,rfl⟩ := bad rfl
    change SAT.readNat xs=none at h
    simp only [StackParse.readUnaryTime,StackParse.readUnaryResult,src,dst,h,List.length_nil,Nat.zero_add] at e
    unfold fieldCode
    convert e using 2
    funext j; cases first <;> fin_cases j <;> rfl
  | true =>
    change SAT.readNat xs=some (v,tail) at h
    simp only [StackParse.readUnaryTime,StackParse.readUnaryResult,src,dst,h,List.length_nil,Nat.zero_add] at e
    unfold fieldCode
    convert e using 2
    funext j; cases first <;> fin_cases j <;> rfl

private def endProgram : Program 12 (Fin 3) where
  start := 0
  code i := if i=0 then .peek 0 1 2 2 else .halt (decide (i=1))
private def eof : Code := ⟨_,endProgram,Encoding.fin 2⟩
private theorem end_run (tail : Word) (c n : ℕ) : Exec eof.prog eof.prog.start
    (raw tail c n) 2 (tail.isEmpty,raw tail c n) := by
  change Exec endProgram 0 _ 2 _
  cases tail with
  | nil => exact .next (q':=1) rfl (.halt rfl)
  | cons b tail => cases b <;> exact .next (q':=2) rfl (.halt rfl)

def header := (fieldCode true).thenDo ((fieldCode false).thenDo eof)

theorem exec_header (xs : Word) :
    ∃ t c n tail ok, t≤2*xs.length+10 ∧ tail.length≤xs.length ∧
      Exec header.prog header.prog.start (raw xs 0 0) t (ok,raw tail c n) ∧
      (if ok then xs=dimensions c n ∧ tail=[] else fromHeader xs=[]) := by
  cases hp : SAT.readNat xs with
  | none =>
    have fail := field (xs:=xs) (v:=xs.length) (tail:=[]) true 0 false hp (by simp)
    have run := exec_seq_failure _ ((fieldCode false).thenDo eof).prog fail
    exact ⟨_,_,_,_,false,by omega,by simp,run,by simp [fromHeader,hp]⟩
  | some p =>
    obtain ⟨c,ys⟩ := p
    have repr := SAT.readNat_eq_some hp
    have sz : xs.length=c+1+ys.length := by rw [repr]; simp
    have first := field true 0 true hp (by simp)
    cases hq : SAT.readNat ys with
    | none =>
      have fail := field (xs:=ys) (v:=ys.length) (tail:=[]) false c false hq (by simp)
      have run := exec_seq _ _ first (exec_seq_failure _ eof.prog fail)
      exact ⟨_,_,_,_,false,by omega,by simp,run,by simp [fromHeader,hp,hq]⟩
    | some p =>
      obtain ⟨n,tail⟩ := p
      have repr' := SAT.readNat_eq_some hq
      have sz' : ys.length=n+1+tail.length := by rw [repr']; simp
      have second := field false c true hq (by simp)
      have run := exec_seq _ _ first (exec_seq _ _ second (end_run tail c n))
      refine ⟨_,c,n,tail,tail.isEmpty,by omega,by omega,run,?_⟩
      cases tail with
      | nil => simp [repr,repr',dimensions]
      | cons b tail => simp [fromHeader,hp,hq]


end D5.S3.Geometry.AngularReadouts.KleinOctantScheduleHeader
