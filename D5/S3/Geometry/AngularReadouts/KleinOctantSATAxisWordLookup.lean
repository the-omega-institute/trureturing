/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisWordLookup
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisWordLookup
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A stack lookup walks a two-bit axis certificate in lockstep with a unary vertex field, restores the certificate on success and charges only the consumed address bits. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisTableWords
import D5.S0.Computability.BinaryMachine.StackPair

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisWordLookup
open Complexity StackProgram KleinOctantSATAxisTableWords KleinOctantSATSharedAxisFaces
open StackMachine (Registers set)
set_option autoImplicit false

/-- The first four registers hold the file, remaining certificate, saved prefix in reverse,
and colour output. The last three belong to the caller. -/
def bank (xs cs saved out : Word) (r : Registers 6) : Registers 6 :=
  ![xs,cs,saved,out,r 4,r 5,r 6]

private theorem set_file (x c s o w : Word) (r : Registers 6) :
    set (bank x c s o r) 0 w=bank w c s o r := by funext i; fin_cases i <;> rfl
private theorem set_cert (x c s o w : Word) (r : Registers 6) :
    set (bank x c s o r) 1 w=bank x w s o r := by funext i; fin_cases i <;> rfl
private theorem set_saved (x c s o w : Word) (r : Registers 6) :
    set (bank x c s o r) 2 w=bank x c w o r := by funext i; fin_cases i <;> rfl
private theorem set_output (x c s o w : Word) (r : Registers 6) :
    set (bank x c s o r) 3 w=bank x c s w r := by funext i; fin_cases i <;> rfl

inductive Label where
  | start | first (skip : Bool) | saveFirst (skip b : Bool) | second (skip b : Bool)
  | saveSecond (b : Bool) | emitLow (hi lo : Bool) | emitHigh (hi : Bool) | stop (ok : Bool)
  deriving DecidableEq, Fintype

def scan : Program 6 Label where
  start := .start
  code
    | .start => .pop 0 (.stop false) (.first false) (.first true)
    | .first skip => .pop 1 (.stop false) (.saveFirst skip false) (.saveFirst skip true)
    | .saveFirst skip b => .push 2 b (.second skip b)
    | .second true _ => .pop 1 (.stop false) (.saveSecond false) (.saveSecond true)
    | .second false hi => .peek 1 (.stop false) (.emitLow hi false) (if hi then .stop false else .emitLow hi true)
    | .saveSecond b => .push 2 b .start
    | .emitLow hi lo => .push 3 lo (.emitHigh hi)
    | .emitHigh hi => .push 3 hi (.stop true)
    | .stop b => .halt b

def program := seq scan (StackWords.transfer (k:=6) 2 1)

def lookup : Word → Word → Option (Axis × Word)
  | [],_ => none
  | false::xs,cs => (readAxis cs).map (fun p => (p.1,xs))
  | true::xs,_::_::cs => lookup xs cs
  | true::_,_ => none

theorem lookup_eq (xs cs : Word) : lookup xs cs = (do
    let (i,tail) ← SAT.readNat xs
    let (a,_) ← readAxis (cs.drop (2*i))
    return (a,tail)) := by
  induction xs generalizing cs with
  | nil => rfl
  | cons b xs ih =>
    cases b
    · simp [lookup,SAT.readNat]
      cases readAxis cs <;> rfl
    · cases h : SAT.readNat xs with
      | none => cases cs with
        | nil => simp [lookup,SAT.readNat,h]
        | cons b cs => cases cs <;> simp [lookup,ih,SAT.readNat,h]
      | some p =>
        obtain ⟨i,t⟩ := p
        cases cs with
        | nil => simp [lookup,SAT.readNat,h,readAxis]
        | cons b cs =>
          cases cs with
          | nil => simp [lookup,SAT.readNat,h,Nat.mul_succ,readAxis,List.drop_succ_cons]
          | cons c cs => simp [lookup,ih,SAT.readNat,h,Nat.mul_succ,List.drop_succ_cons]

def agrees (ans : Option (Axis × Word)) (original out : Word) (r : Registers 6)
    (result : Bool × Registers 6) := match ans with
  | none => result.1=false
  | some (a,tail) => result=(true,bank tail original [] (axisBits a++out) r)

def leftOver (ans : Option (Axis × Word)) := (ans.map (fun p => p.2.length)).getD 0

@[local simp] private theorem f0 (r : Registers 6) (x c s o : Word) : bank x c s o r 0=x := rfl
@[local simp] private theorem f1 (r : Registers 6) (x c s o : Word) : bank x c s o r 1=c := rfl
@[local simp] private theorem f2 (r : Registers 6) (x c s o : Word) : bank x c s o r 2=s := rfl
@[local simp] private theorem f3 (r : Registers 6) (x c s o : Word) : bank x c s o r 3=o := rfl
attribute [local simp] StackProgram.step program seq mapOp scan StackMachine.branch set_file set_cert set_saved set_output

local macro "lookup_tick" : tactic => `(tactic| (apply Exec.next; · simp <;> exact ⟨rfl,rfl⟩))

/-- For an arbitrary prefix saved by the scan, run the remainder and restore the original tape. -/
private theorem walk (xs cs saved out : Word) (r : Registers 6) :
    ∃ t result, t+9*leftOver (lookup xs cs) ≤ 9*xs.length+2*saved.length+2 ∧
      Exec program (.inl .start) (bank xs cs saved out r) t result ∧
      agrees (lookup xs cs) (saved.reverse++cs) out r result := by
  induction xs generalizing cs saved with
  | nil =>
    have run : Exec scan .start (bank [] cs saved out r) 2 (false,bank [] cs saved out r) :=
      by lookup_tick; exact .halt rfl
    exact ⟨_,_,by simp [lookup,leftOver],exec_seq_failure _ _ run,rfl⟩
  | cons b xs ih =>
    cases cs with
    | nil =>
      have run : Exec scan .start (bank (b::xs) [] saved out r) 3 (false,bank xs [] saved out r) := by
        cases b <;> iterate 2 (lookup_tick)
        all_goals exact .halt rfl
      cases b <;> exact ⟨_,_,by simp [lookup,readAxis,leftOver]; omega,exec_seq_failure _ _ run,rfl⟩
    | cons hi cs =>
      cases cs with
      | nil =>
        have run : Exec scan .start (bank (b::xs) [hi] saved out r) 5
            (false,bank xs [] (hi::saved) out r) := by
          cases b <;> cases hi <;> iterate 4 (lookup_tick)
          all_goals exact .halt rfl
        cases b <;> cases hi <;> exact ⟨_,_,by simp [lookup,readAxis,leftOver]; omega,exec_seq_failure _ _ run,rfl⟩
      | cons lo cs =>
        cases b with
        | false =>
          have valid (a : Axis) (eq : axisBits a=[hi,lo]) (accept : Exec scan .start
              (bank (false::xs) (hi::lo::cs) saved out r) 7
              (true,bank xs (lo::cs) (hi::saved) (hi::lo::out) r))
              (read : readAxis (hi::lo::cs)=some (a,cs)) :
              ∃ t result, t+9*leftOver (lookup (false::xs) (hi::lo::cs)) ≤
                9*(false::xs).length+2*saved.length+2 ∧
                Exec program (.inl .start) (bank (false::xs) (hi::lo::cs) saved out r) t result ∧
                agrees (lookup (false::xs) (hi::lo::cs)) (saved.reverse++hi::lo::cs) out r result := by
            have restore := StackWords.exec_transfer (k:=6) 2 1 (by decide)
              (bank xs (lo::cs) (hi::saved) (hi::lo::out) r)
            simp only [f2,f1,set_saved,set_cert,List.reverse_cons,List.append_assoc,List.cons_append,
              List.nil_append] at restore
            refine ⟨_,_,?_,exec_seq _ _ accept restore,?_⟩
            · simp [lookup,read,leftOver,List.length_cons]; omega
            · simp [lookup,read,agrees,eq]
          cases hi <;> cases lo
          all_goals first
            | apply valid 0 rfl _ rfl
            | apply valid 1 rfl _ rfl
            | apply valid 2 rfl _ rfl
            | have fail : Exec scan .start (bank (false::xs) (true::true::cs) saved out r) 5
                  (false,bank xs (true::cs) (true::saved) out r) := by
                iterate 4 (lookup_tick)
                exact .halt rfl
              exact ⟨_,_,by simp [lookup,readAxis,leftOver]; omega,exec_seq_failure _ _ fail,rfl⟩
          all_goals
            iterate 6 (lookup_tick)
            exact .halt rfl
        | true =>
          obtain ⟨t,result,lim,run,ok⟩ := ih cs (lo::hi::saved)
          have advanceRun : ∀ {t result}, Exec program (.inl .start) (bank xs cs (lo::hi::saved) out r) t result →
              Exec program (.inl .start) (bank (true::xs) (hi::lo::cs) saved out r) (t+5) result := by
            intro u z rest
            cases hi <;> cases lo <;>
              iterate 5 (lookup_tick)
            all_goals exact rest
          refine ⟨_,result,?_,advanceRun run,?_⟩
          · simp only [lookup,List.length_cons] at lim ⊢
            omega
          · simpa [lookup,List.append_assoc] using ok

theorem lookup_run (xs cs out : Word) (r : Registers 6) : ∃ t result,
    t + 9*leftOver (lookup xs cs) ≤ 9*xs.length+2 ∧
    Exec program program.start (bank xs cs [] out r) t result ∧ agrees (lookup xs cs) cs out r result := by
  change ∃ t result, _ ∧ Exec program (.inl .start) _ t result ∧ _
  simpa only [List.length_nil,List.reverse_nil,List.nil_append,Nat.mul_zero,Nat.add_zero] using
    walk xs cs [] out r

theorem lookup_encoded {v : ℕ} (a : Fin v → Axis) (i : Fin v) (tail : Word) :
    lookup (SAT.writeNat i.val++tail) (emit axisBits a)=some (a i,tail) := by
  induction v with
  | zero => exact Fin.elim0 i
  | succ v ih =>
    have head : emit axisBits a = axisBits (a 0)++emit axisBits (Fin.tail a) := by
      simp [emit,List.ofFn_succ,Fin.tail_def]
    rw [head]
    refine Fin.cases ?_ (fun j => ?_) i
    · have take (x : Axis) (w : Word) : readAxis (axisBits x++w)=some (x,w) := by fin_cases x <;> rfl
      simp [SAT.writeNat,lookup,take]
    · have skip (x : Axis) (xs cs : Word) : lookup (true::xs) (axisBits x++cs)=lookup xs cs := by
        fin_cases x <;> rfl
      simpa only [Fin.val_succ,Fin.tail_def,SAT.writeNat,List.cons_append,skip] using ih (Fin.tail a) j

theorem encoded_run {v : ℕ} (a : Fin v → Axis) (i : Fin v) (tail out : Word) (r : Registers 6) :
    ∃ t, t≤9*(i.val+1)+2 ∧ Exec program program.start
      (bank (SAT.writeNat i.val++tail) (emit axisBits a) [] out r) t
      (true,bank tail (emit axisBits a) [] (axisBits (a i)++out) r) := by
  obtain ⟨t,res,lim,run,ok⟩ := lookup_run (SAT.writeNat i.val++tail) (emit axisBits a) out r
  rw [lookup_encoded] at ok lim
  change res=_ at ok
  subst res
  simp only [leftOver,Option.map_some,Option.getD_some,List.length_append,SATBounds.writeNat_length] at lim
  exact ⟨t,by omega,run⟩

private def labels : List Label :=
  [.start,.first false,.first true,.saveFirst false false,.saveFirst false true,
   .saveFirst true false,.saveFirst true true,.second false false,.second false true,
   .second true false,.second true true,.saveSecond false,.saveSecond true,
   .emitLow false false,.emitLow false true,.emitLow true false,.emitLow true true,
   .emitHigh false,.emitHigh true,.stop false,.stop true]

private def scanEncoding : Encoding Label where
  states := 20
  encode q := ⟨labels.idxOf q,(by decide +kernel : ∀ q, labels.idxOf q < 21) q⟩
  decode i := labels[i.val]?.getD .start
  decode_encode q := (by decide +kernel : ∀ q, labels[labels.idxOf q]?.getD .start=q) q

def encoding := scanEncoding.sum (Encoding.fin 3)

theorem compiled_run (xs cs out : Word) (r : Registers 6) : ∃ result,
    StackMachine.run (compile program encoding) (9*xs.length+2)
      ⟨(compile program encoding).start,bank xs cs [] out r⟩ = some result ∧
    agrees (lookup xs cs) cs out r result := by
  obtain ⟨t,result,lim,run,ok⟩ := lookup_run xs cs out r
  refine ⟨result,?_,ok⟩
  apply StackMachine.run_mono _ (by omega : t≤9*xs.length+2)
  exact compile_exec encoding run

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisWordLookup
