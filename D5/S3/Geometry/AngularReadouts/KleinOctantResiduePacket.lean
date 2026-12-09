/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantResiduePacket
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantResiduePacket
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A polynomial-time single-tape transducer reads the paired grid and certificate and writes the exact physical-numerator stream required for the fixed signed-residue scan. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantNumeratorWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantResiduePacket
set_option autoImplicit false

open Complexity StackProgram
open StackMachine (Registers set)
open KleinOctantNumeratorWriter KleinOctantBinaryFrame KleinOctantBinaryGrid KleinOctantPinQueries
private abbrev unary (n : ℕ) := List.replicate n true

def fromPair (file cert : Word) : Option Word := do
  let (m,rest) ← SAT.readNat file
  let (b,_) ← SAT.readNat rest
  return stream ((m+1)*107) b cert

def parseStream (xs : Word) := (StackPair.decodePair xs).bind fun p => fromPair p.1 p.2
def format (xs : Word) := (parseStream xs).getD []

theorem format_packet (a : File) (w : Witness a) :
    format (packet a w)=KleinOctantNumeratorTape.input w := by
  simp [format,parseStream,packet,fromPair,pack,physical_stream]

/-- A fixed chain of 107 pushes installs the physical row width. -/
private def widthConstant : Program 6 (Fin 108) where
  start := 107
  code q := if q.val=0 then .halt true else .push 2 true ⟨q.val-1,by have := q.isLt; omega⟩

private theorem width_run (n : ℕ) (hn : n<108) (r : Registers 6) :
    Exec widthConstant ⟨n,hn⟩ r (n+1) (true,set r 2 (unary n++r 2)) := by
  induction n generalizing r with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,StackWords.set_unchanged]
    exact .halt rfl
  | succ n ih =>
    let r' := set r 2 (true::r 2)
    have one : step widthConstant ⟨n+1,hn⟩ r=.inr (⟨n,by omega⟩,r') := rfl
    have e := Exec.next one (ih (by omega) r')
    simpa only [r',StackMachine.set_same,StackWords.set_overwrite,List.replicate_succ',List.append_assoc,List.singleton_append] using e

private def scaleRows := seq (push (k:=6) 3 true)
  (seq widthConstant StackPower.multiply)
private def scaleEncoding := Encoding.bool.sum ((Encoding.fin 107).sum StackPower.multiplyEncoding)
private def widthStep := seq (StackParse.readUnary (k:=6) 0 2) writer
private def body := seq (StackParse.readUnary (k:=6) 0 3) (seq scaleRows widthStep)
private def raw := seq StackPair.unpack body
private def rawEncoding := StackPair.unpackEncoding.sum (StackParse.readUnaryEncoding.sum
  (scaleEncoding.sum (StackParse.readUnaryEncoding.sum KleinOctantNumeratorWriter.encoding)))
private def output := StackTableauProgram.select raw (stop 6 true) (StackWords.clear 0)
private def outputEncoding := rawEncoding.sum (Encoding.unit.sum Encoding.bool)
private def machine := StackProgram.compile output outputEncoding

private theorem scale_run (file cert : Word) (m : ℕ) :
    Exec scaleRows scaleRows.start (state file cert 0 m [] 0) ((m+1)*1186+118)
      (true,state file cert 107 ((m+1)*107) [] 0) := by
  have inc := exec_push (k:=6) 3 true (state file cert 0 m [] 0)
  change Exec _ _ _ 2 (true,set _ 3 (unary (m+1))) at inc
  rw [set3] at inc
  have fixed := width_run 107 (by decide) (state file cert 0 (m+1) [] 0)
  have bank : set (state file cert 0 (m+1) [] 0) 2 (unary 107++[])=state file cert 107 (m+1) [] 0 := by
    rw [List.append_nil]; funext j; fin_cases j <;> rfl
  change Exec widthConstant widthConstant.start _ (107+1) (true,set _ 2 (unary 107++[])) at fixed
  rw [bank] at fixed
  have prod := StackPower.exec_multiply (state file cert 107 (m+1) [] 0) (m+1) 107 rfl rfl rfl rfl rfl
  rw [set3] at prod
  have e := exec_seq _ _ inc (exec_seq _ _ fixed prod)
  exact (show 2+(107+1+((m+1)*(11*107+9)+8))=(m+1)*1186+118 by omega) ▸ e

private def Agrees (ans : Option Word) (b : Bool) (r : Registers 6) :=
  b=ans.isSome ∧ ∀ y, ans=some y → r 0=y

private def bound (n : ℕ) := 6000*(n+1)^2

private theorem parsed_run (file cert : Word) : ∃ t decision r, t≤bound file.length ∧
    Exec body body.start (StackPair.unpacked file cert) t (decision,r) ∧ Agrees (fromPair file cert) decision r := by
  let init := state file cert 0 0 [] 0
  have start : init=StackPair.unpacked file cert := by funext j; fin_cases j <;> rfl
  rw [←start]
  cases h₁ : SAT.readNat file with
  | none =>
    have bad := StackParse.exec_readUnary_malformed (k:=6) 0 3 (by decide) file.length init (StackParse.readNat_none_eq h₁)
    refine ⟨_,false,_,?_,exec_seq_failure _ _ bad,by simp [Agrees,fromPair,h₁]⟩
    change 0+2*file.length+4≤_
    unfold bound
    nlinarith [Nat.zero_le (file.length^2)]
  | some v =>
    obtain ⟨m,rest⟩ := v
    have hlen := congrArg List.length (SAT.readNat_eq_some h₁)
    simp only [List.length_append,SATBounds.writeNat_length] at hlen
    have read := StackParse.exec_readUnary_encoded (k:=6) 0 3 (by decide) m rest init (SAT.readNat_eq_some h₁)
    have read' : Exec (StackParse.readUnary (k:=6) 0 3) (.inl false) init (2*m+4)
        (true,state rest cert 0 m [] 0) := by
      convert read using 2
      · change 2*m=0+2*m; omega
      · funext j; fin_cases j <;> rfl
    have scale := scale_run rest cert m
    let mid := state rest cert 107 ((m+1)*107) [] 0
    cases h₂ : SAT.readNat rest with
    | none =>
      have bad := StackParse.exec_readUnary_malformed (k:=6) 0 2 (by decide) rest.length mid (StackParse.readNat_none_eq h₂)
      have e := exec_seq _ _ read' (exec_seq _ _ scale (exec_seq_failure _ writer bad))
      refine ⟨_,false,_,?_,e,by simp [Agrees,fromPair,h₁,h₂]⟩
      change 2*m+4+((m+1)*1186+118+(107+2*rest.length+4))≤_
      unfold bound
      nlinarith [Nat.zero_le (file.length^2)]
    | some v =>
      obtain ⟨b,tail⟩ := v
      have rlen := congrArg List.length (SAT.readNat_eq_some h₂)
      simp only [List.length_append,SATBounds.writeNat_length] at rlen
      have readB := StackParse.exec_readUnary_encoded (k:=6) 0 2 (by decide) b tail mid (SAT.readNat_eq_some h₂)
      have readB' : Exec (StackParse.readUnary (k:=6) 0 2) (.inl false) mid
          (107+2*b+4) (true,state tail cert b ((m+1)*107) [] 0) := by
        convert readB using 2
        · rfl
        · funext j; fin_cases j <;> rfl
      obtain ⟨r,write,word⟩ := writer_run tail cert b ((m+1)*107)
      have e := exec_seq _ _ read' (exec_seq _ _ scale (exec_seq _ _ readB' write))
      refine ⟨_,true,r,?_,e,by simp [Agrees,fromPair,h₁,h₂,word]⟩
      have mb : m*b≤file.length*file.length := Nat.mul_le_mul (by omega) (by omega)
      unfold ticks bound
      nlinarith [Nat.zero_le (file.length^2)]

private theorem raw_run (xs : Word) : ∃ t decision r, t≤4*xs.length+8+bound xs.length ∧
    Exec raw raw.start (StackPair.initial xs) t (decision,r) ∧ Agrees (parseStream xs) decision r := by
  obtain ⟨u,r,lim,h,frame⟩ := StackPair.unpack_runs xs
  cases hp : StackPair.decodePair xs with
  | none =>
    simp only [hp,Option.isSome_none] at h
    exact ⟨u,false,r,by omega,exec_seq_failure _ _ h,by simp [Agrees,parseStream,hp]⟩
  | some v =>
    obtain ⟨file,cert⟩ := v
    simp only [hp,Option.isSome_some] at h
    rw [frame file cert hp] at h
    obtain ⟨t,d,r,ht,he,result⟩ := parsed_run file cert
    have len := congrArg List.length ((StackPair.decodePair_eq_some_iff ..).1 hp)
    simp [pairWords] at len
    have mono : bound file.length≤bound xs.length := by unfold bound; gcongr; omega
    exact ⟨u+t,d,r,by omega,exec_seq _ _ h he,by simpa only [parseStream,hp,Option.bind_some] using result⟩

private theorem compiled {xs : Word} {t : ℕ} {r : Registers 6}
    (h : Exec output output.start (StackPair.initial xs) t (true,r)) :
    StackMachine.runInput machine t xs=some (true,r) :=
  compile_exec (p:=output) (q:=output.start) (r:=StackPair.initial xs) (t:=t) outputEncoding h

theorem run_stack (xs : Word) : ∃ t out, t≤13000*(xs.length+1)^2 ∧
    StackMachine.runInput machine t xs=some (true,out) ∧ out 0=format xs := by
  obtain ⟨u,d,r,lim,h,result⟩ := raw_run xs
  unfold bound at lim
  cases hp : parseStream xs with
  | none =>
    have no := result.1
    rw [hp] at no
    subst d
    have original : StackMachine.runInput (StackProgram.compile raw rawEncoding) u xs=some (false,r) := compile_exec (p:=raw) rawEncoding h
    have size := StackMachine.runInput_length_le (StackProgram.compile raw rawEncoding) u xs (false,r) original 0
    change (r 0).length≤xs.length+u at size
    have e := StackTableauProgram.exec_select_no raw (stop 6 true) (StackWords.clear 0) h (StackWords.exec_clear 0 r)
    refine ⟨u+((r 0).length+2),set r 0 [],?_,compiled e,by rw [format,hp]; rfl⟩
    nlinarith [Nat.zero_le (xs.length^2)]
  | some ys =>
    have yes := result.1
    rw [hp] at yes
    subst d
    have e := StackTableauProgram.exec_select_yes raw (stop 6 true) (StackWords.clear 0) h (exec_stop 6 true r)
    exact ⟨u+1,r,by nlinarith [Nat.zero_le (xs.length^2)],compiled e,by rw [format,hp]; exact result.2 ys hp⟩

theorem polytime : PolyTime format := by
  apply StackCompile.polyTime_of_stack machine (fun n => 13000*(n+1)^2) _ run_stack
  exact ⟨13000,2,fun n => by simp [powerBound_eq]⟩

def residue (A : KleinOctantResidueAutomaton.Machine) (xs : Word) :=
  KleinOctantNumeratorTape.finish A ((format xs).foldl (KleinOctantNumeratorTape.step A) (KleinOctantNumeratorTape.initial A))

theorem residue_in_p (A : KleinOctantResidueAutomaton.Machine) : InP (fun xs => residue A xs=true) := by
  obtain ⟨M,time,correct⟩ := KleinOctantNumeratorTape.binary_in_p A
  obtain ⟨N,bound,accept⟩ := DecisionComposition.preprocess polytime M time
  exact ⟨N,bound,fun xs => (correct (format xs)).trans (accept xs).symm⟩

def check (A : KleinOctantResidueAutomaton.Machine) (xs : Word) := KleinOctantPinnedVerifier.check xs && residue A xs

theorem in_p (A : KleinOctantResidueAutomaton.Machine) : InP (fun xs => check A xs=true) :=
  BinaryDecisionConjunction.combine (· && ·) KleinOctantPinnedVerifier.in_p (residue_in_p A)

open KleinOctantSynchronousRows TernarySupportTransfer
/-- In the original grid language only the row equations remain outside the combined P predicate. -/
theorem remaining : ∃ A : KleinOctantResidueAutomaton.Machine, ∀ xs, language xs ↔
    ∃ (a : File) (w : Witness a), xs=pack a ∧ check A (packet a w)=true ∧
      rowsMatch lines (den a) w (fun _ => 0) := by
  obtain ⟨A,full⟩ := KleinOctantPinnedVerifier.remaining
  refine ⟨A,fun xs => ?_⟩
  rw [full xs]
  apply exists_congr
  intro a
  apply exists_congr
  intro w
  apply and_congr_right'
  obtain ⟨t,run⟩ := (KleinOctantNumeratorTape.time A (KleinOctantNumeratorTape.input w)).1
  rw [KleinOctantNumeratorTape.input_length] at run
  have exactScan : (∃ tape, runInput (KleinOctantNumeratorTape.tape A) ((a.first+1)*107*(2*a.second+1)+1)
      (KleinOctantNumeratorTape.input w)=some (true,tape)) ↔ residue A (packet a w)=true := by
    rw [residue,format_packet]
    constructor
    · rintro ⟨t',pass⟩
      exact congrArg Prod.fst (Option.some.inj (run.symm.trans pass))
    · intro yes
      exact ⟨t,yes ▸ run⟩
  simp only [exactScan,check,Bool.and_eq_true]
  tauto


end D5.S3.Geometry.AngularReadouts.KleinOctantResiduePacket
