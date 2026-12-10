/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignedBranchTape
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignedBranchTape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unpack the raw certificate and weight directory and simulate their signed scan on a single tape. On every candidate, including spare digits, bound the time independently of directory validity. Compose the resulting votes with the existing face test. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBranchMalformed

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBranchTape
open Complexity StackProgram
open KleinOctantSATAxisTableWords (Table)
open KleinOctantSATSignedFaceBallot (Candidate)
open KleinOctantSATSignedBranchScan (bits vote state)
open KleinOctantSATSignedBranchBallot (certificate rows directory)
set_option autoImplicit false

private def wire (j : Fin 2) : Fin 7 := ⟨j.val,by omega⟩
private def paired (tie : Bool) := seq StackPair.unpack
  (StackFrame.lift wire (KleinOctantSATSignedBranchScan.program tie))
private def encoding := StackPair.unpackEncoding.sum KleinOctantSATSignedBranchScan.encoding
def stack (tie : Bool) := compile (paired tie) encoding
def machine (tie : Bool) := StackCompile.compile (stack tie)

private theorem read_exact (n : ℕ) (w tail : Word) (ks : List ℕ)
    (h : SAT.readMany SAT.readNat n w=some (ks,tail)) :
    ks.length=n ∧ w=SAT.writeValues SAT.writeNat ks++tail := by
  induction n generalizing ks w with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj h
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases h₁ : SAT.readNat w with
    | none => simp [SAT.readMany,h₁] at h
    | some p =>
      obtain ⟨k,rest⟩ := p
      cases h₂ : SAT.readMany SAT.readNat n rest with
      | none => simp [SAT.readMany,h₁,h₂] at h
      | some p =>
        obtain ⟨xs,rem⟩ := p
        obtain ⟨rfl,rfl⟩ : k::xs=ks ∧ rem=tail := by simpa [SAT.readMany,h₁,h₂] using h
        obtain ⟨size,back⟩ := ih _ _ h₂
        exact ⟨by simp [size],by rw [SAT.readNat_eq_some h₁,back]; simp [SAT.writeValues,List.append_assoc]⟩

def signedVote (t : Table 3) (a : Candidate t) (w : Word) (tie : Bool) :=
  match SAT.readMany SAT.readNat (t.vertices*3) w with
  | some (ks,[]) => vote (KleinOctantSATSignedBranchScan.result 1 (rows t ks a)) tie
  | _ => tie

private theorem scan (t : Table 3) (a : Candidate t) (w : Word) (tie : Bool) :
    ∃ u R,u≤2*t.vertices+w.length+3 ∧
      Exec (KleinOctantSATSignedBranchScan.program tie) (KleinOctantSATSignedBranchScan.first 1)
        (state (certificate t a) w) u (signedVote t a w tie,R) := by
  by_cases good : ∃ ks,SAT.readMany SAT.readNat (t.vertices*3) w=some (ks,[])
  · obtain ⟨ks,h⟩ := good
    obtain ⟨hs,hw⟩ := read_exact _ _ _ _ h
    rw [List.append_nil] at hw
    rw [signedVote,h]
    have run := KleinOctantSATSignedBranchScan.scan_rows tie 1 (rows t ks a)
    have cert : (rows t ks a).flatMap (bits ∘ Prod.fst)=certificate t a := by
      simp [rows,certificate,KleinOctantSATAxisTableWords.emit,List.flatMap_def,List.map_ofFn,Function.comp_def]
    have weights : (rows t ks a).flatMap (KleinOctantSATSignedBranchScan.rowBits ∘ Prod.snd)=w := by
      rw [hw,←KleinOctantSATSignedBranchBallot.directory_eq t ks hs]
      simp [rows,directory,List.flatMap_def,List.map_ofFn,Function.comp_def]
    simp only [cert,weights] at run
    refine ⟨_,_,?_,run⟩
    simp [rows]
  · have bad : KleinOctantSATSignedBranchMalformed.complete (3*(List.ofFn a).length) w=false := by
      rw [List.length_ofFn,Nat.mul_comm]
      exact Bool.eq_false_iff.mpr (fun yes => good ((KleinOctantSATSignedBranchMalformed.complete_iff ..).mp yes))
    have same : signedVote t a w tie=tie := by
      unfold signedVote
      cases h : SAT.readMany SAT.readNat (t.vertices*3) w with
      | none => rfl
      | some p =>
        rcases p with ⟨ks,tail⟩
        cases tail with
        | nil => exact False.elim (good ⟨ks,h⟩)
        | cons _ _ => rfl
    rw [same]
    simpa only [List.length_ofFn,certificate,KleinOctantSATAxisTableWords.emit] using
      KleinOctantSATSignedBranchMalformed.malformed tie 1 (List.ofFn a) w bad

theorem tape_run (t : Table 3) (a : Candidate t) (w : Word) (tie : Bool) :
    let input := pairWords (certificate t a) w
    ∃ steps tape,steps≤6000*(input.length+1)^2 ∧
      runInput (machine tie) steps input=some (signedVote t a w tie,tape) := by
  let cs := certificate t a
  let input := pairWords cs w
  obtain ⟨p,U,hp,unpack,ok⟩ := StackPair.unpack_runs input
  have pair : StackPair.decodePair input=some (cs,w) := StackPair.decodePair_pairWords ..
  obtain rfl := ok _ _ pair
  rw [pair] at unpack
  obtain ⟨u,R,hu,small⟩ := scan t a w tie
  have hinj : Function.Injective wire := fun _ _ eq => Fin.ext (congrArg (Fin.val (n:=7)) eq)
  have ready : StackFrame.pull wire (StackPair.unpacked cs w)=state cs w := by
    funext i; fin_cases i <;> rfl
  obtain ⟨out,large,_,_⟩ := StackFrame.exec_lift wire hinj _ small _ ready
  have run : StackMachine.runInput (stack tie) (p+u) input=some (signedVote t a w tie,out) :=
    compile_exec encoding (exec_seq _ _ unpack large)
  have len : cs.length=2*t.vertices := by
    have size (j : Fin 4) : (bits j).length=2 := by fin_cases j <;> rfl
    simp [cs,certificate,KleinOctantSATAxisTableWords.emit,List.length_flatMap,size,Function.comp_def,Nat.mul_comm]
  have input_size := pairWords_length cs w
  change input.length=_ at input_size
  have bound : p+u≤5*input.length+11 := by omega
  obtain ⟨steps,tape,lim,hr,_⟩ := StackCompile.simulate (stack tie) _ input _ run
  refine ⟨steps,tape,lim.trans ((StackCompile.budget_mono _ _ bound).trans ?_),hr⟩
  change 2*input.length+2*6+9+(5*input.length+11)*(4*((6+1)*(input.length+(5*input.length+11)+1)+1)+13)
    ≤6000*(input.length+1)^2
  nlinarith [Nat.zero_le input.length]

theorem guarded_vote (t : Table 3) (a : Candidate t) (ks : List ℕ)
    (size : ks.length=t.vertices*3) (tie : Bool) :
    (if KleinOctantSATAxisTableWords.verify (KleinOctantSATAxisTableWords.file t) (certificate t a) then
      signedVote t a (SAT.writeValues SAT.writeNat ks) tie else tie)=
      KleinOctantSATSignedFaceMajority.accepts t ks (a,tie) := by
  have parsed := SAT.readMany_writeValues SAT.readNat SAT.writeNat SAT.readNat_writeNat ks []
  rw [List.append_nil,size] at parsed
  simpa only [signedVote,parsed,KleinOctantSATSignedBranchBallot.outcome] using
    KleinOctantSATSignedBranchBallot.ballot_eq t ks a tie

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBranchTape
