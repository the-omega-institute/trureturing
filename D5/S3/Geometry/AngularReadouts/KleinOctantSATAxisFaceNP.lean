/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisFaceNP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisFaceNP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The language of three-axis face files is in machine-defined NP. The paired verifier has an explicit quadratic single-tape bound and Cook–Levin gives a total polynomial-time reduction to encoded CNF SAT. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFileVerifier
import D5.S0.Computability.BinaryMachine.SATHardness

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFaceNP
open Complexity StackProgram KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords
  KleinOctantSATAxisCertificateMachine
set_option autoImplicit false

def faces : Language := fun w => ∃ T : Table 3, w=file T ∧ ∃ a, ∀ i, Legal (T.atIndex i) a

theorem witness_iff (w : Word) : faces w ↔ ∃ cs, verify w cs=true := by
  constructor
  · rintro ⟨T,rfl,a,ok⟩
    exact ⟨_,(verify_iff ..).mpr ⟨T,a,rfl,rfl,ok⟩⟩
  · rintro ⟨cs,h⟩
    obtain ⟨T,a,hw,_,legal⟩ := (verify_iff ..).mp h
    exact ⟨T,hw,a,legal⟩

def decision (word : Word) := (StackPair.decodePair word).any (fun p => verify p.1 p.2)
def paired := seq StackPair.unpack KleinOctantSATAxisFileVerifier.program
def encoding := StackPair.unpackEncoding.sum KleinOctantSATAxisFileVerifier.encoding
def stack := StackProgram.compile paired encoding
def machine := StackCompile.compile stack

theorem paired_run (word : Word) : ∃ t R, t≤12*word.length+26 ∧
    StackMachine.runInput stack t word=some (decision word,R) := by
  obtain ⟨t,U,lim,unpack,ok⟩ := StackPair.unpack_runs word
  cases h : StackPair.decodePair word with
  | none =>
    simp only [h,Option.isSome_none] at unpack
    refine ⟨t,U,by omega,?_⟩
    simp only [decision,h,Option.any_none]
    exact compile_exec encoding (exec_seq_failure _ KleinOctantSATAxisFileVerifier.program unpack)
  | some q =>
    obtain ⟨w,cs⟩ := q
    obtain rfl := ok w cs h
    rw [h] at unpack
    have init : StackPair.unpacked w cs=state w cs [] 0 (fun _ => []) := by
      funext i; fin_cases i <;> rfl
    rw [init] at unpack
    obtain ⟨s,R,lim',run⟩ := KleinOctantSATAxisFileVerifier.verifier_run w cs (fun _ => [])
    have len := congrArg List.length ((StackPair.decodePair_eq_some_iff ..).mp h)
    simp only [pairWords,List.length_append,List.length_cons,List.length_replicate] at len
    refine ⟨t+s,R,by omega,?_⟩
    change StackMachine.run stack _ _=_
    simp only [decision,h,Option.any_some]
    exact compile_exec encoding (exec_seq _ _ unpack run)

theorem tape_run (word : Word) : ∃ t tape, t≤21000*(word.length+1)^2 ∧
    runInput machine t word=some (decision word,tape) := by
  obtain ⟨t,R,lim,run⟩ := paired_run word
  obtain ⟨s,tape,bound,sim,_⟩ := StackCompile.simulate stack t word (decision word,R) run
  refine ⟨s,tape,bound.trans ((StackCompile.budget_mono stack word.length lim).trans ?_),sim⟩
  change 2*word.length+2*6+9+(12*word.length+26)*(4*((6+1)*(word.length+(12*word.length+26)+1)+1)+13) ≤ _
  nlinarith [Nat.zero_le word.length]

theorem accepts (word : Word) : Accepts machine word ↔ decision word=true := by
  obtain ⟨t,tape,_,h⟩ := tape_run word
  constructor
  · rintro ⟨s,u,acc⟩
    exact congrArg Prod.fst (run_deterministic machine (initial machine word) h acc)
  · intro yes
    rw [yes] at h
    exact ⟨t,tape,h⟩

theorem inNP : InNP faces := by
  refine ⟨machine,2,1,⟨21000,2,?_⟩,?_⟩
  · intro word
    obtain ⟨t,tape,lim,run⟩ := tape_run word
    exact ⟨t,decision word,tape,lim,run⟩
  · intro w
    have pair (cs : Word) : Accepts machine (pairWords w cs) ↔ verify w cs=true := by
      rw [accepts]
      simp [decision,(StackPair.decodePair_eq_some_iff _ w cs).mpr rfl]
    rw [witness_iff]
    constructor
    · rintro ⟨cs,h⟩
      refine ⟨cs,?_,(pair cs).mpr h⟩
      have len := accepted_length h
      simp [powerBound_eq]
      omega
    · rintro ⟨cs,_,h⟩
      exact ⟨cs,(pair cs).mp h⟩

theorem reduces_to_cnf_sat : PolyRed faces SAT.SAT := inNP.polyRed_sat

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFaceNP
