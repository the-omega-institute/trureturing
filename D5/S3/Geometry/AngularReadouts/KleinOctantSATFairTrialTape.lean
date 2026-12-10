/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFairTrialTape
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFairTrialTape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Decide the branch predicate on one tape starting with a single paired word. Decode the outer pair, dispatch its first random bit, and bound both the entire stack execution and its tape simulation on all inputs. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFairBranchMachine

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFairTrialTape
open Complexity StackProgram
open StackMachine (Registers set)
open KleinOctantSATFairWordTrial (trial)
open KleinOctantSATFairBranchGuard (unpack start)
set_option autoImplicit false

private abbrev labels {k : ℕ} {L : Type} (_ : Program k L) := L
abbrev Inner := labels (KleinOctantSATFairBranchMachine.program false)

def dispatch : Program 8 (Bool ⊕ (Bool × Inner)) where
  start := .inl false
  code q := match q with
    | .inl false => .pop 7 (.inl true) (.inr (false,(KleinOctantSATFairBranchMachine.program false).start))
        (.inr (true,(KleinOctantSATFairBranchMachine.program true).start))
    | .inl true => .halt false
    | .inr (b,i) => mapOp (fun l => .inr (b,l)) Op.halt ((KleinOctantSATFairBranchMachine.program b).code i)

private theorem dispatch_run (w r : Word) : ∃ n R,n≤41*w.length+11*r.length+61 ∧
    Exec dispatch dispatch.start (start w r) n (trial w r,R) := by
  cases r with
  | nil =>
    have keep : set (start w []) 7 []=start w [] := by funext i; fin_cases i <;> rfl
    exact ⟨2,_,by omega,.next (congrArg (fun s => Sum.inr (Sum.inl true,s)) keep) (.halt rfl)⟩
  | cons b r =>
    obtain ⟨n,R,lim,h⟩ := KleinOctantSATFairBranchMachine.runs w r b
    have body := exec_embed (KleinOctantSATFairBranchMachine.program b) dispatch
      (fun q => Sum.inr (b,q)) (by intro q; rfl) h
    have keep : set (start w (b::r)) 7 r=start w r := by funext i; fin_cases i <;> rfl
    have pop : step dispatch dispatch.start (start w (b::r))=
        .inr (.inr (b,(KleinOctantSATFairBranchMachine.program b).start),start w r) := by
      cases b <;> exact congrArg (fun s => Sum.inr (_,s)) keep
    exact ⟨n+1,R,by simp only [List.length_cons]; omega,.next pop body⟩

private def save := StackControl.moveWord (k:=8) 1 7 2
def program := seq unpack (seq save dispatch)
def encoding := StackPair.unpackEncoding.sum (StackControl.moveEncoding.sum
  (Encoding.bool.sum (Encoding.bool.prod KleinOctantSATFairBranchMachine.encoding)))
def stack := compile program encoding
def machine := StackCompile.compile stack
def decision (word : Word) := (StackPair.decodePair word).any fun p => trial p.1 p.2

theorem stack_run (word : Word) : ∃ n R,n≤50*word.length+75 ∧
    StackMachine.runInput stack n word=some (decision word,R) := by
  obtain ⟨u,U,lim,head,post⟩ := StackPair.unpack_runs word
  have lifted := StackFrame.exec_extend _ head [] []
  have initialEq : StackFrame.extend (StackPair.initial word) [] []=
      (StackMachine.initial stack word).registers := by funext i; fin_cases i <;> rfl
  cases pair : StackPair.decodePair word with
  | none =>
    rw [pair] at lifted
    have allRun := exec_seq_failure unpack (seq save dispatch) lifted
    rw [initialEq] at allRun
    refine ⟨u,StackFrame.extend U [] [],by omega,?_⟩
    rw [decision,pair]
    exact compile_exec encoding allRun
  | some p =>
    obtain ⟨w,r⟩ := p
    obtain rfl := post w r pair
    rw [pair] at lifted
    let A := StackFrame.extend (StackPair.unpacked w r) [] []
    have move := StackControl.exec_moveWord (k:=8) 1 7 2 (by decide) (by decide) (by decide) A (by rfl)
    have eq : set (set A 1 []) 7 (A 1)=start w r := by funext i; fin_cases i <;> rfl
    rw [eq] at move
    obtain ⟨t,R,ht,body⟩ := dispatch_run w r
    have allRun := exec_seq unpack _ lifted (exec_seq save dispatch move body)
    rw [initialEq] at allRun
    refine ⟨u+(0+4*r.length+6+t),R,?_,?_⟩
    · have len := congrArg List.length ((StackPair.decodePair_eq_some_iff ..).mp pair)
      simp only [pairWords_length] at len; omega
    · rw [decision,pair]
      exact compile_exec encoding allRun

theorem tape_run (word : Word) : ∃ n tape,n≤220000*(word.length+1)^2 ∧
    runInput machine n word=some (decision word,tape) := by
  obtain ⟨n,R,lim,run⟩ := stack_run word
  obtain ⟨s,tape,ht,onTape,_⟩ := StackCompile.simulate stack _ word _ run
  refine ⟨s,tape,ht.trans ((StackCompile.budget_mono stack word.length lim).trans ?_),onTape⟩
  change 2*word.length+2*8+9+(50*word.length+75)*(4*((8+1)*(word.length+(50*word.length+75)+1)+1)+13)≤_
  nlinarith [Nat.zero_le word.length]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFairTrialTape
