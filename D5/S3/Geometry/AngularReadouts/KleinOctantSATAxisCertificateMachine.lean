/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisCertificateMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisCertificateMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A counted stack scan checks all two-bit axis readings, enforces exact certificate length and restores every accepted certificate for the subsequent face checks. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFaceBodyMachine

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisCertificateMachine
open Complexity StackProgram KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords
  KleinOctantSATAxisWordLookup KleinOctantSATAxisFaceBodyMachine
open StackMachine (Registers)
set_option autoImplicit false

def valid : ℕ → Word → Bool
  | 0,cs => cs.isEmpty
  | n+1,h::l::cs => !(h && l) && valid n cs
  | _+1,_ => false

theorem valid_iff (n : ℕ) (cs : Word) : valid n cs=true ↔ ∃ a : Fin n → Axis, cs=emit axisBits a := by
  induction n generalizing cs with
  | zero => simp [valid,emit]
  | succ n ih =>
    have split (a : Fin (n+1) → Axis) : emit axisBits a=axisBits (a 0)++emit axisBits (Fin.tail a) := by
      simp [emit,List.ofFn_succ,Fin.tail_def]
    constructor
    · intro ok
      match cs with
      | h::l::tail =>
        have ⟨legal,rest⟩ : (!(h && l))=true ∧ valid n tail=true := by simpa only [valid,Bool.and_eq_true] using ok
        obtain ⟨a,rfl⟩ := (ih tail).mp rest
        have first : ∃ x : Axis, axisBits x=[h,l] := by
          cases h <;> cases l
          · exact ⟨0,rfl⟩
          · exact ⟨1,rfl⟩
          · exact ⟨2,rfl⟩
          · contradiction
        obtain ⟨x,hx⟩ := first
        exact ⟨Fin.cons x a,by simp [split,hx]⟩
      | [] | [_] => contradiction
    · rintro ⟨a,rfl⟩
      rw [split]
      have rest := (ih _).mpr ⟨Fin.tail a,rfl⟩
      have prepend (x : Axis) (w : Word) : valid (n+1) (axisBits x++w)=valid n w := by fin_cases x <;> rfl
      rwa [prepend]

def emptyTest (j : Fin 7) : Program 6 (Fin 3) where
  start := 0
  code i := ![.peek j 1 2 2,.halt true,.halt false] i

theorem empty_run (j : Fin 7) (r : Registers 6) :
    Exec (emptyTest j) (emptyTest j).start r 2 ((r j).isEmpty,r) := by
  cases e : r j with
  | nil => exact .next (q':=1) (r':=r) (by simp [StackProgram.step,emptyTest,e,StackMachine.branch]) (.halt rfl)
  | cons b w => cases b <;> exact .next (q':=2) (r':=r) (by simp [StackProgram.step,emptyTest,e,StackMachine.branch]) (.halt rfl)

/-- Move one allowed colour to the reversed prefix. Missing bits and 11 halt with rejection. -/
def color : Program 6 (Fin 9) where
  start := 0
  code i := ![.pop 1 8 1 2,.push 2 false 3,.push 2 true 4,
    .pop 1 8 5 6,.pop 1 8 5 8,.push 2 false 7,.push 2 true 7,.halt true,.halt false] i

def sweep := whileCounter 4 color
def guard := seq sweep (seq (emptyTest 1) (StackWords.transfer (k:=6) 2 1))
def encoding := (Encoding.bool.sum (Encoding.fin 8)).sum ((Encoding.fin 2).sum (Encoding.fin 3))

abbrev state (xs cs saved : Word) (n : ℕ) (r : Registers 6) := bank xs cs saved [] (frame n r)

private theorem cert_at (xs cs saved : Word) (r : Registers 6) : bank xs cs saved [] r 1=cs := rfl
private theorem saved_at (xs cs saved : Word) (r : Registers 6) : bank xs cs saved [] r 2=saved := rfl
attribute [local simp] StackProgram.step color StackMachine.branch cert_at saved_at set_cert set_saved

local macro "color_tick" : tactic => `(tactic| (apply Exec.next; · simp <;> exact ⟨rfl,rfl⟩))

private theorem one (xs cs saved : Word) (r : Registers 6) :
    ∃ t b R, t≤5 ∧ Exec color color.start (bank xs cs saved [] r) t (b,R) ∧
    (match cs with
     | h::l::tail => b=(!(h && l)) ∧ (b=true → R=bank xs tail (l::h::saved) [] r)
     | _ => b=false) := by
  match cs with
  | [] =>
    exact ⟨2,false,_,by decide,by color_tick; exact .halt rfl,rfl⟩
  | [h] =>
    refine ⟨4,false,bank xs [] (h::saved) [] r,by decide,?_,rfl⟩
    cases h
    all_goals iterate 3 (color_tick)
    all_goals exact .halt rfl
  | h::l::tail =>
    cases h <;> cases l
    all_goals first
      | refine ⟨5,true,_,by decide,?_,rfl,fun _ => rfl⟩
        iterate 4 (color_tick)
        exact .halt rfl
      | refine ⟨4,false,bank xs tail (true::saved) [] r,by decide,?_,rfl,by simp⟩
        iterate 3 (color_tick)
        exact .halt rfl

private def scanResult : ℕ → Word → Option Word
  | 0,cs => some cs
  | n+1,h::l::cs => if h && l then none else scanResult n cs
  | _+1,_ => none

private theorem sweep_run (n : ℕ) (xs cs saved : Word) (r : Registers 6) : ∃ t b R,
    t≤6*n+2 ∧ Exec sweep sweep.start (state xs cs saved n r) t (b,R) ∧
    (match scanResult n cs with
     | none => b=false
     | some tail => b=true ∧ ∃ pre, cs=pre++tail ∧ R=state xs tail (pre.reverse++saved) 0 r) := by
  induction n generalizing cs saved with
  | zero =>
    exact ⟨2,true,_,by simp,exec_whileCounter_done 4 color _ rfl,rfl,[],rfl,rfl⟩
  | succ n ih =>
    have count : state xs cs saved (n+1) r 4=true::List.replicate n true := List.replicate_succ
    obtain ⟨t,b,R,lim,run,ok⟩ := one xs cs saved (frame n r)
    have start : StackMachine.set (state xs cs saved (n+1) r) 4 (List.replicate n true)=state xs cs saved n r := set_count ..
    have failed (h : b=false) (miss : scanResult (n+1) cs=none) :
        ∃ t b R, t≤6*(n+1)+2 ∧ Exec sweep sweep.start (state xs cs saved (n+1) r) t (b,R) ∧
        (match scanResult (n+1) cs with
         | none => b=false
         | some tail => b=true ∧ ∃ pre, cs=pre++tail ∧ R=state xs tail (pre.reverse++saved) 0 r) := by
      subst b
      exact ⟨t+1,_,_,by omega,exec_whileCounter_failure 4 color count (by rw [start]; exact run),by rw [miss]⟩
    match cs with
    | [] | [_] => exact failed ok rfl
    | h::l::cs =>
      by_cases bad : h && l
      · exact failed (by simpa [bad] using ok.1) (by simp [scanResult,bad])
      · have hb : b=true := by simpa [bad] using ok.1
        have eq := ok.2 hb
        subst b; subst R
        obtain ⟨s,c,T,lim',rest,agrees⟩ := ih cs (l::h::saved)
        have all := exec_whileCounter_next 4 color count (by rw [start]; exact run) rest
        refine ⟨_,_,_,by omega,all,?_⟩
        simp only [scanResult,ite_eq_right bad]
        cases e : scanResult n cs with
        | none => simpa only [e] using agrees
        | some tail =>
          rw [e] at agrees
          obtain ⟨yes,pre,rfl,hR⟩ := agrees
          exact ⟨yes,h::l::pre,rfl,by simpa [List.append_assoc] using hR⟩

private theorem exact_end (n : ℕ) (cs : Word) :
    valid n cs = (scanResult n cs == some []) := by
  induction n generalizing cs with
  | zero => cases cs <;> rfl
  | succ n ih =>
    match cs with
    | [] | [_] => rfl
    | h::l::cs => cases h <;> cases l <;> simp [valid,scanResult,ih]

theorem guard_run (n : ℕ) (xs cs : Word) (r : Registers 6) : ∃ t R,
    t≤6*n+2*cs.length+6 ∧ Exec guard guard.start (state xs cs [] n r) t (valid n cs,R) ∧
    (valid n cs=true → R=state xs cs [] 0 r) := by
  obtain ⟨s,b,R,lim,run,ok⟩ := sweep_run n xs cs [] r
  rw [exact_end]
  cases h : scanResult n cs with
  | none =>
    rw [h] at ok
    change b=false at ok
    subst b
    exact ⟨s,R,by omega,exec_seq_failure _ _ run,by simp⟩
  | some tail =>
    rw [h] at ok
    obtain ⟨rfl,pre,rfl,rfl⟩ := ok
    cases tail with
    | cons b tail =>
      have eof := empty_run 1 (state xs (b::tail) (pre.reverse++[]) 0 r)
      exact ⟨_,_,by omega,exec_seq _ _ run (exec_seq_failure _ _ eof),by simp⟩
    | nil =>
      have eof := empty_run 1 (state xs [] (pre.reverse++[]) 0 r)
      have back := StackWords.exec_transfer (k:=6) 2 1 (by decide) (state xs [] (pre.reverse++[]) 0 r)
      simp only [state,saved_at,cert_at,set_saved,set_cert,List.append_nil,List.reverse_reverse,List.length_reverse] at back
      simp only [state,List.append_nil] at eof run
      have combined := exec_seq _ _ run (exec_seq (emptyTest 1) (StackWords.transfer (k:=6) 2 1) eof back)
      rw [List.append_nil]
      exact ⟨s+(2+(2*pre.length+2)),_,by omega,combined,fun _ => rfl⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisCertificateMachine
