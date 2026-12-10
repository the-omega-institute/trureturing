/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueNameRankSweep
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueNameRankSweep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sweep candidate source names in numerical order, preserving the formula for reuse. Count one distinct name per positive frequency and leave the query name ready for the final presence test. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameScan

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameRankSweep
open Complexity StackProgram StackControl
open StackMachine (Registers set)
open KleinOctantSATAxisCycleWriter (unary)
open KleinOctantSATFirstTrueNameScan (scan frequency)
open KleinOctantSATFirstTrueVertexNumbers (occursName nameList)
set_option autoImplicit false

def state (input saved : Word) (v hits left rank : ℕ) : Registers 8 :=
  ![input,unary v,[],[],[],unary hits,saved,unary left,unary rank]
private def slot (j : Fin 6) : Fin 9 := ⟨j.val,by omega⟩
def checkName := seq (StackWords.copy (k:=8) 6 0 2) (StackFrame.lift slot scan)
def checkEncoding := StackWords.copyMapEncoding.sum KleinOctantSATFirstTrueNameScan.encoding

theorem check_run (f : SAT.CNF) (v left rank : ℕ) : let w := SAT.encode f
    ∃ t ≤ 15*w.length+8, Exec checkName checkName.start (state [] w v 0 left rank) t
      (true,state [] w v (frequency f v) left rank) := by
  let w := SAT.encode f
  let s := state [] w v 0 left rank
  let ready := state w w v 0 left rank
  have cp := StackWords.exec_copy (k:=8) 6 0 2 (by decide) (by decide) (by decide) s rfl
  have mid : set s 0 (s 6)=ready := by funext j; fin_cases j <;> rfl
  rw [mid] at cp
  have view : StackFrame.pull slot ready=KleinOctantSATFirstTrueNameScan.bank (w++[]) v 0 0 0 := by
    rw [List.append_nil]; funext j; fin_cases j <;> rfl
  obtain ⟨t,ht,h⟩ := KleinOctantSATFirstTrueNameScan.scan_run f v [] 0
  obtain ⟨out,run,post,keep⟩ := StackFrame.exec_lift slot (by decide +revert) _ h ready view
  rw [Nat.zero_add] at post
  have endState : out=state [] w v (frequency f v) left rank := by
    funext i; fin_cases i
    · exact congrFun post 0
    · exact congrFun post 1
    · exact congrFun post 2
    · exact congrFun post 3
    · exact congrFun post 4
    · exact congrFun post 5
    all_goals exact keep _ (by decide)
  rw [endState] at run
  refine ⟨0+5*w.length+6+t,?_,exec_seq _ _ cp run⟩
  dsimp only [w]; omega

/-- Report whether the frequency register has a bit, without consuming it. -/
def present : Program 8 (Fin 3) where
  start := 0
  code q := if q=0 then .peek 5 1 2 2 else .halt (decide (q=2))

theorem present_run (src saved : Word) (v hits left rank : ℕ) : Exec present 0
    (state src saved v hits left rank) 2 (decide (0<hits),state src saved v hits left rank) := by
  cases hits with
  | zero => exact .next (q':=1) rfl (.halt rfl)
  | succ h => exact .next (q':=2) rfl (.halt rfl)

private def inc (flag : Bool) : Program 8 Bool where
  start := false
  code q := if q then .halt true else if flag then .push 8 true true else .goto true
private def tally := choose present (inc true) (inc false)
private def next := seq checkName (seq tally (seq (StackWords.clear (k:=8) 5) (push 1 true)))
def sweep := whileCounter (k:=8) 7 next
def encoding := Encoding.bool.sum (checkEncoding.sum ((chooseEncoding (Encoding.fin 2) Encoding.bool).sum
  (Encoding.bool.sum Encoding.bool)))

private theorem tally_run (w : Word) (v h n r : ℕ) : Exec tally tally.start (state [] w v h n r) 4
    (true,state [] w v h n (r+(decide (0<h)).toNat)) := by
  have test := present_run [] w v h n r
  have incRun (b : Bool) : Exec (if b then inc true else inc false) (if b then inc true else inc false).start
      (state [] w v h n r) 2 (true,state [] w v h n (r+b.toNat)) := by
    cases b with
    | false => exact .next rfl (.halt rfl)
    | true =>
      have put : set (state [] w v h n r) 8 (true::unary r)=state [] w v h n (r+1) := by
        funext j; fin_cases j <;> rfl
      exact .next (congrArg (fun s => Sum.inr (true,s)) put) (.halt rfl)
  exact exec_choose _ _ _ test (incRun _)

theorem frequency_bound (f : SAT.CNF) (v : ℕ) : frequency f v ≤ (SAT.encode f).length := by
  have h : frequency f v ≤ f.flatten.length := by
    induction f with
    | nil => rfl
    | cons c f ih =>
      simp only [frequency,List.map_cons,List.sum_cons,List.flatten_cons,List.length_append] at ih ⊢
      exact Nat.add_le_add (List.countP_le_length ..) ih
  have sz := KleinOctantSATClauseQuotaReduction.counts f
  rw [KleinOctantSATFirstTrueVertexNumbers.flatten_count] at sz
  omega

private theorem next_run (f : SAT.CNF) (v n r : ℕ) : let w := SAT.encode f
    ∃ t ≤ 16*w.length+16, Exec next next.start (state [] w v 0 n r) t
      (true,state [] w (v+1) 0 n (r+(occursName f v).toNat)) := by
  let w := SAT.encode f
  let h := frequency f v
  let k := r+(occursName f v).toNat
  obtain ⟨t,ht,run⟩ := check_run f v n r
  have flag : decide (0<h)=occursName f v := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact KleinOctantSATFirstTrueNameScan.positive_iff f v
  have tallyStep := tally_run w v h n r
  rw [flag] at tallyStep
  let s := state [] w v h n k
  have clear := StackWords.exec_clear (k:=8) 5 s
  have p : set s 5 []=state [] w v 0 n k := by funext j; fin_cases j <;> rfl
  rw [p,show (s 5).length=h from List.length_replicate] at clear
  have bump := exec_push (k:=8) 1 true (state [] w v 0 n k)
  have q : set (state [] w v 0 n k) 1 (true::unary v)=state [] w (v+1) 0 n k := by
    funext j; fin_cases j <;> rfl
  rw [show (state [] w v 0 n k) 1=unary v from rfl,q] at bump
  refine ⟨t+(4+(h+2+2)),?_,exec_seq _ _ run (exec_seq _ _ tallyStep (exec_seq _ _ clear bump))⟩
  have le := frequency_bound f v
  dsimp only [h,w]
  omega

def countRange (f : SAT.CNF) (start len : ℕ) := (List.range' start len).countP (occursName f)

theorem sweep_run (f : SAT.CNF) (v n r : ℕ) : let w := SAT.encode f
    ∃ t ≤ n*(16*w.length+17)+2, Exec sweep sweep.start (state [] w v 0 n r) t
      (true,state [] w (v+n) 0 0 (r+countRange f v n)) := by
  induction n generalizing v r with
  | zero => exact ⟨2,by simp,exec_whileCounter_done 7 next _ rfl⟩
  | succ n ih =>
    let w := SAT.encode f
    let s := state [] w v 0 (n+1) r
    have ctr : s 7=true::unary n := rfl
    have dec : set s 7 (unary n)=state [] w v 0 n r := by funext j; fin_cases j <;> rfl
    obtain ⟨t,ht,nextRun⟩ := next_run f v n r
    obtain ⟨u,hu,rest⟩ := ih (v+1) (r+(occursName f v).toNat)
    have ex := exec_whileCounter_next 7 next ctr (by rw [dec]; exact nextRun) rest
    refine ⟨t+u+1,?_,?_⟩
    · change _ ≤ (n+1)*(16*w.length+17)+2
      dsimp only [w]; rw [Nat.add_mul,one_mul]; omega
    · change Exec (whileCounter 7 next) (.inl false) _ _ _
      have incEq : (occursName f v).toNat=(if occursName f v then 1 else 0) := by cases (occursName f v) <;> rfl
      simpa only [s,countRange,List.range'_succ,List.countP_cons,incEq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using ex

theorem name_rank (f : SAT.CNF) (v : KleinOctantSATClauseFreeVariables.Var f) :
    countRange f 0 v.val=(nameList f).idxOf v.val := by
  let L := (SAT.encode f).length
  have mem : v.val∈nameList f := by simp [KleinOctantSATFirstTrueVertexNumbers.sorted_names]
  have inRange := (List.mem_filter.mp mem).1
  have lt : v.val<L := List.mem_range.mp inRange
  have hit := (List.mem_filter.mp mem).2
  have rows : List.range L = List.range v.val ++ (v.val::(List.range (L-(v.val+1))).map (v.val+1+·)) := by
    conv_lhs => rw [show L=(v.val+1)+(L-(v.val+1)) by omega,List.range_add,List.range_succ]
    simp [List.append_assoc]
  change _ = ((List.range L).filter _).idxOf _
  rw [rows,List.filter_append,List.idxOf_append]
  simp [hit,countRange,List.range_eq_range',List.countP_eq_length_filter]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameRankSweep
