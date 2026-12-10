/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPairedEdgeCount
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPairedEdgeCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite-stack scan counts the distinct row positions containing a given pair of endpoints in linear payload time and tests whether there are exactly two. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedRowMachine

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedEdgeCount
open Complexity StackProgram KleinOctantSATSharedAxisFaces
open KleinOctantSATPairedRowMachine (row row_run state bits)
open KleinOctantSATPairedRowCheck (count both)
open KleinOctantSATAxisCycleWriter (unary)
open StackMachine (Registers set)
set_option autoImplicit false

private def yes := StackControl.widenLeft (B:=Unit) (push (k:=7) 7 true)
private def no := StackControl.widenRight (A:=Bool) (stop 7 true)
private def body := StackControl.choose row yes no
def sweep := whileCounter (k:=7) 6 body
private def sweepEncoding := Encoding.bool.sum
  (StackControl.chooseEncoding KleinOctantSATPairedRowMachine.encoding (Encoding.bool.sum Encoding.unit))

private theorem body_run (r : Face ℕ) (a b : Word) (x y n z : ℕ) :
    ∃ t≤12*(bits r).length+5, Exec body body.start (state (bits r++a) (bits r++b) x y n z) t
      (true,state a b x y n (if both r x y then z+1 else z)) := by
  obtain ⟨t,ht,run⟩ := row_run r a b x y n z
  cases test : both r x y <;> rw [test] at run
  · exact ⟨t+1,by omega,StackControl.exec_choose row yes no run (StackControl.exec_widenRight _ (exec_stop 7 true _))⟩
  · have inc := exec_push (k:=7) 7 true (state a b x y n z)
    have eq : set (state a b x y n z) 7 (true::state a b x y n z 7)=state a b x y n (z+1) := by
      funext j; fin_cases j <;> rfl
    rw [eq] at inc
    exact ⟨t+2,by omega,StackControl.exec_choose row yes no run (StackControl.exec_widenLeft _ inc)⟩

def payload (rs : List (Face ℕ)) := rs.flatMap bits

theorem sweep_run (rs : List (Face ℕ)) (a b : Word) (x y z : ℕ) :
    ∃ t≤12*(payload rs).length+6*rs.length+2,
      Exec sweep sweep.start (state (payload rs++a) (payload rs++b) x y rs.length z) t
        (true,state a b x y 0 (z+count rs x y)) := by
  induction rs generalizing z with
  | nil =>
    refine ⟨2,by simp [payload],?_⟩
    simp [payload,count]
    exact exec_whileCounter_done 6 body _ rfl
  | cons r rs ih =>
    let first := bits r++(payload rs++a)
    let second := bits r++(payload rs++b)
    let before := state first second x y (rs.length+1) z
    have counter : before 6=true::unary rs.length := List.replicate_succ ..
    have pop : set before 6 (unary rs.length)=state first second x y rs.length z := by
      funext j; fin_cases j <;> rfl
    obtain ⟨s,hs,one⟩ := body_run r (payload rs++a) (payload rs++b) x y rs.length z
    rw [←pop] at one
    obtain ⟨t,ht,loop⟩ := ih (if both r x y then z+1 else z)
    have run := exec_whileCounter_next 6 body counter one loop
    refine ⟨s+t+1,?_,?_⟩
    · simp only [payload,List.flatMap_cons,List.length_append,List.length_cons] at *
      omega
    · have c : z+count (r::rs) x y=(if both r x y then z+1 else z)+count rs x y := by
        unfold count; rw [List.countP_cons]; cases both r x y <;> simp; omega
      rw [c]
      simp only [payload,List.flatMap_cons,List.append_assoc,List.length_cons]
      exact run

private def two : Program 7 (Fin 6) where
  start := 0
  code i := match i with
    | 0 => .pop 7 5 1 1
    | 1 => .pop 7 5 2 2
    | 2 => .peek 7 4 3 3
    | 3 => .pop 7 5 3 3
    | 4 => .halt true
    | _ => .halt false

private theorem set_count (a b : Word) (x y z : ℕ) :
    set (state a b x y 0 z) 7 (unary z).tail=state a b x y 0 z.pred := by
  funext i; fin_cases i <;> cases z <;> rfl

private theorem clear_tail (a b : Word) (x y z : ℕ) :
    Exec two 3 (state a b x y 0 z) (z+2) (false,state a b x y 0 0) := by
  induction z with
  | zero => exact .next (congrArg (fun r => Sum.inr ((5 : Fin 6),r)) (set_count ..)) (.halt rfl)
  | succ z ih => exact .next (congrArg (fun r => Sum.inr ((3 : Fin 6),r)) (set_count ..)) ih

private theorem test_two (a b : Word) (x y z : ℕ) : ∃ t≤z+3,
    Exec two two.start (state a b x y 0 z) t (decide (z=2),state a b x y 0 0) := by
  cases z with
  | zero =>
    exact ⟨2,by decide,.next (congrArg (fun r => Sum.inr ((5 : Fin 6),r)) (set_count ..)) (.halt rfl)⟩
  | succ z =>
    have first : step two 0 (state a b x y 0 (z+1))=.inr (1,state a b x y 0 z) :=
      congrArg (fun r => Sum.inr ((1 : Fin 6),r)) (set_count ..)
    cases z with
    | zero => exact ⟨3,by decide,.next first (.next (congrArg (fun r => Sum.inr ((5 : Fin 6),r)) (set_count ..)) (.halt rfl))⟩
    | succ z =>
      have second : step two 1 (state a b x y 0 (z+1))=.inr (2,state a b x y 0 z) :=
        congrArg (fun r => Sum.inr ((2 : Fin 6),r)) (set_count ..)
      cases z with
      | zero => exact ⟨4,by decide,.next first (.next second (.next rfl (.halt rfl)))⟩
      | succ z =>
        exact ⟨_,by omega,.next first (.next second (.next rfl (clear_tail a b x y (z+1))))⟩

def check := seq sweep two
def encoding := sweepEncoding.sum (Encoding.fin 5)

theorem edge_run (rs : List (Face ℕ)) (a b : Word) (x y : ℕ) :
    ∃ t≤12*(payload rs).length+7*rs.length+5,
      Exec check check.start (state (payload rs++a) (payload rs++b) x y rs.length 0) t
        (decide (count rs x y=2),state a b x y 0 0) := by
  obtain ⟨s,hs,scan⟩ := sweep_run rs a b x y 0
  rw [Nat.zero_add] at scan
  obtain ⟨t,ht,last⟩ := test_two a b x y (count rs x y)
  have h : count rs x y≤rs.length := List.countP_le_length
  exact ⟨s+t,by omega,exec_seq _ _ scan last⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedEdgeCount
