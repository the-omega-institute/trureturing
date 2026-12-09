/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantAxisStack
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantAxisStack
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A bounded axis is traversed by ordinary stack instructions. The increasing unary index and decreasing bound are restored after all visits, and the time bound includes initialization of the next traversal by restoration. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantScheduleLoops

namespace D5.S3.Geometry.AngularReadouts.KleinOctantAxisStack
set_option autoImplicit false
open Complexity StackProgram KleinOctantScheduleLoops
open StackMachine (Registers set)
variable {k : ℕ} {L : Type}

private def takeOne (left : Fin (k+1)) : Program k (Option Bool) where
  start := none
  code
    | none => .pop left (some false) (some true) (some true)
    | some b => .halt b

private def stepBody (idx left : Fin (k+1)) (body : Program k L) :=
  seq (takeOne left) (seq body (push idx true))

def traverse (idx left : Fin (k+1)) (body : Program k L) :=
  seq (loop (stepBody idx left body)) (StackWords.transfer idx left)

/-- Both counters overwrite their reserved registers, keeping the rest of the supplied frame. -/
def counters (idx left : Fin (k+1)) (i j : ℕ) (r : Registers k) :=
  set (set r idx (List.replicate i true)) left (List.replicate j true)

private theorem resetLeft (idx left : Fin (k+1)) (i j m : ℕ) (r : Registers k) :
    set (counters idx left i j r) left (List.replicate m true)=counters idx left i m r := by
  funext q; by_cases h : q=left <;> simp [counters,StackMachine.set,h]

private theorem resetIdx {idx left : Fin (k+1)} (disjoint : idx≠left) (i j m : ℕ) (r : Registers k) :
    set (counters idx left i j r) idx (List.replicate m true)=counters idx left m j r := by
  funext q; by_cases h : q=idx
  · subst q; simp [counters,disjoint]
  · simp [counters,StackMachine.set,h]

private theorem take_more (idx left : Fin (k+1)) (r : Registers k) (i j : ℕ) :
    Exec (takeOne left) none (counters idx left i (j+1) r) 2 (true,counters idx left i j r) := by
  refine .next (q':=some true) ?_ (.halt rfl)
  simp [StackProgram.step,takeOne,counters,StackMachine.branch,List.replicate_succ,StackMachine.set]

private theorem take_empty (idx left : Fin (k+1)) (r : Registers k) (i : ℕ) :
    Exec (takeOne left) none (counters idx left i 0 r) 2 (false,counters idx left i 0 r) := by
  refine .next (q':=some false) ?_ (.halt rfl)
  simp [StackProgram.step,takeOne,counters,StackMachine.branch,StackMachine.set]

private def segment (f : ℕ → Word) (i n : ℕ) := axis n (fun t => f (i+t))
private theorem segment_succ (f : ℕ → Word) (i n : ℕ) :
    segment f i (n+1)=f i++segment f (i+1) n := by
  simp only [segment,axis,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,Nat.add_zero]
  congr 1
  apply congrArg (fun g => (List.range n).flatMap g)
  funext j
  change f (i+(j+1))=f ((i+1)+j)
  congr 1; omega

/-- The body sees the current index and the number of subsequent iterations. A body
which restores these two registers may change its framed state through the emitted word. -/
theorem exec_traverse {idx left : Fin (k+1)} (disjoint : idx≠left) (body : Program k L)
    (base : Word → Registers k) (f : ℕ → Word) (n K : ℕ)
    (each : ∀ i j out, i+j+1=n → ∃ t, t≤K ∧
      Exec body body.start (counters idx left i j (base out)) t
        (true,counters idx left i j (base ((f i).reverse++out)))) (out : Word) :
    ∃ t, t≤n*(K+6)+4 ∧ Exec (traverse idx left body) (traverse idx left body).start
      (counters idx left 0 n (base out)) t (true,counters idx left 0 n (base ((axis n f).reverse++out))) := by
  let p := stepBody idx left body
  have sweep (j i : ℕ) (acc : Word) (size : i+j=n) : ∃ t, t≤j*(K+4)+2 ∧
      Exec (loop p) p.start (counters idx left i j (base acc)) t
        (true,counters idx left n 0 (base ((segment f i j).reverse++acc))) := by
    induction j generalizing i acc with
    | zero =>
      have h := exec_loop_exit p (exec_seq_failure _ (seq body (push idx true)) (take_empty idx left (base acc) i))
      refine ⟨2,by simp,?_⟩
      rw [show n=i by omega]
      exact h
    | succ j ih =>
      obtain ⟨t,lim,run⟩ := each i j acc (by omega)
      let saved := base ((f i).reverse++acc)
      have advance := exec_push idx true (counters idx left i j saved)
      have ed : set (counters idx left i j saved) idx (true::counters idx left i j saved idx)=
          counters idx left (i+1) j saved := by
        rw [show counters idx left i j saved idx=List.replicate i true by simp [counters,disjoint]]
        rw [←List.replicate_succ,resetIdx disjoint]
      rw [ed] at advance
      have tick := exec_seq _ _ (take_more idx left (base acc) i j) (exec_seq _ _ run advance)
      obtain ⟨s,lim',done⟩ := ih (i+1) ((f i).reverse++acc) (by omega)
      have all := exec_loop_next p tick done
      refine ⟨2+(t+2)+s,?_,?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [segment_succ,List.reverse_append,List.append_assoc]
        exact all
  obtain ⟨t,lim,run⟩ := sweep n 0 out (by omega)
  have word : segment f 0 n=axis n f := by simp [segment]
  rw [word] at run
  let r := base ((axis n f).reverse++out)
  have restore := StackWords.exec_transfer idx left disjoint (counters idx left n 0 r)
  have curr : counters idx left n 0 r idx=List.replicate n true := by simp [counters,disjoint]
  have remn : counters idx left n 0 r left=[] := by simp [counters]
  rw [curr,remn,List.reverse_replicate,List.append_nil,List.length_replicate] at restore
  have er : set (set (counters idx left n 0 r) idx []) left (List.replicate n true)=counters idx left 0 n r := by
    rw [show ([] : Word)=List.replicate 0 true from rfl,resetIdx disjoint,resetLeft]
  rw [er] at restore
  have all := exec_seq _ _ run restore
  refine ⟨_,?_,all⟩
  rw [Nat.mul_add] at lim ⊢
  omega


end D5.S3.Geometry.AngularReadouts.KleinOctantAxisStack
