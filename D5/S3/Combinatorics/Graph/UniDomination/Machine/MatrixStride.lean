/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/MatrixStride
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Matrix Stride for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.MatrixParser

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace GraphDomination45946.MachineVerifier

open Complexity StackProgram
open Complexity.StackMachine (Registers branch)

theorem exec_boundedFor {k : Nat} {L : Type} (counter : Fin (k+1)) (body : Program k L)
    (count cost : Nat) (good : Nat → Prop) [DecidablePred good] (state : Nat → Registers k)
    (hc : ∀ i ≤ count, state i counter = List.replicate (count-i) true)
    (hb : ∀ i < count, ∃ t out, t ≤ cost ∧
      Exec body body.start (StackMachine.set (state i) counter
        (List.replicate (count-(i+1)) true)) t (decide (good i), out) ∧
      (good i → out = state (i+1))) :
    ∃ t out, t ≤ count * (cost+1) + 2 ∧
      Exec (whileCounter counter body) (whileCounter counter body).start (state 0) t
        (decide (∀ i : Fin count, good i.val), out) ∧
      ((∀ i : Fin count, good i.val) → out = state count) := by
  have go (remaining : Nat) (hle : remaining ≤ count) :
      ∃ t out, t ≤ remaining * (cost+1) + 2 ∧
        Exec (whileCounter counter body) (whileCounter counter body).start
          (state (count-remaining)) t
          (decide (∀ i : Fin count, count-remaining ≤ i.val → good i.val), out) ∧
        ((∀ i : Fin count, count-remaining ≤ i.val → good i.val) → out = state count) := by
    induction remaining with
    | zero =>
      have h : ∀ i : Fin count, count ≤ i.val → good i.val := by
        intro i hi
        exact (Nat.not_le_of_lt i.isLt hi).elim
      refine ⟨2, state count, by simp, ?_, by simp⟩
      simpa [whileCounter, h] using exec_whileCounter_done counter body (state count) (by simp [hc])
    | succ remaining ih =>
      let i := count - (remaining + 1)
      have hi : i < count := by omega
      have hinext : count - remaining = i + 1 := by omega
      have hcounter : state i counter = true :: List.replicate (count-(i+1)) true := by
        have hsub : count-i = (count-(i+1))+1 := by omega
        rw [hc i hi.le, hsub, List.replicate_succ]
      obtain ⟨u, mid, hu, he, hout⟩ := hb i hi
      by_cases hg : good i
      · rw [hout hg] at he
        have he' : Exec body body.start (StackMachine.set (state i) counter
            (List.replicate (count-(i+1)) true)) u (true, state (i+1)) := by simpa [hg] using he
        obtain ⟨v, out, hv, hr, hresult⟩ := ih (by omega)
        rw [hinext] at hr hresult
        have hgood : (∀ j : Fin count, i ≤ j.val → good j.val) ↔
            (∀ j : Fin count, i+1 ≤ j.val → good j.val) := by
          constructor
          · intro h j hj; exact h j (by omega)
          · intro h j hj
            by_cases hji : j.val = i
            · simpa [hji] using hg
            · exact h j (by omega)
        have hh := exec_whileCounter_next counter body hcounter he' hr
        refine ⟨u+v+1, out, ?_, ?_, fun h => hresult (hgood.mp h)⟩
        · rw [Nat.succ_mul]; omega
        · simpa only [← hgood, whileCounter] using hh
      · have hf : ¬ (∀ j : Fin count, i ≤ j.val → good j.val) :=
          fun h => hg (h ⟨i, hi⟩ (Nat.le_refl _))
        have he' : Exec body body.start (StackMachine.set (state i) counter
            (List.replicate (count-(i+1)) true)) u (false, mid) := by simpa [hg] using he
        have h := exec_whileCounter_failure counter body hcounter he'
        refine ⟨u+1, mid, ?_, ?_, fun hv => (hf hv).elim⟩
        · rw [Nat.succ_mul]; omega
        · dsimp [i] at hf
          simpa only [hf, decide_false, whileCounter, i] using h
  simpa using go count (Nat.le_refl count)

def strideBody {k : Nat} (dst work : Fin (k+1)) :=
  seq (push work true) (pop dst)

def stride {k : Nat} (dst counter work : Fin (k+1)) :=
  seq (whileCounter counter (strideBody dst work)) (StackWords.transfer work counter)

def strideEncoding := (Encoding.bool.sum (Encoding.bool.sum Encoding.bool)).sum (Encoding.fin 3)

private theorem exec_strideLoop {k : Nat} (dst counter work : Fin (k+1))
    (hdc : dst ≠ counter) (hdw : dst ≠ work) (hcw : counter ≠ work)
    (n : Nat) (r : Registers k) (hn : r counter = List.replicate n true) :
    Exec (whileCounter counter (strideBody dst work))
      (whileCounter counter (strideBody dst work)).start r (5*n+2)
      (true, StackMachine.set (StackMachine.set (StackMachine.set r counter []) dst ((r dst).drop n))
        work (List.replicate n true ++ r work)) := by
  induction n generalizing r with
  | zero =>
    have ha : StackMachine.set r counter [] = r := by
      rw [show [] = r counter from hn.symm, StackWords.set_unchanged]
    simp [ha]
    exact exec_whileCounter_done counter _ r (by simpa using hn)
  | succ n ih =>
    let s := StackMachine.set r counter (List.replicate n true)
    let u := StackMachine.set s work (true :: s work)
    let v := StackMachine.set u dst (u dst).tail
    have hpush : Exec (push work true) (push work true).start s 2 (true, u) := exec_push _ _ _
    have hpop : Exec (pop dst) (pop dst).start u 2 (true, v) := exec_pop _ _
    have hb : Exec (strideBody dst work) (strideBody dst work).start s 4 (true, v) :=
      exec_seq _ _ hpush hpop
    have hv : v counter = List.replicate n true := by simp [v, u, s, hdc.symm, hcw]
    have hh := exec_whileCounter_next counter (strideBody dst work)
      (by simpa [List.replicate_succ] using hn) hb (ih v hv)
    have htail : ((r dst).tail).drop n = (r dst).drop (n+1) := by
      cases r dst <;> simp
    have hout :
        StackMachine.set (StackMachine.set (StackMachine.set v counter []) dst ((v dst).drop n))
          work (List.replicate n true ++ v work) =
        StackMachine.set (StackMachine.set (StackMachine.set r counter []) dst ((r dst).drop (n+1)))
          work (List.replicate (n+1) true ++ r work) := by
      funext j
      by_cases h₁ : j = work
      · subst j
        simp [v, u, s, hdw.symm, hcw.symm]
        calc
          _ = (List.replicate n true ++ List.replicate 1 true) ++ r work := by
            simp [List.append_assoc]
          _ = _ := by rw [List.replicate_append_replicate]
      · by_cases h₂ : j = dst
        · subst j
          simp [v, u, s, h₁, hdc, hdw, htail]
        · by_cases h₃ : j = counter
          · subst j; simp [h₁, h₂]
          · simp [v, u, s, h₁, h₂, h₃]
    rw [hout] at hh
    have hcost : 4 + (5*n+2) + 1 = 5*(n+1)+2 := by omega
    rwa [hcost] at hh

theorem exec_stride {k : Nat} (dst counter work : Fin (k+1))
    (hdc : dst ≠ counter) (hdw : dst ≠ work) (hcw : counter ≠ work)
    (n : Nat) (r : Registers k) (hn : r counter = List.replicate n true) (hw : r work = []) :
    Exec (stride dst counter work) (stride dst counter work).start r (7*n+4)
      (true, StackMachine.set r dst ((r dst).drop n)) := by
  let s := StackMachine.set (StackMachine.set (StackMachine.set r counter []) dst ((r dst).drop n))
        work (List.replicate n true ++ r work)
  have hloop := exec_strideLoop dst counter work hdc hdw hcw n r hn
  have hcopy := StackWords.exec_transfer work counter hcw.symm s
  have hwork : s work = List.replicate n true := by simp [s, hw]
  have hcnt : s counter = [] := by simp [s, hdc.symm, hcw]
  have hf : StackMachine.set (StackMachine.set s work []) counter ((s work).reverse ++ s counter) =
      StackMachine.set r dst ((r dst).drop n) := by
    rw [hwork, hcnt, List.reverse_replicate, List.append_nil, ← hn]
    funext j
    by_cases h₁ : j = counter
    · subst j; simp [hdc.symm]
    · by_cases h₂ : j = work
      · subst j; simp [hw, h₁, hdw.symm]
      · by_cases h₃ : j = dst
        · subst j; simp [h₁, h₂, s]
        · simp [s, h₁, h₂, h₃]
  rw [hf, hwork, List.length_replicate] at hcopy
  have h := exec_seq _ _ hloop hcopy
  have hcost : 5*n+2 + (2*n+2) = 7*n+4 := by omega
  rwa [hcost] at h

/-- Inspect the head, rejecting both an empty stack and an unequal bit. -/
def expectHead {k : Nat} (j : Fin (k+1)) (b : Bool) : Program k (Fin 3) where
  start := 0
  code q := if q = 0 then .peek j 1 (if b then 1 else 2) (if b then 2 else 1)
    else .halt (q = 2)

theorem exec_expectHead {k : Nat} (j : Fin (k+1)) (b : Bool) (r : Registers k) :
    Exec (expectHead j b) (expectHead j b).start r 2
      (decide ((r j).head? = some b), r) := by
  cases h : r j with
  | nil =>
    exact .next (q' := 1) (by simp [expectHead, StackProgram.step, h, branch]) (.halt rfl)
  | cons a xs =>
    cases a <;> cases b
    all_goals
      first
      | exact .next (q' := 2) (r' := r) (by simp [expectHead, StackProgram.step, h, branch]) (.halt rfl)
      | exact .next (q' := 1) (r' := r) (by simp [expectHead, StackProgram.step, h, branch]) (.halt rfl)

end GraphDomination45946.MachineVerifier
