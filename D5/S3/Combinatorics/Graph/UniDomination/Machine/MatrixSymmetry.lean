/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/MatrixSymmetry
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Matrix Symmetry for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.MatrixDiagonal
import D5.S0.Computability.BinaryMachine.StackFrame

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace GraphDomination45946.MachineVerifier

open Complexity StackProgram
open Complexity.StackMachine (Registers)

private abbrev S := Registers 8

def compareHeads := peekCase (k := 8) 5 (stop 8 false)
  (expectHead (k := 8) 3 false) (expectHead (k := 8) 3 true)

def compareHeadsEncoding := Encoding.unit.sum (Encoding.unit.sum
  ((Encoding.fin 2).sum (Encoding.fin 2)))

private theorem exec_compareHeads (r : S) (b : Bool) (hb : (r 5).head? = some b) :
    Exec compareHeads compareHeads.start r 3 (decide ((r 3).head? = some b), r) := by
  cases hw : r 5 with
  | nil => simp [hw] at hb
  | cons a xs =>
    have hab : a = b := by simpa [hw] using hb
    subst a
    cases b
    · exact exec_peekCase_zero _ _ _ _ hw (exec_expectHead 3 false r)
    · exact exec_peekCase_one _ _ _ _ hw (exec_expectHead 3 true r)

def symmetryCell := seq compareHeads (seq (pop (k := 8) 3) (stride (k := 8) 5 2 6))
def symmetryCellEncoding := compareHeadsEncoding.sum (Encoding.bool.sum strideEncoding)

def symmetryRow := seq (StackWords.copy (k := 8) 4 5 6)
  (seq (StackWords.copy (k := 8) 2 8 6)
    (seq (whileCounter (k := 8) 8 symmetryCell) (pop (k := 8) 4)))

def symmetryRowEncoding := StackWords.copyMapEncoding.sum (StackWords.copyMapEncoding.sum
  ((Encoding.bool.sum symmetryCellEncoding).sum Encoding.bool))

def checkSymmetry := seq (StackWords.copy (k := 8) 0 3 6)
  (seq (StackWords.copy (k := 8) 0 4 6)
    (seq (StackWords.copy (k := 8) 2 7 6)
      (seq (whileCounter (k := 8) 7 symmetryRow) (StackWords.clear (k := 8) 4))))

def checkSymmetryEncoding := StackWords.copyMapEncoding.sum (StackWords.copyMapEncoding.sum
  (StackWords.copyMapEncoding.sum ((Encoding.bool.sum symmetryRowEncoding).sum Encoding.bool)))

private theorem exec_copyTo (r : S) (src dst : Fin 9) (hsd : src ≠ dst)
    (hsw : src ≠ 6) (hdw : dst ≠ 6) (hw : r 6 = []) (hd : r dst = []) :
    Exec (StackWords.copy (k := 8) src dst 6) (StackWords.copy (k := 8) src dst 6).start r
      (5*(r src).length+6) (true, StackMachine.set r dst (r src)) := by
  simpa [StackWords.copy, StackWords.copyMap, StackWords.clear, seq, hd] using
    StackWords.exec_copy src dst 6 hsd hsw hdw r hw

def symmetryBase (n : Nat) (data cert : Word) : S := StackFrame.extend (parsed n data cert) [] []

private def rowState (n : Nat) (data cert : Word) (i : Nat) : S :=
  StackMachine.set (StackMachine.set (StackMachine.set (symmetryBase n data cert)
    3 (data.drop (i*n))) 4 (data.drop i)) 7 (List.replicate (n-i) true)

private def cellState (n : Nat) (data : Word) (s : S) (i j : Nat) : S :=
  StackMachine.set (StackMachine.set (StackMachine.set s 3 (data.drop (i*n+j)))
    5 (data.drop (j*n+i))) 8 (List.replicate (n-j) true)

private theorem exec_symmetryCells {n : Nat} (bits : Fin (n*n) → Bool)
    (i : Fin n) (s : S) (hs₂ : s 2 = List.replicate n true) (hs₆ : s 6 = []) :
    ∃ t out, t ≤ n*(7*n+10)+2 ∧
      Exec (whileCounter (k := 8) 8 symmetryCell) (whileCounter (k := 8) 8 symmetryCell).start
        (cellState n (List.ofFn bits) s i.val 0) t
        (decide (∀ j : Fin n, bits (finProdFinEquiv (i,j)) = bits (finProdFinEquiv (j,i))), out) ∧
      ((∀ j : Fin n, bits (finProdFinEquiv (i,j)) = bits (finProdFinEquiv (j,i))) →
        out = cellState n (List.ofFn bits) s i.val n) := by
  let data := List.ofFn bits
  let state := cellState n data s i.val
  let good (j : Nat) : Prop := (data.drop (i.val*n+j)).head? = (data.drop (j*n+i.val)).head?
  have : DecidablePred good := fun j => by unfold good; infer_instance
  have hstep (j : Nat) (hj : j < n) :
      ∃ t out, t ≤ 7*n+9 ∧
        Exec symmetryCell symmetryCell.start
          (StackMachine.set (state j) 8 (List.replicate (n-(j+1)) true)) t
          (decide (good j), out) ∧ (good j → out = state (j+1)) := by
    let r := StackMachine.set (state j) 8 (List.replicate (n-(j+1)) true)
    let u := StackMachine.set r 3 (r 3).tail
    have h₅ : (r 5).head? = some (bits (finProdFinEquiv (⟨j,hj⟩,i))) := by
      change (data.drop (j*n+i.val)).head? = _
      exact headAt bits ⟨j,hj⟩ i
    have he := exec_compareHeads r _ h₅
    have hgood : ((r 3).head? = some (bits (finProdFinEquiv (⟨j,hj⟩,i)))) ↔ good j := by
      rw [← h₅]
      rfl
    simp only [hgood] at he
    by_cases hg : good j
    · have he' : Exec compareHeads compareHeads.start r 3 (true, r) := by simpa [hg] using he
      have hp : Exec (pop (k := 8) 3) (pop (k := 8) 3).start r 2 (true, u) := exec_pop _ _
      have hd := exec_stride (k := 8) 5 2 6 (by decide) (by decide) (by decide) n u
        (by simpa [u, r, state, cellState] using hs₂) (by simpa [u, r, state, cellState] using hs₆)
      have hout : StackMachine.set u 5 ((u 5).drop n) = state (j+1) := by
        funext a
        fin_cases a <;> simp [u, r, state, cellState, ← List.drop_one, Nat.add_mul,
          Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      rw [hout] at hd
      refine ⟨3 + (2 + (7*n+4)), _, by omega, ?_, by intro; rfl⟩
      simpa [symmetryCell, seq, hg] using exec_seq _ _ he' (exec_seq _ _ hp hd)
    · have he' : Exec compareHeads compareHeads.start r 3 (false, r) := by simpa [hg] using he
      have h := exec_seq_failure _ (seq (pop (k := 8) 3) (stride 5 2 6)) he'
      exact ⟨3, r, by omega, by simpa [symmetryCell, seq, hg] using h, by simp [hg]⟩
  obtain ⟨t, out, ht, he, ho⟩ :=
    exec_boundedFor 8 symmetryCell n (7*n+9) good state (by intro j _; simp [state, cellState]) hstep
  have hgood : (∀ j : Fin n, good j.val) ↔
      ∀ j : Fin n, bits (finProdFinEquiv (i,j)) = bits (finProdFinEquiv (j,i)) := by
    simp only [good, data, headAt, Option.some.injEq]
  change t ≤ n*(7*n+10)+2 at ht
  exact ⟨t, out, ht, by simpa only [hgood] using he, fun h => ho (hgood.mpr h)⟩

def symmetryRowBound (n : Nat) := 5*(n*n)+5*n+12+(n*(7*n+10)+2)+2
def symmetryBound (n : Nat) := 10*(n*n)+5*n+18+(n*(symmetryRowBound n+1)+2)+(n*n+2)

private theorem exec_symmetryRow {n : Nat} (bits : Fin (n*n) → Bool) (cert : Word) (i : Fin n) :
    ∃ t out, t ≤ symmetryRowBound n ∧
      Exec symmetryRow symmetryRow.start
        (StackMachine.set (rowState n (List.ofFn bits) cert i.val)
          7 (List.replicate (n-(i.val+1)) true)) t
        (decide (∀ j : Fin n, bits (finProdFinEquiv (i,j)) = bits (finProdFinEquiv (j,i))), out) ∧
      ((∀ j : Fin n, bits (finProdFinEquiv (i,j)) = bits (finProdFinEquiv (j,i))) →
        out = rowState n (List.ofFn bits) cert (i.val+1)) := by
  let data := List.ofFn bits
  let r := StackMachine.set (rowState n data cert i.val) 7 (List.replicate (n-(i.val+1)) true)
  let s := StackMachine.set r 5 (r 4)
  let good := ∀ j : Fin n, bits (finProdFinEquiv (i,j)) = bits (finProdFinEquiv (j,i))
  have hcopy := exec_copyTo r 4 5 (by decide) (by decide) (by decide) rfl rfl
  have hcount := exec_copyTo s 2 8 (by decide) (by decide) (by decide) rfl rfl
  have hs : StackMachine.set s 8 (s 2) = cellState n data r i.val 0 := by
    funext j
    fin_cases j <;> simp [s, r, rowState, cellState]
    rfl
  have hs₂ : s 2 = List.replicate n true := rfl
  rw [hs, hs₂, List.length_replicate] at hcount
  have hlen : (r 4).length ≤ n*n := by
    change (data.drop i.val).length ≤ _
    simp [data]
  obtain ⟨t, out, ht, he, ho⟩ := exec_symmetryCells bits i r rfl rfl
  by_cases hg : good
  · have he' : Exec (whileCounter (k := 8) 8 symmetryCell) (whileCounter (k := 8) 8 symmetryCell).start
        (cellState n data r i.val 0) t (true, cellState n data r i.val n) := by
      simpa [good, hg, ho hg] using he
    have hp := exec_pop (k := 8) 4 (cellState n data r i.val n)
    have hf : StackMachine.set (cellState n data r i.val n) 4
        ((cellState n data r i.val n) 4).tail = rowState n data cert (i.val+1) := by
      have hdrop : data.drop (n*n+i.val) = [] := List.drop_eq_nil_of_le
        (by simp [data, Nat.le_add_right])
      funext j
      fin_cases j <;> simp [cellState, r, rowState, ← List.drop_one, Nat.add_mul, hdrop]
      all_goals rfl
    rw [hf] at hp
    have h := exec_seq _ _ hcopy (exec_seq _ _ hcount (exec_seq _ _ he' hp))
    refine ⟨(5*(r 4).length+6) + ((5*n+6) + (t+2)), _, by unfold symmetryRowBound; omega, ?_, by intro; rfl⟩
    simpa [symmetryRow, seq, good, hg, pop] using h
  · have he' : Exec (whileCounter (k := 8) 8 symmetryCell) (whileCounter (k := 8) 8 symmetryCell).start
        (cellState n data r i.val 0) t (false, out) := by simpa [good, hg] using he
    have h := exec_seq _ _ hcopy (exec_seq _ _ hcount (exec_seq_failure _ (pop (k := 8) 4) he'))
    refine ⟨(5*(r 4).length+6) + ((5*n+6) + t), out, by unfold symmetryRowBound; omega, ?_, by simp [good, hg]⟩
    simpa [symmetryRow, seq, good, hg] using h

theorem exec_checkSymmetry {n : Nat} (bits : Fin (n*n) → Bool) (cert : Word) :
    ∃ t out, t ≤ symmetryBound n ∧
      Exec checkSymmetry checkSymmetry.start (symmetryBase n (List.ofFn bits) cert) t
        (decide (∀ i j : Fin n, bits (finProdFinEquiv (i,j)) = bits (finProdFinEquiv (j,i))), out) ∧
      ((∀ i j : Fin n, bits (finProdFinEquiv (i,j)) = bits (finProdFinEquiv (j,i))) →
        out = symmetryBase n (List.ofFn bits) cert) := by
  let data := List.ofFn bits
  let r := symmetryBase n data cert
  let s := StackMachine.set r 3 data
  let u := StackMachine.set s 4 data
  let good (i : Nat) : Prop := if hi : i < n then
    ∀ j : Fin n, bits (finProdFinEquiv (⟨i,hi⟩,j)) = bits (finProdFinEquiv (j,⟨i,hi⟩))
    else True
  have : DecidablePred good := fun i => by unfold good; infer_instance
  obtain ⟨v, out, hv, he, ho⟩ := exec_boundedFor 7 symmetryRow n (symmetryRowBound n) good
    (rowState n data cert) (by intro i _; simp [rowState]) (by
      intro i hi
      simpa [good, hi] using exec_symmetryRow bits cert ⟨i, hi⟩)
  have hcopy := exec_copyTo r 0 3 (by decide) (by decide) (by decide) rfl rfl
  have hanchor := exec_copyTo s 0 4 (by decide) (by decide) (by decide) rfl rfl
  have hcount := exec_copyTo u 2 7 (by decide) (by decide) (by decide) rfl rfl
  change Exec _ _ r (5*data.length+6) (true, s) at hcopy
  change Exec _ _ s (5*data.length+6) (true, u) at hanchor
  have hinit : StackMachine.set u 7 (u 2) = rowState n data cert 0  := by
    simp [rowState, u, s, r]
    rfl
  have hu₂ : u 2 = List.replicate n true := rfl
  rw [hinit, hu₂, List.length_replicate] at hcount
  have hgood : (∀ i : Fin n, good i.val) ↔
      ∀ i j : Fin n, bits (finProdFinEquiv (i,j)) = bits (finProdFinEquiv (j,i)) := by
    simp [good, Fin.isLt]
  simp only [hgood] at he
  let ok := ∀ i j : Fin n, bits (finProdFinEquiv (i,j)) = bits (finProdFinEquiv (j,i))
  have hlen : data.length = n*n := by simp [data]
  by_cases hg : ok
  · have he' : Exec (whileCounter (k := 8) 7 symmetryRow) (whileCounter (k := 8) 7 symmetryRow).start
        (rowState n data cert 0) v (true, rowState n data cert n) := by
      simpa [ok, hg, ho (hgood.mpr hg)] using he
    let last := rowState n data cert n
    have hclear := StackWords.exec_clear (k := 8) 4 last
    have hend : StackMachine.set last 4 [] = r := by
      have hdrop : data.drop (n*n) = [] := List.drop_eq_nil_of_le (by omega)
      funext j
      fin_cases j <;> simp [last, rowState, r, hdrop]
      all_goals rfl
    have hcap : (last 4).length ≤ n*n := by simp [last, rowState, hlen]
    rw [hend] at hclear
    have h := exec_seq _ _ hcopy (exec_seq _ _ hanchor
      (exec_seq _ _ hcount (exec_seq _ _ he' hclear)))
    refine ⟨(5*data.length+6)+((5*data.length+6)+((5*n+6)+(v+((last 4).length+2)))), r,
      by unfold symmetryBound; omega, ?_, by intro; rfl⟩
    simpa [checkSymmetry, seq, ok, hg, StackWords.clear] using h
  · have he' : Exec (whileCounter (k := 8) 7 symmetryRow) (whileCounter (k := 8) 7 symmetryRow).start
        (rowState n data cert 0) v (false, out) := by simpa [ok, hg] using he
    have h := exec_seq _ _ hcopy (exec_seq _ _ hanchor
      (exec_seq _ _ hcount (exec_seq_failure _ (StackWords.clear (k := 8) 4) he')))
    refine ⟨(5*data.length+6)+((5*data.length+6)+((5*n+6)+v)), out,
      by unfold symmetryBound; omega, ?_, by simp [ok, hg]⟩
    simpa [checkSymmetry, seq, ok, hg] using h

end GraphDomination45946.MachineVerifier
