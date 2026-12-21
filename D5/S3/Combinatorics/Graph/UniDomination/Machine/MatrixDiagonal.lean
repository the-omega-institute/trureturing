/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/MatrixDiagonal
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Matrix Diagonal for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.ValidGraphVerifier
import D5.S3.Combinatorics.Graph.UniDomination.Machine.MatrixStride

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace GraphDomination45946.MachineVerifier

open Complexity StackProgram

theorem headAt {n : Nat} (bits : Fin (n*n) → Bool) (i j : Fin n) :
    ((List.ofFn bits).drop (i.val * n + j.val)).head? =
      some (bits (finProdFinEquiv (i,j))) := by
  rw [List.head?_drop]
  have hlt : i.val * n + j.val < (List.ofFn bits).length := by
    have h := (finProdFinEquiv (i,j)).isLt
    simpa [finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using h
  rw [List.getElem?_eq_getElem hlt, List.getElem_ofFn]
  congr 2
  apply Fin.ext
  simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

def diagonalBody :=
  seq (expectHead (k := 6) 3 false) (seq (pop (k := 6) 3) (stride (k := 6) 3 2 6))

def diagonalBodyEncoding := (Encoding.fin 2).sum (Encoding.bool.sum strideEncoding)

def checkDiagonal :=
  seq (StackWords.copy (k := 6) 0 3 6)
    (seq (StackWords.copy (k := 6) 2 4 6) (whileCounter (k := 6) 4 diagonalBody))

def checkDiagonalEncoding :=
  StackWords.copyMapEncoding.sum (StackWords.copyMapEncoding.sum
    (Encoding.bool.sum diagonalBodyEncoding))

def diagonalBound (n : Nat) := 5*(n*n) + 5*n + 12 + (n*(7*n+9)+2)

theorem diagonalBound_polynomial : PolynomialBound diagonalBound :=
  ((((PolynomialBound.constant 5).mul (PolynomialBound.identity.mul PolynomialBound.identity)).add
    ((PolynomialBound.constant 5).mul PolynomialBound.identity)).add
    (PolynomialBound.constant 12)).add
    ((PolynomialBound.identity.mul (((PolynomialBound.constant 7).mul PolynomialBound.identity).add
      (PolynomialBound.constant 9))).add (PolynomialBound.constant 2))

theorem exec_checkDiagonal {n : Nat} (bits : Fin (n*n) → Bool) (cert : Word) :
    ∃ t out, t ≤ diagonalBound n ∧
      Exec checkDiagonal checkDiagonal.start (parsed n (List.ofFn bits) cert) t
        (decide (∀ i : Fin n, bits (finProdFinEquiv (i,i)) = false), out) ∧
      ((∀ i : Fin n, bits (finProdFinEquiv (i,i)) = false) → out = parsed n (List.ofFn bits) cert) := by
  let data := List.ofFn bits
  let r := parsed n data cert
  let state (i : Nat) := StackMachine.set (StackMachine.set r 3 (data.drop (i*n+i)))
      4 (List.replicate (n-i) true)
  let good (i : Nat) : Prop := (data.drop (i*n+i)).head? = some false
  have : DecidablePred good := fun i => by unfold good; infer_instance
  have hstep (i : Nat) (hi : i < n) :
      ∃ t out, t ≤ 7*n+8 ∧
        Exec diagonalBody diagonalBody.start
          (StackMachine.set (state i) 4 (List.replicate (n-(i+1)) true)) t
          (decide (good i), out) ∧ (good i → out = state (i+1)) := by
    let s := StackMachine.set (state i) 4 (List.replicate (n-(i+1)) true)
    let u := StackMachine.set s 3 (s 3).tail
    have hh := exec_expectHead (k := 6) 3 false s
    have hs : (s 3).head? = (data.drop (i*n+i)).head? := by simp [s, state]
    rw [hs] at hh
    by_cases hg : good i
    · have hh' : Exec (expectHead (k := 6) 3 false) (expectHead (k := 6) 3 false).start s 2
          (true, s) := by
        dsimp [good] at hg
        simpa only [hg, decide_true] using hh
      have hd := exec_stride (k := 6) 3 2 6 (by decide) (by decide) (by decide) n u
        (by simp [u, s, state, r]) (by rfl)
      have hstate : StackMachine.set u 3 ((u 3).drop n) = state (i+1) := by
        funext j
        fin_cases j <;> simp [u, s, state, ← List.drop_one, Nat.add_mul, Nat.add_assoc,
          Nat.add_left_comm, Nat.add_comm]
      rw [hstate] at hd
      have hp : Exec (pop (k := 6) 3) (pop (k := 6) 3).start s 2 (true, u) :=
        exec_pop _ _
      refine ⟨2 + (2 + (7*n+4)), _, by omega, ?_, by intro; rfl⟩
      simpa [diagonalBody, seq, hg] using exec_seq _ _ hh' (exec_seq _ _ hp hd)
    · have hh' : Exec (expectHead (k := 6) 3 false) (expectHead (k := 6) 3 false).start s 2
          (false, s) := by
        dsimp [good] at hg
        simpa only [hg, decide_false] using hh
      have h := exec_seq_failure _ (seq (pop (k := 6) 3) (stride 3 2 6)) hh'
      exact ⟨2, s, by omega, by simpa [diagonalBody, seq, hg] using h, by simp [hg]⟩
  obtain ⟨t, out, ht, he, ho⟩ :=
    exec_boundedFor 4 diagonalBody n (7*n+8) good state (by intro i _; simp [state]) hstep
  have hdgood : (∀ i : Fin n, good i.val) ↔ ∀ i : Fin n, bits (finProdFinEquiv (i,i)) = false := by
    simp only [good, data, headAt, Option.some.injEq]
  have hdend : state n = r := by
    have hdrop : data.drop (n*n+n) = [] := List.drop_eq_nil_of_le
      (by rw [show data.length = n*n by simp [data]]; omega)
    simp only [state, hdrop, Nat.sub_self, List.replicate_zero]
    funext j
    fin_cases j <;> rfl
  let s := StackMachine.set r 3 data
  have hcopy : Exec (StackWords.copy (k := 6) 0 3 6) (StackWords.copy (k := 6) 0 3 6).start
      r (5*(n*n)+6) (true, s) := by
    have hr₃ : r 3 = [] := rfl
    have hdata : r 0 = data := rfl
    simpa [StackWords.copy, StackWords.copyMap, StackWords.clear, seq, hr₃, hdata, data, s] using
      StackWords.exec_copy (k := 6) 0 3 6 (by decide) (by decide) (by decide) r rfl
  have hcount : Exec (StackWords.copy (k := 6) 2 4 6) (StackWords.copy (k := 6) 2 4 6).start
      s (5*n+6) (true, state 0) := by
    have hs₂ : s 2 = List.replicate n true := rfl
    have hs₄ : s 4 = [] := rfl
    have hh := StackWords.exec_copy (k := 6) 2 4 6 (by decide) (by decide) (by decide) s rfl
    rw [hs₂, hs₄, List.length_replicate] at hh
    simpa [StackWords.copy, StackWords.copyMap, StackWords.clear, seq, s, state] using hh
  have h := exec_seq _ _ hcopy (exec_seq _ _ hcount he)
  change t ≤ n*(7*n+9)+2 at ht
  exact ⟨(5*(n*n)+6) + ((5*n+6) + t), out, by unfold diagonalBound; omega,
    by simpa only [checkDiagonal, seq, hdgood] using h,
    fun hd => (ho (hdgood.mpr hd)).trans hdend⟩

end GraphDomination45946.MachineVerifier
