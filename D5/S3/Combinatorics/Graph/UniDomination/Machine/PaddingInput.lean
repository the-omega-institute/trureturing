/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingInput
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Input for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.MachineVerifier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace GraphDomination45946.MachinePadding

open Complexity StackProgram MachineVerifier
open Complexity.StackMachine (Registers set)

def rawShape := seq readHeader checkMatrix
def rawShapeEncoding := StackParse.readUnaryEncoding.sum checkMatrixEncoding

def rawLayout (word : Word) : Option (Nat × Word) := do
  let (m, data) ← readOrder word
  if data.length = m*m then some (m,data) else none

theorem exec_rawShape (word : Word) :
    ∃ t out, t ≤ parserBound word.length ∧
      Exec rawShape rawShape.start (StackPair.unpacked word []) t ((rawLayout word).isSome, out) ∧
      ∀ m data, rawLayout word = some (m,data) → out = parsed m data [] := by
  let r := StackPair.unpacked word []
  have h₀ : r 0 = word := rfl
  have h₂ : r 2 = [] := rfl
  obtain ⟨t, ht, he⟩ := StackParse.readUnary_runs (k := 6) 0 2 (by decide) r
  have ht' : t ≤ 2 * word.length + 4 := by simpa [h₀, h₂] using ht
  cases hp : readOrder word with
  | none =>
    have he' : Exec readHeader readHeader.start r t
        (false, set (set r 0 []) 2 (List.replicate word.length true)) := by
      simpa [readHeader, StackParse.readUnaryResult, h₀, readNat_eq_readOrder, hp] using he
    refine ⟨t, set (set r 0 []) 2 (List.replicate word.length true), ?_, ?_,
      by simp [rawLayout, hp]⟩
    · unfold parserBound
      nlinarith
    · simpa [rawShape, seq, rawLayout, hp] using exec_seq_failure readHeader checkMatrix he'
  | some entry =>
    obtain ⟨m,data⟩ := entry
    have hstate : set (set r 0 data) 2 (List.replicate m true) = parsed m data [] := by
      funext j
      fin_cases j <;> rfl
    have he' : Exec readHeader readHeader.start r t (true, parsed m data []) := by
      simpa [readHeader, StackParse.readUnaryResult, h₀, readNat_eq_readOrder, hp, hstate] using he
    obtain ⟨u, out, hu, hcheck, hout⟩ := exec_checkMatrix m data []
    have hl := congrArg List.length (readOrder_spec hp)
    simp only [List.length_append, List.length_replicate, List.length_cons] at hl
    have hm : m ≤ word.length := by omega
    have hmul := Nat.mul_le_mul hm (show 11*m+9 ≤ 11*word.length+9 by omega)
    refine ⟨t+u, out, ?_, ?_, ?_⟩
    · unfold parserBound
      nlinarith
    · by_cases hsize : data.length = m*m <;>
        simpa [rawShape, rawLayout, hp, hsize, seq] using exec_seq readHeader checkMatrix he' hcheck
    · intro n matrix hlayout
      by_cases hsize : data.length = m*m
      · have ⟨h₁,h₂⟩ : m = n ∧ data = matrix := by simpa [rawLayout, hp, hsize] using hlayout
        subst n matrix
        exact hout hsize
      · simp [rawLayout, hp, hsize] at hlayout

def validatedInput := seq (StackFrame.lift StackFrame.includeRegister rawShape) validation
def validatedInputEncoding := rawShapeEncoding.sum validationEncoding

private theorem initial_eq (word : Word) :
    StackFrame.extend (StackPair.unpacked word []) [] [] =
      (fun j : Fin 9 => if j = 0 then word else []) := by
  funext j
  fin_cases j <;> rfl

theorem exec_validatedInput :
    ∃ bound : Nat → Nat, PolynomialBound bound ∧
      ∀ word : Word, ∃ t out, t ≤ bound word.length ∧
        Exec validatedInput validatedInput.start (fun j => if j = 0 then word else []) t
          ((AdjacencyMatrix.decode word).isSome, out) ∧
        ∀ m (A : AdjacencyMatrix m), AdjacencyMatrix.decode word = some ⟨m,A⟩ →
          out = symmetryBase m (List.ofFn A.bits) [] := by
  obtain ⟨c,e,hce⟩ := diagonalBound_polynomial.add symmetryBound_polynomial
  refine ⟨_, parserBound_polynomial.add (PolynomialBound.power c e), ?_⟩
  intro word
  obtain ⟨t,out,ht,he,ho⟩ := exec_rawShape word
  cases hp : readOrder word with
  | none =>
    have hr : Exec rawShape rawShape.start (StackPair.unpacked word []) t (false, out) := by
      simpa [rawLayout, hp] using he
    refine ⟨t, StackFrame.extend out [] [], by omega, ?_, ?_⟩
    · have hh := exec_seq_failure _ validation (StackFrame.exec_extend _ hr [] [])
      rw [initial_eq] at hh
      have hdec : AdjacencyMatrix.decode word = none := by simp [AdjacencyMatrix.decode, hp]
      rw [hdec]
      exact hh
    · simp [AdjacencyMatrix.decode, hp]
  | some entry =>
    obtain ⟨m,data⟩ := entry
    by_cases hsize : data.length = m*m
    · have hlay : rawLayout word = some (m,data) := by simp [rawLayout, hp, hsize]
      have hr : Exec rawShape rawShape.start (StackPair.unpacked word []) t
          (true, parsed m data []) := by simpa [hlay, ho m data hlay] using he
      obtain ⟨u, result, hu, hv, hvo⟩ := exec_validation m data [] hsize
      have hh := exec_seq _ validation (StackFrame.exec_extend _ hr [] []) hv
      rw [initial_eq] at hh
      have hl := congrArg List.length (readOrder_spec hp)
      simp only [List.length_append, List.length_replicate, List.length_cons] at hl
      have hm : m ≤ word.length := by omega
      have hbound := hu.trans ((hce m).trans (powerBound_mono c e hm))
      let bits := matrixBits m data hsize
      have hdec : AdjacencyMatrix.decode word =
          if hv : MatrixValid m bits then some ⟨m, ⟨bits,hv⟩⟩ else none := by
        unfold AdjacencyMatrix.decode
        rw [hp]
        change (if h : data.length = m*m then _ else _) = _
        simp only [hsize, dite_true]
        rfl
      refine ⟨t+u, result, by omega, ?_, ?_⟩
      · rw [hdec]
        by_cases valid : MatrixValid m bits
        · simp only [valid, dite_true, Option.isSome_some]
          have hd : decide (MatrixValid m (matrixBits m data hsize)) = true := decide_eq_true valid
          rw [hd] at hh
          exact hh
        · simp only [valid, dite_false, Option.isSome_none]
          have hd : decide (MatrixValid m (matrixBits m data hsize)) = false := decide_eq_false valid
          rw [hd] at hh
          exact hh
      · intro n A ha
        rw [hdec] at ha
        by_cases valid : MatrixValid m bits
        · simp only [valid, dite_true] at ha
          have hA : (⟨m, ⟨bits,valid⟩⟩ : Σ n, AdjacencyMatrix n) = ⟨n,A⟩ :=
            Option.some.inj ha
          cases hA
          rw [hvo valid, ofFn_matrixBits]
        · simp [valid] at ha
    · have hr : Exec rawShape rawShape.start (StackPair.unpacked word []) t (false, out) := by
        simpa [rawLayout, hp, hsize] using he
      refine ⟨t, StackFrame.extend out [] [], by omega, ?_, ?_⟩
      · have hh := exec_seq_failure _ validation (StackFrame.exec_extend _ hr [] [])
        rw [initial_eq] at hh
        have hdec : AdjacencyMatrix.decode word = none := by
          simp [AdjacencyMatrix.decode, hp, hsize]
        rw [hdec]
        exact hh
      · simp [AdjacencyMatrix.decode, hp, hsize]

def restoreHeader :=
  seq (push (k := 8) 0 false) (StackWords.transfer 2 0)

def outputEmpty := StackWords.clear (k := 8) 0

def screen := StackControl.choose validatedInput
  (StackControl.widenLeft (B := Bool) restoreHeader)
  (StackControl.widenRight (A := Sum Bool (Fin 4)) outputEmpty)

def screenEncoding := StackControl.chooseEncoding validatedInputEncoding
  ((Encoding.bool.sum (Encoding.fin 3)).sum Encoding.bool)

def screenWord (word : Word) : Word :=
  if (AdjacencyMatrix.decode word).isSome then word else []

private theorem exec_restoreHeader (m : Nat) (data : Word) :
    ∃ out, Exec restoreHeader restoreHeader.start (symmetryBase m data []) (2*m+4) (true,out) ∧
      out 0 = List.replicate m true ++ false :: data := by
  let r := symmetryBase m data []
  let s := set r 0 (false :: data)
  have hx : Exec (push 0 false) false r 2 (true,s) := exec_push _ _ _
  have hy := StackWords.exec_transfer (k := 8) 2 0 (by decide) s
  have h₂ : s 2 = List.replicate m true := rfl
  rw [h₂, List.length_replicate] at hy
  have h := exec_seq _ _ hx hy
  have htime : 2 + (2*m+2) = 2*m+4 := by omega
  rw [htime] at h
  refine ⟨_, h, ?_⟩
  have h₀ : s 0 = false :: data := rfl
  simp [h₀, List.reverse_replicate]

theorem screenWord_polyTime : PolyTime screenWord := by
  obtain ⟨bound, hpoly, hex⟩ := exec_validatedInput
  let finalBound := fun n => 3*bound n + 3*n + 5
  have hfinal : PolynomialBound finalBound :=
    ((((PolynomialBound.constant 3).mul hpoly).add
      ((PolynomialBound.constant 3).mul PolynomialBound.identity)).add
      (PolynomialBound.constant 5))
  apply StackCompile.polyTime_of_stack (compile screen screenEncoding) finalBound hfinal
  intro word
  obtain ⟨t,out,ht,he,ho⟩ := hex word
  cases hp : AdjacencyMatrix.decode word with
  | none =>
    have hv : Exec validatedInput validatedInput.start (fun j => if j = 0 then word else []) t
        (false,out) := by simpa [hp] using he
    have hx := StackWords.exec_clear 0 out
    have hm := StackControl.exec_widenRight (A := Sum Bool (Fin 4)) outputEmpty hx
    have h := StackControl.exec_choose _ (StackControl.widenLeft (B := Bool) restoreHeader)
      (StackControl.widenRight (A := Sum Bool (Fin 4)) outputEmpty) hv hm
    have hl : (out 0).length ≤ word.length + t := by
      have hs := compile_exec validatedInputEncoding hv
      exact StackMachine.runInput_length_le _ _ word _ hs 0
    exact ⟨_, _, by dsimp [finalBound]; omega, compile_exec screenEncoding h, by simp [screenWord,hp]⟩
  | some entry =>
    obtain ⟨m,A⟩ := entry
    have hv : Exec validatedInput validatedInput.start (fun j => if j = 0 then word else []) t
        (true,symmetryBase m (List.ofFn A.bits) []) := by simpa [hp, ho m A hp] using he
    obtain ⟨result,hx,hout⟩ := exec_restoreHeader m (List.ofFn A.bits)
    have hm := StackControl.exec_widenLeft (B := Bool) restoreHeader hx
    have h := StackControl.exec_choose _ (StackControl.widenLeft (B := Bool) restoreHeader)
      (StackControl.widenRight (A := Sum Bool (Fin 4)) outputEmpty) hv hm
    have hw := AdjacencyMatrix.encode_of_decode hp
    have hl := congrArg List.length hw
    simp only [AdjacencyMatrix.encode_length] at hl
    refine ⟨_, result, by dsimp [finalBound]; omega, compile_exec screenEncoding h, ?_⟩
    simp only [screenWord, hp, Option.isSome_some, ite_true]
    exact hout.trans hw

end GraphDomination45946.MachinePadding
