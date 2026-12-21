/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/MachineVerifier
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/UniDomination/Machine/MachineVerifier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: NP verification of the weak graph threshold. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.MatrixSymmetry
import D5.S3.Combinatorics.Graph.UniDomination.ComplexityTransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace GraphDomination45946.MachineVerifier

open Complexity StackProgram

def validation := seq (StackFrame.lift StackFrame.includeRegister checkDiagonal) checkSymmetry
def validationEncoding := checkDiagonalEncoding.sum checkSymmetryEncoding

def validationBound (n : Nat) := diagonalBound n + symmetryBound n

theorem symmetryBound_polynomial : PolynomialBound symmetryBound := by
  unfold symmetryBound symmetryRowBound
  repeat first
  | apply PolynomialBound.add
  | apply PolynomialBound.mul
  | exact PolynomialBound.identity
  | apply PolynomialBound.constant

theorem exec_validation (n : Nat) (data cert : Word) (hm : data.length = n*n) :
    ∃ t out, t ≤ validationBound n ∧
      Exec validation validation.start (symmetryBase n data cert) t
        (decide (MatrixValid n (matrixBits n data hm)), out) ∧
      (MatrixValid n (matrixBits n data hm) → out = symmetryBase n data cert) := by
  let bits := matrixBits n data hm
  have hb : List.ofFn bits = data := ofFn_matrixBits n data hm
  obtain ⟨t, out, ht, hd, hdo⟩ := exec_checkDiagonal bits cert
  rw [hb] at hd hdo
  let diag := ∀ i : Fin n, bits (finProdFinEquiv (i,i)) = false
  let sym := ∀ i j : Fin n, bits (finProdFinEquiv (i,j)) = bits (finProdFinEquiv (j,i))
  by_cases hdiag : diag
  · have hd' : Exec checkDiagonal checkDiagonal.start (parsed n data cert) t
        (true, parsed n data cert) := by
      rw [hdo hdiag] at hd
      dsimp [diag] at hdiag
      simpa [hdiag] using hd
    have hl := StackFrame.exec_extend checkDiagonal hd' [] []
    obtain ⟨u, result, hu, hs, hso⟩ := exec_checkSymmetry bits cert
    rw [hb] at hs hso
    have hv : MatrixValid n (matrixBits n data hm) ↔ sym := by
      change (diag ∧ sym) ↔ sym
      simp [hdiag]
    have h := exec_seq _ _ hl hs
    exact ⟨t+u, result, by unfold validationBound; omega,
      by simpa only [validation, seq, StackFrame.lift, hv, symmetryBase, sym] using h, fun h => hso (hv.mp h)⟩
  · have hv : ¬ MatrixValid n (matrixBits n data hm) := fun h => hdiag h.1
    have hd' : Exec checkDiagonal checkDiagonal.start (parsed n data cert) t (false, out) := by
      dsimp [diag] at hdiag
      simpa only [hdiag, decide_false] using hd
    have h := exec_seq_failure _ checkSymmetry (StackFrame.exec_extend checkDiagonal hd' [] [])
    exact ⟨t, _, by unfold validationBound; omega,
      by simpa only [validation, seq, StackFrame.lift, hv, decide_false, symmetryBase] using h, by simp [hv]⟩

def checkPayload (a d : Nat) :=
  seq validation (StackFrame.lift StackFrame.includeRegister (checkValidGraph a d))

def checkPayloadEncoding (a d : Nat) := validationEncoding.sum (checkValidGraphEncoding a d)

theorem exec_checkPayload (a d n : Nat) (data cert : Word)
    (hm : data.length = n*n) (hc : cert.length = n) :
    ∃ t out, t ≤ validationBound n + validGraphBound a d n ∧
      Exec (checkPayload a d) (checkPayload a d).start (symmetryBase n data cert) t
        (verifyParsed a d n data cert, out) := by
  obtain ⟨t, out, ht, he, ho⟩ := exec_validation n data cert hm
  by_cases hv : MatrixValid n (matrixBits n data hm)
  · rw [ho hv] at he
    have he' : Exec validation validation.start (symmetryBase n data cert) t
        (true, symmetryBase n data cert) := by simpa only [hv, decide_true] using he
    let A : AdjacencyMatrix n := ⟨matrixBits n data hm, hv⟩
    obtain ⟨u, regs, hu, hr⟩ := exec_checkValidGraph a d A (selectionBits n cert hc)
    have hA : A.bits = matrixBits n data hm := rfl
    rw [hA, ofFn_matrixBits, ofFn_selectionBits] at hr
    have h := exec_seq _ _ he' (StackFrame.exec_extend (checkValidGraph a d) hr [] [])
    rw [verifyParsed_valid a d n data cert hm hc hv]
    exact ⟨t+u, _, by omega, h⟩
  · have he' : Exec validation validation.start (symmetryBase n data cert) t (false, out) :=
      by simpa only [hv, decide_false] using he
    have h := exec_seq_failure _ (StackFrame.lift StackFrame.includeRegister (checkValidGraph a d)) he'
    rw [verifyParsed_invalid a d n data cert hm hv]
    exact ⟨t, _, by omega, h⟩

def verifierProgram (a d : Nat) :=
  seq (StackFrame.lift StackFrame.includeRegister parser) (checkPayload a d)
def verifierEncoding (a d : Nat) := parserEncoding.sum (checkPayloadEncoding a d)

def verifierStack (a d : Nat) := compile (verifierProgram a d) (verifierEncoding a d)

/-- The actual finite single-tape verifier of adjacency-matrix words and packing certificates. -/
def foucaudVerifier (a d : Nat) : Machine := StackCompile.compile (verifierStack a d)

private theorem initial_extend (input : Word) :
    StackFrame.extend (StackPair.initial input) [] [] = fun j : Fin 9 => if j = 0 then input else [] := by
  funext j
  fin_cases j <;> rfl

theorem foucaudVerifier_spec (a d : Nat) :
    PolynomialTimeMachine (foucaudVerifier a d) ∧
    ∀ input, Accepts (foucaudVerifier a d) input ↔ parsedDecision a d input = true := by
  obtain ⟨c, e, hce⟩ := (diagonalBound_polynomial.add symmetryBound_polynomial).add
    (validGraphBound_polynomial a d)
  let S := verifierStack a d
  have hs (input : Word) : ∃ t out, t ≤ parserBound input.length + powerBound c e input.length ∧
      StackMachine.runInput S t input = some (parsedDecision a d input, out) := by
    obtain ⟨t, out, ht, he, ho⟩ := parser_exec input
    cases hp : parseLayout input with
    | none =>
      have he' : Exec parser parser.start (StackPair.initial input) t (false, out) := by
        simpa [hp] using he
      have h := exec_seq_failure _ (checkPayload a d) (StackFrame.exec_extend parser he' [] [])
      rw [initial_extend] at h
      refine ⟨t, StackFrame.extend out [] [], by omega, ?_⟩
      simp only [parsedDecision, hp]
      exact compile_exec (verifierEncoding a d) h
    | some entry =>
      obtain ⟨n, data, cert⟩ := entry
      obtain ⟨hm, hc, hn⟩ := parseLayout_spec hp
      rw [ho n data cert hp] at he
      have he' : Exec parser parser.start (StackPair.initial input) t (true, parsed n data cert) := by
        simpa [hp] using he
      obtain ⟨u, result, hu, hr⟩ := exec_checkPayload a d n data cert hm hc
      have h := exec_seq _ _ (StackFrame.exec_extend parser he' [] []) hr
      rw [initial_extend] at h
      have hbound := (hu.trans (hce n)).trans (powerBound_mono c e hn)
      refine ⟨t+u, result, by omega, ?_⟩
      simp only [parsedDecision, hp]
      exact compile_exec (verifierEncoding a d) h
  refine ⟨StackCompile.polynomialTimeMachine_of_stack S _
    (parserBound_polynomial.add (PolynomialBound.power c e)) (fun input => ?_), ?_⟩
  · obtain ⟨t, out, ht, he⟩ := hs input
    exact ⟨t, _, out, ht, he⟩
  · intro input
    obtain ⟨t, out, _, he⟩ := hs input
    rw [foucaudVerifier, StackCompile.accepts_iff S input ⟨t, _, out, he⟩]
    constructor
    · rintro ⟨u, result, hu⟩
      exact congrArg Prod.fst (StackMachine.run_deterministic S (StackMachine.initial S input) he hu)
    · intro h
      exact ⟨t, out, by simpa [h] using he⟩

theorem foucaudVerifier_premises (a d : Nat) :
    PolynomialTimeMachine (foucaudVerifier a d) ∧
    ∀ word cert : Word, Accepts (foucaudVerifier a d) (pairWords word cert) ↔
      verifyWord a d word cert = true := by
  obtain ⟨ht, ha⟩ := foucaudVerifier_spec a d
  exact ⟨ht, fun word cert => by rw [ha, parsedDecision_pair]⟩

theorem thresholdLanguage_inNP (a d : Nat) : InNP (thresholdLanguage a d) :=
  thresholdLanguage_inNP_of_verifier a d (foucaudVerifier a d)
    (foucaudVerifier_premises a d).1 (foucaudVerifier_premises a d).2

end GraphDomination45946.MachineVerifier
