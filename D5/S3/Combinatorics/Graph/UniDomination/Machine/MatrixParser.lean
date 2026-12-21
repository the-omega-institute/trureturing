/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/MatrixParser
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Matrix Parser for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.AdjacencyEncoding
import D5.S0.Computability.BinaryMachine.StackPair
import D5.S0.Computability.BinaryMachine.StackPower
import D5.S0.Computability.BinaryMachine.StackCompile
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace GraphDomination45946.MachineVerifier

open Complexity
open Complexity.StackProgram
open Complexity.StackMachine (Registers branch)

abbrev R := Registers 6

/-- Compare two stack lengths, popping one cell from each per iteration.
    Both stacks are empty on success. -/
def sameLength {k : Nat} (left right : Fin (k + 1)) : Program k (Fin 5) where
  start := 0
  code q :=
    if q = 0 then .pop left 2 1 1
    else if q = 1 then .pop right 4 0 0
    else if q = 2 then .peek right 3 4 4
    else .halt (q = 3)

theorem exec_sameLength {k : Nat} (left right : Fin (k + 1)) (hneq : left ≠ right)
    (r : Registers k) :
    ∃ t out, t ≤ 2 * (r left).length + 3 ∧
      Exec (sameLength left right) (sameLength left right).start r t
        (decide ((r left).length = (r right).length), out) ∧
      ((r left).length = (r right).length → out = StackMachine.set (StackMachine.set r left []) right []) := by
  generalize hl : r left = word
  induction word generalizing r with
  | nil =>
    let s := StackMachine.set r left []
    have hsr : s right = r right := by simp [s, Ne.symm hneq]
    have hs : StackProgram.step (sameLength left right) 0 r = .inr (2, s) := by
      simp [StackProgram.step, sameLength, hl, branch, s]
    cases hr : r right with
    | nil =>
      have hstep : StackProgram.step (sameLength left right) 2 s = .inr (3, s) := by
        simp [StackProgram.step, sameLength, hsr, hr, branch]
      refine ⟨3, s, by simp, ?_, ?_⟩
      · have h : Exec (sameLength left right) 0 r 3 (true, s) :=
          .next hs (.next hstep (.halt (by simp [StackProgram.step, sameLength])))
        simpa [sameLength, hr] using h
      · intro _
        have hh : StackMachine.set s right (s right) = s := StackWords.set_unchanged _ _
        rw [hsr, hr] at hh
        exact hh.symm
    | cons b tail =>
      have hstep : StackProgram.step (sameLength left right) 2 s = .inr (4, s) := by
        cases b <;> simp [StackProgram.step, sameLength, hsr, hr, branch]
      refine ⟨3, s, by simp, ?_, by simp [hr]⟩
      have h : Exec (sameLength left right) 0 r 3 (false, s) :=
        .next hs (.next hstep (.halt (by simp [StackProgram.step, sameLength])))
      simpa [sameLength, hr] using h
  | cons a word ih =>
    let s := StackMachine.set r left word
    have hsr : s right = r right := by simp [s, Ne.symm hneq]
    have hs : StackProgram.step (sameLength left right) 0 r = .inr (1, s) := by
      cases a <;> simp [StackProgram.step, sameLength, hl, branch, s]
    cases hr : r right with
    | nil =>
      let u := StackMachine.set s right []
      have hstep : StackProgram.step (sameLength left right) 1 s = .inr (4, u) := by
        simp [StackProgram.step, sameLength, hsr, hr, branch, u]
      refine ⟨3, u, by simp, ?_, by simp [hr]⟩
      have h : Exec (sameLength left right) 0 r 3 (false, u) :=
        .next hs (.next hstep (.halt (by simp [StackProgram.step, sameLength])))
      simpa [sameLength, hr] using h
    | cons b tail =>
      let u := StackMachine.set s right tail
      have hu : u left = word := by simp [u, s, hneq]
      have hstep : StackProgram.step (sameLength left right) 1 s = .inr (0, u) := by
        cases b <;> simp [StackProgram.step, sameLength, hsr, hr, branch, u]
      obtain ⟨t, out, ht, he, ho⟩ := ih u hu
      have h : Exec (sameLength left right) 0 u t
          (decide (word.length = tail.length), out) := by
        simpa [sameLength, u] using he
      refine ⟨t + 2, out, by simp; omega, ?_, ?_⟩
      · have hh : Exec (sameLength left right) 0 r (t + 2)
            (decide (word.length = tail.length), out) := .next hs (.next hstep h)
        simpa [sameLength, hr] using hh
      · intro hh
        have hout := ho (by simpa [u, hr] using hh)
        rw [hout]
        funext j
        by_cases hL : j = left <;> by_cases hR : j = right <;>
          simp_all [StackMachine.set, u, s]

/-- Parser exit layout. Registers 0, 1 and 2 contain the row-major matrix,
    certificate and unary order respectively. -/
def parsed (n : Nat) (data cert : Word) : R :=
  fun j => if j = 2 then List.replicate n true else StackPair.unpacked data cert j

@[simp] theorem parsed_matrix (n : Nat) (data cert : Word) : parsed n data cert 0 = data := rfl
@[simp] theorem parsed_certificate (n : Nat) (data cert : Word) : parsed n data cert 1 = cert := rfl
@[simp] theorem parsed_order (n : Nat) (data cert : Word) :
    parsed n data cert 2 = List.replicate n true := rfl

def readHeader := StackParse.readUnary (k := 6) 0 2

def copyOrder := StackWords.copy (k := 6) 2 3 6

/-- Compare a preserved payload with the expected length in register 3. -/
def checkLength (src : Fin 7) :=
  seq (StackWords.length (k := 6) src 4 6) (sameLength (k := 6) 4 3)

def checkLengthEncoding := StackWords.copyMapEncoding.sum (Encoding.fin 4)

theorem exec_checkLength (src : Fin 7) (hs₄ : src ≠ 4) (hs₆ : src ≠ 6)
    (r : R) (expected : Nat) (h₃ : r 3 = List.replicate expected true)
    (h₄ : r 4 = []) (h₆ : r 6 = []) :
    ∃ t out, t ≤ 7 * (r src).length + 9 ∧
      Exec (checkLength src) (checkLength src).start r t
        (decide ((r src).length = expected), out) ∧
      ((r src).length = expected → out = StackMachine.set r 3 []) := by
  let u := StackMachine.set r 4 (List.replicate (r src).length true)
  have hc := StackWords.exec_length src 4 6 hs₄ hs₆ (by decide) r h₆
  obtain ⟨t, out, ht, he, ho⟩ := exec_sameLength (k := 6) 4 3 (by decide) u
  have hu₄ : u 4 = List.replicate (r src).length true := by simp [u]
  have hu₃ : u 3 = List.replicate expected true := by simpa [u] using h₃
  simp only [hu₄, hu₃, List.length_replicate] at ht he ho
  have hh := exec_seq _ _ hc he
  refine ⟨_, out, ?_, hh, ?_⟩
  · simp [h₄]; omega
  · intro h
    rw [ho h]
    have hclear : StackMachine.set u 4 [] = r := by simp [u, ← h₄]
    rw [hclear]

def checkCertificate := seq copyOrder (checkLength 1)
def checkCertificateEncoding := StackWords.copyMapEncoding.sum checkLengthEncoding
def checkMatrix := seq copyOrder (seq StackPower.multiply (checkLength 0))
def checkMatrixEncoding := StackWords.copyMapEncoding.sum
  (StackPower.multiplyEncoding.sum checkLengthEncoding)

def parseParts := seq readHeader (seq checkCertificate checkMatrix)
def parsePartsEncoding := StackParse.readUnaryEncoding.sum
  (checkCertificateEncoding.sum checkMatrixEncoding)

def parser := seq StackPair.unpack parseParts
def parserEncoding := StackPair.unpackEncoding.sum parsePartsEncoding

/-- Successful sizing gives the original payloads and the order, ready for validation. -/
def layout (word cert : Word) : Option (Nat × Word) := do
  let (n, data) ← readOrder word
  if data.length = n * n ∧ cert.length = n then some (n, data) else none

theorem readNat_eq_readOrder (word : Word) : SAT.readNat word = readOrder word := by
  cases h : SAT.readNat word with
  | some result =>
    obtain ⟨n, data⟩ := result
    have hw := SAT.readNat_eq_some h
    rw [StackParse.writeNat_eq, List.append_assoc] at hw
    rw [hw]
    exact (readOrder_encode n data).symm
  | none =>
    rw [StackParse.readNat_none_eq h]
    have hnone (n : Nat) : readOrder (List.replicate n true) = none := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, readOrder, ih]
    rw [hnone]

private theorem exec_readHeader (word cert : Word) :
    ∃ t out, t ≤ 2 * word.length + 4 ∧
      Exec readHeader readHeader.start (StackPair.unpacked word cert) t
        ((readOrder word).isSome, out) ∧
      ∀ n data, readOrder word = some (n, data) → out = parsed n data cert := by
  let r := StackPair.unpacked word cert
  have hsrc : r 0 = word := rfl
  have hdst : r 2 = [] := rfl
  obtain ⟨t, ht, hr⟩ := StackParse.readUnary_runs (k := 6) 0 2 (by decide) r
  have ht' : t ≤ 2 * word.length + 4 := by simpa [hsrc, hdst] using ht
  cases hp : readOrder word with
  | none =>
    have he : Exec readHeader readHeader.start r t
        (false, StackMachine.set (StackMachine.set r 0 []) 2 (List.replicate word.length true)) := by
      simpa [readHeader, StackParse.readUnaryResult, hsrc, readNat_eq_readOrder, hp] using hr
    exact ⟨t, _, ht', he, by simp⟩
  | some result =>
    obtain ⟨n, data⟩ := result
    have he : Exec readHeader readHeader.start r t
        (true, StackMachine.set (StackMachine.set r 0 data) 2 (List.replicate n true)) := by
      simpa [readHeader, StackParse.readUnaryResult, hsrc, readNat_eq_readOrder, hp] using hr
    have hstate : StackMachine.set (StackMachine.set r 0 data) 2 (List.replicate n true) =
        parsed n data cert := by
      funext j
      fin_cases j <;> rfl
    rw [hstate] at he
    refine ⟨t, _, ht', he, ?_⟩
    intro m bits h
    obtain ⟨rfl, rfl⟩ : n = m ∧ data = bits := by simpa using h
    rfl

theorem exec_checkCertificate (n : Nat) (data cert : Word) :
    ∃ t out, t ≤ 5 * n + 7 * cert.length + 15 ∧
      Exec checkCertificate checkCertificate.start (parsed n data cert) t
        (decide (cert.length = n), out) ∧ (cert.length = n → out = parsed n data cert) := by
  let r := parsed n data cert
  let s := StackMachine.set r 3 (List.replicate n true)
  have hc : Exec copyOrder copyOrder.start r (5 * n + 6) (true, s) := by
    have h := StackWords.exec_copy (k := 6) 2 3 6 (by decide) (by decide) (by decide) r (by rfl)
    change Exec copyOrder copyOrder.start r ((r 3).length + 5 * (r 2).length + 6)
      (true, StackMachine.set r 3 (r 2)) at h
    have h₃ : r 3 = [] := rfl
    have h₂ : r 2 = List.replicate n true := rfl
    simpa [h₃, h₂, s] using h
  obtain ⟨t, out, ht, he, hout⟩ := exec_checkLength 1 (by decide) (by decide) s n
    (by rfl) (by rfl) (by rfl)
  have hs : s 1 = cert := rfl
  rw [hs] at ht he hout
  refine ⟨_, out, by omega, exec_seq _ _ hc he, ?_⟩
  intro h
  rw [hout h]
  have h₃ : r 3 = [] := rfl
  simp [s, ← h₃]
  rfl

theorem exec_checkMatrix (n : Nat) (data cert : Word) :
    ∃ t out, t ≤ n * (11 * n + 9) + 5 * n + 7 * data.length + 23 ∧
      Exec checkMatrix checkMatrix.start (parsed n data cert) t
        (decide (data.length = n * n), out) ∧ (data.length = n * n → out = parsed n data cert) := by
  let r := parsed n data cert
  let s := StackMachine.set r 3 (List.replicate n true)
  let u := StackMachine.set r 3 (List.replicate (n * n) true)
  have hc : Exec copyOrder copyOrder.start r (5 * n + 6) (true, s) := by
    have h := StackWords.exec_copy (k := 6) 2 3 6 (by decide) (by decide) (by decide) r (by rfl)
    change Exec copyOrder copyOrder.start r ((r 3).length + 5 * (r 2).length + 6)
      (true, StackMachine.set r 3 (r 2)) at h
    have h₃ : r 3 = [] := rfl
    have h₂ : r 2 = List.replicate n true := rfl
    simpa [h₃, h₂, s] using h
  have hm := StackPower.exec_multiply s n n (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  change Exec StackPower.multiply StackPower.multiply.start s (n * (11 * n + 9) + 8)
    (true, StackMachine.set s 3 (List.replicate (n * n) true)) at hm
  have hsu : StackMachine.set s 3 (List.replicate (n * n) true) = u := by simp [s, u]
  rw [hsu] at hm
  obtain ⟨t, out, ht, he, hout⟩ := exec_checkLength 0 (by decide) (by decide) u (n * n)
    (by rfl) (by rfl) (by rfl)
  have hu : u 0 = data := rfl
  rw [hu] at ht he hout
  refine ⟨_, out, by omega, exec_seq _ _ hc (exec_seq _ _ hm he), ?_⟩
  intro h
  rw [hout h]
  have h₃ : r 3 = [] := rfl
  simp [u, ← h₃]
  rfl

/-- Bound in terms of the original payload lengths, before any shape checks. -/
def partsBound (wordLength certLength : Nat) : Nat :=
  wordLength * (11 * wordLength + 9) + 19 * wordLength + 7 * certLength + 42

theorem exec_parseParts (word cert : Word) :
    ∃ t out, t ≤ partsBound word.length cert.length ∧
      Exec parseParts parseParts.start (StackPair.unpacked word cert) t
        ((layout word cert).isSome, out) ∧
      ∀ n data, layout word cert = some (n, data) → out = parsed n data cert := by
  obtain ⟨u, mid, hu, hhead, hheadOut⟩ := exec_readHeader word cert
  cases hh : readOrder word with
  | none =>
    rw [hh] at hhead
    have h := exec_seq_failure readHeader (seq checkCertificate checkMatrix) hhead
    refine ⟨u, mid, ?_, ?_, ?_⟩
    · unfold partsBound; omega
    · simpa [parseParts, seq, layout, hh] using h
    · simp [layout, hh]
  | some result =>
    obtain ⟨n, data⟩ := result
    rw [hheadOut n data hh] at hhead
    rw [hh] at hhead
    have hlength := congrArg List.length (readOrder_spec hh)
    simp only [List.length_append, List.length_replicate, List.length_cons] at hlength
    have hn : n ≤ word.length := by omega
    have hm := Nat.mul_le_mul hn (by omega : 11 * n + 9 ≤ 11 * word.length + 9)
    obtain ⟨v, mid, hv, hcert, hcertOut⟩ := exec_checkCertificate n data cert
    by_cases hc : cert.length = n
    · rw [hcertOut hc] at hcert
      have hcert' : Exec checkCertificate checkCertificate.start (parsed n data cert) v
          (true, parsed n data cert) := by simpa [hc] using hcert
      obtain ⟨w, out, hw, hmatrix, hmatrixOut⟩ := exec_checkMatrix n data cert
      have h := exec_seq readHeader _ hhead (exec_seq checkCertificate checkMatrix hcert' hmatrix)
      refine ⟨u + (v + w), out, ?_, ?_, ?_⟩
      · unfold partsBound; omega
      · by_cases hd : data.length = n * n <;>
          simpa [parseParts, seq, layout, hh, hc, hd] using h
      · intro m bits hs
        by_cases hd : data.length = n * n
        · obtain ⟨rfl, rfl⟩ : n = m ∧ data = bits := by simpa [parseParts, seq, layout, hh, hc, hd] using hs
          exact hmatrixOut hd
        · simp [layout, hh, hd] at hs
    · have hcert' : Exec checkCertificate checkCertificate.start (parsed n data cert) v
          (false, mid) := by simpa [hc] using hcert
      have h := exec_seq readHeader _ hhead (exec_seq_failure checkCertificate checkMatrix hcert')
      refine ⟨u + v, mid, ?_, ?_, ?_⟩
      · unfold partsBound; omega
      · simpa [parseParts, seq, layout, hh, hc] using h
      · simp [layout, hh, hc]

def parseLayout (input : Word) : Option (Nat × Word × Word) := do
  let (word, cert) ← StackPair.decodePair input
  let (n, data) ← layout word cert
  return (n, data, cert)

def parserBound (length : Nat) : Nat := 100 * (length + 1)^2

theorem parserBound_polynomial : PolynomialBound parserBound := by
  exact (PolynomialBound.constant 100).mul
    ((PolynomialBound.identity.add (PolynomialBound.constant 1)).pow 2)

theorem parser_exec (input : Word) :
    ∃ t out, t ≤ parserBound input.length ∧
      Exec parser parser.start (StackPair.initial input) t ((parseLayout input).isSome, out) ∧
      ∀ n data cert, parseLayout input = some (n, data, cert) → out = parsed n data cert := by
  obtain ⟨u, mid, hu, huRun, huOut⟩ := StackPair.unpack_runs input
  cases hpair : StackPair.decodePair input with
  | none =>
    rw [hpair] at huRun
    have h := exec_seq_failure StackPair.unpack parseParts huRun
    refine ⟨u, mid, ?_, ?_, by simp [parseLayout, hpair]⟩
    · unfold parserBound
      nlinarith
    · simpa [parser, seq, parseLayout, hpair] using h
  | some pair =>
    obtain ⟨word, cert⟩ := pair
    rw [hpair, huOut word cert hpair] at huRun
    have hinput := (StackPair.decodePair_eq_some_iff input word cert).mp hpair
    have hlength := congrArg List.length hinput
    simp only [pairWords, List.length_append, List.length_replicate, List.length_cons] at hlength
    have hword : word.length ≤ input.length := by omega
    have hmul := Nat.mul_le_mul hword (by omega : 11 * word.length + 9 ≤ 11 * input.length + 9)
    obtain ⟨v, out, hv, hvRun, hvOut⟩ := exec_parseParts word cert
    have h := exec_seq StackPair.unpack parseParts huRun hvRun
    refine ⟨u + v, out, ?_, ?_, ?_⟩
    · unfold partsBound at hv
      unfold parserBound
      have hsum : u + v ≤ 11 * input.length * input.length + 39 * input.length + 50 := by
        have hpoly : input.length * (11 * input.length + 9) =
            11 * input.length * input.length + 9 * input.length := by ring
        rw [hpoly] at hmul
        omega
      exact hsum.trans (by nlinarith)
    · cases hl : layout word cert <;> simpa [parser, seq, parseLayout, hpair, hl] using h
    · intro m bits ys hs
      cases hl : layout word cert with
      | none => simp [parseLayout, hpair, hl] at hs
      | some x =>
        obtain ⟨n, data⟩ := x
        obtain ⟨rfl, rfl, rfl⟩ : n = m ∧ data = bits ∧ cert = ys := by
          simpa [parser, seq, parseLayout, hpair, hl] using hs
        exact hvOut n data hl

def parserStack := compile parser parserEncoding

theorem parser_stack_runs (input : Word) :
    ∃ t out, t ≤ parserBound input.length ∧
      StackMachine.runInput parserStack t input = some ((parseLayout input).isSome, out) ∧
      ∀ n data cert, parseLayout input = some (n, data, cert) → out = parsed n data cert := by
  obtain ⟨t, out, ht, he, ho⟩ := parser_exec input
  exact ⟨t, out, ht, compile_exec parserEncoding he, ho⟩

def parserMachine := StackCompile.compile parserStack

theorem parser_polynomialTimeMachine : PolynomialTimeMachine parserMachine :=
  StackCompile.polynomialTimeMachine_of_stack parserStack parserBound parserBound_polynomial
    (fun input => by
      obtain ⟨t, out, ht, he, _⟩ := parser_stack_runs input
      exact ⟨t, _, out, ht, he⟩)

end GraphDomination45946.MachineVerifier
