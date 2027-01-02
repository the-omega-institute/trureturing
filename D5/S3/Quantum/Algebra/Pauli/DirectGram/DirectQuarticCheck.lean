/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/DirectQuarticCheck
   generality: I
   mirror-B: none(waiver:Parameterized checking and soundness consumed on the actual input by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; instance=D5/S3/Quantum/Algebra/Pauli/DirectGram/DirectQuarticLiterals.directData
   digest: Checking and soundness on the named actual input for the same complex four-qubit moment theorem. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticData
import Mathlib.Data.List.FinRange
import Mathlib.Data.Bool.Basic

/- A list/Bool finite reflection layer. Its soundness is proved in Lean;
concrete literal checks remain kernel decisions in generated smoke modules. -/

namespace PauliDirectGramDraft.Quartic

/-- Computable finite universal quantification, avoiding classical instances. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n+1, f => f 0 && allFin n (fun i => f i.succ)

def anyFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n+1, f => f 0 || anyFin n (fun i => f i.succ)

theorem anyFin_sound : ∀ n (f : Fin n → Bool),
    anyFin n f = true → ∃ i, f i = true := by
  intro n
  induction n with
  | zero =>
    intro f h
    cases h
  | succ n ih =>
    intro f h
    have h' : f 0 = true ∨ anyFin n (fun i => f i.succ) = true := by
      simpa only [anyFin, Bool.or_eq_true_eq_eq_true_or_eq_true] using h
    cases h' with
    | inl hzero => exact ⟨0,hzero⟩
    | inr hrest =>
      obtain ⟨i,hi⟩ := ih (fun i => f i.succ) hrest
      exact ⟨i.succ,hi⟩

theorem allFin_sound : ∀ n (f : Fin n → Bool),
    allFin n f = true → ∀ i, f i = true := by
  intro n
  induction n with
  | zero =>
    intro f h i
    exact Fin.elim0 i
  | succ n ih =>
    intro f h i
    have h' : f 0 = true ∧ allFin n (fun j => f j.succ) = true := by
      simpa only [allFin, Bool.and_eq_true_eq_eq_true_and_eq_true] using h
    refine Fin.cases h'.1 (fun j => ?_) i
    exact ih (fun j => f j.succ) h'.2 j

theorem allFin_complete : ∀ n (f : Fin n → Bool),
    (∀ i, f i = true) → allFin n f = true := by
  intro n
  induction n with
  | zero =>
    intro f h
    rfl
  | succ n ih =>
    intro f h
    simpa only [allFin, Bool.and_eq_true_eq_eq_true_and_eq_true] using
      And.intro (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))

theorem allFin_iff (n : Nat) (f : Fin n → Bool) :
    allFin n f = true ↔ ∀ i, f i = true :=
  ⟨allFin_sound n f,allFin_complete n f⟩

theorem allFin_decide_sound {n : Nat} (P : Fin n → Prop)
    [∀ i, Decidable (P i)] (h : allFin n (fun i => decide (P i)) = true) :
    ∀ i, P i := by
  intro i
  exact of_decide_eq_true (allFin_sound n _ h i)

def checkWords (D : DirectQuarticRaw) : Bool :=
  decide (D.words.size = 67) && allFin 67 (fun a => decide ((D.word a).Valid))

theorem checkWords_sound (D : DirectQuarticRaw) (h : checkWords D = true) :
    D.words.size = 67 ∧ ∀ a : CoeffIndex, (D.word a).Valid := by
  have h' : decide (D.words.size = 67) = true ∧
      allFin 67 (fun a => decide ((D.word a).Valid)) = true := by
    simpa only [checkWords, Bool.and_eq_true_eq_eq_true_and_eq_true] using h
  exact ⟨of_decide_eq_true h'.1,allFin_decide_sound _ h'.2⟩

/-- Basic array extents and representative shape; each concrete check is
finite and computable, with no classical finite matrix instance. -/
def checkArrayShape (D : DirectQuarticRaw) : Bool :=
  decide (D.holoGrams.size = 5 ∧ D.mixedGrams.size = 5 ∧
    D.holoMaps.size = 256 ∧ D.mixedMaps.size = 256 ∧
    D.holoLocations.size = 2278 ∧ D.mixedLocations.size = 4489 ∧
    D.sortedPairs.size = 2278 ∧ D.holoPairsByXor.size = 256) &&
  allFin 5 (fun k => decide
    (0 < D.holoGrams[k.val]!.denominator ∧
     D.holoGrams[k.val]!.numerators.size =
       D.holoGrams[k.val]!.dimension * D.holoGrams[k.val]!.dimension ∧
     0 < D.mixedGrams[k.val]!.denominator ∧
     D.mixedGrams[k.val]!.numerators.size =
       D.mixedGrams[k.val]!.dimension * D.mixedGrams[k.val]!.dimension))

def checkHoloMapEntry (D : DirectQuarticRaw) (code : Fin 256)
    (i : Fin D.holoMaps[code.val]!.pairNumbers.size) : Bool :=
  let m := D.holoMaps[code.val]!
  let p := m.pairNumbers[i.val]!
  match D.decodePair p with
  | none => false
  | some q => decide
      (D.pairXor q = code.val ∧
       D.holoLocations[p]!.localIndex = i.val ∧
       D.holoLocations[p]!.sign = m.signs[i.val]! ∧
       (m.signs[i.val]! = 1 ∨ m.signs[i.val]! = -1))

def checkHoloMap (D : DirectQuarticRaw) (code : Fin 256) : Bool :=
  let m := D.holoMaps[code.val]!
  decide (m.representative < 5 ∧ m.signs.size = m.pairNumbers.size ∧
    m.pairNumbers.size = D.holoGrams[m.representative]!.dimension) &&
    allFin m.pairNumbers.size (checkHoloMapEntry D code)

def checkMixedMap (D : DirectQuarticRaw) (code : Fin 256) : Bool :=
  let m := D.mixedMaps[code.val]!
  decide (m.representative < 5 ∧ m.signs.size = m.pairNumbers.size ∧
    m.pairNumbers.size = D.mixedGrams[m.representative]!.dimension) &&
  allFin m.pairNumbers.size fun i =>
    let p := m.pairNumbers[i.val]!
    decide (p < 4489 ∧
      xorCode D.words[p / 67]! D.words[p % 67]! = code.val ∧
      D.mixedLocations[p]!.localIndex = i.val ∧
      D.mixedLocations[p]!.sign = m.signs[i.val]! ∧
      (m.signs[i.val]! = 1 ∨ m.signs[i.val]! = -1))

def checkAllMaps (D : DirectQuarticRaw) : Bool :=
  allFin 256 (fun code => checkHoloMap D code && checkMixedMap D code)

def checkHoloLocation (D : DirectQuarticRaw) (p : Fin 2278) : Bool :=
  match D.decodePair p.val with
  | none => false
  | some q =>
    let m := D.holoMaps[D.pairXor q]!
    let loc := D.holoLocations[p.val]!
    decide (loc.localIndex < m.pairNumbers.size ∧
      m.pairNumbers[loc.localIndex]! = p.val ∧
      m.signs[loc.localIndex]! = loc.sign)

def checkMixedLocation (D : DirectQuarticRaw) (p : Fin 4489) : Bool :=
  let code := xorCode D.words[p.val / 67]! D.words[p.val % 67]!
  let m := D.mixedMaps[code]!
  let loc := D.mixedLocations[p.val]!
  decide (loc.localIndex < m.pairNumbers.size ∧
    m.pairNumbers[loc.localIndex]! = p.val ∧
    m.signs[loc.localIndex]! = loc.sign)

def checkAllLocations (D : DirectQuarticRaw) : Bool :=
  allFin 2278 (checkHoloLocation D) && allFin 4489 (checkMixedLocation D)

/-- Computable universal quantification over all sorted pairs, with the
ordering proof constructed from the finite branch itself. -/
def allSortedPairs (f : Pair → Bool) : Bool :=
  allFin 67 fun a => allFin 67 fun c =>
    if h : a ≤ c then f ⟨(a,c),h⟩ else true

theorem allSortedPairs_sound (f : Pair → Bool) (h : allSortedPairs f = true) :
    ∀ p : Pair, f p = true := by
  intro p
  rcases p with ⟨⟨a,c⟩,hac⟩
  have ha := allFin_sound 67 _ h a
  have hc := allFin_sound 67 _ ha c
  simpa [hac] using hc

def checkPairEnumeration (D : DirectQuarticRaw) : Bool :=
  allSortedPairs fun p => decide
    (pairNumber p < 2278 ∧ D.decodePair (pairNumber p) = some p)

theorem checkPairEnumeration_sound (D : DirectQuarticRaw)
    (h : checkPairEnumeration D = true) :
    ∀ p : Pair, pairNumber p < 2278 ∧ D.decodePair (pairNumber p) = some p := by
  intro p
  exact of_decide_eq_true (allSortedPairs_sound _ h p)

/-- Check a supplied finite shard of unbarred pair columns for one barred row. -/
def checkRowColumns (D : DirectQuarticRaw) (p : Pair) (columns : Array Nat) : Bool :=
  allFin columns.size fun k =>
    match D.decodePair columns[k.val]! with
    | none => false
    | some q => decide (D.CoefficientIdentity p q)

theorem checkRowColumns_sound (D : DirectQuarticRaw) (p : Pair) (columns : Array Nat)
    (h : checkRowColumns D p columns = true) (k : Fin columns.size)
    (q : Pair) (hq : D.decodePair columns[k.val]! = some q) :
    D.CoefficientIdentity p q := by
  have hk := allFin_sound columns.size _ h k
  have hk' : decide (D.CoefficientIdentity p q) = true := by
    simpa only [hq] using hk
  exact of_decide_eq_true hk'

/-- Use the actual same-XOR column list; no thousands-term Gram expansion
is performed at a single key (at most four mixed entries per coefficient). -/
def checkSupportedRow (D : DirectQuarticRaw) (p : Pair) : Bool :=
  checkRowColumns D p D.holoPairsByXor[D.pairXor p]!

theorem checkSupportedRow_sound (D : DirectQuarticRaw) (p : Pair)
    (h : checkSupportedRow D p = true) (q : Pair)
    (k : Fin D.holoPairsByXor[D.pairXor p]!.size)
    (hq : D.decodePair D.holoPairsByXor[D.pairXor p]![k.val]! = some q) :
    D.CoefficientIdentity p q := by
  exact checkRowColumns_sound D p _ h k q hq

/-- The semantic coverage proposition that must be proved from the generated
sorted-pair/XOR lists. It is data coverage, not group/PPT symmetry. -/
def DirectQuarticRaw.SupportedRowCoverage (D : DirectQuarticRaw) : Prop :=
  ∀ p q : Pair, D.pairXor p = D.pairXor q →
    ∃ k : Fin D.holoPairsByXor[D.pairXor p]!.size,
      D.decodePair D.holoPairsByXor[D.pairXor p]![k.val]! = some q

theorem supported_coefficients_of_checked_rows
    (D : DirectQuarticRaw) (hcover : D.SupportedRowCoverage)
    (hrows : ∀ p : Pair, checkSupportedRow D p = true) :
    ∀ p q : Pair, D.pairXor p = D.pairXor q → D.CoefficientIdentity p q := by
  intro p q hxor
  obtain ⟨k,hk⟩ := hcover p q hxor
  exact checkSupportedRow_sound D p (hrows p) q k hk

/-- Decode the exact numbered pair table; no pair proof is fabricated. -/
def checkPairDecoding (D : DirectQuarticRaw) (p : Pair) : Bool :=
  decide (D.decodePair (pairNumber p) = some p)

theorem pair_decoding_of_checked (D : DirectQuarticRaw) (p : Pair)
    (h : checkPairDecoding D p = true) :
    D.decodePair (pairNumber p) = some p :=
  of_decide_eq_true h

/-- A finite check for coverage of one decoded column by its XOR list. -/
def checkPairCoverage (D : DirectQuarticRaw) (q : Pair) : Bool :=
  let columns := D.holoPairsByXor[D.pairXor q]!
  anyFin columns.size fun k => decide (D.decodePair columns[k.val]! = some q)

theorem pair_coverage_of_checked (D : DirectQuarticRaw)
    (h : ∀ q : Pair, checkPairCoverage D q = true) :
    D.SupportedRowCoverage := by
  intro p q hpq
  obtain ⟨k,hk⟩ := anyFin_sound
    D.holoPairsByXor[D.pairXor q]!.size _ (h q)
  have hdecoded : D.decodePair D.holoPairsByXor[D.pairXor q]![k.val]! = some q :=
    of_decide_eq_true hk
  rw [hpq]
  exact ⟨k,hdecoded⟩

def checkAllPairCoverage (D : DirectQuarticRaw) : Bool :=
  allSortedPairs (checkPairCoverage D)

theorem checkAllPairCoverage_sound (D : DirectQuarticRaw)
    (h : checkAllPairCoverage D = true) : D.SupportedRowCoverage := by
  apply pair_coverage_of_checked D
  exact allSortedPairs_sound _ h

def checkAllSupportedRows (D : DirectQuarticRaw) : Bool :=
  allSortedPairs (checkSupportedRow D)

theorem checkAllSupportedRows_sound (D : DirectQuarticRaw)
    (hcover : checkAllPairCoverage D = true)
    (hrows : checkAllSupportedRows D = true) :
    ∀ p q : Pair, D.pairXor p = D.pairXor q → D.CoefficientIdentity p q := by
  exact supported_coefficients_of_checked_rows D
    (checkAllPairCoverage_sound D hcover) (allSortedPairs_sound _ hrows)

/-- Row-sharded proof consumers can use decoded numbered pairs without
enumerating the subtype through a classical Fintype instance. -/
def checkNumberedRow (D : DirectQuarticRaw) (p : Nat) : Bool :=
  match D.decodePair p with
  | none => false
  | some pair => checkSupportedRow D pair

theorem checked_rows_of_numbered_rows (D : DirectQuarticRaw)
    (hdecode : ∀ p : Pair, D.decodePair (pairNumber p) = some p)
    (hrows : ∀ p : Pair, checkNumberedRow D (pairNumber p) = true) :
    ∀ p : Pair, checkSupportedRow D p = true := by
  intro p
  have h := hrows p
  simpa [checkNumberedRow,hdecode p] using h

/-- This is only the final assembly interface. Quality supplies the semantic
off-XOR zero lemma after tying phaseTrace4 to the actual Pauli trace. -/
theorem all_coefficients_of_supported_and_offSupport
    (D : DirectQuarticRaw)
    (hsupported : ∀ p q : Pair,
      D.pairXor p = D.pairXor q → D.CoefficientIdentity p q)
    (hoff : ∀ p q : Pair,
      D.pairXor p ≠ D.pairXor q → D.CoefficientIdentity p q) :
    ∀ p q : Pair, D.CoefficientIdentity p q := by
  intro p q
  by_cases h : D.pairXor p = D.pairXor q
  · exact hsupported p q h
  · exact hoff p q h

end PauliDirectGramDraft.Quartic
