/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/NativeDegreeTwoEnumeration
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite literal_native_degree_two_from_supported consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/NativeDegreeTwoEnumeration.literal_native_degree_two_from_supported
   digest: Exact literal_native_degree_two_from_supported prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.SmokeQuarticMetadata
import D5.S3.Quantum.Algebra.Pauli.DirectGram.PauliQuarticExpansion
import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticCheck
import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticLiterals
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
Finite native-label suppliers for the direct quartic certificate.

This persistent draft has not been compiled. The executable checks below use
only explicit `allFin`/`anyFin`, Nat/Fin equality, and the literal word array.
They never decide equality of functions by a classical instance. The proof
consumers provide equality and coverage of the repository-native labels.

Implementation: finch_quality61, inherited session/model; no alternate model
or independent-review claim. The coordinator reports model gpt6.1sol.
-/

namespace PauliDirectGramDraft.NativeDegreeTwoEnumeration

open PauliDirectGramDraft.Quartic
open PauliDirectGramDraft.PauliQuarticExpansion
open D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank
open scoped Matrix BigOperators ComplexConjugate

/-- Four explicit digits; enumeration ranges over4^4 labels, not a function Fintype. -/
def digitsLabel (a b c d : Fin 4) : PauliLabel 4 := ![a, b, c, d]

theorem digitsLabel_eta (p : PauliLabel 4) :
    digitsLabel (p 0) (p 1) (p 2) (p 3) = p := by
  funext i
  fin_cases i <;> rfl

/-- An explicit computable weight, kept separate from generic big operators. -/
def nativeWeight4 (p : PauliLabel 4) : Nat :=
  (if p 0 = 0 then 0 else 1) + (if p 1 = 0 then 0 else 1) +
    (if p 2 = 0 then 0 else 1) + (if p 3 = 0 then 0 else 1)

theorem weight_eq_nativeWeight4 (p : PauliLabel 4) : weight p = nativeWeight4 p := by
  unfold weight nativeWeight4
  exact Fin.sum_univ_four _

def rawSameLetters (D : DirectQuarticRaw) (a b : CoeffIndex) : Bool :=
  allFin 4 fun i => decide ((D.word a).letters[i.val]! = (D.word b).letters[i.val]!)

def rawMatchesLabel (D : DirectQuarticRaw) (a : CoeffIndex) (p : PauliLabel 4) : Bool :=
  allFin 4 fun i => decide ((D.word a).letters[i.val]! = (p i).val)

/-- At most67^2 pairs and four Nat comparisons per pair. -/
def checkNativeInjective (D : DirectQuarticRaw) : Bool :=
  allFin 67 fun a => allFin 67 fun b => decide (a = b) || !(rawSameLetters D a b)

/-- All256 native labels are tested; the at-most67-row search is conditional on degree. -/
def checkNativeCoverage (D : DirectQuarticRaw) : Bool :=
  allFin 4 fun a => allFin 4 fun b => allFin 4 fun c => allFin 4 fun d =>
    let p := digitsLabel a b c d
    if nativeWeight4 p ≤ 2 then anyFin 67 (fun k => rawMatchesLabel D k p) else true

/-- One-way inclusion is checked as well, so the exported family is exactly degree<=2. -/
def checkNativeDegree (D : DirectQuarticRaw) : Bool :=
  allFin 67 fun a => decide
    ((if (D.word a).letters[0]! = 0 then 0 else 1) +
      (if (D.word a).letters[1]! = 0 then 0 else 1) +
      (if (D.word a).letters[2]! = 0 then 0 else 1) +
      (if (D.word a).letters[3]! = 0 then 0 else 1) ≤ 2)

theorem rawSameLetters_of_literalLabel_eq (D : DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) {a b : CoeffIndex}
    (h : literalLabel D hwords a = literalLabel D hwords b) :
    rawSameLetters D a b = true := by
  apply allFin_complete
  intro i
  apply decide_eq_true_eq.mpr
  exact congrArg Fin.val (congrFun h i)

theorem rawMatchesLabel_sound (D : DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) (a : CoeffIndex) (p : PauliLabel 4)
    (h : rawMatchesLabel D a p = true) : literalLabel D hwords a = p := by
  funext i
  apply Fin.ext
  exact of_decide_eq_true (allFin_sound 4 _ h i)

theorem checkNativeInjective_sound (D : DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) (h : checkNativeInjective D = true) :
    Function.Injective (literalLabel D hwords) := by
  intro a b hab
  have hp := allFin_sound 67 _ (allFin_sound 67 _ h a) b
  have hs := rawSameLetters_of_literalLabel_eq D hwords hab
  have hp_or : decide (a = b) = true ∨ (!(rawSameLetters D a b)) = true := by
    simpa only [Bool.or_eq_true_eq_eq_true_or_eq_true] using hp
  rcases hp_or with heq | hne
  · exact of_decide_eq_true heq
  · simp [hs] at hne

/-- This is full native coverage: every original label of degree at most2 is in range. -/
theorem checkNativeCoverage_sound (D : DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) (h : checkNativeCoverage D = true) :
    ∀ p : PauliLabel 4, weight p ≤ 2 → p ∈ Set.range (literalLabel D hwords) := by
  intro p hp
  have hw : nativeWeight4 p ≤ 2 := by rwa [weight_eq_nativeWeight4] at hp
  have h0 := allFin_sound 4 _ h (p 0)
  have h1 := allFin_sound 4 _ h0 (p 1)
  have h2 := allFin_sound 4 _ h1 (p 2)
  have h3 := allFin_sound 4 _ h2 (p 3)
  have hfind : anyFin 67 (fun a => rawMatchesLabel D a p) = true := by
    simpa only [digitsLabel_eta, if_pos hw] using h3
  obtain ⟨a, ha⟩ := anyFin_sound 67 _ hfind
  exact ⟨a, rawMatchesLabel_sound D hwords a p ha⟩

theorem checkNativeDegree_sound (D : DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) (h : checkNativeDegree D = true) :
    ∀ a, weight (literalLabel D hwords a) ≤ 2 := by
  intro a
  have ha := of_decide_eq_true (allFin_sound 67 _ h a)
  rw [weight_eq_nativeWeight4]
  simpa [nativeWeight4, literalLabel, Fin.ext_iff] using ha

/-- A small first gate. This proof body has not yet been run. -/
theorem literal_checkWords : checkWords Quartic.Generated.directData = true :=
  Quartic.Generated.literal_words_valid

theorem literal_hwords : ∀ a, (Quartic.Generated.directData.word a).Valid :=
  (checkWords_sound Quartic.Generated.directData literal_checkWords).2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem literal_checkNativeDegree :
    checkNativeDegree Quartic.Generated.directData = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem literal_checkNativeInjective :
    checkNativeInjective Quartic.Generated.directData = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem literal_checkNativeCoverage :
    checkNativeCoverage Quartic.Generated.directData = true := by
  decide +kernel

theorem literal_label_injective :
    Function.Injective (literalLabel Quartic.Generated.directData literal_hwords) :=
  checkNativeInjective_sound Quartic.Generated.directData literal_hwords
    literal_checkNativeInjective

theorem literal_label_coverage :
    ∀ p : PauliLabel 4, weight p ≤ 2 →
      p ∈ Set.range (literalLabel Quartic.Generated.directData literal_hwords) :=
  checkNativeCoverage_sound Quartic.Generated.directData literal_hwords
    literal_checkNativeCoverage

theorem literal_label_degree :
    ∀ a, weight (literalLabel Quartic.Generated.directData literal_hwords a) ≤ 2 :=
  checkNativeDegree_sound Quartic.Generated.directData literal_hwords literal_checkNativeDegree

section XorSupport

/-- The small mask bound is a256-case finite arithmetic fact. -/
theorem xor_lt_sixteen (a b : Nat) (ha : a < 16) (hb : b < 16) :
    Nat.xor a b < 16 := by
  interval_cases a <;> interval_cases b <;> decide +kernel

theorem xor_swap_tail (a b c : Nat) :
    Nat.xor (Nat.xor a b) c = Nat.xor (Nat.xor a c) b := by
  simp only [Nat.xor_eq]
  rw [Nat.xor_assoc, Nat.xor_comm b c, ← Nat.xor_assoc]

/-- The mixed monomial reversal preserves the total XOR support condition. -/
theorem xor_cross {a b c d : Nat} (h : Nat.xor a b = Nat.xor d c) :
    Nat.xor a c = Nat.xor b d := by
  calc
    Nat.xor a c = Nat.xor (Nat.xor (Nat.xor a b) b) c := by
      simp only [Nat.xor_eq, Nat.xor_xor_cancel_right]
    _ = Nat.xor (Nat.xor (Nat.xor d c) b) c := by rw [h]
    _ = Nat.xor (Nat.xor (Nat.xor d c) c) b := xor_swap_tail _ _ _
    _ = Nat.xor d b := by
      simp only [Nat.xor_eq, Nat.xor_xor_cancel_right]
    _ = Nat.xor b d := by
      simpa only [Nat.xor_eq] using Nat.xor_comm d b

theorem orderedXor_comm (D : DirectQuarticRaw) (a b : CoeffIndex) :
    D.orderedXor a b = D.orderedXor b a := by
  simp only [DirectQuarticRaw.orderedXor, xorCode, Nat.xor_eq, Nat.xor_comm]

theorem xorCode_components {wa wb wc wd : PauliWord}
    (ha : wa.xMask < 16) (hb : wb.xMask < 16)
    (hc : wc.xMask < 16) (hd : wd.xMask < 16)
    (h : xorCode wa wb = xorCode wc wd) :
    Nat.xor wa.xMask wb.xMask = Nat.xor wc.xMask wd.xMask ∧
      Nat.xor wa.zMask wb.zMask = Nat.xor wc.zMask wd.zMask := by
  have hab := xor_lt_sixteen _ _ ha hb
  have hcd := xor_lt_sixteen _ _ hc hd
  unfold xorCode at h
  omega

theorem orderedXor_cross (D : DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) (a b c d : CoeffIndex)
    (h : D.orderedXor a b = D.orderedXor d c) :
    D.orderedXor a c = D.orderedXor b d := by
  have hcomp := xorCode_components
    (hwords a).2.2.2.2.1 (hwords b).2.2.2.2.1
    (hwords d).2.2.2.2.1 (hwords c).2.2.2.2.1 h
  have hx := xor_cross hcomp.1
  have hz := xor_cross hcomp.2
  exact congrArg₂ (fun x z => x + 16 * z) hx hz

theorem letterX_lt_two (a : Nat) : letterX a < 2 := by
  unfold letterX
  split_ifs <;> decide

theorem letterZ_lt_two (a : Nat) : letterZ a < 2 := by
  unfold letterZ
  split_ifs <;> decide

def packBits (f : Fin 4 → Nat) : Nat := f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3

/-- No high-dimensional word enumeration: four-bit XOR is a256-case identity. -/
theorem xor_packBits (f g : Fin 4 → Nat)
    (hf : ∀ i, f i < 2) (hg : ∀ i, g i < 2) :
    Nat.xor (packBits f) (packBits g) = packBits (fun i => Nat.xor (f i) (g i)) := by
  have hf0 := hf 0
  have hf1 := hf 1
  have hf2 := hf 2
  have hf3 := hf 3
  have hg0 := hg 0
  have hg1 := hg 1
  have hg2 := hg 2
  have hg3 := hg 3
  dsimp only [packBits]
  generalize hf0eq : f 0 = f0 at *
  generalize hf1eq : f 1 = f1 at *
  generalize hf2eq : f 2 = f2 at *
  generalize hf3eq : f 3 = f3 at *
  generalize hg0eq : g 0 = g0 at *
  generalize hg1eq : g 1 = g1 at *
  generalize hg2eq : g 2 = g2 at *
  generalize hg3eq : g 3 = g3 at *
  interval_cases f0 <;> interval_cases f1 <;> interval_cases f2 <;> interval_cases f3 <;>
    interval_cases g0 <;> interval_cases g1 <;> interval_cases g2 <;> interval_cases g3 <;>
    decide +kernel

def packedMask (bit : Nat → Nat) (w : PauliWord) : Nat :=
  packBits fun i => bit w.letters[i.val]!

theorem packedMask_xor_eq (bit : Nat → Nat) (hbit : ∀ a, bit a < 2)
    (wa wb wc wd : PauliWord)
    (hsite : ∀ i : Fin 4,
      Nat.xor (bit wa.letters[i.val]!) (bit wc.letters[i.val]!) =
        Nat.xor (bit wb.letters[i.val]!) (bit wd.letters[i.val]!)) :
    Nat.xor (packedMask bit wa) (packedMask bit wc) =
      Nat.xor (packedMask bit wb) (packedMask bit wd) := by
  unfold packedMask
  rw [xor_packBits _ _ (fun i => hbit _) (fun i => hbit _),
    xor_packBits _ _ (fun i => hbit _) (fun i => hbit _)]
  apply congrArg packBits
  exact funext hsite

/-- The actual finite letter-product table supplies both local parity equations. -/
theorem letterFour_zero_xor (a b c d : Nat)
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) :
    (letterFour a b c d).2 = 0 →
      Nat.xor (letterX a) (letterX c) = Nat.xor (letterX b) (letterX d) ∧
        Nat.xor (letterZ a) (letterZ c) = Nat.xor (letterZ b) (letterZ d) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    decide +kernel

def localFourOutput (D : DirectQuarticRaw) (a b c d : CoeffIndex) (i : Fin 4) : Nat :=
  (letterFour (D.word a).letters[i.val]! (D.word b).letters[i.val]!
    (D.word c).letters[i.val]! (D.word d).letters[i.val]!).2

theorem all_outputs_zero_implies_orderedXor
    (D : DirectQuarticRaw) (hwords : ∀ a, (D.word a).Valid)
    (a b c d : CoeffIndex) (hout : ∀ i, localFourOutput D a b c d i = 0) :
    D.orderedXor a c = D.orderedXor b d := by
  have hsite (i : Fin 4) := letterFour_zero_xor
    (D.word a).letters[i.val]! (D.word b).letters[i.val]!
    (D.word c).letters[i.val]! (D.word d).letters[i.val]!
    ((hwords a).2.1 i) ((hwords b).2.1 i) ((hwords c).2.1 i) ((hwords d).2.1 i)
    (hout i)
  have hx := packedMask_xor_eq letterX letterX_lt_two
    (D.word a) (D.word b) (D.word c) (D.word d) (fun i => (hsite i).1)
  have hz := packedMask_xor_eq letterZ letterZ_lt_two
    (D.word a) (D.word b) (D.word c) (D.word d) (fun i => (hsite i).2)
  change Nat.xor (D.word a).xMask (D.word c).xMask +
      16 * Nat.xor (D.word a).zMask (D.word c).zMask =
    Nat.xor (D.word b).xMask (D.word d).xMask +
      16 * Nat.xor (D.word b).zMask (D.word d).zMask
  rw [(hwords a).2.2.1, (hwords b).2.2.1, (hwords c).2.2.1, (hwords d).2.2.1,
    (hwords a).2.2.2.1, (hwords b).2.2.2.1,
    (hwords c).2.2.2.1, (hwords d).2.2.2.1]
  change Nat.xor (packedMask letterX (D.word a)) (packedMask letterX (D.word c)) +
      16 * Nat.xor (packedMask letterZ (D.word a)) (packedMask letterZ (D.word c)) =
    Nat.xor (packedMask letterX (D.word b)) (packedMask letterX (D.word d)) +
      16 * Nat.xor (packedMask letterZ (D.word b)) (packedMask letterZ (D.word d))
  exact congrArg₂ (fun x z => x + 16 * z) hx hz

/-- Off-support vanishing is derived from the literal Pauli phase computation. -/
theorem phaseTrace4_offXor (D : DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) (a b c d : CoeffIndex)
    (hxor : D.orderedXor a c ≠ D.orderedXor b d) :
    D.phaseTrace4 a b c d = GaussianInt.zero := by
  have hnot : ¬ (localFourOutput D a b c d 0 = 0 ∧
      localFourOutput D a b c d 1 = 0 ∧ localFourOutput D a b c d 2 = 0 ∧
        localFourOutput D a b c d 3 = 0) := by
    intro hout
    apply hxor
    apply all_outputs_zero_implies_orderedXor D hwords a b c d
    intro i
    fin_cases i
    · exact hout.1
    · exact hout.2.1
    · exact hout.2.2.1
    · exact hout.2.2.2
  have hnot' := hnot
  have hv0 : (0 : Fin 4).val = 0 := rfl
  have hv1 : (1 : Fin 4).val = 1 := rfl
  have hv2 : (2 : Fin 4).val = 2 := rfl
  have hv3 : (3 : Fin 4).val = 3 := rfl
  simp only [localFourOutput, hv0, hv1, hv2, hv3] at hnot'
  dsimp only [DirectQuarticRaw.phaseTrace4]
  rw [if_neg hnot']

/-- The finite support argument is transported through the existing actual-Pauli bridge. -/
theorem actual_trace4_offXor (D : DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) (a b c d : CoeffIndex)
    (hxor : D.orderedXor a c ≠ D.orderedXor b d) :
    Matrix.trace ((literalMatrix D a * literalMatrix D b) *
      (literalMatrix D c * literalMatrix D d)) = 0 := by
  have htrace := phaseTrace4_eq_matrix_trace D hwords a b c d
  rw [phaseTrace4_offXor D hwords a b c d hxor, gaussianComplex_zero] at htrace
  exact (div_eq_zero_iff.mp htrace.symm).resolve_right (by norm_num)

theorem orderedXor_of_mem_pairPerms (D : DirectQuarticRaw)
    (p : Pair) (ac : CoeffIndex × CoeffIndex) (h : ac ∈ Quartic.pairPerms p) :
    D.orderedXor ac.1 ac.2 = D.pairXor p := by
  by_cases heq : p.val.1 = p.val.2
  · have hac : ac = p.val := by simpa [Quartic.pairPerms, heq] using h
    subst ac
    rfl
  · have hac : ac = p.val ∨ ac = (p.val.2, p.val.1) := by
      simpa [Quartic.pairPerms, heq] using h
    rcases hac with rfl | rfl
    · rfl
    · exact orderedXor_comm D _ _

private theorem self_mem_pairPerms (p : Pair) : p.val ∈ Quartic.pairPerms p := by
  by_cases hp : p.val.1 = p.val.2 <;> simp [Quartic.pairPerms, hp]

private theorem swap_mem_pairPerms (p : Pair) :
    (p.val.2, p.val.1) ∈ Quartic.pairPerms p := by
  by_cases hp : p.val.1 = p.val.2 <;>
    simp [Quartic.pairPerms, hp, Prod.ext_iff, eq_comm]

theorem quarticCoefficient_offXor (D : DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) (p q : Pair)
    (hxor : D.pairXor p ≠ D.pairXor q) :
    D.quarticCoefficient p q = GaussianInt.zero := by
  have hphase (ac bd : CoeffIndex × CoeffIndex)
      (hac : ac ∈ Quartic.pairPerms p) (hbd : bd ∈ Quartic.pairPerms q) :
      D.phaseTrace4 ac.1 bd.1 ac.2 bd.2 = GaussianInt.zero := by
    apply phaseTrace4_offXor D hwords
    rw [orderedXor_of_mem_pairPerms D p ac hac, orderedXor_of_mem_pairPerms D q bd hbd]
    exact hxor
  have h00 := hphase p.val q.val (self_mem_pairPerms p) (self_mem_pairPerms q)
  have h01 := hphase p.val (q.val.2, q.val.1)
    (self_mem_pairPerms p) (swap_mem_pairPerms q)
  have h10 := hphase (p.val.2, p.val.1) q.val
    (swap_mem_pairPerms p) (self_mem_pairPerms q)
  have h11 := hphase (p.val.2, p.val.1) (q.val.2, q.val.1)
    (swap_mem_pairPerms p) (swap_mem_pairPerms q)
  unfold DirectQuarticRaw.quarticCoefficient
  by_cases hp : p.val.1 = p.val.2 <;> by_cases hq : q.val.1 = q.val.2
  all_goals
    simp only [hp, hq] at h00 h01 h10 h11
    simp only [Quartic.pairPerms, hp, hq, ite_true, ite_false, List.flatMap_cons,
      List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
    simp [h00, h01, h10, h11, GaussianInt.add, GaussianInt.zero]

theorem gramCoefficient_offXor (D : DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) (p q : Pair)
    (hxor : D.pairXor p ≠ D.pairXor q) : D.gramCoefficient p q = 0 := by
  have hK (ac bd : CoeffIndex × CoeffIndex)
      (hac : ac ∈ Quartic.pairPerms p) (hbd : bd ∈ Quartic.pairPerms q) :
      D.K ac.1 bd.1 bd.2 ac.2 = 0 := by
    unfold DirectQuarticRaw.K
    have hne : D.orderedXor ac.1 bd.1 ≠ D.orderedXor bd.2 ac.2 := by
      intro heq
      have hc := orderedXor_cross D hwords ac.1 bd.1 ac.2 bd.2 heq
      rw [orderedXor_of_mem_pairPerms D p ac hac,
        orderedXor_of_mem_pairPerms D q bd hbd] at hc
      exact hxor hc
    rw [if_neg hne]
  have h00 := hK p.val q.val (self_mem_pairPerms p) (self_mem_pairPerms q)
  have h01 := hK p.val (q.val.2, q.val.1)
    (self_mem_pairPerms p) (swap_mem_pairPerms q)
  have h10 := hK (p.val.2, p.val.1) q.val
    (swap_mem_pairPerms p) (self_mem_pairPerms q)
  have h11 := hK (p.val.2, p.val.1) (q.val.2, q.val.1)
    (swap_mem_pairPerms p) (swap_mem_pairPerms q)
  have hH : D.H p q = 0 := by simp [DirectQuarticRaw.H, hxor]
  unfold DirectQuarticRaw.gramCoefficient
  rw [hH, zero_add]
  by_cases hp : p.val.1 = p.val.2 <;> by_cases hq : q.val.1 = q.val.2
  all_goals
    simp only [hp, hq] at h00 h01 h10 h11
    simp only [Quartic.pairPerms, hp, hq, ite_true, ite_false, List.flatMap_cons,
      List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.cons_append, List.nil_append, List.sum_cons, List.sum_nil]
    simp [h00, h01, h10, h11]

theorem coefficientIdentity_offXor (D : DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) (p q : Pair)
    (hxor : D.pairXor p ≠ D.pairXor q) : D.CoefficientIdentity p q := by
  have hpq : p ≠ q := by intro h; exact hxor (congrArg D.pairXor h)
  simp [DirectQuarticRaw.CoefficientIdentity, quarticCoefficient_offXor D hwords p q hxor,
    GaussianInt.zero, DirectQuarticRaw.normCoefficient, hpq,
    gramCoefficient_offXor D hwords p q hxor]

theorem all_coefficientIdentities (D : DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid)
    (hsupported : ∀ p q, D.pairXor p = D.pairXor q → D.CoefficientIdentity p q) :
    ∀ p q, D.CoefficientIdentity p q :=
  all_coefficients_of_supported_and_offSupport D hsupported
    (coefficientIdentity_offXor D hwords)

end XorSupport

theorem literal_all_coefficientIdentities
    (hsupported : ∀ p q,
      Quartic.Generated.directData.pairXor p = Quartic.Generated.directData.pairXor q →
        Quartic.Generated.directData.CoefficientIdentity p q) :
    ∀ p q, Quartic.Generated.directData.CoefficientIdentity p q :=
  all_coefficientIdentities Quartic.Generated.directData literal_hwords hsupported

/-- Concrete enumeration/support inputs for the prior native-matrix consumer.
Only the on-XOR coefficient checks and the Gram/SOS lower bound remain inputs. -/
theorem literal_native_degree_two_from_supported
    (hsupported : ∀ p q,
      Quartic.Generated.directData.pairXor p = Quartic.Generated.directData.pairXor q →
        Quartic.Generated.directData.CoefficientIdentity p q)
    (hlower : ∀ c : CoeffIndex → ℂ,
      (1 / 200 : ℝ) * (∑ a, Complex.normSq (c a)) ^ 2 ≤
        (coefficientEval (fun p q => (Quartic.Generated.directData.gramCoefficient p q : ℂ))
          (fun a => conj (c a)) c).re)
    (B : RegisterMatrix 4) (hB : HasDegree 2 B) :
    3200 * (Matrix.trace ((Bᴴ * B) ^ 2)).re ≤
      1599 * ((Matrix.trace (Bᴴ * B)).re) ^ 2 := by
  exact native_degree_two_quantitative Quartic.Generated.directData literal_hwords
    literal_label_injective literal_label_coverage
    (literal_all_coefficientIdentities hsupported) hlower B hB

end PauliDirectGramDraft.NativeDegreeTwoEnumeration
