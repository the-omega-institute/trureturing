import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneReduction
import D5.S0.Computability.BinaryMachine.SATBounds
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace Foucaud45946.PositiveExactOne

open Complexity

/-- Three unary indices in order. The clause arity is fixed by the type. -/
def encodeTriple (t : Triple) : Word :=
  SAT.writeNat t.first ++ SAT.writeNat t.second ++ SAT.writeNat t.third

def readTriple : SAT.Parser Triple := fun input => do
  let (x, rest) ← SAT.readNat input
  let (y, rest) ← SAT.readNat rest
  let (z, rest) ← SAT.readNat rest
  pure (⟨x, y, z⟩, rest)

theorem readTriple_encode (t : Triple) (rest : Word) :
    readTriple (encodeTriple t ++ rest) = some (t, rest) := by
  cases t
  simp [encodeTriple, readTriple, List.append_assoc]

/-- Unary clause count followed by the triples in list order. -/
def encode (g : Formula) : Word := SAT.writeList encodeTriple g

def readFormula : SAT.Parser Formula := SAT.readList readTriple

def decode (word : Word) : Option Formula :=
  match readFormula word with
  | some (g, []) => some g
  | _ => none

@[simp] theorem decode_encode (g : Formula) : decode (encode g) = some g := by
  have h := SAT.readList_writeList readTriple encodeTriple readTriple_encode g []
  simp only [List.append_nil] at h
  simp [decode, encode, readFormula, h]

theorem readTriple_eq_some {input rest : Word} {t : Triple}
    (h : readTriple input = some (t, rest)) : input = encodeTriple t ++ rest := by
  cases h₁ : SAT.readNat input with
  | none => simp [readTriple, h₁] at h
  | some p =>
    obtain ⟨x, tail₁⟩ := p
    cases h₂ : SAT.readNat tail₁ with
    | none => simp [readTriple, h₁, h₂] at h
    | some p =>
      obtain ⟨y, tail₂⟩ := p
      cases h₃ : SAT.readNat tail₂ with
      | none => simp [readTriple, h₁, h₂, h₃] at h
      | some p =>
        obtain ⟨z, tail₃⟩ := p
        simp [readTriple, h₁, h₂, h₃] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [SAT.readNat_eq_some h₁, SAT.readNat_eq_some h₂, SAT.readNat_eq_some h₃]
        simp [encodeTriple, List.append_assoc]

theorem decode_eq_some_iff (w : Word) (g : Formula) :
    decode w = some g ↔ w = encode g := by
  constructor
  · intro h
    cases hp : readFormula w with
    | none => simp [decode, hp] at h
    | some p =>
      obtain ⟨g', tail⟩ := p
      cases tail with
      | nil =>
        have hg : g' = g := by simpa [decode, hp] using h
        subst g'
        have he := SAT.readList_eq_some readTriple encodeTriple readTriple_eq_some hp
        simpa [encode] using he
      | cons bit rest => simp [decode, hp] at h
  · rintro rfl
    exact decode_encode g

def language : Complexity.Language := fun word =>
  ∃ g, decode word = some g ∧ WellFormed g ∧ Satisfiable g

@[simp] theorem language_encode_iff (g : Formula) :
    language (encode g) ↔ WellFormed g ∧ Satisfiable g := by
  simp [language]

def reduceCNF (n : Nat) (f : SAT.CNF) : Formula :=
  match normalizeCNF f with
  | none => noFormula
  | some ts => build n ts

def reduceFormula (word : Word) : Formula :=
  match SAT.decode word with
  | none => noFormula
  | some f => reduceCNF word.length f

def reduceWord (word : Word) : Word := encode (reduceFormula word)

theorem reduceCNF_wellFormed {f : SAT.CNF} {n : Nat} (hn : SAT.variableBound f ≤ n) :
    WellFormed (reduceCNF n f) := by
  cases h : normalizeCNF f with
  | none => simpa [reduceCNF, h] using noFormula_wellFormed
  | some ts => simpa [reduceCNF, h] using build_wellFormed (normalizeCNF_below h hn)

theorem normalizeCNF_exists_of_satisfiable {f : SAT.CNF}
    (h₃ : SAT.IsThreeCNF f) (hs : SAT.Satisfiable f) : ∃ ts, normalizeCNF f = some ts := by
  apply normalizeCNF_some.mpr
  obtain ⟨a, ha⟩ := hs
  intro c hc
  refine ⟨?_, h₃ c hc⟩
  rintro rfl
  have h := List.all_eq_true.mp ha [] hc
  simp at h

theorem reduceCNF_correct {f : SAT.CNF} {n : Nat} (hn : SAT.variableBound f ≤ n) :
    (SAT.IsThreeCNF f ∧ SAT.Satisfiable f) ↔ Satisfiable (reduceCNF n f) := by
  cases h : normalizeCNF f with
  | none =>
    have hnotsat : ¬ (SAT.IsThreeCNF f ∧ SAT.Satisfiable f) := by
      rintro ⟨h₃, hs⟩
      obtain ⟨ts, hts⟩ := normalizeCNF_exists_of_satisfiable h₃ hs
      simp [h] at hts
    simp [reduceCNF, h, noFormula_unsatisfiable, hnotsat]
  | some ts =>
    have h₃ : SAT.IsThreeCNF f :=
      fun c hc => ((normalizeCNF_some.mp ⟨ts, h⟩) c hc).2
    simpa [reduceCNF, h, h₃] using build_satisfiable_iff h hn

theorem decoded_variableBound {word : Word} {f : SAT.CNF} (h : SAT.decode word = some f) :
    SAT.variableBound f ≤ word.length := by
  rw [(SAT.decode_eq_some_iff word f).mp h]
  exact SATBounds.variableBound_le_encode_length f

theorem reduceFormula_wellFormed (word : Word) : WellFormed (reduceFormula word) := by
  cases h : SAT.decode word with
  | none => simpa [reduceFormula, h] using noFormula_wellFormed
  | some f =>
    simpa [reduceFormula, h] using reduceCNF_wellFormed (decoded_variableBound h)

theorem reduceFormula_correct (word : Word) :
    SAT.ThreeSAT word ↔ Satisfiable (reduceFormula word) := by
  cases h : SAT.decode word with
  | none => simp [SAT.ThreeSAT_iff_decode, h, reduceFormula, noFormula_unsatisfiable]
  | some f =>
    simpa [SAT.ThreeSAT_iff_decode, h, reduceFormula] using
      reduceCNF_correct (decoded_variableBound h)

theorem reduceWord_correct (word : Word) : SAT.ThreeSAT word ↔ language (reduceWord word) := by
  simpa [reduceWord, reduceFormula_wellFormed] using reduceFormula_correct word

theorem polyRed_of_polyTime (ht : PolyTime reduceWord) : PolyRed SAT.ThreeSAT language :=
  ⟨reduceWord, ht, reduceWord_correct⟩

/-- A downstream emitter can consume the actual triples, independent of their unary encoding. -/
theorem compose_formula_readout (emit : Formula → Word) (L : Complexity.Language)
    (hemit : ∀ g, WellFormed g → (Satisfiable g ↔ L (emit g))) (word : Word) :
    SAT.ThreeSAT word ↔ L (emit (reduceFormula word)) :=
  (reduceFormula_correct word).trans (hemit _ (reduceFormula_wellFormed word))

theorem polyRed_of_composed_polyTime (emit : Formula → Word) (L : Complexity.Language)
    (hemit : ∀ g, WellFormed g → (Satisfiable g ↔ L (emit g)))
    (ht : PolyTime (fun word => emit (reduceFormula word))) : PolyRed SAT.ThreeSAT L :=
  ⟨_, ht, compose_formula_readout emit L hemit⟩

theorem encodeTriple_length (t : Triple) :
    (encodeTriple t).length = t.first + t.second + t.third + 3 := by
  simp [encodeTriple, SATBounds.writeNat_length]
  omega

theorem encode_cons_length (t : Triple) (g : Formula) :
    (encode (t :: g)).length = (encodeTriple t).length + (encode g).length + 1 := by
  simp [encode, SAT.writeList, SAT.writeValues, SATBounds.writeNat_length]
  omega

theorem encode_length_of_below {g : Formula} {n : Nat} (hg : Below g n) :
    (encode g).length ≤ (3 * n + 1) * g.length + 1 := by
  induction g with
  | nil => exact Nat.le_refl _
  | cons t g ih =>
    have ht := hg t (by simp)
    have htail := ih (fun u hu => hg u (by simp [hu]))
    rw [encode_cons_length, encodeTriple_length, List.length_cons, Nat.mul_succ]
    omega

theorem decoded_clauseCount {word : Word} {f : SAT.CNF} (h : SAT.decode word = some f) :
    f.length ≤ word.length := by
  rw [(SAT.decode_eq_some_iff word f).mp h]
  simp [SAT.encode, SAT.writeList, SATBounds.writeNat_length]
  omega

theorem reduceFormula_size (word : Word) :
    (reduceFormula word).length ≤ 3 + 5 * word.length ∨ reduceFormula word = noFormula := by
  cases h : SAT.decode word with
  | none => exact Or.inr (by simp [reduceFormula, h])
  | some f =>
    cases hn : normalizeCNF f with
    | none => exact Or.inr (by simp [reduceFormula, h, reduceCNF, hn])
    | some ts =>
      have hcount := decoded_clauseCount h
      left
      simp only [reduceFormula, h, reduceCNF, hn, build_length, normalizeCNF_length hn]
      omega

theorem reduceFormula_below (word : Word) :
    Below (reduceFormula word) (4 + 8 * word.length) := by
  have hno : Below noFormula (4 + 8 * word.length) := by
    intro t ht
    obtain ⟨h₁, h₂, h₃⟩ := noFormula_below t ht
    omega
  cases h : SAT.decode word with
  | none => simpa [reduceFormula, h] using hno
  | some f =>
    cases hn : normalizeCNF f with
    | none => simpa [reduceFormula, h, reduceCNF, hn] using hno
    | some ts =>
      intro t ht
      simp only [reduceFormula, h, reduceCNF, hn] at ht
      obtain ⟨h₁, h₂, h₃⟩ := build_below (normalizeCNF_below hn (decoded_variableBound h)) t ht
      simp only [clauseBase, normalizeCNF_length hn] at h₁ h₂ h₃
      have hcount := decoded_clauseCount h
      omega

theorem reduceWord_length (word : Word) :
    (reduceWord word).length ≤ (13 + 24 * word.length) * (4 + 5 * word.length) + 1 := by
  have hcount : (reduceFormula word).length ≤ 4 + 5 * word.length := by
    cases reduceFormula_size word with
    | inl h => omega
    | inr h =>
      rw [h]
      change 4 ≤ 4 + 5 * word.length
      omega
  have hb := encode_length_of_below (reduceFormula_below word)
  have hm := Nat.mul_le_mul_left (13 + 24 * word.length) hcount
  have heq : 3 * (4 + 8 * word.length) + 1 = 13 + 24 * word.length := by omega
  rw [heq] at hb
  exact Nat.le_trans hb (Nat.add_le_add_right hm 1)

end Foucaud45946.PositiveExactOne
