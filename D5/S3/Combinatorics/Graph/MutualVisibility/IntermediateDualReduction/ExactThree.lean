/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction/ExactThree
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction/ExactThree
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Unary-prefix exact-three CNF words reduce to dual visibility. -/

module

public import D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction
public import D5.S0.Computability.BinaryMachine.UnaryWords
import Mathlib.Data.List.Nodup

/-! Source-word semantics for the intermediate-fault dual visibility reduction. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction.ExactThree

/- The source CNF format follows Complexity/SAT.lean and Complexity/SATVariants.lean
   in RBarish-UTokyo/NPCompleteness-Lean4 at revision
   3e603e795b44fedcf7d6dd65b7d1e30547ead925 (Apache-2.0).
   The unary prefix comes from the existing UnaryWords port. The local list encoding
   and semantics retain just the operations used by the graph reduction.
   See docs/reports/licenses/RBarishBinaryMachine-LICENSE.txt. -/

/-- A variable index and its satisfying polarity. -/
abbrev Literal := ℕ × Bool
abbrev CNF := List (List Literal)

/-- Each clause has exactly three slots on distinct variables. -/
def WellFormed (f : CNF) : Prop :=
  ∀ c ∈ f, c.length = 3 ∧ (c.map Prod.fst).Nodup

/-- Each clause contains a literal whose polarity agrees with the assignment. -/
def Satisfiable (f : CNF) : Prop :=
  ∃ a : ℕ → Bool, ∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2

open Complexity.SAT (Word writeNat)

/-- Unary list lengths and variable indices, with one sign bit before each variable index. -/
def encode (f : CNF) : Word :=
  writeNat f.length ++ f.flatMap fun c =>
    writeNat c.length ++ c.flatMap fun l => l.2 :: writeNat l.1

/-- The binary language of encoded satisfiable exact-three formulas. -/
def Language (w : Word) : Prop :=
  ∃ f : CNF, encode f = w ∧ WellFormed f ∧ Satisfiable f

private def variableBound (f : CNF) : ℕ :=
  f.flatten.foldr (fun l b => max (l.1 + 1) b) 0

private theorem lt_foldr {xs : List Literal} {l : Literal} (h : l ∈ xs) :
    l.1 < xs.foldr (fun a b => max (a.1 + 1) b) 0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
    · exact (ih h).trans_le (le_max_right _ _)

/-- Three fresh variables for a satisfiable final clause, including on empty input. -/
@[no_expose] def variableCount (f : CNF) : ℕ := variableBound f + 3

private theorem clauseLength {f : CNF} (hf : WellFormed f)
    (c : Fin f.length) : (f[c.val]).length = 3 :=
  (hf _ (List.getElem_mem c.isLt)).1

private def getLiteral {f : CNF} (hf : WellFormed f)
    (c : Fin f.length) (j : Fin 3) : Literal :=
  f[c.val][j.val]'(by rw [clauseLength hf c]; exact j.isLt)

private theorem literalBound {f : CNF} (hf : WellFormed f)
    (c : Fin f.length) (j : Fin 3) :
    (getLiteral hf c j).1 < variableBound f :=
  lt_foldr (List.mem_flatten.mpr ⟨f[c.val], List.getElem_mem c.isLt, List.getElem_mem _⟩)

private def inputClause {f : CNF} (hf : WellFormed f)
    (c : Fin f.length) (j : Fin 3) : Lit (variableCount f) :=
  (⟨(getLiteral hf c j).1,
    (literalBound hf c j).trans_le (Nat.le_add_right _ _)⟩, (getLiteral hf c j).2)

/-- Preserve clause and slot order and append one fresh all-negative clause. -/
@[no_expose] def formula {f : CNF} (hf : WellFormed f) : Formula (variableCount f) (f.length + 1) :=
  fun c j =>
    if h : c.val < f.length then inputClause hf ⟨c.val, h⟩ j
    else (Fin.natAdd (variableBound f) j, false)

private theorem formula_input {f : CNF} (hf : WellFormed f)
    (c : Fin f.length) (j : Fin 3) : formula hf c.castSucc j = inputClause hf c j := by
  simp [formula, c.isLt]

private theorem formula_normalized {f : CNF} (hf : WellFormed f) :
    Normalized (formula hf) := by
  intro c i j hij
  by_cases hc : c.val < f.length
  · simp only [formula, dite_eq_left hc] at hij
    let a : Fin f.length := ⟨c.val, hc⟩
    have he : (getLiteral hf a i).1 = (getLiteral hf a j).1 := congrArg Fin.val hij
    have hlen := clauseLength hf a
    have hi : i.val < (f[a.val].map Prod.fst).length := by simp [hlen]
    have hj : j.val < (f[a.val].map Prod.fst).length := by simp [hlen]
    apply Fin.ext
    apply (hf f[a.val] (List.getElem_mem a.isLt)).2.eq_of_getElem_eq hi hj
    simpa only [List.getElem_map, getLiteral] using he
  · simp only [formula, dite_eq_right hc] at hij
    have h := congrArg Fin.val hij
    change variableBound f + i.val = variableBound f + j.val at h
    exact Fin.ext (Nat.add_left_cancel h)

private theorem sat_iff_input_clauses {f : CNF} (hf : WellFormed f) (a : ℕ → Bool) :
    (∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2) ↔
      ∀ c : Fin f.length, ∃ j : Fin 3, a (getLiteral hf c j).1 = (getLiteral hf c j).2 := by
  constructor
  · intro h c
    obtain ⟨l, hl, he⟩ := h f[c.val] (List.getElem_mem c.isLt)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
    exact ⟨⟨j, clauseLength hf c ▸ hj⟩, he⟩
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj⟩ := h ⟨i, hi⟩
    exact ⟨getLiteral hf ⟨i, hi⟩ j, List.getElem_mem _, hj⟩

private theorem formula_satisfiable_iff {f : CNF} (hf : WellFormed f) :
    Satisfiable f ↔ ∃ s : Fin (variableCount f) → Bool, ∀ c, Satisfies (formula hf) s c := by
  constructor
  · rintro ⟨a, ha⟩
    let s : Fin (variableCount f) → Bool :=
      fun v => if v.val < variableBound f then a v.val else false
    refine ⟨s, fun c => ?_⟩
    by_cases hc : c.val < f.length
    · obtain ⟨j, hj⟩ := (sat_iff_input_clauses hf a).mp ha ⟨c.val, hc⟩
      exact ⟨j, by simpa [formula, hc, inputClause, s, literalBound] using hj⟩
    · exact ⟨0, by simp [formula, hc, s]⟩
  · rintro ⟨s, hs⟩
    let a : ℕ → Bool := fun v => if h : v < variableCount f then s ⟨v, h⟩ else false
    refine ⟨a, (sat_iff_input_clauses hf a).mpr fun c => ?_⟩
    obtain ⟨j, hj⟩ := hs c.castSucc
    have hb : (getLiteral hf c j).1 < variableCount f := (inputClause hf c j).1.isLt
    exact ⟨j, by simpa [formula_input, inputClause, a, hb] using hj⟩

/-- Word semantics of the graph reduction for unary-prefix exact-three CNF. -/
theorem encoded_exact_three_iff_dual (w : Complexity.SAT.Word) :
    Language w ↔ ∃ f : CNF, encode f = w ∧
      ∃ hf : WellFormed f, ∃ X : Finset (Vertex (formula hf)),
        DualShortest (G (formula hf)) X (k (formula hf)) := by
  have graph (f : CNF) (hf : WellFormed f) :
      Satisfiable f ↔ ∃ X : Finset (Vertex (formula hf)),
        DualShortest (G (formula hf)) X (k (formula hf)) := by
    have hn : 3 ≤ variableCount f := Nat.le_add_left _ _
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hsat⟩ :=
      constructor_correct (formula hf) (formula_normalized hf) hn
    exact (formula_satisfiable_iff hf).trans hsat
  constructor
  · rintro ⟨f, hw, hf, hs⟩
    exact ⟨f, hw, hf, (graph f hf).mp hs⟩
  · rintro ⟨f, hw, hf, hs⟩
    exact ⟨f, hw, hf, (graph f hf).mpr hs⟩

end D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction.ExactThree
