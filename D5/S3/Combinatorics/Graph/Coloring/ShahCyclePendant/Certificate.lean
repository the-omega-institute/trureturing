/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Certificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sound SAT clause interpretations for the bipartite and marked octagon Ramsey cases. -/

import D5.S0.Certificates.LRATUnsatisfiable
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Unbalanced

/-! Clause soundness for the CNFs used in the high-degree cases. -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant

open Sat Set

local instance : Membership Literal Clause := inferInstanceAs (Membership Literal (List Literal))

/-- The zero-based DIMACS variable for a crossing entry in row-major order. -/
def crossVariableIndex {n : ℕ} (i : Fin 8) (j : Fin n) : ℕ :=
  (finProdFinEquiv (i, j)).val

/-- A positive literal records a red entry. -/
def positiveCrossLiteral {n : ℕ} (i : Fin 8) (j : Fin n) : Literal :=
  .pos (crossVariableIndex i j)

/-- A negative literal records a blue entry. -/
def negativeCrossLiteral {n : ℕ} (i : Fin 8) (j : Fin n) : Literal :=
  .neg (crossVariableIndex i j)

private def valuation {n : ℕ} (red : Fin 8 → Fin n → Bool) : Valuation :=
  fun k => ∃ i j, crossVariableIndex i j = k ∧ red i j = true

private theorem valuation_at {n : ℕ} (red : Fin 8 → Fin n → Bool) (i : Fin 8) (j : Fin n) :
    valuation red (crossVariableIndex i j) ↔ red i j = true := by
  refine ⟨?_, fun h => ⟨i, j, rfl, h⟩⟩
  rintro ⟨u, w, hu, h⟩
  have he := finProdFinEquiv.injective (Fin.ext hu)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact h

private theorem satisfies_of_no_falsification (v : Valuation) (c : List Literal) :
    (¬ ∀ l ∈ c, v.neg l) → v.satisfies c := by
  induction c with
  | nil =>
    intro h
    exact h (by simp)
  | cons l c ih =>
    intro h hl
    apply ih
    intro hc
    exact h (by
      intro l' hl'
      rcases List.mem_cons.mp hl' with rfl | hl'
      · exact hl
      · exact hc l' hl')

private theorem red_of_false_negative {n : ℕ} {red : Fin 8 → Fin n → Bool}
    {i : Fin 8} {j : Fin n} (h : (valuation red).neg (negativeCrossLiteral i j)) :
    red i j = true := (valuation_at _ _ _).mp h

private theorem blue_of_false_positive {n : ℕ} {red : Fin 8 → Fin n → Bool}
    {i : Fin 8} {j : Fin n} (h : (valuation red).neg (positiveCrossLiteral i j)) :
    red i j = false := Bool.eq_false_iff.mpr (fun he => h ((valuation_at _ _ _).mpr he))

/-- Each retained bipartite clause contains the six negative literals for a
red path, or the eight positive literals for a blue cycle. -/
inductive BipartiteClause (c : Clause) : Prop
  | path (a : Fin 4 ↪ Fin 8) (b : Fin 3 ↪ Fin 6)
      (h : ∀ i : Fin 3, negativeCrossLiteral (a i.castSucc) (b i) ∈ c ∧ negativeCrossLiteral (a i.succ) (b i) ∈ c)
  | cycle (a : Fin 4 ↪ Fin 8) (b : Fin 4 ↪ Fin 6)
      (h : ∀ i : Fin 4, positiveCrossLiteral (a i) (b i) ∈ c ∧ positiveCrossLiteral (a (i + 1)) (b i) ∈ c)

private theorem BipartiteClause.witness_of_false {c : Clause} {red : Fin 8 → Fin 6 → Bool}
    (hc : BipartiteClause c) (hf : ∀ l ∈ c, (valuation red).neg l) :
    RedPathSeven red ∨ BlueCycleEight red := by
  cases hc with
  | path a b h =>
    exact Or.inl ⟨a, b, fun i => ⟨red_of_false_negative (hf _ (h i).1),
      red_of_false_negative (hf _ (h i).2)⟩⟩
  | cycle a b h =>
    exact Or.inr ⟨a, b, fun i => ⟨blue_of_false_positive (hf _ (h i).1),
      blue_of_false_positive (hf _ (h i).2)⟩⟩

/-- Refuting a CNF whose clauses are justified by paths or cycles proves
the bipartite alternative for every red assignment. -/
theorem bipartiteAlternative_of_refutation {cnf : Fmla}
    (hclauses : ∀ c ∈ cnf, BipartiteClause c)
    (hrefute : D5.S0.Certificates.LRATUnsatisfiable.Refutation cnf) : BipartiteAlternative := by
  intro red
  by_contra havoids
  apply hrefute.sound (valuation red)
  exact ⟨fun c hc => satisfies_of_no_falsification _ _
    (fun hf => havoids ((hclauses c hc).witness_of_false hf))⟩

/-- The unordered crossing pair has one vertex on each side. -/
def CrossingPair (x y : MatrixVertex) (i j : Fin 8) : Prop :=
  (x = .inl i ∧ y = .inr j) ∨ (x = .inr j ∧ y = .inl i)

/-- Falsifying one of these same-polarity pairs forces the corresponding entries equal. -/
def ContainsEqualPair {n : ℕ} (c : Clause) (i : Fin 8) (j : Fin n) (i' : Fin 8) (j' : Fin n) : Prop :=
  (positiveCrossLiteral i j ∈ c ∧ positiveCrossLiteral i' j' ∈ c) ∨ (negativeCrossLiteral i j ∈ c ∧ negativeCrossLiteral i' j' ∈ c)

private theorem equal_of_false_pair {n : ℕ} {c : Clause} {red : Fin 8 → Fin n → Bool}
    (hf : ∀ l ∈ c, (valuation red).neg l)
    {i i' : Fin 8} {j j' : Fin n} (h : ContainsEqualPair c i j i' j') : red i j = red i' j' := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact (blue_of_false_positive (hf _ h)).trans (blue_of_false_positive (hf _ h')).symm
  · exact (red_of_false_negative (hf _ h)).trans (red_of_false_negative (hf _ h')).symm

/-- A clause forbids the first lexicographic inversion of two rows. -/
def RowOrderClause {n : ℕ} (a : ℕ) (c : Clause) (i j : Fin 8) (k : Fin n) : Prop :=
  i < j ∧ (i.val < a ↔ j.val < a) ∧
    (∀ l < k, ContainsEqualPair c i l j l) ∧
    positiveCrossLiteral i k ∈ c ∧ negativeCrossLiteral j k ∈ c

/-- A clause forbids the first lexicographic inversion of two columns. -/
def ColumnOrderClause {n : ℕ} (b : ℕ) (c : Clause) (i j : Fin n) (k : Fin 8) : Prop :=
  i < j ∧ (i.val < b ↔ j.val < b) ∧
    (∀ l < k, ContainsEqualPair c l i l j) ∧
    positiveCrossLiteral k i ∈ c ∧ negativeCrossLiteral k j ∈ c

private theorem not_false_of_rowOrder {n a : ℕ} {red : Fin 8 → Fin n → Bool} {c : Clause}
    {i j : Fin 8} {k : Fin n} (h : RowOrderClause a c i j k) (rows : RowsDecreasing a red)
    (hf : ∀ l ∈ c, (valuation red).neg l) : False :=
  rows i j h.1 h.2.1 k (fun l hl => equal_of_false_pair hf (h.2.2.1 l hl))
    ⟨blue_of_false_positive (hf _ h.2.2.2.1), red_of_false_negative (hf _ h.2.2.2.2)⟩

private theorem not_false_of_columnOrder {n b : ℕ} {red : Fin 8 → Fin n → Bool} {c : Clause}
    {i j : Fin n} {k : Fin 8} (h : ColumnOrderClause b c i j k)
    (columns : ColumnsDecreasing b red) (hf : ∀ l ∈ c, (valuation red).neg l) : False :=
  columns i j h.1 h.2.1 k (fun l hl => equal_of_false_pair hf (h.2.2.1 l hl))
    ⟨blue_of_false_positive (hf _ h.2.2.2.1), red_of_false_negative (hf _ h.2.2.2.2)⟩

/-- The paths and cycles are supplemented by order clauses with a single block on each axis. -/
inductive OrderedBipartiteClause (c : Clause) : Prop
  | graph (h : BipartiteClause c)
  | row (i j : Fin 8) (k : Fin 6) (h : RowOrderClause 0 c i j k)
  | column (i j : Fin 6) (k : Fin 8) (h : ColumnOrderClause 0 c i j k)

/-- Every matrix has a simultaneously sorted relabeling. Its path and cycle
witnesses transport back along the row and column permutations. -/
theorem bipartiteAlternative_of_ordered_refutation {cnf : Fmla}
    (hclauses : ∀ c ∈ cnf, OrderedBipartiteClause c)
    (hrefute : D5.S0.Certificates.LRATUnsatisfiable.Refutation cnf) : BipartiteAlternative := by
  intro red
  obtain ⟨p, q, _, _, hrows, hcolumns⟩ := lex_relabel 0 0 red
  let sorted : Fin 8 → Fin 6 → Bool := fun i j => red (p i) (q j)
  suffices h : RedPathSeven sorted ∨ BlueCycleEight sorted by
    rcases h with ⟨a, b, h⟩ | ⟨a, b, h⟩
    · exact Or.inl ⟨a.trans p.toEmbedding, b.trans q.toEmbedding, h⟩
    · exact Or.inr ⟨a.trans p.toEmbedding, b.trans q.toEmbedding, h⟩
  by_contra havoids
  apply hrefute.sound (valuation sorted)
  refine ⟨fun c hc => satisfies_of_no_falsification _ _ (fun hf => ?_)⟩
  cases hclauses c hc with
  | graph h => exact havoids (h.witness_of_false hf)
  | row i j k h => exact not_false_of_rowOrder h hrows hf
  | column i j k h => exact not_false_of_columnOrder h hcolumns hf

/-- The marked CNFs use row clauses, path clauses, and the two kinds of
lexicographic clauses. A clause can contain more literals than its witness requires. -/
inductive MarkedClause (a b : ℕ) (c : Clause) : Prop
  | row (i : Fin 8) (s : Set (Fin 8))
      (hs : (if i.val < a then 5 ≤ s.ncard else 4 ≤ s.ncard))
      (h : ∀ j ∈ s, positiveCrossLiteral i j ∈ c)
  | path (p : Fin 7 ↪ MatrixVertex) (hstart : IsMarked a b (p 0)) (hend : IsMarked a b (p 6))
      (hleaves : 5 ≤ ({w | IsMarked a b w} \ range p).ncard)
      (h : ∀ k : Fin 6, ∃ i j, CrossingPair (p k.castSucc) (p k.succ) i j ∧ negativeCrossLiteral i j ∈ c)
  | rowOrder (i j k : Fin 8) (hij : i < j) (hmark : i.val < a ↔ j.val < a)
      (hprefix : ∀ l < k, ContainsEqualPair c i l j l)
      (hfirst : positiveCrossLiteral i k ∈ c) (hsecond : negativeCrossLiteral j k ∈ c)
  | columnOrder (i j k : Fin 8) (hij : i < j) (hmark : i.val < b ↔ j.val < b)
      (hprefix : ∀ l < k, ContainsEqualPair c l i l j)
      (hfirst : positiveCrossLiteral k i ∈ c) (hsecond : negativeCrossLiteral k j ∈ c)

/-- An LRAT refutation of a marked formula excludes the corresponding avoiding
matrix once each initial clause has its graph or order witness. -/
theorem not_avoidingMatrix_of_refutation {a b : ℕ} {cnf : Fmla}
    (hclauses : ∀ c ∈ cnf, MarkedClause a b c)
    (hrefute : D5.S0.Certificates.LRATUnsatisfiable.Refutation cnf)
    (red : Fin 8 → Fin 8 → Bool) : ¬ AvoidingMatrix a b red := by
  intro avoid
  apply hrefute.sound (valuation red)
  refine ⟨fun c hc => satisfies_of_no_falsification _ _ (fun hf => ?_)⟩
  cases hclauses c hc with
  | row i s hs h =>
    obtain ⟨j, hj, hr⟩ := avoid.rows i s hs
    exact Bool.false_ne_true ((blue_of_false_positive (hf _ (h j hj))).symm.trans hr)
  | path p hstart hend hleaves h =>
    obtain ⟨k, hk⟩ := avoid.paths p hstart hend hleaves
    obtain ⟨i, j, hcross, hlit⟩ := h k
    have hr : red i j = true := red_of_false_negative (hf _ hlit)
    apply hk
    rcases hcross with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;> exact hr
  | rowOrder i j k hij hmark hprefix hfirst hsecond =>
    exact not_false_of_rowOrder ⟨hij, hmark, hprefix, hfirst, hsecond⟩ avoid.rowOrder hf
  | columnOrder i j k hij hmark hprefix hfirst hsecond =>
    exact not_false_of_columnOrder ⟨hij, hmark, hprefix, hfirst, hsecond⟩ avoid.columnOrder hf

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
