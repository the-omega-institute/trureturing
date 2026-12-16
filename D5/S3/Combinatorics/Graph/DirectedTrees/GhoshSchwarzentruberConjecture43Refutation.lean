/- GID: D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture43Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture43Refutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture43Refutation.claim; result=D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture43Refutation.result; claim=D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture43Refutation.claim
   digest: Full Boolean bias allows a majority formula with constant probability one third. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Combinatorics.Colex
import D5.S3.Combinatorics.Graph.DirectedTrees.GhoshSchwarzentruberConjecture38Refutation

/-! A root atom in a majority formula obstructs the zero–one law of Appendix B.1. -/

namespace D5.S3.Combinatorics.Graph.DirectedTrees.GhoshSchwarzentruberConjecture43Refutation

open Filter Finset
open scoped Topology

-- Open the frozen declarations locally to preserve their identities.
open private Atom Formula Expr Formula.atom Formula.neg Formula.or Formula.nonneg
  Expr.add Expr.count Expr.scale Formula.eval Expr.eval proportion proportion_congr from
  D5.S3.Combinatorics.Graph.DirectedTrees.GhoshSchwarzentruberConjecture38Refutation

private abbrev Valuation := Atom → Bool

/-- Conjunction expressed in the paper's Boolean grammar. -/
private def conj (f g : Formula) : Formula :=
  Formula.neg (Formula.or (Formula.neg f) (Formula.neg g))

/-- The arithmetic syntax for the majority comparison of two successor counts. -/
private def comparison (f g : Formula) : Expr :=
  Expr.add (Expr.count f) (Expr.scale (-1) (Expr.count g))

/-- Appendix B permits every Boolean connective and restricts each comparison to two counts. -/
private inductive Majority : Formula → Prop
  | atom (a : Atom) : Majority (Formula.atom a)
  | neg {f : Formula} : Majority f → Majority (Formula.neg f)
  | or {f g : Formula} : Majority f → Majority g → Majority (Formula.or f g)
  | compare {f g : Formula} : Majority f → Majority g → Majority (Formula.nonneg (comparison f g))

/-- The witness is p ∧ (#q ≥ #(q ∧ ¬q)), with p indexed by false and q by true. -/
private def witness : Formula :=
  let q := Formula.atom true
  conj (Formula.atom false) (Formula.nonneg (comparison q (conj q (Formula.neg q))))

private theorem witness_majority : Majority witness := by
  unfold witness conj
  repeat constructor

private theorem eval_witness {V : Type} (succ : V → Finset V) (v : V → Valuation) (w : V) :
    Formula.eval succ v witness w = v w false := by
  simp [witness, conj, comparison, Formula.eval, Expr.eval]

/-- Two independent uniform draws give the single-vertex biased valuation. -/
private def biasedLabel (draw : Fin 3 × Fin 5) (a : Atom) : Bool :=
  if a then decide (draw.2 = 0) else decide (draw.1 = 0)

/-- The binary exponent of a valuation's integer weight. -/
private def weightIndex (v : Valuation) : ℕ :=
  (if v false then 0 else 1) + (if v true then 0 else 2)

private theorem weightIndex_injective : Function.Injective weightIndex := by
  change ∀ v w : Valuation, weightIndex v = weightIndex w → v = w
  decide

private theorem biasedLabel_fiber :
    ∀ v : Valuation, (univ.filter fun draw => biasedLabel draw = v).card = 2 ^ weightIndex v := by
  decide

private noncomputable def eventMass (event : Finset Valuation) : ℝ :=
  proportion (fun draw => biasedLabel draw ∈ event)

private theorem eventMass_eq (event : Finset Valuation) :
    eventMass event = ((∑ v ∈ event, 2 ^ weightIndex v : ℕ) : ℝ) / 15 := by
  classical
  unfold eventMass proportion
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfiber (v : Valuation) (hv : v ∈ event) :
      ((univ.filter fun draw => biasedLabel draw ∈ event).filter
        fun draw => biasedLabel draw = v).card = 2 ^ weightIndex v := by
    rw [← biasedLabel_fiber v]
    congr 1
    ext draw
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ hv, h⟩⟩
  have hcount : (univ.filter fun draw => biasedLabel draw ∈ event).card =
      ∑ v ∈ event, 2 ^ weightIndex v :=
    (card_eq_sum_card_fiberwise (f := biasedLabel) (s := univ.filter fun draw =>
      biasedLabel draw ∈ event) (t := event) (fun _ h => (mem_filter.mp h).2)).trans
      (sum_congr rfl hfiber)
  rw [hcount]
  simp

private theorem full_boolean_bias : Function.Injective eventMass := by
  let index : Valuation ↪ ℕ := ⟨weightIndex, weightIndex_injective⟩
  intro s t h
  rw [eventMass_eq, eventMass_eq] at h
  have hsum : (∑ v ∈ s, 2 ^ weightIndex v : ℕ) = ∑ v ∈ t, 2 ^ weightIndex v := by
    exact_mod_cast (div_left_inj' (by norm_num : (15 : ℝ) ≠ 0)).mp h
  apply (Finset.map_injective index)
  apply Finset.geomSum_injective (n := 2) le_rfl
  simpa only [Finset.sum_map, index, Function.Embedding.coeFn_mk] using hsum

/-- Complete Boolean adjacency matrices include the diagonal. -/
private abbrev Adjacency (n : ℕ) := Fin n → Fin n → Bool

/-- Section 4.1 fixes the distinguished vertex. Index the nonempty orders by n + 1. -/
private noncomputable def graphProbability {D : Type} [Fintype D]
    (label : D → Valuation) (f : Formula) (n : ℕ) : ℝ :=
  proportion (fun sample : (Fin (n + 1) → D) × Adjacency (n + 1) =>
    Formula.eval (fun i => univ.filter fun j => sample.2 i j = true)
      (fun i => label (sample.1 i)) f 0 = true)

private theorem card_root_event {D : Type} [Fintype D] (event : D → Prop) (n : ℕ) :
    Nat.card {v : Fin (n + 1) → D // event (v 0)} =
      Nat.card {d : D // event d} * Fintype.card D ^ n := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun v : Fin (n + 1) → D => v 0)
    (s := univ.filter fun v : Fin (n + 1) → D => event (v 0))
    (t := univ.filter event) (fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩)]
  apply sum_const_nat
  intro d hd
  have hf :
      (univ.filter fun v : Fin (n + 1) → D => event (v 0)).filter (fun v => v 0 = d) =
        univ.filter (fun v => v 0 = d) := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ (mem_filter.mp hd).2, h⟩⟩
  rw [hf]
  simpa only [Fintype.piFinset_univ, Fintype.card_fin, card_univ, Nat.add_sub_cancel] using
    (Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset D)
      (0 : Fin (n + 1)) (mem_univ d))

private theorem graphProbability_witness {D : Type} [Fintype D] [Nonempty D]
    (label : D → Valuation) (n : ℕ) :
    graphProbability label witness n = proportion (fun d => label d false = true) := by
  unfold graphProbability
  rw [proportion_congr (Equiv.refl _) (event' := fun sample => label (sample.1 0) false = true)
    (fun sample => by rw [eval_witness]; rfl)]
  unfold proportion
  let e : {sample : (Fin (n + 1) → D) × Adjacency (n + 1) //
      label (sample.1 0) false = true} ≃
      {v : Fin (n + 1) → D // label (v 0) false = true} × Adjacency (n + 1) :=
    Equiv.prodSubtypeFstEquivSubtypeProd (p := fun v : Fin (n + 1) → D => label (v 0) false = true)
  have hLabels : Fintype.card (Fin (n + 1) → D) = Fintype.card D * Fintype.card D ^ n := by
    rw [Fintype.card_pi_const, pow_succ']
  rw [Nat.card_congr e, Nat.card_prod, card_root_event (fun d => label d false = true) n,
    Nat.card_eq_fintype_card (α := Adjacency (n + 1)), Fintype.card_prod, hLabels]
  push_cast
  have hDraw : (Fintype.card D : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card D ≠ 0)
  have hAdj : (Fintype.card (Adjacency (n + 1)) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Adjacency (n + 1)) ≠ 0)
  rw [mul_assoc, mul_assoc]
  exact mul_div_mul_right _ _ (mul_ne_zero (pow_ne_zero _ hDraw) hAdj)

private theorem biased_witness_probability (n : ℕ) :
    graphProbability biasedLabel witness n = 1 / 3 := by
  rw [graphProbability_witness, proportion, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h : (univ.filter fun draw : Fin 3 × Fin 5 => biasedLabel draw false = true).card = 5 := by
    decide
  rw [h]
  norm_num

/-- For the literal Section 4.1 ratio, draws are the valuations themselves. -/
private theorem uniform_witness_probability (n : ℕ) :
    graphProbability (id : Valuation → Valuation) witness n = 1 / 2 := by
  rw [graphProbability_witness, proportion, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h : (univ.filter fun v : Valuation => id v false = true).card = 2 := by decide
  rw [h]
  norm_num [Valuation, Fintype.card_fun]

/-- Conjecture 43 specialized to the Example 42 law, over all majority formulas on p and q. -/
def claim : Prop :=
  Function.Injective eventMass →
    ∀ f : Formula, Majority f →
      ∃ l : ℝ, Tendsto (graphProbability biasedLabel f) atTop (𝓝 l) ∧ (l = 0 ∨ l = 1)

/-- The computed probability sequence has an interior limit under full Boolean bias. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨l, hl, hl01⟩ := h full_boolean_bias witness witness_majority
  have hthird : Tendsto (graphProbability biasedLabel witness) atTop (𝓝 (1 / 3 : ℝ)) :=
    tendsto_const_nhds.congr (fun n => (biased_witness_probability n).symm)
  rw [tendsto_nhds_unique hl hthird] at hl01
  norm_num at hl01

end D5.S3.Combinatorics.Graph.DirectedTrees.GhoshSchwarzentruberConjecture43Refutation

-- The repository's utility header is a single machine-readable line.
set_option linter.style.longLine false
