/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Coloring15
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Algebra.Order.BigOperators.Group.Finset]
   utility: none
   digest: Color matchings give a triangular lower bound on internal edges. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.
proof_shape and live content
Coloring.mem_active: bind-only, consumed by Events15.atCut_beforeColor.
Coloring.active_card: content, by disjoint endpoint counting.
Coloring.weight_le_internal: content, by the injection into outside active vertices.
Coloring.sum_weight_le_cap: content, by disjoint color fibers and simple-pair capacity.
-/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder15.Potential15
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Interval edge colorings on fifteen vertices and the internal matching bound. -/

set_option autoImplicit false

namespace IntervalOrder15
open Finset
open scoped BigOperators

abbrev Vertex := Fin 15
abbrev Pair := Vertex × Vertex

/-- Each edge is stored once, in increasing endpoint order. -/
def ends (e : Pair) : Finset Vertex := {e.1, e.2}

/-- A simple interval edge-coloring on fifteen labeled vertices.
The half-open spectrum can be empty, and there is no connectivity requirement. -/
structure Coloring (span : ℕ) where
  edges : Finset Pair
  color : Pair → ℕ
  ordered : ∀ e ∈ edges, e.1 < e.2
  palette : ∀ e ∈ edges, 1 ≤ color e ∧ color e ≤ span
  proper : ∀ e ∈ edges, ∀ f ∈ edges, ∀ v ∈ ends e, v ∈ ends f → color e = color f → e = f
  covers : ∀ t : ℕ, 1 ≤ t → t ≤ span → ∃ e ∈ edges, color e = t
  first : Vertex → ℕ
  stop : Vertex → ℕ
  spectrum : ∀ v : Vertex, ∀ t : ℕ,
    (∃ e ∈ edges, color e = t ∧ v ∈ ends e) ↔ first v ≤ t ∧ t < stop v

/-- Truncate to an initial color segment, preserving all fifteen vertices. -/
def Coloring.truncate {span : ℕ} (G : Coloring span) (k : ℕ) (hk : k ≤ span) : Coloring k where
  edges := G.edges.filter (fun e => G.color e ≤ k)
  color := G.color
  ordered e he := G.ordered e (mem_filter.mp he).1
  palette e he := ⟨(G.palette e (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩
  proper e he f hf v hev hfv hc :=
    G.proper e (mem_filter.mp he).1 f (mem_filter.mp hf).1 v hev hfv hc
  covers t ht ht' := by
    obtain ⟨e, he, hc⟩ := G.covers t ht (ht'.trans hk)
    exact ⟨e, mem_filter.mpr ⟨he, hc ▸ ht'⟩, hc⟩
  first := G.first
  stop v := min (G.stop v) (k + 1)
  spectrum v t := by
    rw [lt_min_iff]
    constructor
    · rintro ⟨e, he, hc, hv⟩
      obtain ⟨hl, hr⟩ := (G.spectrum v t).mp ⟨e, (mem_filter.mp he).1, hc, hv⟩
      have := (mem_filter.mp he).2
      exact ⟨hl, hr, by omega⟩
    · rintro ⟨hl, hr, hk'⟩
      obtain ⟨e, he, hc, hv⟩ := (G.spectrum v t).mpr ⟨hl, hr⟩
      exact ⟨e, mem_filter.mpr ⟨he, by omega⟩, hc, hv⟩

variable {span : ℕ}

/-- The matching belonging to a single color. -/
def Coloring.matching (G : Coloring span) (t : ℕ) : Finset Pair :=
  G.edges.filter (fun e => G.color e = t)

/-- The vertices incident with the matching of a color. -/
def Coloring.active (G : Coloring span) (t : ℕ) : Finset Vertex :=
  (G.matching t).biUnion ends

theorem Coloring.mem_active (G : Coloring span) (v : Vertex) (t : ℕ) :
    v ∈ G.active t ↔ G.first v ≤ t ∧ t < G.stop v := by
  simpa [Coloring.active, Coloring.matching, and_assoc] using G.spectrum v t

theorem Coloring.active_card (G : Coloring span) (t : ℕ) :
    (G.active t).card = 2 * (G.matching t).card := by
  unfold Coloring.active
  rw [Finset.card_biUnion]
  · rw [Finset.sum_const_nat (m := 2)]
    · omega
    · intro e he
      have hne := (G.ordered e (mem_filter.mp he).1).ne
      simp [ends, hne]
  · intro e he f hf hef
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    change e ∈ G.matching t at he
    change f ∈ G.matching t at hf
    exact hef (G.proper e (mem_filter.mp he).1 f (mem_filter.mp hf).1 v hv hv'
      ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm))

def inside (S : Finset Vertex) (E : Finset Pair) : Finset Pair :=
  E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

/-- Every matching edge that is not internal uses a distinct vertex outside S. -/
private theorem Coloring.bad_edges_card (G : Coloring span) (t : ℕ) (S : Finset Vertex) :
    ((G.matching t) \ inside S (G.matching t)).card ≤ (G.active t \ S).card := by
  let pick (e : Pair) : Vertex := if e.1 ∈ S then e.2 else e.1
  have hpick (e : Pair) : pick e ∈ ends e := by
    simp only [ends, mem_insert, mem_singleton]
    unfold pick
    split <;> simp
  apply Finset.card_le_card_of_injOn pick
  · intro e he
    change e ∈ (G.matching t) \ inside S (G.matching t) at he
    obtain ⟨hm, hbad⟩ := mem_sdiff.mp he
    apply mem_sdiff.mpr
    refine ⟨mem_biUnion.mpr ⟨e, hm, hpick e⟩, ?_⟩
    have hbad' : ¬ (e.1 ∈ S ∧ e.2 ∈ S) := fun h => hbad (mem_filter.mpr ⟨hm, h⟩)
    unfold pick
    split <;> simp_all
  · intro e he f hf h
    change e ∈ (G.matching t) \ inside S (G.matching t) at he
    change f ∈ (G.matching t) \ inside S (G.matching t) at hf
    have hm := mem_filter.mp (mem_sdiff.mp he).1
    have hn := mem_filter.mp (mem_sdiff.mp hf).1
    exact G.proper e hm.1 f hn.1 (pick e) (hpick e) (h ▸ hpick f)
      (hm.2.trans hn.2.symm)

/-- Two endpoint counts and the cost of the vertices in their symmetric difference. -/
theorem Coloring.weight_le_internal (G : Coloring span) (t x y b : ℕ) (S : Finset Vertex)
    (hS : S.card = 2 * b)
    (hd : (S \ G.active t).card + (G.active t \ S).card ≤ 2 * max (x - y) (y - x)) :
    weight x b y ≤ ((inside S (G.matching t)).card : ℤ) := by
  have hcard := G.active_card t
  have hbad := G.bad_edges_card t S
  have hinside : inside S (G.matching t) ⊆ G.matching t := filter_subset _ _
  have hsplit := Finset.card_sdiff_add_card_eq_card hinside
  have hdiff₁ := Finset.card_sdiff_add_card_inter S (G.active t)
  have hdiff₂ := Finset.card_sdiff_add_card_inter (G.active t) S
  rw [inter_comm] at hdiff₂
  unfold weight
  omega

private theorem Coloring.internal_cap (G : Coloring span) (S : Finset Vertex) (b : ℕ)
    (hS : S.card = 2 * b) :
    ((inside S G.edges).card : ℤ) ≤ (b : ℤ) * (2 * (b : ℤ) - 1) := by
  have hc : (inside S G.edges).card ≤ (S.card).choose 2 := by
    rw [← Finset.card_product_filter_lt]
    apply Finset.card_le_card
    intro e he
    obtain ⟨he, hu, hv⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, G.ordered e he⟩
  by_cases hb : b = 0
  · subst b
    simp_all
  · rw [hS, Nat.choose_two_right, show 2 * b * (2 * b - 1) =
      (b * (2 * b - 1)) * 2 by ring, Nat.mul_div_cancel _ (by decide)] at hc
    have hc' : ((inside S G.edges).card : ℤ) ≤ (↑(b * (2 * b - 1)) : ℤ) :=
      Int.ofNat_le.mpr hc
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * b), Nat.cast_mul] at hc'
    exact hc'

set_option maxHeartbeats 600000 in
-- The fiberwise cardinality calculation elaborates a sum over Fin 24.
theorem Coloring.sum_weight_le_cap (G : Coloring 24) (coord : Fin 24 → ℕ) (x b : ℕ)
    (S : Finset Vertex) (hS : S.card = 2 * b)
    (hd : ∀ t : Fin 24, (S \ G.active (t.val + 1)).card +
      (G.active (t.val + 1) \ S).card ≤ 2 * max (x - coord t) (coord t - x)) :
    (∑ t, weight x b (coord t)) ≤ (b : ℤ) * (2 * (b : ℤ) - 1) := by
  let idx (e : Pair) : Fin 24 := ⟨(G.color e - 1) % 24, Nat.mod_lt _ (by decide)⟩
  have hidx (e : Pair) (he : e ∈ G.edges) : (idx e).val + 1 = G.color e := by
    have ⟨hl, hr⟩ := G.palette e he
    change ((G.color e - 1) % 24) + 1 = G.color e
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hfiber (t : Fin 24) :
      inside S (G.matching (t.val + 1)) = (inside S G.edges).filter (fun e => idx e = t) := by
    ext e
    simp only [inside, matching, mem_filter, ← Fin.val_inj]
    constructor
    · rintro ⟨⟨he, hc⟩, hu, hv⟩
      exact ⟨⟨he, hu, hv⟩, by have := hidx e he; omega⟩
    · rintro ⟨⟨he, hu, hv⟩, hc⟩
      exact ⟨⟨he, by have := hidx e he; omega⟩, hu, hv⟩
  have hsum : (∑ t : Fin 24, (inside S (G.matching (t.val + 1))).card) =
      (inside S G.edges).card := by
    simp_rw [hfiber]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  calc
    _ ≤ ∑ t : Fin 24, ((inside S (G.matching (t.val + 1))).card : ℤ) :=
      Finset.sum_le_sum fun t _ => G.weight_le_internal (t.val + 1) x (coord t) b S hS (hd t)
    _ = ((inside S G.edges).card : ℤ) := by rw [← Nat.cast_sum, hsum]
    _ ≤ _ := G.internal_cap S b hS

end IntervalOrder15
