/- GID: D5/S3/Combinatorics/Graph/Distances/HierarchicalProductAdjacencyTable
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/HierarchicalProductAdjacencyTable
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Marked-factor rows determine the hierarchical product adjacency entries. -/

module

public import D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
public import Mathlib.Data.Fintype.Option

/-!
# Adjacency tables of hierarchical products

The graph is the generalized hierarchical product of arXiv:2101.10012v2,
Section 2.1, with the adjacency-distance constraints of Definition 3.1 in
Khan, Hayat and Haidar (arXiv:2612.29991v1). The marked set determines
which individual vertices can have edges across layers.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Distances.HierarchicalProductAdjacencyTable

open D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
open D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
  (Feasible adjacencyEntry cap minimum le_minimum_iff le_two_minima_iff le_cap_sum_iff
    distance_ne_two adjacencyEntry_le_iff)

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

/-- The product has the factor edges within a layer and an edge across
layers only at the same marked vertex over an edge of the layer graph. -/
def hierarchicalProduct (G : SimpleGraph V) (U : Finset V)
    (H : SimpleGraph I) : SimpleGraph (V × I) where
  Adj x y :=
    if x.2 = y.2 then G.Adj x.1 y.1 else x.1 = y.1 ∧ x.1 ∈ U ∧ H.Adj x.2 y.2
  symm := ⟨by
    rintro ⟨x, i⟩ ⟨y, j⟩
    by_cases h : i = j
    · simpa [h] using (G.adj_symm (u := x) (v := y))
    · have h' : j ≠ i := Ne.symm h
      simp only [ite_eq_right h, ite_eq_right h']
      rintro ⟨rfl, hx, hij⟩
      exact ⟨rfl, hx, H.adj_symm hij⟩⟩
  loopless := ⟨by rintro ⟨x, i⟩; simp⟩

variable (G : SimpleGraph V) (U : Finset V) (H : SimpleGraph I)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

instance hierarchicalProductDecidableRel : DecidableRel (hierarchicalProduct G U H).Adj :=
  fun x y => inferInstanceAs (Decidable
    (if x.2 = y.2 then G.Adj x.1 y.1 else x.1 = y.1 ∧ x.1 ∈ U ∧ H.Adj x.2 y.2))

/-- Each marked vertex is a separate class, and `none` is the unmarked class. -/
abbrev Class (U : Finset V) := Option (↥U)

def vertexClass (x : V) : Class U :=
  if hx : x ∈ U then some ⟨x, hx⟩ else none

/-- The external target presents its marked class over a layer edge. -/
def externalRule {C : Type*} (i j : I) (target : Option C) : Option C :=
  if H.Adj i j then target else none

/-- A rule of `none` gives distance two to every class. -/
def externalDistance {C : Type*} [DecidableEq C] (rule landmark : Option C) : ℕ :=
  if rule.isSome ∧ landmark = rule then 1 else 2

private theorem isSome_vertexClass_eq (z x : V) :
    (vertexClass U x).isSome ∧ vertexClass U z = vertexClass U x ↔ z = x ∧ z ∈ U := by
  by_cases he : z = x
  · subst z
    by_cases hx : x ∈ U <;> simp [vertexClass, hx]
  · by_cases hx : x ∈ U <;> by_cases hz : z ∈ U <;> simp [vertexClass, hx, hz, he]

omit [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
private theorem same_adj (i : I) (z x : V) :
    (hierarchicalProduct G U H).Adj (z, i) (x, i) ↔ G.Adj z x := by
  simp [hierarchicalProduct]

omit [DecidableRel G.Adj] in
private theorem different_adj {i j : I} (h : i ≠ j) (z x : V) :
    (hierarchicalProduct G U H).Adj (z, i) (x, j) ↔
      (externalRule H i j (vertexClass U x)).isSome ∧
        vertexClass U z = externalRule H i j (vertexClass U x) := by
  by_cases he : H.Adj i j <;>
    simp [hierarchicalProduct, h, externalRule, he, isSome_vertexClass_eq]

private theorem same_distance (i : I) (z x : V) :
    adjDistance (hierarchicalProduct G U H) (z, i) (x, i) = adjDistance G z x := by
  simp [adjDistance, same_adj]

private theorem different_distance {i j : I} (h : i ≠ j) (z x : V) :
    adjDistance (hierarchicalProduct G U H) (z, i) (x, j) =
      externalDistance (externalRule H i j (vertexClass U x)) (vertexClass U z) := by
  simp [adjDistance, h, externalDistance, different_adj G U H h]

/-- The two class-indexed vectors and the two class-pair matrices of one row.
Every coordinate belongs to `Fin (k + 1)`. -/
structure Row (C : Type*) (k : ℕ) where
  counts : C → Fin (k + 1)
  within : C → C → Fin (k + 1)
  external : C → C → Fin (k + 1)
  outside : C → Fin (k + 1)

variable [Fintype V]

def classCount (S : Finset V) (s : Class U) : ℕ :=
  (S.filter fun z => vertexClass U z = s).card

def targets (t : Class U) : Finset V :=
  Finset.univ.filter fun x => vertexClass U x = t

def pairs (t u : Class U) : Finset (V × V) :=
  Finset.univ.filter fun xy => xy.1 ≠ xy.2 ∧ vertexClass U xy.1 = t ∧ vertexClass U xy.2 = u

def localExternal (S : Finset V) (x : V) (rule : Class U) : ℕ :=
  (S.filter fun z => adjDistance G z x ≠ externalDistance rule (vertexClass U z)).card

/-- All coordinates are realized by the same local set. Each empty
minimum is the top element of `Fin (k + 1)`, with value `k`. -/
def signature (k : ℕ) (S : Finset V) : Row (Class U) k where
  counts s := cap k (classCount U S s)
  within t u := minimum k (pairs U t u) fun xy => (distinguishers G S xy.1 xy.2).card
  external t p := minimum k (targets U t) fun x => localExternal G U S x p
  outside t := minimum k (targets U t) fun x => (outside G S x).card

variable [Fintype I]

private def layerEquiv : (Σ _ : I, V) ≃ V × I :=
  (Equiv.sigmaEquivProd I V).trans (Equiv.prodComm I V)

private def assemble (A : I → Finset V) : Finset (V × I) :=
  (RootedProductAdjacencyTable.assemble A).map layerEquiv.toEmbedding

omit [DecidableEq V] [DecidableEq I] [Fintype V] in
private theorem card_assemble (A : I → Finset V) :
    (assemble A).card = ∑ i, (A i).card := by
  rw [assemble, Finset.card_map, RootedProductAdjacencyTable.assemble, Finset.card_sigma]

omit [DecidableEq V] [DecidableEq I] [Fintype V] in
private theorem card_assemble_filter (A : I → Finset V)
    (p : V × I → Prop) [DecidablePred p] :
    ((assemble A).filter p).card = ∑ i, ((A i).filter fun z => p (z, i)).card := by
  rw [assemble, Finset.filter_map, Finset.card_map,
    RootedProductAdjacencyTable.assemble, Finset.filter_sigma, Finset.card_sigma]
  rfl

/-- Sum counts of the classes satisfying the external test in the given layers. -/
def externalSum {C : Type*} [Fintype C] (counts : I → C → ℕ)
    (layers : Finset I) (p : I → C → Prop) [∀ i, DecidablePred (p i)] : ℕ :=
  ∑ i ∈ layers, ∑ s ∈ Finset.univ.filter (p i), counts i s

/-- In a layer distinct from both targets, a class contributes precisely
when its two hypothetical external distances differ. -/
def separates {C : Type*} [DecidableEq C] (i j l : I) (t u s : Option C) : Prop :=
  externalDistance (externalRule H l i t) s ≠ externalDistance (externalRule H l j u) s

instance separatesDecidable {C : Type*} [DecidableEq C] (i j l : I) (t u s : Option C) :
    Decidable (separates H i j l t u s) :=
  inferInstanceAs (Decidable
    (externalDistance (externalRule H l i t) s ≠ externalDistance (externalRule H l j u) s))

def adjacentClass {C : Type*} (i j : I) (t s : Option C) : Prop :=
  (externalRule H j i t).isSome ∧ s = externalRule H j i t

instance adjacentClassDecidable {C : Type*} [DecidableEq C] (i j : I) (t s : Option C) :
    Decidable (adjacentClass H i j t s) :=
  inferInstanceAs (Decidable ((externalRule H j i t).isSome ∧ s = externalRule H j i t))

/-- All tests use the layer graph and the capped rows. For the closed
neighborhood the row uses the constant-distance-two rule. -/
def Compatible {C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}
    (a b : ℕ) (Q : I → Row (Option C) k) : Prop :=
  let count i s := ((Q i).counts s).val
  (∀ i t u, k ≤ ((Q i).within t u).val +
    externalSum count (Finset.univ.erase i) (fun l => separates H i i l t u)) ∧
  (∀ i j, i ≠ j → ∀ t u, k ≤
    ((Q i).external t (externalRule H i j u)).val +
    ((Q j).external u (externalRule H j i t)).val +
    externalSum count ((Finset.univ.erase i).erase j) (fun l => separates H i j l t u)) ∧
  (∀ i t, a ≤ ((Q i).outside t).val +
    externalSum count (Finset.univ.erase i) (fun l s => ¬ adjacentClass H i l t s)) ∧
  (∀ i t, b ≤ ((Q i).external t none).val +
    externalSum count (Finset.univ.erase i) (fun l => adjacentClass H i l t))

omit [DecidableEq I] [Fintype V] [Fintype I] in
private theorem sum_classCount (A : I → Finset V) (L : Finset I)
    (p : I → Class U → Prop) [∀ i, DecidablePred (p i)] :
    externalSum (fun i => classCount U (A i)) L p =
      ∑ i ∈ L, ((A i).filter fun z => p i (vertexClass U z)).card := by
  unfold externalSum
  apply Finset.sum_congr rfl
  intro i _
  simpa [classCount] using
    (Finset.sum_card_fiberwise_eq_card_filter (A i) (Finset.univ.filter (p i)) (vertexClass U))

omit [DecidableEq I] [Fintype V] [Fintype I] in
private theorem le_externalSum_iff (A : I → Finset V) (L : Finset I)
    (p : I → Class U → Prop) [∀ i, DecidablePred (p i)] {k t c : ℕ} (ht : t ≤ k) :
    t ≤ c + externalSum (fun i s => (cap k (classCount U (A i) s)).val) L p ↔
      t ≤ c + externalSum (fun i => classCount U (A i)) L p := by
  have hs (n : ℕ) : t ≤ c + n ↔ t - c ≤ n := by omega
  simp only [hs, externalSum, Finset.sum_sigma', cap]
  exact le_cap_sum_iff ((Nat.sub_le t c).trans ht) _ _

omit [Fintype V] in
private theorem within_count (A : I → Finset V) (i : I) (x y : V) :
    (distinguishers (hierarchicalProduct G U H) (assemble A) (x, i) (y, i)).card =
      (distinguishers G (A i) x y).card +
      externalSum (fun l => classCount U (A l)) (Finset.univ.erase i)
        (fun l => separates H i i l (vertexClass U x) (vertexClass U y)) := by
  rw [distinguishers, card_assemble_filter, sum_classCount]
  let f (l : I) := ((A l).filter fun z =>
    adjDistance (hierarchicalProduct G U H) (z, l) (x, i) ≠
      adjDistance (hierarchicalProduct G U H) (z, l) (y, i)).card
  change ∑ l, f l = _
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  simp only [f, same_distance G U H, distinguishers]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro z _
  simp only [different_distance G U H (Finset.mem_erase.mp hl).1, separates]

omit [Fintype V] in
private theorem cross_count (A : I → Finset V) {i j : I} (hij : i ≠ j) (x y : V) :
    (distinguishers (hierarchicalProduct G U H) (assemble A) (x, i) (y, j)).card =
      localExternal G U (A i) x (externalRule H i j (vertexClass U y)) +
      localExternal G U (A j) y (externalRule H j i (vertexClass U x)) +
      externalSum (fun l => classCount U (A l)) ((Finset.univ.erase i).erase j)
        (fun l => separates H i j l (vertexClass U x) (vertexClass U y)) := by
  rw [distinguishers, card_assemble_filter, sum_classCount]
  let f (l : I) := ((A l).filter fun z =>
    adjDistance (hierarchicalProduct G U H) (z, l) (x, i) ≠
      adjDistance (hierarchicalProduct G U H) (z, l) (y, j)).card
  change ∑ l, f l = _
  have hj : j ∈ (Finset.univ : Finset I).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) f hj, ← Nat.add_assoc]
  have hi : f i = localExternal G U (A i) x (externalRule H i j (vertexClass U y)) := by
    simp only [f, same_distance G U H, different_distance G U H hij, localExternal]
  have hj' : f j = localExternal G U (A j) y (externalRule H j i (vertexClass U x)) := by
    simp only [f, same_distance G U H, different_distance G U H (Ne.symm hij), localExternal]
    congr 1
    exact Finset.filter_congr fun _ _ => ne_comm
  rw [hi, hj']
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨hlj, hli⟩ := Finset.mem_erase.mp hl
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro z _
  simp only [different_distance G U H (Finset.mem_erase.mp hli).1,
    different_distance G U H hlj, separates]

omit [Fintype V] in
private theorem outside_count (A : I → Finset V) (i : I) (x : V) :
    (outside (hierarchicalProduct G U H) (assemble A) (x, i)).card =
      (outside G (A i) x).card +
      externalSum (fun l => classCount U (A l)) (Finset.univ.erase i)
        (fun l s => ¬ adjacentClass H i l (vertexClass U x) s) := by
  rw [outside, card_assemble_filter, sum_classCount]
  let f (l : I) := ((A l).filter fun z => ¬(hierarchicalProduct G U H).Adj (z, l) (x, i)).card
  change ∑ l, f l = _
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  simp only [f, same_adj G U H, outside]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro z _
  simp only [different_adj G U H (Finset.mem_erase.mp hl).1, adjacentClass]

omit [Fintype V] in
private theorem closed_count (A : I → Finset V) (i : I) (x : V) :
    ((assemble A).filter fun z => (hierarchicalProduct G U H).Adj z (x, i) ∨ z = (x, i)).card =
      localExternal G U (A i) x none +
      externalSum (fun l => classCount U (A l)) (Finset.univ.erase i)
        (fun l => adjacentClass H i l (vertexClass U x)) := by
  rw [card_assemble_filter, sum_classCount]
  let f (l : I) := ((A l).filter fun z =>
    (hierarchicalProduct G U H).Adj (z, l) (x, i) ∨ (z, l) = (x, i)).card
  change ∑ l, f l = _
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  have hi : f i = localExternal G U (A i) x none := by
    simp [f, same_adj G U H, localExternal, externalDistance, distance_ne_two]
  rw [hi]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have hli := (Finset.mem_erase.mp hl).1
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro z _
  simp [hli, different_adj G U H hli, adjacentClass]

private theorem within_minimum_iff (A : I → Finset V) (k : ℕ) (i : I) (t u : Class U) :
    k ≤ ((signature G U k (A i)).within t u).val +
      externalSum (fun l s => ((signature G U k (A l)).counts s).val) (Finset.univ.erase i)
        (fun l => separates H i i l t u) ↔
    ∀ x y : V, x ≠ y → vertexClass U x = t → vertexClass U y = u →
      k ≤ (distinguishers (hierarchicalProduct G U H) (assemble A) (x, i) (y, i)).card := by
  change k ≤ (minimum k (pairs U t u) _).val +
    externalSum (fun l s => (cap k (classCount U (A l) s)).val) _ _ ↔ _
  rw [le_externalSum_iff U A _ _ le_rfl, le_minimum_iff le_rfl]
  simp only [Prod.forall, pairs, Finset.mem_filter, Finset.mem_univ, true_and, and_imp,
    within_count G U H A]
  constructor
  · intro h x y hxy hx hy
    simpa only [hx, hy] using h x y hxy hx hy
  · intro h x y hxy hx hy
    simpa only [hx, hy] using h x y hxy hx hy

private theorem cross_minimum_iff (A : I → Finset V) (k : ℕ) {i j : I} (hij : i ≠ j)
    (t u : Class U) :
    k ≤ ((signature G U k (A i)).external t (externalRule H i j u)).val +
      ((signature G U k (A j)).external u (externalRule H j i t)).val +
      externalSum (fun l s => ((signature G U k (A l)).counts s).val)
        ((Finset.univ.erase i).erase j) (fun l => separates H i j l t u) ↔
    ∀ x y : V, vertexClass U x = t → vertexClass U y = u →
      k ≤ (distinguishers (hierarchicalProduct G U H) (assemble A) (x, i) (y, j)).card := by
  change k ≤ (minimum k (targets U t) _).val + (minimum k (targets U u) _).val +
    externalSum (fun l s => (cap k (classCount U (A l) s)).val) _ _ ↔ _
  rw [le_externalSum_iff U A _ _ le_rfl, le_two_minima_iff le_rfl]
  simp only [targets, Finset.mem_filter, Finset.mem_univ, true_and, cross_count G U H A hij]
  constructor
  · intro h x y hx hy
    simpa only [hx, hy] using h x hx y hy
  · intro h x hx y hy
    simpa only [hx, hy] using h x y hx hy

private theorem outside_minimum_iff (A : I → Finset V) {k a : ℕ} (ha : a ≤ k)
    (i : I) (t : Class U) :
    a ≤ ((signature G U k (A i)).outside t).val +
      externalSum (fun l s => ((signature G U k (A l)).counts s).val) (Finset.univ.erase i)
        (fun l s => ¬ adjacentClass H i l t s) ↔
    ∀ x : V, vertexClass U x = t →
      a ≤ (outside (hierarchicalProduct G U H) (assemble A) (x, i)).card := by
  change a ≤ (minimum k (targets U t) _).val +
    externalSum (fun l s => (cap k (classCount U (A l) s)).val) _ _ ↔ _
  rw [le_externalSum_iff U A _ _ ha, le_minimum_iff ha]
  simp only [targets, Finset.mem_filter, Finset.mem_univ, true_and, outside_count G U H A]
  exact forall_congr' fun x => imp_congr_right fun hx => by rw [hx]

private theorem closed_minimum_iff (A : I → Finset V) {k b : ℕ} (hb : b ≤ k)
    (i : I) (t : Class U) :
    b ≤ ((signature G U k (A i)).external t none).val +
      externalSum (fun l s => ((signature G U k (A l)).counts s).val) (Finset.univ.erase i)
        (fun l => adjacentClass H i l t) ↔
    ∀ x : V, vertexClass U x = t →
      b ≤ ((assemble A).filter
        fun z => (hierarchicalProduct G U H).Adj z (x, i) ∨ z = (x, i)).card := by
  change b ≤ (minimum k (targets U t) _).val +
    externalSum (fun l s => (cap k (classCount U (A l) s)).val) _ _ ↔ _
  rw [le_externalSum_iff U A _ _ hb, le_minimum_iff hb]
  simp only [targets, Finset.mem_filter, Finset.mem_univ, true_and, closed_count G U H A]
  exact forall_congr' fun x => imp_congr_right fun hx => by rw [hx]

private theorem feasible_iff_compatible (A : I → Finset V) {k a b : ℕ}
    (ha : a ≤ k) (hb : b ≤ k) :
    Feasible (hierarchicalProduct G U H) k a b (assemble A) ↔
      Compatible H a b (fun i => signature G U k (A i)) := by
  constructor
  · rintro ⟨hgen, hout, hclosed⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t u
      apply (within_minimum_iff G U H A k i t u).mpr
      intro x y hxy _ _
      exact hgen (x, i) (y, i) (fun he => hxy (congrArg Prod.fst he))
    · intro i j hij t u
      apply (cross_minimum_iff G U H A k hij t u).mpr
      intro x y _ _
      exact hgen (x, i) (y, j) (fun he => hij (congrArg Prod.snd he))
    · intro i t
      exact (outside_minimum_iff G U H A ha i t).mpr fun x _ => hout (x, i)
    · intro i t
      exact (closed_minimum_iff G U H A hb i t).mpr fun x _ => hclosed (x, i)
  · rintro ⟨hwithin, hcross, hout, hclosed⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, i⟩ ⟨y, j⟩ hxy
      by_cases hij : i = j
      · subst j
        exact (within_minimum_iff G U H A k i _ _).mp (hwithin i _ _) x y
          (fun he => hxy (congrArg (fun z => (z, i)) he)) rfl rfl
      · exact (cross_minimum_iff G U H A k hij _ _).mp (hcross i j hij _ _) x y rfl rfl
    · rintro ⟨x, i⟩
      exact (outside_minimum_iff G U H A ha i _).mp (hout i _) x rfl
    · rintro ⟨x, i⟩
      exact (closed_minimum_iff G U H A hb i _).mp (hclosed i _) x rfl

/-- The four blocks of coordinates present the row as a finite product. -/
def rowEquiv (C : Type*) (k : ℕ) : Row C k ≃
    (C → Fin (k + 1)) × (C → C → Fin (k + 1)) ×
      (C → C → Fin (k + 1)) × (C → Fin (k + 1)) where
  toFun q := ⟨q.counts, q.within, q.external, q.outside⟩
  invFun := fun ⟨n, w, f, o⟩ => ⟨n, w, f, o⟩
  left_inv := by intro q; cases q; rfl
  right_inv := by rintro ⟨n, w, f, o⟩; rfl

instance {C : Type*} [Fintype C] [DecidableEq C] (k : ℕ) : Fintype (Row C k) :=
  Fintype.ofEquiv _ (rowEquiv C k).symm

instance {C : Type*} [Fintype C] (k : ℕ) : DecidableEq (Row C k) :=
  (rowEquiv C k).injective.decidableEq

/-- The realizations of every coordinate of a row by a single set. -/
def realizations {k : ℕ} (q : Row (Class U) k) : Finset (Finset V) :=
  Finset.univ.powerset.filter fun S => signature G U k S = q

/-- A row costs the least size of any simultaneous realization, with
infinite cost if it has no realization. -/
def rowCost {k : ℕ} (q : Row (Class U) k) : ℕ∞ :=
  Finset.inf (α := WithTop ℕ) (realizations G U q) fun S => (S.card : WithTop ℕ)

private theorem rowCost_attained {k : ℕ} (q : Row (Class U) k)
    (hq : rowCost G U q ≠ ⊤) :
    ∃ S, signature G U k S = q ∧ (S.card : ℕ∞) = rowCost G U q := by
  have hlt : (show WithTop ℕ from rowCost G U q) < ⊤ :=
    lt_top_iff_ne_top.mpr hq
  have h : Finset.inf (α := WithTop ℕ) (realizations G U q) (fun S => (S.card : WithTop ℕ)) ≤
      (show WithTop ℕ from rowCost G U q) := le_rfl
  rw [Finset.inf_le_iff hlt] at h
  obtain ⟨S, hS, hle⟩ := h
  have hge : (show WithTop ℕ from rowCost G U q) ≤ (S.card : WithTop ℕ) :=
    Finset.inf_le hS
  exact ⟨S, (Finset.mem_filter.mp hS).2, le_antisymm hle hge⟩

/-- The realized marked-factor rows, shared by all layers. -/
def factorRows (k : ℕ) : Finset (Row (Class U) k) :=
  Finset.univ.powerset.image (signature G U k)

/-- The exact finite-budget equivalence for Definition 3.1. -/
theorem budget_iff (k a b B : ℕ) (ha : a ≤ k) (hb : b ≤ k) :
    (∃ S : Finset (V × I), Feasible (hierarchicalProduct G U H) k a b S ∧ S.card ≤ B) ↔
    (∃ Q : I → Row (Class U) k, Compatible H a b Q ∧
      (∑ i, rowCost G U (Q i)) ≤ (B : ℕ∞)) := by
  constructor
  · rintro ⟨S, hS, hB⟩
    let A := RootedProductAdjacencyTable.fiber (S.map layerEquiv.symm.toEmbedding)
    have hSA : assemble A = S := by
      have he : (layerEquiv (I := I) (V := V)).symm.toEmbedding.trans layerEquiv.toEmbedding =
          Function.Embedding.refl (V × I) := by
        apply Function.Embedding.ext
        exact layerEquiv.apply_symm_apply
      change ((RootedProductAdjacencyTable.assemble
        (RootedProductAdjacencyTable.fiber (S.map layerEquiv.symm.toEmbedding))).map
          layerEquiv.toEmbedding) = S
      rw [RootedProductAdjacencyTable.assemble_fiber, Finset.map_map, he, Finset.map_refl]
    refine ⟨fun i => signature G U k (A i),
      (feasible_iff_compatible G U H A ha hb).mp (hSA ▸ hS), ?_⟩
    calc
      _ ≤ ∑ i, ((A i).card : ℕ∞) :=
        Finset.sum_le_sum fun i _ => by
          change Finset.inf (α := WithTop ℕ) (realizations G U _) _ ≤ _
          exact Finset.inf_le (by simp [realizations])
      _ = (S.card : ℕ∞) := by rw [← Nat.cast_sum, ← card_assemble, hSA]
      _ ≤ (B : ℕ∞) := by exact_mod_cast hB
  · rintro ⟨Q, hQ, hB⟩
    have hfin (i : I) : rowCost G U (Q i) ≠ ⊤ :=
      (ENat.sum_lt_top.mp (hB.trans_lt (by simp)) i (Finset.mem_univ i)).ne
    choose A hsig hcard using fun i => rowCost_attained G U (Q i) (hfin i)
    have hprofiles : (fun i => signature G U k (A i)) = Q := funext hsig
    refine ⟨assemble A, (feasible_iff_compatible G U H A ha hb).mpr (hprofiles ▸ hQ), ?_⟩
    have hle : ((assemble A).card : ℕ∞) ≤ (B : ℕ∞) := by
      rw [card_assemble, Nat.cast_sum]
      simpa only [hcard] using hB
    exact_mod_cast hle

instance compatibleDecidable {C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}
    (a b : ℕ) (Q : I → Row (Option C) k) : Decidable (Compatible H a b Q) := by
  unfold Compatible
  infer_instance

/-- Optimize over the available row assignments with the given costs. -/
def optimize {C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}
    (a b : ℕ) (rows : Finset (Row (Option C) k)) (cost : Row (Option C) k → ℕ∞) : ℕ∞ :=
  Finset.inf (α := WithTop ℕ)
    ((Fintype.piFinset fun _ : I => rows).filter fun Q => Compatible H a b Q)
    fun Q => ∑ i, (show WithTop ℕ from cost (Q i))

/-- The value of the finite table program for the marked hierarchical product. -/
def tableEntry (k a b : ℕ) : ℕ∞ :=
  optimize H a b (factorRows G U k) (rowCost G U)

private theorem tableEntry_le_iff (k a b B : ℕ) :
    tableEntry G U H k a b ≤ (B : ℕ∞) ↔
      ∃ Q : I → Row (Class U) k, Compatible H a b Q ∧
        (∑ i, rowCost G U (Q i)) ≤ (B : ℕ∞) := by
  change Finset.inf (α := WithTop ℕ) _ _ ≤ (B : WithTop ℕ) ↔ _
  rw [Finset.inf_le_iff (by simp : (B : WithTop ℕ) < ⊤)]
  constructor
  · rintro ⟨Q, hQ, hQB⟩
    exact ⟨Q, (Finset.mem_filter.mp hQ).2, hQB⟩
  · rintro ⟨Q, hQ, hQB⟩
    refine ⟨Q, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hQ⟩, hQB⟩
    have hi := ENat.sum_lt_top.mp (hQB.trans_lt (by simp)) i (Finset.mem_univ i)
    obtain ⟨S, hS, _⟩ := rowCost_attained G U (Q i) hi.ne
    exact Finset.mem_image.mpr ⟨S, by simp, hS⟩

/-- Every entry, including infinity, equals the finite marked-row program. -/
theorem adjacencyEntry_eq_tableEntry (k a b : ℕ) (ha : a ≤ k) (hb : b ≤ k) :
    adjacencyEntry (hierarchicalProduct G U H) k a b = tableEntry G U H k a b := by
  apply eq_of_forall_ge_iff
  intro B
  induction B using ENat.recTopCoe with
  | top => simp
  | coe n =>
    rw [adjacencyEntry_le_iff, tableEntry_le_iff]
    exact budget_iff G U H k a b n ha hb

end D5.S3.Combinatorics.Graph.Distances.HierarchicalProductAdjacencyTable
