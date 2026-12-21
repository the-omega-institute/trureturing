/- GID: D5/S3/Combinatorics/Graph/Distances/RootedProductAdjacencyTable
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/RootedProductAdjacencyTable
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Finite capped rows determine the adjacency tables of heterogeneous rooted products. -/

module

public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Fin.Basic

/-!
# Adjacency tables of rooted products

The constraints are those of Definition 3.1 in Khan, Hayat and Haidar,
arXiv:2612.29991v1. The base graph joins the roots of a finite family of
possibly different factors. Each row records the capped minima needed by
the base graph and has the least size of a single set realizing all its fields.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable

open D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

variable {I : Type*} {V : I → Type*}
variable (G : SimpleGraph I) (H : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i)

/-- Inside a copy use the factor adjacency. Different copies are adjacent
precisely at their roots across a base edge. -/
def rootedProduct [DecidableEq I] : SimpleGraph (Σ i, V i) where
  Adj x y :=
    if h : x.1 = y.1 then (H y.1).Adj (cast (congrArg V h) x.2) y.2
    else G.Adj x.1 y.1 ∧ x.2 = r x.1 ∧ y.2 = r y.1
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases hij : i = j
    · subst j
      simpa using (H i).adj_symm (u := x) (v := y)
    · have hji : j ≠ i := Ne.symm hij
      simp only [dite_eq_right hij, dite_eq_right hji]
      exact fun h => ⟨G.adj_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨by
    rintro ⟨i, x⟩
    simp⟩

variable [DecidableEq I] [∀ i, DecidableEq (V i)]
variable [DecidableRel G.Adj] [∀ i, DecidableRel (H i).Adj]

instance rootedProductDecidableRel : DecidableRel (rootedProduct G H r).Adj :=
  fun x y => inferInstanceAs (Decidable
    (if h : x.1 = y.1 then (H y.1).Adj (cast (congrArg V h) x.2) y.2
     else G.Adj x.1 y.1 ∧ x.2 = r x.1 ∧ y.2 = r y.1))

@[simp] private theorem same_adj (i : I) (z x : V i) :
    (rootedProduct G H r).Adj ⟨i, z⟩ ⟨i, x⟩ ↔ (H i).Adj z x := by
  simp [rootedProduct]

private theorem different_adj {i j : I} (h : i ≠ j) (z : V i) (x : V j) :
    (rootedProduct G H r).Adj ⟨i, z⟩ ⟨j, x⟩ ↔
      G.Adj i j ∧ z = r i ∧ x = r j := by
  simp [rootedProduct, h]

def rootType {W : Type*} [DecidableEq W] (root x : W) : Bool :=
  decide (x = root)

def edge (i j : I) (targetRoot : Bool) : Bool :=
  targetRoot && decide (G.Adj i j)

/-- The distance from a local landmark to a hypothetical external target.
The bit specifies whether the external target is adjacent to the local root. -/
def externalDistance {W : Type*} [DecidableEq W] (root : W) (e : Bool) (z : W) : ℕ :=
  if rootType root z && e then 1 else 2

@[simp] private theorem same_distance (i : I) (z x : V i) :
    adjDistance (rootedProduct G H r) ⟨i, z⟩ ⟨i, x⟩ = adjDistance (H i) z x := by
  simp [adjDistance, same_adj]

private theorem different_distance {i j : I} (h : i ≠ j) (z : V i) (x : V j) :
    adjDistance (rootedProduct G H r) ⟨i, z⟩ ⟨j, x⟩ =
      externalDistance (r i) (edge G i j (rootType (r j) x)) z := by
  have hn : (⟨i, z⟩ : Σ l, V l) ≠ ⟨j, x⟩ := fun he => h (congrArg Sigma.fst he)
  simp only [adjDistance, hn, ite_false, externalDistance, edge, rootType,
    Bool.and_eq_true, decide_eq_true_eq, different_adj G H r h]
  simp only [and_assoc, and_comm]

private theorem distance_ne_two {W : Type*} [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (z x : W) :
    adjDistance J z x ≠ 2 ↔ J.Adj z x ∨ z = x := by
  by_cases h : z = x
  · simp [adjDistance, h]
  · by_cases hadj : J.Adj z x <;> simp [adjDistance, h, hadj]

/-- The admissible sets in the source's Definition 3.1. -/
def Feasible {W : Type*} [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (k a b : ℕ) (S : Finset W) : Prop :=
  Generator J k S ∧
    (∀ x, a ≤ (outside J S x).card) ∧
    (∀ x, b ≤ (S.filter fun z => J.Adj z x ∨ z = x).card)

/-- Membership of the root and nine counts capped at `k`. The within-copy
bit indexes mixed pairs, and the other target bits index root status. -/
structure Row (k : ℕ) where
  root : Bool
  nonroot : Fin (k + 1)
  within : Bool → Fin (k + 1)
  external : Bool → Bool → Fin (k + 1)
  outside : Bool → Fin (k + 1)
  deriving DecidableEq

instance (k : ℕ) : Fintype (Row k) :=
  Fintype.ofEquiv
    (Bool × Fin (k + 1) × (Bool → Fin (k + 1)) ×
      (Bool → Bool → Fin (k + 1)) × (Bool → Fin (k + 1)))
    { toFun := fun ⟨r, n, w, e, o⟩ => ⟨r, n, w, e, o⟩
      invFun := fun q => ⟨q.root, q.nonroot, q.within, q.external, q.outside⟩
      left_inv := by rintro ⟨r, n, w, e, o⟩; rfl
      right_inv := by intro q; cases q; rfl }

def cap (k n : ℕ) : Fin (k + 1) :=
  ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

def minimum {W : Type*} (k : ℕ) (T : Finset W) (f : W → ℕ) : Fin (k + 1) :=
  T.inf fun x => cap k (f x)

private theorem le_minimum_iff {W : Type*} {k t c : ℕ} (ht : t ≤ k)
    (T : Finset W) (f : W → ℕ) :
    t ≤ (minimum k T f).val + c ↔ ∀ x ∈ T, t ≤ f x + c := by
  have hl (n : ℕ) : t ≤ n + c ↔ t - c ≤ n := by omega
  have hc : t - c ≤ k := (Nat.sub_le t c).trans ht
  simp only [hl]
  have heq : (cap k (t - c)).val = t - c := min_eq_right hc
  rw [← heq]
  change cap k (t - c) ≤ minimum k T f ↔ _
  simp only [minimum, Finset.le_inf_iff, Fin.le_def, cap, min_eq_right hc, le_min_iff, hc,
    true_and]

private theorem le_two_minima_iff {W X : Type*} {k t c : ℕ} (ht : t ≤ k)
    (T : Finset W) (U : Finset X) (f : W → ℕ) (g : X → ℕ) :
    t ≤ (minimum k T f).val + (minimum k U g).val + c ↔
      ∀ x ∈ T, ∀ y ∈ U, t ≤ f x + g y + c := by
  rw [Nat.add_assoc, le_minimum_iff ht]
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [Nat.add_left_comm, le_minimum_iff ht]
  simp only [Nat.add_left_comm, Nat.add_assoc]

private theorem le_cap_sum_iff {A : Type*} {k t : ℕ} (ht : t ≤ k)
    (s : Finset A) (f : A → ℕ) :
    t ≤ ∑ i ∈ s, min k (f i) ↔ t ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    by_cases h : k ≤ f i
    · rw [min_eq_left h]
      exact iff_of_true (by omega) (by omega)
    · rw [min_eq_right (by omega : f i ≤ k)]
      have hs (n : ℕ) : t ≤ f i + n ↔ t - f i ≤ n := by omega
      simp only [hs]
      exact ih ((Nat.sub_le t (f i)).trans ht)

def targets {W : Type*} [Fintype W] [DecidableEq W]
    (root : W) (τ : Bool) : Finset W :=
  Finset.univ.filter fun x => rootType root x = τ

def pairs {W : Type*} [Fintype W] [DecidableEq W]
    (root : W) (mixed : Bool) : Finset (W × W) :=
  Finset.univ.filter fun xy =>
    xy.1 ≠ xy.2 ∧ (rootType root xy.1 != rootType root xy.2) = mixed

def localExternal {W : Type*} [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (root : W) (S : Finset W) (x : W) (e : Bool) : ℕ :=
  (S.filter fun z => adjDistance J z x ≠ externalDistance root e z).card

/-- Compute all fields from one selected set. Empty target classes have
minimum `k`, the greatest element of `Fin (k + 1)`. -/
def signature {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (root : W) (k : ℕ) (S : Finset W) : Row k where
  root := decide (root ∈ S)
  nonroot := cap k (S.erase root).card
  within mixed := minimum k (pairs root mixed)
    fun xy => (distinguishers J S xy.1 xy.2).card
  external τ e := minimum k (targets root τ) fun x => localExternal J root S x e
  outside τ := minimum k (targets root τ) fun x => (outside J S x).card

variable [Fintype I] [∀ i, Fintype (V i)]

def assemble (A : ∀ i, Finset (V i)) : Finset (Σ i, V i) :=
  Finset.univ.sigma A

private noncomputable def fiber (S : Finset (Σ i, V i)) (i : I) : Finset (V i) :=
  S.preimage (Sigma.mk i) (Function.Embedding.sigmaMk i).injective.injOn

private theorem assemble_fiber (S : Finset (Σ i, V i)) : assemble (fiber S) = S := by
  apply Finset.sigma_preimage_mk_of_subset
  exact Finset.subset_univ _

private theorem card_assemble (A : ∀ i, Finset (V i)) :
    (assemble A).card = ∑ i, (A i).card :=
  Finset.card_sigma _ _

private theorem card_assemble_filter (A : ∀ i, Finset (V i))
    (p : (Σ i, V i) → Prop) [DecidablePred p] :
    ((assemble A).filter p).card = ∑ i, ((A i).filter fun z => p ⟨i, z⟩).card := by
  rw [assemble, Finset.filter_sigma, Finset.card_sigma]

def rootContribution (selected condition : Bool) : ℕ :=
  if selected && condition then 1 else 0

private theorem card_root_filter {W : Type*} [DecidableEq W]
    (S : Finset W) (root : W) (e : Bool) :
    (S.filter (fun z => (rootType root z && e) = true)).card =
      rootContribution (decide (root ∈ S)) e := by
  cases e
  · simp [rootContribution]
  · by_cases h : root ∈ S
    · have hf : S.filter (fun z => (rootType root z && true) = true) = {root} := by
        ext z
        by_cases hz : z = root <;> simp [rootType, hz, h]
      rw [hf]
      simp [rootContribution, h]
    · have hf : S.filter (fun z => (rootType root z && true) = true) = ∅ := by
        ext z
        by_cases hz : z = root <;> simp [rootType, hz, h]
      rw [hf]
      simp [rootContribution, h]

private theorem card_nonadjacent_external {W : Type*} [DecidableEq W]
    (S : Finset W) (root : W) (e : Bool) :
    (S.filter (fun z => ¬ (rootType root z && e) = true)).card =
      (S.erase root).card + rootContribution (decide (root ∈ S)) (!e) := by
  have hc (b : Bool) :
      (S.filter fun z => (rootType root z && b) = true).card =
        rootContribution (decide (root ∈ S)) b := card_root_filter S root b
  have he : (S.filter fun z => ¬ (rootType root z && true) = true) = S.erase root := by
    ext z
    simp [rootType, and_comm]
  cases e
  · have := Finset.card_filter_add_card_filter_not (s := S) (fun z => (rootType root z && true) = true)
    rw [he, hc true] at this
    simpa [Nat.add_comm] using this.symm
  · rw [he]
    simp [rootContribution]

private theorem externalDistance_ne_iff {W : Type*} [DecidableEq W]
    (root : W) (e f : Bool) (z : W) :
    externalDistance root e z ≠ externalDistance root f z ↔
      (rootType root z && (e != f)) = true := by
  unfold externalDistance
  cases rootType root z <;> cases e <;> cases f <;> decide

private theorem edge_ne_edge (i j : I) (u v : Bool) :
    (edge G i j u != edge G i j v) = edge G i j (u != v) := by
  unfold edge
  cases u <;> cases v <;> cases decide (G.Adj i j) <;> rfl

def neighboringRoots {k : ℕ} (A : I → Row k) (i : I) (τ : Bool) : ℕ :=
  ∑ j ∈ Finset.univ.erase i, rootContribution (A j).root (edge G j i τ)

def separatingRoots {k : ℕ} (A : I → Row k) (i j : I) (τ σ : Bool) : ℕ :=
  ∑ l ∈ (Finset.univ.erase i).erase j,
    rootContribution (A l).root (edge G l i τ != edge G l j σ)

def outsideCopies {k : ℕ} (A : I → Row k) (i : I) (τ : Bool) : ℕ :=
  ∑ j ∈ Finset.univ.erase i,
    ((A j).nonroot.val + rootContribution (A j).root (!(edge G j i τ)))

/-- The base constraints on the finite row assignment. No vertex or selected
set in a factor enters these tests. -/
def Compatible {k : ℕ} (a b : ℕ) (A : I → Row k) : Prop :=
  (∀ i mixed, k ≤ ((A i).within mixed).val + neighboringRoots G A i mixed) ∧
  (∀ i j, i ≠ j → ∀ τ σ, k ≤
    ((A i).external τ (edge G i j σ)).val +
      ((A j).external σ (edge G j i τ)).val + separatingRoots G A i j τ σ) ∧
  (∀ i τ, a ≤ ((A i).outside τ).val + outsideCopies G A i τ) ∧
  (∀ i τ, b ≤ ((A i).external τ false).val + neighboringRoots G A i τ)

/-- A row cost is infinite when no set realizes the complete row. -/
def rowCost {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (root : W) {k : ℕ} (q : Row k) : ℕ∞ :=
  ((Finset.univ.powerset.filter fun S => signature J root k S = q).image Finset.card).min

private theorem rowCost_le_iff {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (root : W) {k : ℕ} (q : Row k) (B : ℕ) :
    rowCost J root q ≤ (B : ℕ∞) ↔
      ∃ S, signature J root k S = q ∧ S.card ≤ B := by
  change Finset.min _ ≤ (B : WithTop ℕ) ↔ _
  rw [Finset.min_eq_inf_coe, Finset.inf_le_iff (by simp : (B : WithTop ℕ) < ⊤)]
  simp


private theorem rowCost_attained {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (root : W) {k : ℕ} (q : Row k)
    (h : rowCost J root q ≠ ⊤) :
    ∃ S, signature J root k S = q ∧ (S.card : ℕ∞) = rowCost J root q := by
  obtain ⟨S, hS, hc⟩ :=
    (rowCost_le_iff J root q (rowCost J root q).toNat).mp (by rw [ENat.natCast_toNat h])
  refine ⟨S, hS, le_antisymm ?_ ((rowCost_le_iff J root q S.card).mpr ⟨S, hS, le_rfl⟩)⟩
  rw [← ENat.natCast_toNat h]
  exact_mod_cast hc

/-- Enumerate the realized row codes of one factor. Unlisted codes have
infinite cost and can be skipped by the optimizer. -/
def factorRows {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (root : W) (k : ℕ) : Finset (Row k) :=
  Finset.univ.powerset.image (signature J root k)

private theorem mem_factorRows {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (root : W) {k : ℕ} {q : Row k} :
    q ∈ factorRows J root k ↔ ∃ S, signature J root k S = q := by
  simp [factorRows]

private def profiles (k : ℕ) (A : ∀ i, Finset (V i)) : I → Row k :=
  fun i => signature (H i) (r i) k (A i)

private theorem different_adj_bool {i j : I} (h : i ≠ j) (z : V i) (x : V j) :
    (rootedProduct G H r).Adj ⟨i, z⟩ ⟨j, x⟩ ↔
      (rootType (r i) z && edge G i j (rootType (r j) x)) = true := by
  simp only [different_adj G H r h, edge, rootType, Bool.and_eq_true, decide_eq_true_eq]
  tauto

private theorem within_count (A : ∀ i, Finset (V i)) (k : ℕ) (i : I) (x y : V i) :
    (distinguishers (rootedProduct G H r) (assemble A) ⟨i, x⟩ ⟨i, y⟩).card =
      (distinguishers (H i) (A i) x y).card +
        neighboringRoots G (profiles H r k A) i (rootType (r i) x != rootType (r i) y) := by
  unfold distinguishers at *
  let f (j : I) := ((A j).filter fun z =>
    adjDistance (rootedProduct G H r) ⟨j, z⟩ ⟨i, x⟩ ≠
      adjDistance (rootedProduct G H r) ⟨j, z⟩ ⟨i, y⟩).card
  rw [card_assemble_filter]
  change ∑ j, f j = _
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  have hi : f i = ((A i).filter fun z => adjDistance (H i) z x ≠ adjDistance (H i) z y).card := by
    simp only [f, same_distance]
  rw [hi]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  simp only [f, different_distance G H r hji, externalDistance_ne_iff, edge_ne_edge]
  exact card_root_filter (A j) (r j) _

private theorem cross_count (A : ∀ i, Finset (V i)) (k : ℕ) {i j : I} (h : i ≠ j)
    (x : V i) (y : V j) :
    (distinguishers (rootedProduct G H r) (assemble A) ⟨i, x⟩ ⟨j, y⟩).card =
      localExternal (H i) (r i) (A i) x (edge G i j (rootType (r j) y)) +
      localExternal (H j) (r j) (A j) y (edge G j i (rootType (r i) x)) +
      separatingRoots G (profiles H r k A) i j (rootType (r i) x) (rootType (r j) y) := by
  unfold distinguishers
  let f (l : I) := ((A l).filter fun z =>
    adjDistance (rootedProduct G H r) ⟨l, z⟩ ⟨i, x⟩ ≠
      adjDistance (rootedProduct G H r) ⟨l, z⟩ ⟨j, y⟩).card
  rw [card_assemble_filter]
  change ∑ l, f l = _
  have hj : j ∈ (Finset.univ : Finset I).erase i := Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) f hj, ← Nat.add_assoc]
  have hi : f i = localExternal (H i) (r i) (A i) x (edge G i j (rootType (r j) y)) := by
    simp only [f, same_distance, different_distance G H r h, localExternal]
  have hj' : f j = localExternal (H j) (r j) (A j) y (edge G j i (rootType (r i) x)) := by
    simp only [f, same_distance, different_distance G H r h.symm, localExternal]
    congr 1
    exact Finset.filter_congr fun _ _ => ne_comm
  rw [hi, hj']
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨hlj, hli⟩ := Finset.mem_erase.mp hl
  simp only [f, different_distance G H r (Finset.mem_erase.mp hli).1,
    different_distance G H r hlj, externalDistance_ne_iff]
  exact card_root_filter (A l) (r l) _

private theorem closed_count (A : ∀ i, Finset (V i)) (k : ℕ) (i : I) (x : V i) :
    ((assemble A).filter fun z => (rootedProduct G H r).Adj z ⟨i, x⟩ ∨ z = ⟨i, x⟩).card =
      localExternal (H i) (r i) (A i) x false +
        neighboringRoots G (profiles H r k A) i (rootType (r i) x) := by
  let f (j : I) := ((A j).filter fun z =>
    (rootedProduct G H r).Adj ⟨j, z⟩ ⟨i, x⟩ ∨ (⟨j, z⟩ : Σ l, V l) = ⟨i, x⟩).card
  rw [card_assemble_filter]
  change ∑ j, f j = _
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  have hi : f i = localExternal (H i) (r i) (A i) x false := by
    simp only [f, localExternal, externalDistance, Bool.and_false, Bool.false_eq_true, ite_false,
      distance_ne_two, same_adj, Sigma.mk.injEq, heq_eq_eq, true_and]
  rw [hi]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  have hn (z : V j) : (⟨j, z⟩ : Σ l, V l) ≠ ⟨i, x⟩ := fun he => hji (congrArg Sigma.fst he)
  simp only [f, hn, or_false, different_adj_bool G H r hji]
  exact card_root_filter (A j) (r j) _

private def outsideCopiesExact (A : ∀ i, Finset (V i)) (i : I) (τ : Bool) : ℕ :=
  ∑ j ∈ Finset.univ.erase i,
    (((A j).erase (r j)).card + rootContribution (decide (r j ∈ A j)) (!(edge G j i τ)))

private theorem outside_count (A : ∀ i, Finset (V i)) (i : I) (x : V i) :
    (outside (rootedProduct G H r) (assemble A) ⟨i, x⟩).card =
      (outside (H i) (A i) x).card + outsideCopiesExact G r A i (rootType (r i) x) := by
  unfold outside
  let f (j : I) := ((A j).filter fun z => ¬(rootedProduct G H r).Adj ⟨j, z⟩ ⟨i, x⟩).card
  rw [card_assemble_filter]
  change ∑ j, f j = _
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  have hi : f i = ((A i).filter fun z => ¬(H i).Adj z x).card := by
    simp only [f, same_adj]
  rw [hi, outsideCopiesExact]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  simp only [f, different_adj_bool G H r hji]
  exact card_nonadjacent_external (A j) (r j) _

private theorem le_outsideCopies_iff (A : ∀ i, Finset (V i)) (i : I) (τ : Bool)
    {k t c : ℕ} (ht : t ≤ k) :
    t ≤ c + outsideCopies G (profiles H r k A) i τ ↔ t ≤ c + outsideCopiesExact G r A i τ := by
  simp only [outsideCopies, outsideCopiesExact, profiles, signature, cap, Finset.sum_add_distrib]
  let m := ∑ j ∈ Finset.univ.erase i,
    rootContribution (decide (r j ∈ A j)) (!(edge G j i τ))
  have h (n : ℕ) : t ≤ c + (n + m) ↔ t - (c + m) ≤ n := by omega
  change t ≤ c + ((∑ j ∈ Finset.univ.erase i, min k ((A j).erase (r j)).card) + m) ↔
    t ≤ c + ((∑ j ∈ Finset.univ.erase i, ((A j).erase (r j)).card) + m)
  rw [h, h]
  exact le_cap_sum_iff ((Nat.sub_le t (c + m)).trans ht) _ _


private theorem mem_targets {W : Type*} [Fintype W] [DecidableEq W] {r x : W} {τ : Bool} :
    x ∈ targets r τ ↔ rootType r x = τ := by
  simp [targets]

private theorem mem_pairs {W : Type*} [Fintype W] [DecidableEq W] {r x y : W} {mixed : Bool} :
    (x, y) ∈ pairs r mixed ↔ x ≠ y ∧ (rootType r x != rootType r y) = mixed := by
  simp [pairs]

private theorem within_minimum_iff (A : ∀ i, Finset (V i)) (k : ℕ) (i : I) (mixed : Bool) :
    k ≤ ((profiles H r k A i).within mixed).val +
      neighboringRoots G (profiles H r k A) i mixed ↔
    ∀ x y : V i, x ≠ y → (rootType (r i) x != rootType (r i) y) = mixed →
      k ≤ (distinguishers (rootedProduct G H r) (assemble A) ⟨i, x⟩ ⟨i, y⟩).card := by
  change k ≤ (minimum k (pairs (r i) mixed) _).val + _ ↔ _
  rw [le_minimum_iff le_rfl]
  simp only [Prod.forall, mem_pairs, and_imp, within_count G H r A k]
  constructor
  · intro h x y hxy hm
    simpa only [hm] using h x y hxy hm
  · intro h x y hxy hm
    simpa only [hm] using h x y hxy hm

private theorem cross_minimum_iff (A : ∀ i, Finset (V i)) (k : ℕ) {i j : I} (hij : i ≠ j)
    (τ σ : Bool) :
    k ≤ ((profiles H r k A i).external τ (edge G i j σ)).val +
      ((profiles H r k A j).external σ (edge G j i τ)).val +
      separatingRoots G (profiles H r k A) i j τ σ ↔
    ∀ (x : V i) (y : V j), rootType (r i) x = τ → rootType (r j) y = σ →
      k ≤ (distinguishers (rootedProduct G H r) (assemble A) ⟨i, x⟩ ⟨j, y⟩).card := by
  change k ≤ (minimum k (targets (r i) τ) _).val + (minimum k (targets (r j) σ) _).val + _ ↔ _
  rw [le_two_minima_iff le_rfl]
  simp only [mem_targets, cross_count G H r A k hij]
  constructor
  · intro h x y hx hy
    simpa only [hx, hy] using h x hx y hy
  · intro h x hx y hy
    simpa only [hx, hy] using h x y hx hy

private theorem outside_minimum_iff (A : ∀ i, Finset (V i)) {k a : ℕ} (ha : a ≤ k)
    (i : I) (τ : Bool) :
    a ≤ ((profiles H r k A i).outside τ).val + outsideCopies G (profiles H r k A) i τ ↔
      ∀ x : V i, rootType (r i) x = τ →
        a ≤ (outside (rootedProduct G H r) (assemble A) ⟨i, x⟩).card := by
  rw [le_outsideCopies_iff G H r A i τ ha]
  change a ≤ (minimum k (targets (r i) τ) _).val + _ ↔ _
  rw [le_minimum_iff ha]
  simp only [mem_targets, outside_count G H r A]
  constructor
  · intro h x hx
    simpa only [hx] using h x hx
  · intro h x hx
    simpa only [hx] using h x hx

private theorem closed_minimum_iff (A : ∀ i, Finset (V i)) {k b : ℕ} (hb : b ≤ k)
    (i : I) (τ : Bool) :
    b ≤ ((profiles H r k A i).external τ false).val +
      neighboringRoots G (profiles H r k A) i τ ↔
      ∀ x : V i, rootType (r i) x = τ →
        b ≤ ((assemble A).filter
          fun z => (rootedProduct G H r).Adj z ⟨i, x⟩ ∨ z = ⟨i, x⟩).card := by
  change b ≤ (minimum k (targets (r i) τ) _).val + _ ↔ _
  rw [le_minimum_iff hb]
  simp only [mem_targets, closed_count G H r A k]
  constructor
  · intro h x hx
    simpa only [hx] using h x hx
  · intro h x hx
    simpa only [hx] using h x hx

private theorem feasible_iff_compatible (A : ∀ i, Finset (V i)) {k a b : ℕ} (ha : a ≤ k)
    (hb : b ≤ k) :
    Feasible (rootedProduct G H r) k a b (assemble A) ↔ Compatible G a b (profiles H r k A) := by
  constructor
  · rintro ⟨hgen, hout, hclosed⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i mixed
      apply (within_minimum_iff G H r A k i mixed).mpr
      intro x y hxy _
      exact hgen ⟨i, x⟩ ⟨i, y⟩ (fun he => hxy ((Function.Embedding.sigmaMk i).injective he))
    · intro i j hij τ σ
      apply (cross_minimum_iff G H r A k hij τ σ).mpr
      intro x y _ _
      exact hgen ⟨i, x⟩ ⟨j, y⟩ (fun he => hij (congrArg Sigma.fst he))
    · intro i τ
      exact (outside_minimum_iff G H r A ha i τ).mpr fun x _ => hout ⟨i, x⟩
    · intro i τ
      exact (closed_minimum_iff G H r A hb i τ).mpr fun x _ => hclosed ⟨i, x⟩
  · rintro ⟨hwithin, hcross, hout, hclosed⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      by_cases hij : i = j
      · subst j
        let mixed := rootType (r i) x != rootType (r i) y
        exact (within_minimum_iff G H r A k i mixed).mp (hwithin i mixed) x y
          (fun he => hxy (congrArg (Sigma.mk i) he)) rfl
      · exact (cross_minimum_iff G H r A k hij _ _).mp (hcross i j hij _ _) x y rfl rfl
    · rintro ⟨i, x⟩
      exact (outside_minimum_iff G H r A ha i _).mp (hout i _) x rfl
    · rintro ⟨i, x⟩
      exact (closed_minimum_iff G H r A hb i _).mp (hclosed i _) x rfl

/-- Global feasibility under a budget is equivalent to selecting compatible
finite rows whose least simultaneous realization costs fit the same budget.
This also gives the empty feasible family, represented by an infinite entry. -/
theorem budget_iff (k a b B : ℕ) (ha : a ≤ k) (hb : b ≤ k) :
    (∃ S : Finset (Σ i, V i), Feasible (rootedProduct G H r) k a b S ∧ S.card ≤ B) ↔
    (∃ Q : I → Row k, Compatible G a b Q ∧ (∑ i, rowCost (H i) (r i) (Q i)) ≤ (B : ℕ∞)) := by
  classical
  constructor
  · rintro ⟨S, hS, hB⟩
    let A := fiber S
    have hSA : assemble A = S := assemble_fiber S
    refine ⟨profiles H r k A, (feasible_iff_compatible G H r A ha hb).mp (hSA ▸ hS), ?_⟩
    calc
      _ ≤ ∑ i, ((A i).card : ℕ∞) :=
        Finset.sum_le_sum fun i _ => (rowCost_le_iff (H i) (r i) _ _).mpr ⟨A i, rfl, le_rfl⟩
      _ = (S.card : ℕ∞) := by rw [← Nat.cast_sum, ← card_assemble, hSA]
      _ ≤ (B : ℕ∞) := by exact_mod_cast hB
  · rintro ⟨Q, hQ, hB⟩
    have hfin (i : I) : rowCost (H i) (r i) (Q i) ≠ ⊤ :=
      (ENat.sum_lt_top.mp (hB.trans_lt (by simp))) i (Finset.mem_univ _) |>.ne
    choose A hsig hcard using fun i => rowCost_attained (H i) (r i) (Q i) (hfin i)
    have hprofiles : profiles H r k A = Q := funext hsig
    refine ⟨assemble A, (feasible_iff_compatible G H r A ha hb).mpr (hprofiles ▸ hQ), ?_⟩
    have hle : ((assemble A).card : ℕ∞) ≤ (B : ℕ∞) := by
      rw [card_assemble, Nat.cast_sum]
      simpa only [hcard] using hB
    exact_mod_cast hle

instance compatibleDecidable {k : ℕ} (a b : ℕ) (Q : I → Row k) :
    Decidable (Compatible G a b Q) := by
  unfold Compatible
  infer_instance

/-- Optimize using only the base graph, the available rows and their costs. -/
def optimize {k : ℕ} (a b : ℕ) (rows : I → Finset (Row k)) (cost : I → Row k → ℕ∞) : ℕ∞ :=
  Finset.inf (α := WithTop ℕ)
    ((Fintype.piFinset rows).filter fun Q => Compatible G a b Q)
    fun Q => ∑ i, (show WithTop ℕ from cost i (Q i))

/-- The finite table program, with infinity for an infeasible entry. -/
def tableEntry (k a b : ℕ) : ℕ∞ :=
  optimize G a b (fun i => factorRows (H i) (r i) k) (fun i => rowCost (H i) (r i))

private theorem tableEntry_le_iff (k a b B : ℕ) :
    tableEntry G H r k a b ≤ (B : ℕ∞) ↔
      ∃ Q : I → Row k, Compatible G a b Q ∧ (∑ i, rowCost (H i) (r i) (Q i)) ≤ (B : ℕ∞) := by
  change Finset.inf (α := WithTop ℕ) _ _ ≤ (B : WithTop ℕ) ↔ _
  rw [Finset.inf_le_iff (by simp : (B : WithTop ℕ) < ⊤)]
  constructor
  · rintro ⟨Q, hQ, hQB⟩
    exact ⟨Q, (Finset.mem_filter.mp hQ).2, hQB⟩
  · rintro ⟨Q, hQ, hQB⟩
    refine ⟨Q, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hQ⟩, hQB⟩
    have hi := (ENat.sum_lt_top.mp (hQB.trans_lt (by simp))) i (Finset.mem_univ i)
    obtain ⟨S, hS, _⟩ := rowCost_attained (H i) (r i) (Q i) hi.ne
    exact (mem_factorRows (H i) (r i)).mpr ⟨S, hS⟩

/-- The minimum in Definition 3.1, completed by infinity. -/
noncomputable def adjacencyEntry {W : Type*} [DecidableEq W] (J : SimpleGraph W)
    [DecidableRel J.Adj] (k a b : ℕ) : ℕ∞ :=
  ⨅ S : {S : Finset W // Feasible J k a b S}, (S.val.card : ℕ∞)

private theorem adjacencyEntry_le_iff {W : Type*} [DecidableEq W] (J : SimpleGraph W)
    [DecidableRel J.Adj] (k a b B : ℕ) :
    adjacencyEntry J k a b ≤ (B : ℕ∞) ↔ ∃ S, Feasible J k a b S ∧ S.card ≤ B := by
  constructor
  · intro h
    by_contra! hn
    have hl : ((B + 1 : ℕ) : ℕ∞) ≤ adjacencyEntry J k a b := by
      refine le_iInf fun S => ?_
      exact_mod_cast (hn S.val S.property)
    have hc : ((B + 1 : ℕ) : ℕ∞) ≤ (B : ℕ∞) := hl.trans h
    exact (Nat.not_succ_le_self B) (by exact_mod_cast hc)
  · rintro ⟨S, hs, h⟩
    have hl : adjacencyEntry J k a b ≤ (S.card : ℕ∞) :=
      iInf_le (fun T : {T : Finset W // Feasible J k a b T} => (T.val.card : ℕ∞)) ⟨S, hs⟩
    exact hl.trans (by exact_mod_cast h)

/-- Every entry, including infeasibility, is the optimum of the finite
base-graph program with the rooted-factor row costs. -/
theorem adjacencyEntry_eq_tableEntry (k a b : ℕ) (ha : a ≤ k) (hb : b ≤ k) :
    adjacencyEntry (rootedProduct G H r) k a b = tableEntry G H r k a b := by
  apply eq_of_forall_ge_iff
  intro B
  induction B using ENat.recTopCoe with
  | top => simp
  | coe n =>
    rw [adjacencyEntry_le_iff, tableEntry_le_iff]
    exact budget_iff G H r k a b n ha hb

end D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
