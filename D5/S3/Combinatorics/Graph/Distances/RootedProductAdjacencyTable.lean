/- GID: D5/S3/Combinatorics/Graph/Distances/RootedProductAdjacencyTable
   generality: G
   mirror-B: none(waiver:initial-bounded-probe)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Capped rooted-factor rows determine all adjacency-table entries of a heterogeneous rooted product. -/

module

public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.DeriveFintype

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
      simpa using (H i).adj_symm (a := x) (b := y)
    · simp only [dif_neg hij, dif_neg hij.symm]
      exact fun h => ⟨G.adj_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨by
    rintro ⟨i, x⟩
    simpa using (H i).irrefl (a := x)⟩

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
  simp only [adjDistance, hn, if_false, externalDistance, edge, rootType,
    Bool.and_eq_true, decide_eq_true_eq, different_adj G H r h]
  rw [and_comm (x = r j), ← and_assoc, and_left_comm]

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
  deriving DecidableEq, Fintype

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
  change cap k (t - c) ≤ minimum k T f ↔ _
  · simp only [minimum, Finset.le_inf_iff, Fin.le_def, cap, min_eq_right hc, le_min_iff, hc,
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

def fiber (S : Finset (Σ i, V i)) (i : I) : Finset (V i) :=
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
      simp [hf, rootContribution, h]
    · have hf : S.filter (fun z => (rootType root z && true) = true) = ∅ := by
        ext z
        by_cases hz : z = root <;> simp [rootType, hz, h]
      simp [hf, rootContribution, h]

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
  · have := Finset.card_filter_add_card_filter_not S (fun z => (rootType root z && true) = true)
    rw [he, hc true] at this
    simpa [Nat.add_comm] using this.symm
  · simp [he, rootContribution]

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
  (Finset.univ.powerset.filter fun S => signature J root k S = q).inf
    fun S => (S.card : ℕ∞)

private theorem rowCost_le_iff {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (root : W) {k : ℕ} (q : Row k) (B : ℕ) :
    rowCost J root q ≤ (B : ℕ∞) ↔
      ∃ S, signature J root k S = q ∧ S.card ≤ B := by
  rw [rowCost, Finset.inf_le_iff (by simp : (B : ℕ∞) < ⊤)]
  simp

end D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
