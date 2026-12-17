/- GID: D5/S3/Combinatorics/Graph/SpiderExactness/Threshold
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpiderExactness/Threshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.claim; result=D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.result; claim=D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.claim
   digest: The six-vertex spider with legs of lengths 2, 2 and 1 has exact host threshold eleven. -/

import D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedObstructions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

namespace D5.S3.Combinatorics.Graph.SpiderExactness.Threshold

section

set_option autoImplicit false

/-- The six-vertex spider with arms of lengths two, two, and one. -/
def T : SimpleGraph (Fin 6) where
  Adj i j :=
    (min i j = 0 ∧ (max i j = 1 ∨ max i j = 3 ∨ max i j = 5)) ∨
      (min i j = 1 ∧ max i j = 2) ∨ (min i j = 3 ∧ max i j = 4)
  symm.symm i j := by
    simp only [min_comm j i, max_comm j i]
    exact id
  loopless.irrefl := by decide

private local instance : DecidableRel T.Adj := fun i j => by
  unfold T
  dsimp
  infer_instance

/-- Exactness quantifies over all labelings of all induced six-sets. -/
def Exact {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ e : Fin 6 ↪ V, ¬ T < G.comap e ∧ ¬ G.comap e < T

private theorem Exact.comap {V W : Type*} {G : SimpleGraph V} (hG : Exact G) (f : W ↪ V) : Exact (G.comap f) :=
  fun e => hG (e.trans f)

namespace Components

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Grow a connected induced set of the specified size and label it by `Fin k`. -/
private theorem exists_connected_comap [Fintype V] (hG : G.Connected)
    {k : ℕ} (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    ∃ e : Fin k ↪ V, (G.comap e).Connected := by
  obtain ⟨s, hs, hconn⟩ := ConnectedInduced.exists_finset_card_induce_connected hG hk hcard
  let e := (Finset.equivFinOfCardEq hs).symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s)), ?_⟩
  exact (Iso.comap e (G.induce (s : Set V))).connected_iff.mpr hconn

/-- The order-eight exclusion bounds every component of every finite exact graph. -/
private theorem component_card_le_seven [Finite V]
    (h8 : ∀ H : SimpleGraph (Fin 8), H.Connected → Exact H → False)
    (hG : Exact G) (C : G.ConnectedComponent) : Nat.card C ≤ 7 := by
  let : Fintype C := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card]
  by_contra! hcard
  obtain ⟨e, he⟩ := exists_connected_comap C.connected_toSimpleGraph (k := 8)
    (by decide) (by omega)
  exact h8 _ he ((hG.comap (Function.Embedding.subtype (· ∈ C.supp))).comap e)

/-- In path order the four labels are 2, 1, 0, 5. The remaining two labels are 3 and 4. -/
private def splitLabel (i : Fin 6) : Fin 4 ⊕ Fin 2 :=
  match i.val with
  | 0 => .inl 2
  | 1 => .inl 1
  | 2 => .inl 0
  | 3 => .inr 0
  | 4 => .inr 1
  | _ => .inl 3

private def pathAndEdge : SimpleGraph (Fin 6) :=
  ((pathGraph 4).sum (pathGraph 2)).comap splitLabel

private def decidableSumAdj (i j : Fin 4 ⊕ Fin 2) :
    Decidable (((pathGraph 4).sum (pathGraph 2)).Adj i j) :=
  match i, j with
  | .inl u, .inl v => inferInstanceAs (Decidable ((pathGraph 4).Adj u v))
  | .inr u, .inr v => inferInstanceAs (Decidable ((pathGraph 2).Adj u v))
  | .inl _, .inr _ => isFalse (by simp)
  | .inr _, .inl _ => isFalse (by simp)

private local instance : DecidableRel pathAndEdge.Adj :=
  fun i j => decidableSumAdj (splitLabel i) (splitLabel j)

private theorem pathAndEdge_lt_spider : pathAndEdge < T := by
  apply lt_of_le_not_ge
  · change ∀ i j, pathAndEdge.Adj i j → T.Adj i j
    decide
  · intro h
    exact (show ¬ pathAndEdge.Adj 0 3 by decide) (h (show T.Adj 0 3 by decide))

/-- Four vertices spanning-embeddable into the path and two further vertices with no
cross edges give a strict induced spanning subgraph of the spider. -/
private theorem exists_strict_comap_of_path_four_and_two
    (a : Fin 4 ↪ V) (b : Fin 2 ↪ V)
    (ha : G.comap a ≤ pathGraph 4)
    (hdisj : ∀ i j, a i ≠ b j)
    (hcross : ∀ i j, ¬ G.Adj (a i) (b j)) :
    ∃ e : Fin 6 ↪ V, G.comap e < T := by
  let join : Fin 4 ⊕ Fin 2 ↪ V :=
    ⟨Sum.elim a b, a.injective.sumElim b.injective hdisj⟩
  let label : Fin 6 ↪ Fin 4 ⊕ Fin 2 :=
    ⟨splitLabel, show ∀ i j, splitLabel i = splitLabel j → i = j by decide⟩
  have hjoin : G.comap join ≤ (pathGraph 4).sum (pathGraph 2) := by
    rintro (i | i) (j | j) hij
    · exact ha hij
    · exact (hcross i j hij).elim
    · exact (hcross j i hij.symm).elim
    · apply SimpleGraph.sum_adj_inr.mpr
      rw [pathGraph_two_eq_top]
      change G.Adj (b i) (b j) at hij
      exact hij.ne ∘ congrArg b
  exact ⟨label.trans join, lt_of_le_of_lt (fun _ _ h => hjoin h) pathAndEdge_lt_spider⟩

/-- Any component with at least six vertices and at least two vertices outside it
contradicts exactness, given the four-vertex consequence at order six. -/
private theorem component_card_lt_six_of_compl [Finite V]
    (h6 : ∀ H : SimpleGraph (Fin 6), H.Connected → Exact H →
      ∃ a : Fin 4 ↪ Fin 6, H.comap a ≤ pathGraph 4)
    (hG : Exact G) (C : G.ConnectedComponent)
    (hout : 2 ≤ Nat.card (↥C.suppᶜ)) : Nat.card C < 6 := by
  let : Fintype C := Fintype.ofFinite C
  let : Fintype (↥C.suppᶜ) := Fintype.ofFinite (↥C.suppᶜ)
  rw [Nat.card_eq_fintype_card] at hout ⊢
  by_contra! hcard
  obtain ⟨e, he⟩ := exists_connected_comap C.connected_toSimpleGraph (k := 6) (by decide) hcard
  let inc : C ↪ V := Function.Embedding.subtype (· ∈ C.supp)
  obtain ⟨a, ha⟩ := h6 (C.toSimpleGraph.comap e) he ((hG.comap inc).comap e)
  let outside := (Fin.castLEEmb hout).trans (Fintype.equivFin (↥C.suppᶜ)).symm.toEmbedding
  let inside := a.trans e
  obtain ⟨w, hw⟩ := exists_strict_comap_of_path_four_and_two
    (inside.trans inc) (outside.trans (Function.Embedding.subtype (· ∈ C.suppᶜ)))
    ha
    (by
      intro i j hij
      change (inside i).val = (outside j).val at hij
      exact (outside j).property (hij ▸ (inside i).property))
    (fun i j hij => (outside j).property ((C.mem_supp_congr_adj hij).mp (inside i).property))
  exact (hG w).2 hw

/-- The two finite consequences reduce exact graphs on twelve vertices to components
of order at most five. -/
private theorem component_card_le_five_on_twelve
    (h8 : ∀ H : SimpleGraph (Fin 8), H.Connected → Exact H → False)
    (h6 : ∀ H : SimpleGraph (Fin 6), H.Connected → Exact H →
      ∃ a : Fin 4 ↪ Fin 6, H.comap a ≤ pathGraph 4)
    {G : SimpleGraph (Fin 12)} (hG : Exact G) (C : G.ConnectedComponent) :
    Nat.card C ≤ 5 := by
  have h7 := component_card_le_seven h8 hG C
  have hout : 2 ≤ Nat.card (↥C.suppᶜ) := by
    let : Fintype (↥C.supp) := Fintype.ofFinite (↥C.supp)
    let : Fintype (↥C.suppᶜ) := Fintype.ofFinite (↥C.suppᶜ)
    change Nat.card (↥C.supp) ≤ 7 at h7
    rw [Nat.card_eq_fintype_card] at h7 ⊢
    rw [Fintype.card_compl_set, Fintype.card_fin]
    omega
  exact Nat.le_of_lt_succ (component_card_lt_six_of_compl h6 hG C hout)

/-- When every component has at most five vertices, `5 * k - 3` available vertices
suffice to pick `k` disjoint pairs with no adjacency between different pairs. -/
private theorem exists_separated_pairs [Finite V]
    (hsize : ∀ C : G.ConnectedComponent, Nat.card C ≤ 5)
    (k : ℕ) (s : Set V) (hcard : 5 * k - 3 ≤ s.ncard) :
    ∃ e : Fin k × Fin 2 ↪ V, (∀ x, e x ∈ s) ∧
      ∀ x y, G.Adj (e x) (e y) → x.1 = y.1 := by
  induction k generalizing s with
  | zero =>
    exact ⟨Function.Embedding.ofIsEmpty, fun x => x.1.elim0, fun x => x.1.elim0⟩
  | succ k ih =>
    by_cases h : ∃ v ∈ s, ∃ w ∈ s, G.Adj v w
    · obtain ⟨v, hv, w, hw, hvw⟩ := h
      let C := G.connectedComponentMk v
      have hvC : v ∈ C.supp := rfl
      have hwC : w ∈ C.supp := (C.mem_supp_congr_adj hvw).mp hvC
      have hC : C.supp.ncard ≤ 5 := hsize C
      have hr := Set.ncard_le_ncard_sdiff_add_ncard s C.supp
      obtain ⟨tail, htail, hsep⟩ := ih (s \ C.supp) (by omega)
      let head : Fin 2 ↪ V :=
        ⟨Fin.cons v (fun _ : Fin 1 => w), by
          intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exact (hvw.ne hij).elim
          · exact (hvw.ne hij.symm).elim
          · rfl⟩
      have hhead (a : Fin 2) : head a ∈ s ∧ head a ∈ C.supp := by
        fin_cases a
        · exact ⟨hv, hvC⟩
        · exact ⟨hw, hwC⟩
      let select (x : Fin (k + 1) × Fin 2) : V :=
        Fin.cases (motive := fun _ => Fin 2 → V) head (fun i a => tail (i, a)) x.1 x.2
      have hdisj (a : Fin 2) (x : Fin k × Fin 2) : head a ≠ tail x :=
        fun hax => (htail x).2 (hax ▸ (hhead a).2)
      have hcross (a : Fin 2) (x : Fin k × Fin 2) : ¬ G.Adj (head a) (tail x) :=
        fun hax => (htail x).2 ((C.mem_supp_congr_adj hax).mp (hhead a).2)
      refine ⟨⟨select, ?_⟩, ?_, ?_⟩
      · rintro ⟨i, a⟩ ⟨j, b⟩
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · intro hab
          exact congrArg (Prod.mk 0) (head.injective hab)
        · exact fun hab => (hdisj a (j, b) hab).elim
        · exact fun hab => (hdisj b (i, a) hab.symm).elim
        · intro hab
          exact congrArg (fun p : Fin k × Fin 2 => (p.1.succ, p.2)) (tail.injective hab)
      · rintro ⟨i, a⟩
        exact Fin.cases (motive := fun j => select (j, a) ∈ s)
          (hhead a).1 (fun j => (htail (j, a)).1) i
      · rintro ⟨i, a⟩ ⟨j, b⟩
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · exact fun _ => rfl
        · exact fun hab => (hcross a (j, b) hab).elim
        · exact fun hab => (hcross b (i, a) hab.symm).elim
        · intro hab
          exact congrArg Fin.succ (hsep (i, a) (j, b) hab)
    · let : Fintype (↥s) := Fintype.ofFinite (↥s)
      have hroom : Fintype.card (Fin (k + 1) × Fin 2) ≤ Fintype.card (↥s) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        omega
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hroom
      exact ⟨e.trans (Function.Embedding.subtype (· ∈ s)), fun x => (e x).property,
        fun x y hxy => (h ⟨e x, (e x).property, e y, (e y).property, hxy⟩).elim⟩

/-- The three pairs lie on the spider edges 05, 12, and 34. -/
private def pairLabel (i : Fin 6) : Fin 3 × Fin 2 :=
  match i.val with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (2, 0)
  | 4 => (2, 1)
  | _ => (0, 1)

private theorem not_exact_of_small_components [Finite V]
    (hsize : ∀ C : G.ConnectedComponent, Nat.card C ≤ 5)
    (hcard : 12 ≤ Nat.card V) : ¬ Exact G := by
  intro hG
  obtain ⟨e, _, hsep⟩ := exists_separated_pairs hsize 3 Set.univ (by simpa using hcard)
  let label : Fin 6 ↪ Fin 3 × Fin 2 :=
    ⟨pairLabel, show ∀ i j, pairLabel i = pairLabel j → i = j by decide⟩
  have hmatch : ∀ i j : Fin 6, i ≠ j → (pairLabel i).1 = (pairLabel j).1 → T.Adj i j := by
    decide
  apply (hG (label.trans e)).2
  apply lt_of_le_not_ge
  · intro i j hij
    exact hmatch i j hij.ne (hsep _ _ hij)
  · intro hrev
    have hadj := hrev (show T.Adj 0 1 by decide)
    exact (show (pairLabel 0).1 ≠ (pairLabel 1).1 by decide) (hsep _ _ hadj)

/-- The two finite consequences imply that no graph on twelve vertices is exact. -/
private theorem no_exact_on_twelve
    (h8 : ∀ H : SimpleGraph (Fin 8), H.Connected → Exact H → False)
    (h6 : ∀ H : SimpleGraph (Fin 6), H.Connected → Exact H →
      ∃ a : Fin 4 ↪ Fin 6, H.comap a ≤ pathGraph 4)
    (G : SimpleGraph (Fin 12)) : ¬ Exact G := by
  intro hG
  exact not_exact_of_small_components (component_card_le_five_on_twelve h8 h6 hG)
    (by simp) hG

end Components

end

namespace Witness

set_option autoImplicit false

open scoped BigOperators

private local instance : DecidableRel T.Adj := fun i j => by
  unfold T
  dsimp
  infer_instance

/-- The blocks are `{0,1,2,3,4}`, `{5,6,7,8,9}`, and `{10}`. -/
private def block (v : Fin 11) : Fin 3 :=
  ⟨v.val / 5, by
    have := v.isLt
    omega⟩

private def G : SimpleGraph (Fin 11) where
  Adj u v := u ≠ v ∧ block u = block v
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private def slot (v : Fin 11) : Fin 5 :=
  ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩

private theorem eq_of_block_slot :
    ∀ u v : Fin 11, block u = block v → slot u = slot v → u = v := by
  decide

private theorem singleton_block : ∀ v : Fin 11, block v = 2 → v = 10 := by
  decide

private theorem spider_in_one_block (f : Fin 6 → Fin 3)
    (h : ∀ i j, T.Adj i j → f i = f j) (i : Fin 6) : f i = f 0 := by
  have h10 := h 1 0 (by decide)
  have h30 := h 3 0 (by decide)
  fin_cases i
  · rfl
  · exact h10
  · exact (h 2 1 (by decide)).trans h10
  · exact h30
  · exact (h 4 3 (by decide)).trans h30
  · exact h 5 0 (by decide)

private theorem spider_triangle_free :
    ∀ i j k : Fin 6, T.Adj i j → T.Adj i k → ¬ T.Adj j k := by
  decide

private theorem large_block_has_three (e : Fin 6 ↪ Fin 11) :
    ∃ b : Fin 3, b ≠ 2 ∧
      2 < (Finset.univ.filter (fun i : Fin 6 => block (e i) = b)).card := by
  let fiber (b : Fin 3) := Finset.univ.filter (fun i : Fin 6 => block (e i) = b)
  have total : (fiber 0).card + (fiber 1).card + (fiber 2).card = 6 := by
    have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ
      (fun i : Fin 6 => block (e i))
    simpa [fiber, Fin.sum_univ_three] using h
  have singleton : (fiber 2).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact e.injective ((singleton_block _ (Finset.mem_filter.mp hi).2).trans
      (singleton_block _ (Finset.mem_filter.mp hj).2).symm)
  by_cases first : 2 < (fiber 0).card
  · exact ⟨0, by decide, first⟩
  · exact ⟨1, by decide, show 2 < (fiber 1).card by omega⟩

/-- The disjoint union of two five-cliques and a singleton is an eleven-vertex exact host. -/
private theorem exact_host : ∀ e : Fin 6 ↪ Fin 11, ¬ T < G.comap e ∧ ¬ G.comap e < T := by
  intro e
  constructor
  · intro h
    have same := spider_in_one_block (fun i => block (e i))
      (fun i j hij => (h.le hij).2)
    have injective : Function.Injective (fun i : Fin 6 => slot (e i)) := by
      intro i j hij
      exact e.injective (eq_of_block_slot _ _ ((same i).trans (same j).symm) hij)
    have impossible := Fintype.card_le_of_injective _ injective
    simp at impossible
  · intro h
    obtain ⟨b, _, card⟩ := large_block_has_three e
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp card
    have same_i := (Finset.mem_filter.mp hi).2
    have same_j := (Finset.mem_filter.mp hj).2
    have same_k := (Finset.mem_filter.mp hk).2
    have edge {u v : Fin 6} (hne : u ≠ v) (hsame : block (e u) = block (e v)) :
        T.Adj u v :=
      h.le ⟨fun he => hne (e.injective he), hsame⟩
    exact spider_triangle_free i j k
      (edge hij (same_i.trans same_j.symm))
      (edge hik (same_i.trans same_k.symm))
      (edge hjk (same_j.trans same_k.symm))

end Witness

open SimpleGraph

private theorem spiderGraph_eq : AttachmentReplay.spiderGraph = T := by
  ext i j
  unfold AttachmentReplay.spiderGraph T
  dsimp only
  fin_cases i <;> fin_cases j <;> decide

private theorem cover_exact_iff {V : Type*} {G : SimpleGraph V} :
    AttachmentReplay.Exact G ↔ Exact G := by
  change (∀ e : Fin 6 ↪ V,
      ¬ AttachmentReplay.spiderGraph < G.comap e ∧ ¬ G.comap e < AttachmentReplay.spiderGraph) ↔
    (∀ e : Fin 6 ↪ V, ¬ T < G.comap e ∧ ¬ G.comap e < T)
  rw [spiderGraph_eq]

private theorem no_exact_on_twelve (G : SimpleGraph (Fin 12)) : ¬ Exact G :=
  Components.no_exact_on_twelve
    (fun H conn exactH =>
      ConnectedObstructions.result (Or.inl ⟨H, conn, cover_exact_iff.mpr exactH⟩))
    (fun H conn exactH => by
      by_contra hNoPath
      exact ConnectedObstructions.result (Or.inr ⟨H, conn, cover_exact_iff.mpr exactH, hNoPath⟩))
    G

/-- The claim that an exact host for the spider exists on twelve vertices. -/
def claim : Prop := ∃ G : SimpleGraph (Fin 12), Exact G

/-- No graph on twelve vertices is exact for the spider. -/
theorem result : ¬ claim := by
  rintro ⟨G, hG⟩
  exact no_exact_on_twelve G hG

private theorem card_le_eleven {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : Exact G) : Fintype.card V ≤ 11 := by
  by_contra! hcard
  have card : Fintype.card (Fin 12) ≤ Fintype.card V := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  exact result ⟨G.comap e, h.comap e⟩

/-- An eleven-vertex exact host exists, and every exact host on `Fin n` has `n ≤ 11`. -/
theorem exact_threshold :
    (∃ G : SimpleGraph (Fin 11), Exact G) ∧
      ∀ (n : Nat) (G : SimpleGraph (Fin n)), Exact G → n ≤ 11 := by
  refine ⟨⟨Witness.G, Witness.exact_host⟩, ?_⟩
  intro n G hG
  simpa using card_le_eleven hG

end D5.S3.Combinatorics.Graph.SpiderExactness.Threshold
