/- GID: D5/S3/Combinatorics/Graph/Conductance/UpperInterval
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Conductance/UpperInterval
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The minimum rational conductance of a finite simple graph with positive degrees avoids the open interval (5/7, 3/4). -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.NormNum

namespace ConductanceUpper

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def volume (S : Finset V) : ℕ := ∑ v ∈ S, G.degree v

private def internal (S : Finset V) : ℕ := (G.induce (S : Set V)).edgeFinset.card

private def crossing (S : Finset V) : ℕ :=
  ((S ×ˢ Sᶜ).filter fun p : V × V => G.Adj p.1 p.2).card

private def GoodCut (S : Finset V) : Prop :=
  S.Nonempty ∧ Sᶜ.Nonempty ∧ 7 * crossing G S ≤ 5 * min (volume G S) (volume G Sᶜ)

private def IsStar : Prop := ∃ c, ∀ x y, G.Adj x y ↔ (x = c ∧ y ≠ c) ∨ (y = c ∧ x ≠ c)

private def UpperGapTheorem : Prop :=
  (∀ v, 0 < G.degree v) → 2 ≤ Fintype.card V →
    (∃ S, GoodCut G S) ∨ IsStar G ∨
    (G = ⊤ ∧ (Fintype.card V = 3 ∨ Fintype.card V = 5))

@[simp] private theorem volume_empty : volume G ∅ = 0 := by simp [volume]

@[simp] private theorem volume_univ : volume G univ = 2 * G.edgeFinset.card :=
  G.sum_degrees_eq_twice_card_edges

private theorem volume_add_compl (S : Finset V) :
    volume G S + volume G Sᶜ = 2 * G.edgeFinset.card := by
  rw [← volume_univ G]
  exact sum_add_sum_compl S _

private theorem volume_mono {S T : Finset V} (h : S ⊆ T) : volume G S ≤ volume G T :=
  sum_le_sum_of_subset h

private theorem crossing_compl (S : Finset V) : crossing G Sᶜ = crossing G S := by
  unfold crossing
  apply card_bij (fun p _ => p.swap)
  · rintro ⟨x,y⟩ hp
    simpa [G.adj_comm, and_comm] using hp
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ h
    simpa [Prod.mk.injEq, and_comm] using h
  · rintro ⟨x,y⟩ h
    exact ⟨(y,x), by simpa [G.adj_comm, and_comm] using h, rfl⟩

private theorem card_adj_prod (S T : Finset V) :
    ((S ×ˢ T).filter fun p : V × V => G.Adj p.1 p.2).card =
      ∑ x ∈ S, ((G.neighborFinset x).filter (· ∈ T)).card := by
  rw [card_filter, sum_product]
  apply sum_congr rfl
  intro x hx
  have heq : T.filter (fun y => G.Adj x y) = (G.neighborFinset x).filter (· ∈ T) := by
    ext y
    simp [and_comm]
  rw [← card_filter, heq]

private theorem internal_twice (S : Finset V) :
    2 * internal G S = ∑ x ∈ S, ((G.neighborFinset x).filter (· ∈ S)).card := by
  unfold internal
  rw [← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges,
    Finset.sum_subtype S (p := fun x => x ∈ (S : Set V)) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro x hx
  have hm := congrArg Finset.card
    (SimpleGraph.map_neighborFinset_induce (G := G) (s := (S : Set V)) x)
  rw [card_map, SimpleGraph.card_neighborFinset_eq_degree] at hm
  refine (Eq.trans ?_ hm).trans (congrArg Finset.card ?_)
  · unfold SimpleGraph.degree
    apply congrArg Finset.card
    ext y
    simp only [SimpleGraph.mem_neighborFinset]
  · ext y
    simp

private theorem volume_eq_twice_internal_add_crossing (S : Finset V) :
    volume G S = 2 * internal G S + crossing G S := by
  rw [internal_twice, crossing, card_adj_prod, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [mem_compl]
  rw [card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree]

private theorem internal_add_internal_add_crossing (S : Finset V) :
    internal G S + internal G Sᶜ + crossing G S = G.edgeFinset.card := by
  have h := volume_add_compl G S
  rw [volume_eq_twice_internal_add_crossing G S,
    volume_eq_twice_internal_add_crossing G Sᶜ, crossing_compl] at h
  omega

private theorem goodCut_iff_of_volume_le {S : Finset V} (hle : volume G S ≤ G.edgeFinset.card) :
    GoodCut G S ↔ S.Nonempty ∧ Sᶜ.Nonempty ∧ volume G S ≤ 7 * internal G S := by
  have hmin : min (volume G S) (volume G Sᶜ) = volume G S :=
    min_eq_left (by have := volume_add_compl G S; omega)
  unfold GoodCut
  rw [hmin]
  have hv := volume_eq_twice_internal_add_crossing G S
  constructor <;> rintro ⟨hne, hc, hcut⟩ <;> exact ⟨hne, hc, by omega⟩

private theorem high_of_no_goodCut
    (h : ¬ ∃ S, GoodCut G S) {S : Finset V} (hne : S.Nonempty) (hc : Sᶜ.Nonempty)
    (hvol : volume G S ≤ G.edgeFinset.card) : 7 * internal G S + 1 ≤ volume G S := by
  by_contra! hlt
  exact h ⟨S, (goodCut_iff_of_volume_le G hvol).2 ⟨hne, hc, by omega⟩⟩

private theorem internal_add_one_ge_card {S : Finset V} (h : (G.induce (S : Set V)).Connected) :
    S.card ≤ internal G S + 1 := by
  have hh := h.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hh
  rw [show Fintype.card ↑(S : Set V) = S.card from
    (Fintype.card_congr (Equiv.refl (↑(S : Set V)))).trans (Fintype.card_coe S)] at hh
  exact hh

private theorem crossing_le_card_of_boundary {S : Finset V} {v : V}
    (h : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → y = v) : crossing G S ≤ S.card := by
  unfold crossing
  apply card_le_card_of_injOn (fun p : V × V => p.1)
  · intro p hp
    exact (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).1
  · intro p hp q hq heq
    simp only [mem_coe, mem_filter, mem_product, mem_compl] at hp hq
    exact Prod.ext heq ((h _ hp.1.1 _ hp.1.2 hp.2).trans (h _ hq.1.1 _ hq.1.2 hq.2).symm)

private theorem crossing_eq_zero_of_no_boundary {S : Finset V}
    (h : ∀ x ∈ S, ∀ y ∉ S, ¬ G.Adj x y) : crossing G S = 0 := by
  simp only [crossing, card_eq_zero, filter_eq_empty_iff, Prod.forall, mem_product, mem_compl]
  exact fun x y hxy => h x hxy.1 y hxy.2

private theorem goodCut_of_connected_single_boundary {S : Finset V}
    (hne : Sᶜ.Nonempty) (hcard : 2 ≤ S.card) (hvol : volume G S ≤ G.edgeFinset.card)
    (hconn : (G.induce (S : Set V)).Connected) {v : V}
    (hboundary : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → y = v) : GoodCut G S := by
  apply (goodCut_iff_of_volume_le G hvol).2
  refine ⟨card_pos.mp (by omega), hne, ?_⟩
  have := volume_eq_twice_internal_add_crossing G S
  have := internal_add_one_ge_card G hconn
  have := crossing_le_card_of_boundary G hboundary
  omega

end ConductanceUpper

namespace ConductanceUpper

open Finset SimpleGraph

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def componentVertices {T : Finset V}
    (C : (G.induce (T : Set V)).ConnectedComponent) : Finset V := by
  classical
  exact univ.filter (fun x => ∃ hx : x ∈ T, (⟨x, hx⟩ : ↑(T : Set V)) ∈ C)

private theorem mem_componentVertices {T : Finset V} {C : (G.induce (T : Set V)).ConnectedComponent}
    {x : V} : x ∈ componentVertices G C ↔ ∃ hx : x ∈ T, (⟨x, hx⟩ : ↑(T : Set V)) ∈ C := by
  classical
  simp [componentVertices]

private theorem componentVertices_boundary {T : Finset V}
    {C : (G.induce (T : Set V)).ConnectedComponent} {x y : V}
    (hx : x ∈ componentVertices G C) (hy : y ∈ T) (hxy : G.Adj x y) :
    y ∈ componentVertices G C := by
  obtain ⟨hxt, hxc⟩ := (mem_componentVertices G).mp hx
  exact (mem_componentVertices G).mpr ⟨hy, C.mem_supp_of_adj_mem_supp hxc hxy⟩

private theorem componentVertices_connected {T : Finset V}
    (C : (G.induce (T : Set V)).ConnectedComponent) :
    (G.induce (componentVertices G C : Set V)).Connected := by
  let f : ((G.induce (T : Set V)).induce C.supp) →g
      (G.induce (componentVertices G C : Set V)) :=
    ⟨fun x => ⟨x.val.val, (mem_componentVertices G).mpr ⟨x.val.property, x.property⟩⟩,
      fun h => h⟩
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨hxt, hxc⟩ := (mem_componentVertices G).mp x.property
    exact ⟨⟨⟨x.val, hxt⟩, hxc⟩, Subtype.ext rfl⟩
  exact C.maximal_connected_induce_supp.1.map f hf

private theorem componentVertices_disjoint {T : Finset V}
    {C D : (G.induce (T : Set V)).ConnectedComponent} (hne : C ≠ D) :
    Disjoint (componentVertices G C) (componentVertices G D) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hxt, hxc⟩ := (mem_componentVertices G).mp hx
  obtain ⟨_, hxd⟩ := (mem_componentVertices G).mp hy
  exact hne (hxc.symm.trans hxd)

private theorem componentVertices_nonempty {T : Finset V}
    (C : (G.induce (T : Set V)).ConnectedComponent) : (componentVertices G C).Nonempty :=
  ⟨C.out.val, (mem_componentVertices G).mpr ⟨C.out.property, C.out_eq⟩⟩

private theorem one_volume_le_of_disjoint {S T : Finset V} (h : Disjoint S T) :
    volume G S ≤ G.edgeFinset.card ∨ volume G T ≤ G.edgeFinset.card := by
  have hsubset : T ⊆ Sᶜ := by
    intro x hx
    exact mem_compl.mpr fun hs => Finset.disjoint_left.mp h hs hx
  have := volume_mono G hsubset
  have := volume_add_compl G S
  omega

private theorem connected_of_no_goodCut [Nonempty V] (h : ¬ ∃ S, GoodCut G S) : G.Connected := by
  classical
  refine { preconnected := ?_, nonempty := inferInstance }
  intro a b
  let S := univ.filter (G.Reachable a)
  by_contra hreach
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ Sᶜ := by simp [S, hreach]
  have hc : crossing G S = 0 := by
    apply crossing_eq_zero_of_no_boundary
    intro x hx y hy hxy
    have hax : G.Reachable a x := by simpa [S] using hx
    exact hy (by simpa [S] using hax.trans hxy.reachable)
  exact h ⟨S, ⟨⟨a, ha⟩, ⟨b, hb⟩, by simp [hc]⟩⟩

private theorem exists_neighbor_ne_of_two_le_degree {x v : V} (h : 2 ≤ G.degree x) :
    ∃ y, G.Adj x y ∧ y ≠ v := by
  by_contra! hn
  have hs : G.neighborFinset x ⊆ {v} := by
    intro y hy
    simpa using hn y ((G.mem_neighborFinset x y).mp hy)
  have := Finset.card_le_card hs
  simp only [card_singleton, SimpleGraph.card_neighborFinset_eq_degree] at this
  omega

/-- The cut inequality and minimum degree two rule out an articulation vertex. -/
private theorem preconnected_delete_of_no_goodCut
    (h : ¬ ∃ S, GoodCut G S) (hdeg : ∀ x, 2 ≤ G.degree x) (v : V) :
    (G.induce ((univ.erase v : Finset V) : Set V)).Preconnected := by
  let T : Finset V := univ.erase v
  let H := G.induce (T : Set V)
  intro a b
  by_contra hreach
  let C := H.connectedComponentMk a
  let D := H.connectedComponentMk b
  have hcd : C ≠ D := fun heq => hreach (ConnectedComponent.exact heq)
  suffices hsmall : ∀ E : H.ConnectedComponent,
      volume G (componentVertices G E) ≤ G.edgeFinset.card → False by
    exact (one_volume_le_of_disjoint G (componentVertices_disjoint G hcd)).elim
      (hsmall C) (hsmall D)
  intro E hvol
  let S := componentVertices G E
  have hv : v ∈ Sᶜ := by
    apply mem_compl.mpr
    intro hvs
    obtain ⟨hvt, _⟩ := (mem_componentVertices G).mp hvs
    simp [T] at hvt
  have hb : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → y = v := by
    intro x hx y hy hxy
    by_contra hne
    exact hy (componentVertices_boundary G hx (by simp [T, hne]) hxy)
  obtain ⟨x, hx⟩ := componentVertices_nonempty G E
  obtain ⟨y, hxy, hyv⟩ := exists_neighbor_ne_of_two_le_degree G (v := v) (hdeg x)
  have hy : y ∈ S := componentVertices_boundary G hx (by simp [T, hyv]) hxy
  change x ∈ S at hx
  have hcard : 2 ≤ S.card := by
    have hs : {x,y} ⊆ S := by simp [insert_subset_iff, hx, hy]
    have := card_le_card hs
    simpa [hxy.ne] using this
  exact h ⟨S, goodCut_of_connected_single_boundary G ⟨v, hv⟩ hcard hvol
    (componentVertices_connected G E) hb⟩

end ConductanceUpper

namespace ConductanceUpper

open Finset SimpleGraph

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem reachable_stays {a b : V} (h : G.Reachable a b) {P : V → Prop}
    (ha : P a) (hstep : ∀ x y, P x → G.Adj x y → P y) : P b := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ha
  | tail _ hxy ih => exact hstep _ _ ih hxy

private theorem exists_ear_endpoints {S : Finset V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (htwo : 2 ≤ S.card) (hc : G.Preconnected)
    (hd : ∀ v, (G.induce ((univ.erase v : Finset V) : Set V)).Preconnected) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ x : ↑(Sᶜ : Finset V), ∃ y : ↑(Sᶜ : Finset V), a ≠ b ∧
      G.Adj a x ∧ G.Adj y b ∧ (G.induce ((Sᶜ : Finset V) : Set V)).Reachable x y := by
  have hx : ∃ a ∈ S, ∃ x ∉ S, G.Adj a x := by
    by_contra! hn
    obtain ⟨s, hs⟩ := hS
    obtain ⟨t, ht⟩ := hSc
    exact (mem_compl.mp ht) (reachable_stays G (hc s t) hs fun a b ha hab => by
      by_contra hb
      exact hn a ha b hb hab)
  obtain ⟨a, ha, x, hx, hax⟩ := hx
  let x' : ↑(Sᶜ : Finset V) := ⟨x, mem_compl.mpr hx⟩
  let H := G.induce ((Sᶜ : Finset V) : Set V)
  let C := H.connectedComponentMk x'
  let U := componentVertices G C
  have hxU : x ∈ U := (mem_componentVertices G).mpr ⟨x'.property, rfl⟩
  have hxa : x ≠ a := fun e => hx (e.symm ▸ ha)
  have hy : ∃ b ∈ S, ∃ y ∈ U, b ≠ a ∧ G.Adj y b := by
    by_contra! hn
    have hrest : (S.erase a).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem ha]
      omega
    obtain ⟨b, hb⟩ := hrest
    have hba := (mem_erase.mp hb).1
    have hbS := (mem_erase.mp hb).2
    let T : Finset V := univ.erase a
    let K := G.induce (T : Set V)
    let xT : ↑(T : Set V) := ⟨x, by simp [T, hxa]⟩
    let bT : ↑(T : Set V) := ⟨b, by simp [T, hba]⟩
    have hstep : ∀ u w : ↑(T : Set V), u.val ∈ U → K.Adj u w → w.val ∈ U := by
      intro u w hu huw
      by_cases hw : w.val ∈ S
      · have hwa : w.val ≠ a := (mem_erase.mp w.property).1
        exact (hn _ hw _ hu hwa huw).elim
      · exact componentVertices_boundary G hu (mem_compl.mpr hw) huw
    have hbU := reachable_stays K (hd a xT bT) hxU hstep
    obtain ⟨hbSc, _⟩ := (mem_componentVertices G).mp hbU
    exact (mem_compl.mp hbSc) hbS
  obtain ⟨b, hb, y, hy, hba, hyb⟩ := hy
  obtain ⟨hySc, hyC⟩ := (mem_componentVertices G).mp hy
  exact ⟨a, ha, b, hb, x', ⟨y, hySc⟩, hba.symm, hax, hyb,
    C.reachable_of_mem_supp rfl hyC⟩

/-- A partial vertex order with fixed endpoints and neighbors on both sides of each
interior vertex. -/
private structure ConnectedOrderOn (S : Finset V) (s t : V) (r : V → ℕ) : Prop where
  start_mem : s ∈ S
  end_mem : t ∈ S
  endpoints : s ≠ t
  injective : Set.InjOn r (S : Set V)
  lower : ∀ x ∈ S, r s ≤ r x
  upper : ∀ x ∈ S, r x ≤ r t
  earlier : ∀ x ∈ S, x ≠ s → ∃ y ∈ S, G.Adj x y ∧ r y < r x
  later : ∀ x ∈ S, x ≠ t → ∃ y ∈ S, G.Adj x y ∧ r x < r y

private theorem ConnectedOrderOn.extend {S : Finset V} {s t : V} {r : V → ℕ}
    (h : ConnectedOrderOn G S s t r) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hab : r a < r b) {k : ℕ} (p : G.Walk a b) (hp : p.IsPath)
    (hlen : p.length = k + 2) (houtside : ∀ i, 0 < i → i < p.length → p.getVert i ∉ S) :
    ∃ T r', S ⊂ T ∧ ConnectedOrderOn G T s t r' := by
  classical
  let f : Fin (k + 1) → V := fun i => p.getVert (i.val + 1)
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have hidx := hp.getVert_injOn
      (show i.val + 1 ∈ {i | i ≤ p.length} from by rw [Set.mem_ofPred_eq, hlen]; omega)
      (show j.val + 1 ∈ {i | i ≤ p.length} from by rw [Set.mem_ofPred_eq, hlen]; omega) hij
    omega
  let P := univ.image f
  have hout : ∀ i, f i ∉ S := fun i => houtside (i.val + 1) (by omega) (by omega)
  let T := S ∪ P
  let shift (n : ℕ) := if n ≤ r a then n else n + (k + 1)
  have hshift : StrictMono shift := by
    intro u v huv
    dsimp [shift]
    split <;> split <;> omega
  have index_exists (x : V) : ∃ i : Fin (k + 1), f i = x ∨ x ∉ P := by
    by_cases hx : x ∈ P
    · obtain ⟨i, _, hi⟩ := mem_image.mp hx
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr hx⟩
  let r' (x : V) := if x ∈ S then shift (r x) else r a + (index_exists x).choose.val + 1
  have hrS {x : V} (hx : x ∈ S) : r' x = shift (r x) := ite_eq_left hx
  have hmem (i : Fin (k + 1)) : f i ∈ P := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have hrP (i : Fin (k + 1)) : r' (f i) = r a + i.val + 1 := by
    unfold r'
    rw [ite_eq_right (hout i)]
    have hchoice : (index_exists (f i)).choose = i :=
      hf ((index_exists (f i)).choose_spec.resolve_right (not_not_intro (hmem i)))
    rw [hchoice]
  have hPbounds (i : Fin (k + 1)) : r' a < r' (f i) ∧ r' (f i) < r' b := by
    rw [hrP, hrS ha, hrS hb]
    simp only [shift, ite_eq_left (le_refl _), ite_eq_right (not_le.mpr hab)]
    omega
  have hmix {x : V} (hx : x ∈ S) (i : Fin (k + 1)) : r' x ≠ r' (f i) := by
    rw [hrS hx, hrP]
    dsimp [shift]
    split <;> omega
  have hT (x : V) : x ∈ T ↔ x ∈ S ∨ ∃ i : Fin (k + 1), f i = x := by
    simp [T, P]
  refine ⟨T, r', ?_, ?_⟩
  · apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨subset_union_left, ?_⟩
    intro he
    exact hout 0 (he ▸ (hT _).mpr (Or.inr ⟨0, rfl⟩))
  · refine ⟨(hT _).mpr (Or.inl h.start_mem), (hT _).mpr (Or.inl h.end_mem),
      h.endpoints, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu v hv huv
      rcases (hT u).mp hu with hu | ⟨i, rfl⟩ <;>
        rcases (hT v).mp hv with hv | ⟨j, rfl⟩
      · rw [hrS hu, hrS hv] at huv
        exact h.injective hu hv (hshift.injective huv)
      · exact (hmix hu j huv).elim
      · exact (hmix hv i huv.symm).elim
      · rw [hrP, hrP] at huv
        exact congrArg f (Fin.ext (by omega))
    · intro x hx
      rcases (hT x).mp hx with hx | ⟨i, rfl⟩
      · rw [hrS h.start_mem, hrS hx]
        exact hshift.monotone (h.lower _ hx)
      · exact le_trans (by rw [hrS h.start_mem, hrS ha]; exact hshift.monotone (h.lower _ ha))
          (hPbounds i).1.le
    · intro x hx
      rcases (hT x).mp hx with hx | ⟨i, rfl⟩
      · rw [hrS h.end_mem, hrS hx]
        exact hshift.monotone (h.upper _ hx)
      · exact le_trans (hPbounds i).2.le (by
          rw [hrS hb, hrS h.end_mem]
          exact hshift.monotone (h.upper _ hb))
    · intro x hx hxs
      rcases (hT x).mp hx with hx | ⟨i, rfl⟩
      · obtain ⟨y, hy, hxy, hlt⟩ := h.earlier x hx hxs
        exact ⟨y, (hT _).mpr (Or.inl hy), hxy, by rw [hrS hy, hrS hx]; exact hshift hlt⟩
      · by_cases hi : i.val = 0
        · refine ⟨a, (hT _).mpr (Or.inl ha), ?_, (hPbounds i).1⟩
          simpa [f, hi] using (p.adj_getVert_succ (i := 0) (by omega)).symm
        · let j : Fin (k + 1) := ⟨i.val - 1, by omega⟩
          refine ⟨f j, (hT _).mpr (Or.inr ⟨j, rfl⟩), ?_, ?_⟩
          · have hadd : j.val + 1 = i.val := by dsimp [j]; omega
            simpa [f, hadd] using (p.adj_getVert_succ (i := i.val) (by omega)).symm
          · rw [hrP, hrP]
            dsimp [j]
            omega
    · intro x hx hxt
      rcases (hT x).mp hx with hx | ⟨i, rfl⟩
      · obtain ⟨y, hy, hxy, hlt⟩ := h.later x hx hxt
        exact ⟨y, (hT _).mpr (Or.inl hy), hxy, by rw [hrS hx, hrS hy]; exact hshift hlt⟩
      · by_cases hi : i.val = k
        · refine ⟨b, (hT _).mpr (Or.inl hb), ?_, (hPbounds i).2⟩
          have hlast : i.val + 1 + 1 = p.length := by omega
          simpa [f, hlast] using p.adj_getVert_succ (i := i.val + 1) (by omega)
        · let j : Fin (k + 1) := ⟨i.val + 1, by omega⟩
          refine ⟨f j, (hT _).mpr (Or.inr ⟨j, rfl⟩), ?_, ?_⟩
          · exact p.adj_getVert_succ (i := i.val + 1) (by omega)
          · rw [hrP, hrP]
            dsimp [j]
            omega

private theorem extend_from_component {S : Finset V} {s t : V} {r : V → ℕ}
    (h : ConnectedOrderOn G S s t r) (hSc : Sᶜ.Nonempty) (hc : G.Preconnected)
    (hd : ∀ v, (G.induce ((univ.erase v : Finset V) : Set V)).Preconnected) :
    ∃ T r', S ⊂ T ∧ ConnectedOrderOn G T s t r' := by
  have htwo : 2 ≤ S.card := by
    have hsub : {s,t} ⊆ S := by simp [insert_subset_iff, h.start_mem, h.end_mem]
    simpa [h.endpoints] using card_le_card hsub
  obtain ⟨a, ha, b, hb, x, y, hab, hax, hyb, hreach⟩ :=
    exists_ear_endpoints G ⟨s, h.start_mem⟩ hSc htwo hc hd
  suffices extend : ∀ (a b : V) (x y : ↑(Sᶜ : Finset V)), a ∈ S → b ∈ S →
      r a < r b → G.Adj a x → G.Adj y b →
      (G.induce ((Sᶜ : Finset V) : Set V)).Reachable x y →
      ∃ T r', S ⊂ T ∧ ConnectedOrderOn G T s t r' by
    rcases lt_or_gt_of_ne (fun he => hab (h.injective ha hb he)) with hlt | hgt
    · exact extend a b x y ha hb hlt hax hyb hreach
    · exact extend b a y x hb ha hgt hyb.symm hax.symm hreach.symm
  intro a b x y ha hb hab hax hyb hreach
  obtain ⟨q, hq⟩ := hreach.exists_isPath
  let f := (SimpleGraph.Embedding.induce (G := G) ((Sᶜ : Finset V) : Set V)).toHom
  change G.Adj a (f x) at hax
  change G.Adj (f y) b at hyb
  let w := q.map f
  have hw : w.IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact hq.support_nodup.map Subtype.val_injective
  have hwout : ∀ u ∈ w.support, u ∉ S := by
    intro u hu
    rw [Walk.support_map] at hu
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
    exact mem_compl.mp v.property
  let p := (w.cons hax).concat hyb
  have hp : p.IsPath := by
    apply (hw.cons (fun hm => hwout _ hm ha)).concat
    rw [Walk.support_cons, List.mem_cons]
    exact fun hm => hm.elim (fun he => (ne_of_gt hab) (congrArg r he))
      (fun hm => hwout _ hm hb)
  have hlen : p.length = w.length + 2 := by
    simp only [p, Walk.length_concat, Walk.length_cons]
  apply h.extend G ha hb hab p hp hlen
  intro i hi hil
  have hmem := p.getVert_mem_support i
  change p.getVert i ∈ ((w.cons hax).concat hyb).support at hmem
  rw [Walk.support_concat, Walk.support_cons, List.mem_append, List.mem_cons, List.mem_singleton]
    at hmem
  rcases hmem with (he | hmem) | he
  · exact False.elim (Nat.ne_of_gt hi ((hp.getVert_eq_start_iff hil.le).mp he))
  · exact hwout _ hmem
  · exact False.elim (Nat.ne_of_lt hil ((hp.getVert_eq_end_iff hil.le).mp he))

/-- Starting from an edge, insert paths through unplaced vertices until the order
covers the whole graph. The original edge retains the two endpoints of the order. -/
private theorem connectedOrder_of_preconnected_delete {s t : V} (hst : G.Adj s t)
    (hc : G.Preconnected)
    (hd : ∀ v, (G.induce ((univ.erase v : Finset V) : Set V)).Preconnected) :
    ∃ r, ConnectedOrderOn G univ s t r := by
  classical
  let R := (univ : Finset V).powerset.filter (fun S => ∃ r, ConnectedOrderOn G S s t r)
  have hbase : ConnectedOrderOn G {s,t} s t (fun x => if x = s then 0 else 1) := by
    refine ⟨by simp, by simp, hst.ne, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy he
      change x ∈ ({s,t} : Finset V) at hx
      change y ∈ ({s,t} : Finset V) at hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [hst.ne.symm]
    · simp
    · intro x _
      split <;> simp [hst.ne.symm]
    · intro x hx hxs
      have : x = t := by simpa [hxs] using hx
      subst x
      exact ⟨s, by simp, hst.symm, by simp [hst.ne.symm]⟩
    · intro x hx hxt
      have : x = s := by simpa [hxt] using hx
      subst x
      exact ⟨t, by simp, hst, by simp [hst.ne.symm]⟩
  have hR : R.Nonempty := ⟨{s,t}, by simp [R]; exact ⟨_, hbase⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image R Finset.card hR
  obtain ⟨r, hr⟩ : ∃ r, ConnectedOrderOn G S s t r := by simpa [R] using hS
  by_cases he : S = univ
  · exact ⟨r, he ▸ hr⟩
  · have hSc : Sᶜ.Nonempty := by simpa [Finset.nonempty_iff_ne_empty] using he
    obtain ⟨T, r', hst, ht⟩ := extend_from_component G hr hSc hc hd
    exact False.elim (not_lt_of_ge (hmax T (by simp [R]; exact ⟨r', ht⟩))
      (card_lt_card hst))

end ConductanceUpper

namespace ConductanceUpper

open Finset SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem connected_of_decreasing_neighbors {S : Finset V} (hS : S.Nonempty)
    (root : V) (measure : V → ℕ)
    (step : ∀ x ∈ S, x ≠ root → ∃ y ∈ S, G.Adj x y ∧ measure y < measure x) :
    (G.induce (S : Set V)).Connected := by
  obtain ⟨x, hx, hmin⟩ := exists_min_image S measure hS
  have hroot : root ∈ S := by
    by_cases he : x = root
    · exact he ▸ hx
    · obtain ⟨y, hy, _, hlt⟩ := step x hx he
      exact (not_lt_of_ge (hmin y hy) hlt).elim
  let H := G.induce (S : Set V)
  let u : ↑(S : Set V) := ⟨root, hroot⟩
  have reach (d : ℕ) : ∀ x : ↑(S : Set V), measure x.val = d → H.Reachable x u := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x hx
      by_cases he : x.val = root
      · have he' : x = u := Subtype.ext he
        subst x
        exact .rfl
      · obtain ⟨y, hy, hxy, hlt⟩ := step x.val x.property he
        let y' : ↑(S : Set V) := ⟨y, hy⟩
        have hadj : H.Adj x y' := hxy
        exact hadj.reachable.trans (ih (measure y) (hlt.trans_le hx.le) y' rfl)
  exact (SimpleGraph.connected_iff_exists_forall_reachable (G := H)).mpr
    ⟨u, fun x => (reach _ x rfl).symm⟩

private theorem degree_lt_edges_of_preconnected_delete (hn : 3 ≤ Fintype.card V)
    (hd : ∀ v, (G.induce ((univ.erase v : Finset V) : Set V)).Preconnected) (v : V) :
    G.degree v < G.edgeFinset.card := by
  classical
  have hcard : 2 ≤ (univ.erase v : Finset V).card := by
    rw [card_erase_of_mem (mem_univ v), card_univ]
    omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (univ.erase v : Finset V).card by omega)
  have hconn : (G.induce ((univ.erase v : Finset V) : Set V)).Connected :=
    { preconnected := hd v, nonempty := ⟨⟨x, hx⟩⟩ }
  have hinternal := internal_add_one_ge_card G hconn
  have herase : (univ.erase v : Finset V) = ({v} : Finset V)ᶜ := by
    ext y
    simp
  have hfilter : (G.neighborFinset v).filter (· ∈ ({v} : Finset V)) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro y hy hyn
    have he : y = v := mem_singleton.mp hyn
    exact ((G.mem_neighborFinset v y).mp hy).ne he.symm
  have hsingle : internal G {v} = 0 := by
    have h := internal_twice G ({v} : Finset V)
    rw [sum_singleton, hfilter, card_empty] at h
    omega
  have hvolume := volume_eq_twice_internal_add_crossing G ({v} : Finset V)
  have hv : volume G {v} = G.degree v := by simp [volume]
  rw [hv, hsingle] at hvolume
  have hpartition := internal_add_internal_add_crossing G ({v} : Finset V)
  rw [hsingle, ← herase] at hpartition
  omega

/-- Equation (2) for a nonempty graph with minimum degree at least two and no good cut. -/
private theorem twice_edges_ge_half_volume_density [Nonempty V]
    (h : ¬ ∃ S, GoodCut G S) (hdeg : ∀ x, 2 ≤ G.degree x) :
    7 * (Fintype.card V - 3) + G.minDegree + 2 ≤ 2 * G.edgeFinset.card := by
  classical
  let s : V := Classical.choice ‹Nonempty V›
  obtain ⟨t, hst, _⟩ := exists_neighbor_ne_of_two_le_degree G (v := s) (hdeg s)
  have hn : 3 ≤ Fintype.card V := by
    have htwo := hdeg s
    have hlt := G.degree_lt_card_verts s
    omega
  have hd := preconnected_delete_of_no_goodCut G h hdeg
  have hc := (connected_of_no_goodCut G h).preconnected
  obtain ⟨r, ord⟩ := connectedOrder_of_preconnected_delete G hst hc hd
  have hrmax (x : V) : r x ≤ r t := ord.upper x (mem_univ x)

  let P (j : ℕ) : Finset V := univ.filter (fun x => r x < j)
  have hP (j : ℕ) (x : V) : x ∈ P j ↔ r x < j := by simp [P]
  have hP0 : P 0 = ∅ := by simp [P]
  have hPfull : P (r t + 1) = univ := by
    ext x
    exact ⟨fun _ => mem_univ x, fun _ => (hP _ x).mpr (Nat.lt_succ_of_le (hrmax x))⟩
  have hdegree (x : V) : G.degree x < G.edgeFinset.card :=
    degree_lt_edges_of_preconnected_delete G hn hd x
  have hex : ∃ j : ℕ, G.edgeFinset.card < volume G (P (j + 1)) := by
    refine ⟨r t, ?_⟩
    rw [hPfull, volume_univ]
    have := hdegree s
    omega
  let k := Nat.find hex
  have hcross : G.edgeFinset.card < volume G (P (k + 1)) := Nat.find_spec hex
  have hbelow : volume G (P k) ≤ G.edgeFinset.card := by
    cases hk : k with
    | zero => simp only [hP0, volume_empty, Nat.zero_le]
    | succ j =>
      apply le_of_not_gt
      apply Nat.find_min hex
      change j < k
      omega

  obtain ⟨v, hv⟩ : ∃ v : V, r v = k := by
    by_contra hnone
    have he : P (k + 1) = P k := by
      ext x
      rw [hP (k + 1) x, hP k x]
      have hne : r x ≠ k := fun hx => hnone ⟨x, hx⟩
      omega
    rw [he] at hcross
    omega
  have hvP : v ∉ P k := fun hmem => (Nat.ne_of_lt ((hP k v).mp hmem)) hv
  have hinsert : P (k + 1) = insert v (P k) := by
    ext x
    rw [hP (k + 1) x, mem_insert, hP k x]
    constructor
    · intro hx
      by_cases he : r x = k
      · exact Or.inl (ord.injective (mem_univ x) (mem_univ v) (he.trans hv.symm))
      · exact Or.inr (by omega)
    · rintro (rfl | hx) <;> omega

  let B : Finset V := univ.filter (fun x => k < r x)
  have hB (x : V) : x ∈ B ↔ k < r x := by simp [B]
  have hcompl : B = (P (k + 1))ᶜ := by
    ext x
    rw [hB, mem_compl, hP]
    omega
  have hsplit : volume G (P (k + 1)) = G.degree v + volume G (P k) := by
    simp only [hinsert, volume, sum_insert hvP]
  have htotal := volume_add_compl G (P (k + 1))
  rw [← hcompl] at htotal
  have hBvol : volume G B < G.edgeFinset.card := by omega
  have hdv := hdegree v
  have hAne : (P k).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    rw [he, volume_empty] at hsplit
    omega
  have hBne : B.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    rw [he, volume_empty] at htotal
    omega

  have hAconn : (G.induce (P k : Set V)).Connected := by
    apply connected_of_decreasing_neighbors G hAne s r
    intro x hx hxs
    obtain ⟨y, _, hadj, hyx⟩ := ord.earlier x (mem_univ x) hxs
    exact ⟨y, (hP k y).mpr (hyx.trans ((hP k x).mp hx)), hadj, hyx⟩
  have hBconn : (G.induce (B : Set V)).Connected := by
    apply connected_of_decreasing_neighbors G hBne t (fun x => r t - r x)
    intro x hx hxt
    obtain ⟨y, _, hadj, hxy⟩ := ord.later x (mem_univ x) hxt
    have := hrmax y
    exact ⟨y, (hB y).mpr (((hB x).mp hx).trans hxy), hadj, by omega⟩
  have hvB : v ∈ Bᶜ := mem_compl.mpr fun hmem => (Nat.ne_of_gt ((hB v).mp hmem)) hv
  have ha := high_of_no_goodCut G h hAne ⟨v, mem_compl.mpr hvP⟩ hbelow
  have hb := high_of_no_goodCut G h hBne ⟨v, hvB⟩ hBvol.le
  have hAcard := internal_add_one_ge_card G hAconn
  have hBcard := internal_add_one_ge_card G hBconn
  have hcard : (P (k + 1)).card + B.card = Fintype.card V := by
    calc
      (P (k + 1)).card + B.card = (P (k + 1) ∪ (P (k + 1))ᶜ).card := by
        rw [hcompl, card_union_of_disjoint disjoint_compl_right]
      _ = Fintype.card V := by simp
  rw [hinsert, card_insert_of_notMem hvP] at hcard
  have hδ := G.minDegree_le_degree v
  omega

end ConductanceUpper

namespace ConductanceUpper.SortedPairing

open Finset
open scoped BigOperators Sym2

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

local notation "n" => Fintype.card V

/-- Increasing keys put larger degrees first. An arbitrary vertex index breaks ties. -/
private noncomputable def degreeKey (v : V) : ℕ :=
  n * (n - G.degree v) + (Fintype.equivFin V v).val

private theorem degreeKey_lt {v w : V} (h : G.degree v < G.degree w) :
    degreeKey G w < degreeKey G v := by
  have hv := G.degree_lt_card_verts v
  have hw := G.degree_lt_card_verts w
  unfold degreeKey
  calc
    _ < n * (n - G.degree w) + n := Nat.add_lt_add_left (Fintype.equivFin V w).isLt _
    _ = n * (n - G.degree w + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ n * (n - G.degree v) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := Nat.le_add_right _ _

private noncomputable def keyEmbedding : V ↪ ℕ where
  toFun := degreeKey G
  inj' := by
    intro v w h
    have h₁ : ¬ G.degree v < G.degree w := fun hl => (degreeKey_lt G hl).ne h.symm
    have h₂ : ¬ G.degree w < G.degree v := fun hl => (degreeKey_lt G hl).ne h
    have hd : G.degree v = G.degree w := by omega
    unfold degreeKey at h
    rw [hd] at h
    exact (Fintype.equivFin V).injective (Fin.ext (by omega))

private noncomputable def keys : Finset ℕ := univ.map (keyEmbedding G)

private theorem card_keys : (keys G).card = n := by
  simp [keys]

private noncomputable def vertexKey : V ≃ ↥(keys G) :=
  Equiv.ofBijective
    (fun v => ⟨degreeKey G v, mem_map.mpr ⟨v, mem_univ v, rfl⟩⟩)
    ⟨fun _ _ h => (keyEmbedding G).injective (congrArg Subtype.val h), by
      intro z
      obtain ⟨v, _, hv⟩ := mem_map.mp z.property
      exact ⟨v, Subtype.ext hv⟩⟩

/-- The sorted sequence of all vertices, with no repetitions. -/
private noncomputable def vertices : Fin n ≃ V :=
  ((keys G).orderIsoOfFin (card_keys G)).toEquiv.trans (vertexKey G).symm

private theorem vertices_antitone : Antitone (fun i => G.degree (vertices G i)) := by
  intro i j hij
  let sorted := (keys G).orderIsoOfFin (card_keys G)
  have hkey : ∀ i, degreeKey G (vertices G i) = (sorted i).val := by
    intro i
    exact congrArg Subtype.val ((vertexKey G).apply_symm_apply (sorted i))
  by_contra! h
  have hlt := degreeKey_lt G h
  rw [hkey i, hkey j] at hlt
  exact (not_lt_of_ge (show (sorted i).val ≤ (sorted j).val from sorted.monotone hij)) hlt

variable (e : Fin (Fintype.card V) ≃ V)

/-- The first component gives the pair number, and the second is true for its odd slot. -/
private def slot : V ↪ Fin ((n + 1) / 2) × Bool where
  toFun v := (⟨(e.symm v).val / 2, by have := (e.symm v).isLt; omega⟩,
    decide ((e.symm v).val % 2 = 1))
  inj' := by
    intro v w h
    have hpair := congrArg (fun p : Fin ((n + 1) / 2) × Bool => p.1.val) h
    have htag := congrArg Prod.snd h
    change (e.symm v).val / 2 = (e.symm w).val / 2 at hpair
    change decide ((e.symm v).val % 2 = 1) = decide ((e.symm w).val % 2 = 1) at htag
    have hparity : ((e.symm v).val % 2 = 1) ↔ ((e.symm w).val % 2 = 1) := by
      constructor
      · intro hv
        exact of_decide_eq_true (htag.symm.trans (decide_eq_true hv))
      · intro hw
        exact of_decide_eq_true (htag.trans (decide_eq_true hw))
    exact e.symm.injective (Fin.ext (by omega))

/-- With odd order the final odd slot is the dummy. -/
private def vertexAt (j : ℕ) : Option V :=
  if hj : j < n then some (e ⟨j, hj⟩) else none

private def degreeAt (j : ℕ) : ℕ := (vertexAt e j).elim 0 (fun v => G.degree v)

private theorem degreeAt_antitone (h : Antitone fun i => G.degree (e i)) :
    Antitone (degreeAt G e) := by
  intro i j hij
  by_cases hj : j < n
  · have hi : i < n := lt_of_le_of_lt hij hj
    simpa [degreeAt, vertexAt, hi, hj] using h (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
  · simp [degreeAt, vertexAt, hj]

private def gapSum (d : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, (d (2 * i) - d (2 * i + 1))

private def sigma : ℕ := gapSum (degreeAt G e) ((n + 1) / 2)

/-- The omitted differences between pairs are nonnegative. -/
private theorem gapSum_add_last_le (d : ℕ → ℕ) (hd : Antitone d) (k : ℕ) :
    gapSum d k + d (2 * k - 1) ≤ d 0 := by
  induction k with
  | zero => simp [gapSum]
  | succ k ih =>
    have hnext := hd (show 2 * k - 1 ≤ 2 * k by omega)
    have hpair := hd (show 2 * k ≤ 2 * k + 1 by omega)
    unfold gapSum at ih ⊢
    rw [sum_range_succ, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    omega

private theorem sorted_sigma_le_even (heven : n % 2 = 0) :
    sigma G (vertices G) ≤ degreeAt G (vertices G) 0 - degreeAt G (vertices G) (n - 1) := by
  have h := gapSum_add_last_le _ (degreeAt_antitone G (vertices G) (vertices_antitone G)) ((n + 1) / 2)
  rw [show 2 * ((n + 1) / 2) - 1 = n - 1 by omega] at h
  unfold sigma
  omega

private theorem sorted_sigma_le_odd (_hodd : n % 2 = 1) :
    sigma G (vertices G) ≤ degreeAt G (vertices G) 0 := by
  have h := gapSum_add_last_le _ (degreeAt_antitone G (vertices G) (vertices_antitone G)) ((n + 1) / 2)
  unfold sigma
  omega

/-- The numerical gap bounds used in the even and odd density cases. -/
private theorem sorted_sigma_le_degree_bounds (hδ : ∀ v, δ ≤ G.degree v) :
    sigma G (vertices G) ≤ if n % 2 = 0 then n - 1 - δ else n - 1 := by
  by_cases hn : 0 < n
  · have htop : degreeAt G (vertices G) 0 ≤ n - 1 := by
      have := G.degree_lt_card_verts (vertices G ⟨0, hn⟩)
      simp only [degreeAt, vertexAt, dite_eq_left hn, Option.elim]
      omega
    have hbottom : δ ≤ degreeAt G (vertices G) (n - 1) := by
      have hi : n - 1 < n := by omega
      simpa [degreeAt, vertexAt, hi] using hδ (vertices G ⟨n - 1, hi⟩)
    split_ifs with heven
    · exact (sorted_sigma_le_even G heven).trans (by omega)
    · exact (sorted_sigma_le_odd G (by omega)).trans htop
  · have hk : (n + 1) / 2 = 0 := by omega
    simp [sigma, gapSum, hk]

variable [DecidableEq V]

/-- The orientation and cut agree with the definitions in the averaging draft. -/
private def color (a : Fin ((n + 1) / 2) → Bool) (v : V) : Bool :=
  decide ((slot e v).2 = a (slot e v).1)

private def side (a : Fin ((n + 1) / 2) → Bool) (b : Bool) : Finset V :=
  univ.filter fun v => color e a v = b

private theorem side_false_eq_compl (a : Fin ((n + 1) / 2) → Bool) :
    side e a false = (side e a true)ᶜ := by
  ext v
  simp only [side, mem_filter, mem_univ, true_and, mem_compl]
  cases color e a v <;> simp

private def sideDegreeAt (a : Fin ((n + 1) / 2) → Bool) (b : Bool) (j : ℕ) : ℕ :=
  (vertexAt e j).elim 0 fun v => if color e a v = b then G.degree v else 0

private theorem sum_range_double (f : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ range (2 * k), f j = ∑ i ∈ range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, Nat.add_assoc]

omit [DecidableEq V] in
private theorem volume_eq_sum_sideDegreeAt (a : Fin ((n + 1) / 2) → Bool) (b : Bool) :
    volume G (side e a b) = ∑ j ∈ range (2 * ((n + 1) / 2)), sideDegreeAt G e a b j := by
  have hreindex : volume G (side e a b) = ∑ j ∈ range n, sideDegreeAt G e a b j := by
    rw [volume, side, sum_filter, ← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ i : Fin n, (if color e a (e i) = b then G.degree (e i) else 0) :=
        (e.sum_comp fun v => if color e a v = b then G.degree v else 0).symm
      _ = _ := sum_congr rfl fun i _ => by simp [sideDegreeAt, vertexAt, i.isLt]
  rw [hreindex]
  by_cases heven : n % 2 = 0
  · rw [show 2 * ((n + 1) / 2) = n by omega]
  · rw [show 2 * ((n + 1) / 2) = n + 1 by omega, sum_range_succ]
    simp [sideDegreeAt, vertexAt]

omit [DecidableEq V] in
private theorem color_at (a : Fin ((n + 1) / 2) → Bool) (j : Fin n) :
    color e a (e j) =
      decide (decide (j.val % 2 = 1) = a ⟨j.val / 2, by have := j.isLt; omega⟩) := by
  have hslot : slot e (e j) =
      (⟨j.val / 2, by have := j.isLt; omega⟩, decide (j.val % 2 = 1)) := by
    apply Prod.ext
    · apply Fin.ext
      change (e.symm (e j)).val / 2 = j.val / 2
      rw [Equiv.symm_apply_apply]
    · change decide ((e.symm (e j)).val % 2 = 1) = decide (j.val % 2 = 1)
      rw [Equiv.symm_apply_apply]
  unfold color
  rw [hslot]

omit [DecidableEq V] in
/-- Either orientation of a real pair contributes at least its smaller degree. -/
private theorem smallDegree_le_pairContribution
    (h : Antitone (degreeAt G e)) (a : Fin ((n + 1) / 2) → Bool) (b : Bool)
    (i : ℕ) (hi : i < (n + 1) / 2) :
    degreeAt G e (2 * i + 1) ≤ sideDegreeAt G e a b (2 * i) +
      sideDegreeAt G e a b (2 * i + 1) := by
  have hleft : 2 * i < n := by omega
  by_cases hright : 2 * i + 1 < n
  · let p : Fin ((n + 1) / 2) := ⟨i, hi⟩
    have hleftColor : color e a (e ⟨2 * i, hleft⟩) = decide (false = a p) := by
      rw [color_at]
      have hdiv : (⟨(2 * i) / 2, by omega⟩ : Fin ((n + 1) / 2)) = p := by
        apply Fin.ext
        change (2 * i) / 2 = i
        omega
      change decide (decide (2 * i % 2 = 1) = a ⟨(2 * i) / 2, _⟩) = _
      rw [hdiv]
      simp
    have hrightColor : color e a (e ⟨2 * i + 1, hright⟩) = decide (true = a p) := by
      rw [color_at]
      have hdiv : (⟨(2 * i + 1) / 2, by omega⟩ : Fin ((n + 1) / 2)) = p := by
        apply Fin.ext
        change (2 * i + 1) / 2 = i
        omega
      change decide (decide ((2 * i + 1) % 2 = 1) = a ⟨(2 * i + 1) / 2, _⟩) = _
      rw [hdiv]
      simp [show (2 * i + 1) % 2 = 1 by omega]
    have hdeg := h (show 2 * i ≤ 2 * i + 1 by omega)
    simp only [degreeAt, vertexAt, dite_eq_left hleft, dite_eq_left hright, Option.elim] at hdeg
    simp only [sideDegreeAt, degreeAt, vertexAt, dite_eq_left hleft, dite_eq_left hright, Option.elim,
      hleftColor, hrightColor]
    cases a p <;> cases b <;> simp_all
  · simp [degreeAt, vertexAt, hright]

omit [DecidableEq V] in
private theorem sum_degreeAt :
    ∑ j ∈ range (2 * ((n + 1) / 2)), degreeAt G e j = 2 * G.edgeFinset.card := by
  have heq : ∑ j ∈ range n, degreeAt G e j = 2 * G.edgeFinset.card := by
    rw [← Fin.sum_univ_eq_sum_range, ← G.sum_degrees_eq_twice_card_edges,
      ← e.sum_comp (fun v => G.degree v)]
    exact sum_congr rfl fun i _ => by simp [degreeAt, vertexAt, i.isLt]
  by_cases heven : n % 2 = 0
  · rwa [show 2 * ((n + 1) / 2) = n by omega]
  · simpa [show 2 * ((n + 1) / 2) = n + 1 by omega, sum_range_succ, degreeAt, vertexAt] using
      heq

omit [DecidableEq V] in
private theorem twice_volume_add_sigma_ge
    (h : Antitone (degreeAt G e)) (a : Fin ((n + 1) / 2) → Bool) (b : Bool) :
    2 * G.edgeFinset.card ≤ 2 * volume G (side e a b) + sigma G e := by
  let d := degreeAt G e
  let k := (n + 1) / 2
  have hsmall : ∑ i ∈ range k, d (2 * i + 1) ≤ volume G (side e a b) := by
    rw [volume_eq_sum_sideDegreeAt, sum_range_double]
    exact sum_le_sum fun i hi => smallDegree_le_pairContribution G e h a b i (mem_range.mp hi)
  have htotal := sum_degreeAt G e
  rw [sum_range_double] at htotal
  change (∑ i ∈ range k, (d (2 * i) + d (2 * i + 1))) = _ at htotal
  have hdecompose :
      (∑ i ∈ range k, (d (2 * i) + d (2 * i + 1))) =
        2 * (∑ i ∈ range k, d (2 * i + 1)) + sigma G e := by
    unfold sigma gapSum
    change _ = 2 * (∑ i ∈ range k, d (2 * i + 1)) +
      ∑ i ∈ range k, (d (2 * i) - d (2 * i + 1))
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      have hpair : d (2 * i + 1) ≤ d (2 * i) := h (by omega)
      omega
  omega

/-- Every orientation has smaller-side volume at least half of total volume minus the gap. -/
private theorem sorted_volume_bound (a : Fin ((n + 1) / 2) → Bool) :
    2 * G.edgeFinset.card ≤
      2 * min (volume G (side (vertices G) a true)) (volume G (side (vertices G) a true)ᶜ) +
        sigma G (vertices G) := by
  have h := degreeAt_antitone G (vertices G) (vertices_antitone G)
  have ht := twice_volume_add_sigma_ge G (vertices G) h a true
  have hf := twice_volume_add_sigma_ge G (vertices G) h a false
  rw [side_false_eq_compl] at hf
  rcases le_total (volume G (side (vertices G) a true))
      (volume G (side (vertices G) a true)ᶜ) with hle | hle
  · simpa only [min_eq_left hle] using ht
  · simpa only [min_eq_right hle] using hf

private noncomputable def pairedEdges : Finset (Sym2 V) :=
  open scoped Classical in
  G.edgeFinset.filter fun edge => (edge.map fun v => (slot e v).1).IsDiag

private def fullPair (i : Fin (n / 2)) : Sym2 V :=
  s(e ⟨2 * i.val, by have := i.isLt; omega⟩, e ⟨2 * i.val + 1, by have := i.isLt; omega⟩)

/-- A paired edge is the unordered pair of slots in one full block. -/
private theorem card_pairedEdges_le : (pairedEdges G e).card ≤ n / 2 := by
  classical
  have hsubset : pairedEdges G e ⊆ (univ : Finset (Fin (n / 2))).image (fullPair e) := by
    intro edge
    refine Sym2.inductionOn edge ?_
    intro x y he
    obtain ⟨hedge, hsame⟩ := mem_filter.mp he
    have hne : x ≠ y := (G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hedge)).ne
    have hblocks : (slot e x).1 = (slot e y).1 :=
      Sym2.mk_isDiag_iff.mp (by simpa only [Sym2.map_mk] using hsame)
    let rx := (e.symm x).val
    let ry := (e.symm y).val
    have hx : rx < n := (e.symm x).isLt
    have hy : ry < n := (e.symm y).isLt
    have hblock : rx / 2 = ry / 2 := congrArg Fin.val hblocks
    have hrank : rx ≠ ry := fun heq => hne (e.symm.injective (Fin.ext heq))
    have hfull : rx / 2 < n / 2 := by omega
    let i : Fin (n / 2) := ⟨rx / 2, hfull⟩
    have hpositions : (2 * i.val = rx ∧ 2 * i.val + 1 = ry) ∨
        (2 * i.val = ry ∧ 2 * i.val + 1 = rx) := by
      change (2 * (rx / 2) = rx ∧ 2 * (rx / 2) + 1 = ry) ∨
        (2 * (rx / 2) = ry ∧ 2 * (rx / 2) + 1 = rx)
      omega
    refine mem_image.mpr ⟨i, mem_univ i, ?_⟩
    unfold fullPair
    apply Sym2.eq_iff.mpr
    have hat {j : Fin n} {v : V} (h : j.val = (e.symm v).val) : e j = v := by
      rw [show j = e.symm v from Fin.ext h, e.apply_symm_apply]
    rcases hpositions with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Or.inl ⟨hat hl, hat hr⟩
    · exact Or.inr ⟨hat hl, hat hr⟩
  exact (card_le_card hsubset).trans (card_image_le.trans (by simp))

omit [DecidableEq V] in
/-- When the first pair is full, its opposite colors witness both sides. -/
private theorem side_nonempty (a : Fin ((n + 1) / 2) → Bool) (b : Bool) (hn : 2 ≤ n) :
    (side e a b).Nonempty := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  let i : Fin ((n + 1) / 2) := ⟨0, by omega⟩
  have hx : color e a (e x) = decide (false = a i) := by
    simp [color_at, x, i]
  have hy : color e a (e y) = decide (true = a i) := by
    simp [color_at, y, i]
  by_cases h : color e a (e x) = b
  · exact ⟨e x, by simp [side, h]⟩
  · refine ⟨e y, ?_⟩
    simp only [side, mem_filter, mem_univ, true_and, hy]
    rw [hx] at h
    cases ha : a i <;> cases b <;> simp [ha] at h ⊢

/-- The sorted slot embedding supplies both bounds needed by the averaging argument. -/
private theorem sorted_pairing_bounds :
    (pairedEdges G (vertices G)).card ≤ n / 2 ∧
      ∀ a : Fin ((n + 1) / 2) → Bool,
        2 * G.edgeFinset.card ≤
          2 * min (volume G (side (vertices G) a true))
            (volume G (side (vertices G) a true)ᶜ) + sigma G (vertices G) :=
  ⟨card_pairedEdges_le G _, sorted_volume_bound G⟩

end ConductanceUpper.SortedPairing

namespace ConductanceUpper

open scoped BigOperators Sym2
open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The true side chooses the tag specified by the assignment in each block. -/
private def color (slot : V ↪ I × Bool) (a : I → Bool) (v : V) : Bool :=
  decide ((slot v).2 = a (slot v).1)

/-- Count unordered edges whose ends have different colors. -/
private def cutSize (c : V → Bool) : ℕ :=
  (G.edgeFinset.filter fun e => ¬ (e.map c).IsDiag).card

/-- Edges whose ends are in the same block. -/
private def pairedEdges (slot : V ↪ I × Bool) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => (e.map fun v => (slot v).1).IsDiag

private theorem opposite_tags_cross (s t b : Bool) (h : s ≠ t) :
    decide (s = b) ≠ decide (t = b) := by
  cases s <;> cases t <;> cases b <;> first | exact (h rfl).elim | decide

private theorem swap_cross_iff (s t b d : Bool) :
    (decide (s = b) ≠ decide (t = d)) ↔
      ¬ (decide (s = Equiv.swap false true b) ≠ decide (t = d)) := by
  cases s <;> cases t <;> cases b <;> cases d <;> decide

omit [DecidableEq V] in
private theorem two_mul_crossing_assignments (slot : V ↪ I × Bool)
    (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    2 * ((univ : Finset (I → Bool)).filter fun a => ¬ (e.map (color slot a)).IsDiag).card =
      Fintype.card (I → Bool) +
        if (e.map fun v => (slot v).1).IsDiag then Fintype.card (I → Bool) else 0 := by
  revert he
  refine Sym2.inductionOn e ?_
  intro x y he
  let crosses (a : I → Bool) : Prop := color slot a x ≠ color slot a y
  have hfilter :
      ((univ : Finset (I → Bool)).filter fun a => ¬ (s(x, y).map (color slot a)).IsDiag) =
        (univ : Finset (I → Bool)).filter crosses :=
    Finset.filter_congr fun a _ => by simp only [crosses, Sym2.map_mk, Sym2.mk_isDiag_iff]
  rw [hfilter]
  by_cases hblock : (slot x).1 = (slot y).1
  · have hpaired : (s(x, y).map fun v => (slot v).1).IsDiag :=
      Sym2.mk_isDiag_iff.mpr hblock
    have hxy : x ≠ y :=
      (G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)).ne
    have htag : (slot x).2 ≠ (slot y).2 := fun h =>
      hxy (slot.injective (Prod.ext hblock h))
    have hall : ∀ a : I → Bool, color slot a x ≠ color slot a y := by
      intro a
      unfold color
      rw [hblock]
      exact opposite_tags_cross _ _ _ htag
    rw [Finset.filter_true_of_mem (fun a _ => hall a), Finset.card_univ, ite_eq_left hpaired,
      two_mul]
  · let flip : (I → Bool) ≃ (I → Bool) :=
      Equiv.piCongrRight (fun i =>
        if i = (slot x).1 then Equiv.swap false true else Equiv.refl Bool)
    have hflip_x (a : I → Bool) :
        flip a (slot x).1 = Equiv.swap false true (a (slot x).1) := by
      change (if (slot x).1 = (slot x).1 then Equiv.swap false true else Equiv.refl Bool)
        (a (slot x).1) = _
      rw [ite_eq_left rfl]
    have hflip_y (a : I → Bool) : flip a (slot y).1 = a (slot y).1 := by
      change (if (slot y).1 = (slot x).1 then Equiv.swap false true else Equiv.refl Bool)
        (a (slot y).1) = _
      rw [ite_eq_right (fun h => hblock h.symm)]
      rfl
    have hbalance :
        ((univ : Finset (I → Bool)).filter crosses).card =
          ((univ : Finset (I → Bool)).filter fun a => ¬ crosses a).card := by
      apply Finset.card_equiv flip
      intro a
      simp only [mem_filter, mem_univ, true_and]
      unfold crosses color
      rw [hflip_x, hflip_y]
      exact swap_cross_iff _ _ _ _
    have htotal := Finset.card_filter_add_card_filter_not (s := (univ : Finset (I → Bool))) crosses
    have hnotPaired : ¬ (s(x, y).map fun v => (slot v).1).IsDiag :=
      fun h => hblock (Sym2.mk_isDiag_iff.mp h)
    rw [ite_eq_right hnotPaired, add_zero, two_mul]
    simpa only [← hbalance, Finset.card_univ] using htotal

omit [DecidableEq V] in
/-- Every paired edge crosses on every assignment. Each other edge crosses on half
the assignments. Double counting gives an identity over natural numbers. -/
private theorem two_mul_sum_paired_cuts (slot : V ↪ I × Bool) :
    2 * (∑ a : I → Bool, cutSize G (color slot a)) =
      Fintype.card (I → Bool) * (G.edgeFinset.card + (pairedEdges G slot).card) := by
  have hcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (I → Bool))) (t := G.edgeFinset)
    (fun a e => ¬ (e.map (color slot a)).IsDiag)
  change (∑ a : I → Bool, cutSize G (color slot a)) =
    ∑ e ∈ G.edgeFinset, ((univ : Finset (I → Bool)).filter
      fun a => ¬ (e.map (color slot a)).IsDiag).card at hcount
  rw [hcount, mul_sum]
  calc
    _ = ∑ e ∈ G.edgeFinset, (Fintype.card (I → Bool) +
        if (e.map fun v => (slot v).1).IsDiag then Fintype.card (I → Bool) else 0) :=
      sum_congr rfl fun e he => two_mul_crossing_assignments G slot e he
    _ = Fintype.card (I → Bool) * (G.edgeFinset.card + (pairedEdges G slot).card) := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, pairedEdges, Nat.mul_add]
      rw [Nat.mul_comm G.edgeFinset.card, Nat.mul_comm (G.edgeFinset.filter _).card]

omit [DecidableEq V] in
/-- A minimizing assignment meets the upper bound given by the finite average. -/
private theorem exists_paired_cut_le (slot : V ↪ I × Bool) :
    ∃ a : I → Bool, 2 * cutSize G (color slot a) ≤ G.edgeFinset.card + (pairedEdges G slot).card := by
  obtain ⟨a, _, hmin⟩ := (univ : Finset (I → Bool)).exists_min_image
    (fun b => cutSize G (color slot b)) ⟨fun _ => false, mem_univ _⟩
  refine ⟨a, ?_⟩
  have hbound :
      Fintype.card (I → Bool) * (2 * cutSize G (color slot a)) ≤
        Fintype.card (I → Bool) * (G.edgeFinset.card + (pairedEdges G slot).card) := by
    calc
      _ = 2 * (∑ _b : I → Bool, cutSize G (color slot a)) := by
        simp [Nat.mul_left_comm]
      _ ≤ 2 * (∑ b : I → Bool, cutSize G (color slot b)) :=
        Nat.mul_le_mul_left 2 (sum_le_sum fun b hb => hmin b hb)
      _ = _ := two_mul_sum_paired_cuts G slot
  have hpos : 0 < Fintype.card (I → Bool) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  by_contra! h
  exact (not_lt_of_ge hbound) (Nat.mul_lt_mul_of_pos_left h hpos)

/-- The true side of a Boolean coloring. -/
private def boolSide (c : V → Bool) : Finset V := univ.filter fun v => c v = true

private theorem bool_ne_iff (b d : Bool) :
    b ≠ d ↔ (b = true ∧ d = false) ∨ (d = true ∧ b = false) := by
  cases b <;> cases d <;> decide

/-- Orienting each crossing edge from the true side gives the count in crossing. -/
private theorem crossing_boolSide_eq_cutSize (c : V → Bool) :
    crossing G (boolSide c) = cutSize G c := by
  have hmem (x y : V) :
      (x, y) ∈ ((boolSide c ×ˢ (boolSide c)ᶜ).filter fun p : V × V => G.Adj p.1 p.2) ↔
        (c x = true ∧ c y = false) ∧ G.Adj x y := by
    simp only [mem_filter, mem_product, mem_compl, boolSide, mem_univ, true_and]
    cases c y <;> simp
  unfold crossing cutSize
  apply Finset.card_bij (fun p _ => s(p.1, p.2))
  · rintro ⟨x, y⟩ hp
    obtain ⟨⟨hx, hy⟩, hadj⟩ := (hmem x y).mp hp
    refine mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj), ?_⟩
    simp [Sym2.map_mk, Sym2.mk_isDiag_iff, hx, hy]
  · rintro ⟨x, y⟩ hp ⟨u, v⟩ hq he
    obtain ⟨⟨hx, _⟩, _⟩ := (hmem x y).mp hp
    obtain ⟨⟨_, hv⟩, _⟩ := (hmem u v).mp hq
    rcases Sym2.eq_iff.mp he with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
    · exact Prod.ext hxu hyv
    · have hvx : c x = false := (congrArg c hxv).trans hv
      exact ((by decide : true ≠ false) (hx.symm.trans hvx)).elim
  · intro e
    refine Sym2.inductionOn e ?_
    intro x y he
    obtain ⟨hedge, hcross⟩ := mem_filter.mp he
    have hadj := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hedge)
    rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hcross
    rcases (bool_ne_iff _ _).mp hcross with hxy | hyx
    · exact ⟨(x, y), (hmem x y).mpr ⟨hxy, hadj⟩, rfl⟩
    · exact ⟨(y, x), (hmem y x).mpr ⟨hyx, hadj.symm⟩,
        Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)⟩

end ConductanceUpper

namespace ConductanceUpper

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The average crossing bound and the sorted pairing's volume bound give a good cut. -/
private theorem exists_goodCut_of_sorted_pairing_bound (hn : 2 ≤ Fintype.card V)
    (h : 7 * (Fintype.card V / 2) + 5 * SortedPairing.sigma G
      (SortedPairing.vertices G) ≤ 3 * G.edgeFinset.card) :
    ∃ S, GoodCut G S := by
  let e := SortedPairing.vertices G
  obtain ⟨a, ha⟩ := exists_paired_cut_le G (SortedPairing.slot e)
  let S := SortedPairing.side e a true
  have hside : boolSide (color (SortedPairing.slot e) a) = S := rfl
  have hpaired : pairedEdges G (SortedPairing.slot e) =
      SortedPairing.pairedEdges G e := by
    ext edge
    simp only [pairedEdges, SortedPairing.pairedEdges, Finset.mem_filter]
  rw [← crossing_boolSide_eq_cutSize, hside, hpaired] at ha
  obtain ⟨hpairs, hvolume⟩ := SortedPairing.sorted_pairing_bounds G
  have hcross : 2 * crossing G S ≤ G.edgeFinset.card + Fintype.card V / 2 :=
    ha.trans (Nat.add_le_add_left hpairs _)
  have hvol : 2 * G.edgeFinset.card ≤
      2 * min (volume G S) (volume G Sᶜ) + SortedPairing.sigma G e :=
    hvolume a
  have hS : S.Nonempty := SortedPairing.side_nonempty e a true hn
  have hSc : Sᶜ.Nonempty := by
    rw [show Sᶜ = SortedPairing.side e a false from
      (SortedPairing.side_false_eq_compl e a).symm]
    exact SortedPairing.side_nonempty e a false hn
  refine ⟨S, hS, hSc, ?_⟩
  change 7 * (Fintype.card V / 2) + 5 * SortedPairing.sigma G e ≤
    3 * G.edgeFinset.card at h
  omega

end ConductanceUpper

namespace ConductanceUpper

open SortedPairing (sigma vertices sorted_sigma_le_degree_bounds)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

local notation "n" => Fintype.card V
local notation "m" => G.edgeFinset.card

/-- The density and even or odd gap bounds give the inequality for sorted-slot averaging. -/
private theorem sorted_slot_arithmetic
    (h : ¬ ∃ S, GoodCut G S) (hdeg : ∀ v, 2 ≤ G.degree v)
    (horder : (6 ≤ n ∧ n % 2 = 0) ∨ (9 ≤ n ∧ n % 2 = 1) ∨ (n = 7 ∧ 17 ≤ m)) :
    7 * (n / 2) + 5 * sigma G (vertices G) ≤ 3 * m := by
  have hn : 0 < n := by omega
  let _ : Nonempty V := Fintype.card_pos_iff.mp hn
  have hmin := G.le_minDegree_of_forall_le_degree 2 hdeg
  have hdensity := twice_edges_ge_half_volume_density G h hdeg
  have hgap := sorted_sigma_le_degree_bounds G hdeg
  rcases horder with ⟨hn, heven⟩ | ⟨hn, hodd⟩ | ⟨hseven, hm⟩
  · rw [ite_eq_left heven] at hgap
    omega
  · rw [ite_eq_right (by omega : n % 2 ≠ 0)] at hgap
    omega
  · rw [ite_eq_right (by omega : n % 2 ≠ 0)] at hgap
    omega

end ConductanceUpper

namespace ConductanceUpper

open Finset SimpleGraph
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem exists_triangle_of_order_seven_degree_two
    (hn : Fintype.card V = 7) (hm : G.edgeFinset.card = 16) (v : V)
    (hv : G.degree v = 2) :
    ∃ S : Finset V, S.card = 3 ∧ G.IsClique (S : Set V) ∧
      ∀ x ∈ S, x ≠ v ∧ ¬ G.Adj v x := by
  let U : Set V := {v}ᶜ
  let H := G.induce U
  have hU : Fintype.card U = 6 := by
    change Fintype.card ↑(({v} : Set V)ᶜ) = 6
    rw [Fintype.card_compl_set, hn]
    simp
  have hH : H.edgeFinset.card = 14 := by
    change (G.induce ({v} : Set V)ᶜ).edgeFinset.card = 14
    rw [G.card_edgeFinset_induce_compl_singleton, G.edgeFinset_deleteIncidenceSet_eq_sdiff,
      card_sdiff_of_subset (G.incidenceFinset_subset v), G.card_incidenceFinset_eq_degree, hm, hv]
  let missing := (⊤ : SimpleGraph U).edgeFinset \ H.edgeFinset
  have hmissing : missing.card = 1 := by
    dsimp only [missing]
    rw [card_sdiff_of_subset (edgeFinset_mono (show H ≤ ⊤ from le_top)),
      card_edgeFinset_top_eq_card_choose_two, hU, hH]
    decide
  have missing_mem {x y : U} (hne : x ≠ y) (hnadj : ¬ G.Adj x.val y.val) :
      s(x, y) ∈ missing := by
    apply mem_sdiff.mpr
    simp only [mem_edgeFinset, mem_edgeSet, top_adj]
    exact ⟨hne, hnadj⟩
  let T := ((G.neighborFinset v)ᶜ).erase v
  have hv_compl : v ∈ (G.neighborFinset v)ᶜ := by simp
  have hT : T.card = 4 := by
    rw [show T = ((G.neighborFinset v)ᶜ).erase v from rfl, card_erase_of_mem hv_compl,
      card_compl, G.card_neighborFinset_eq_degree, hn, hv]
  have nonneighbor {x : V} (hx : x ∈ T) : x ≠ v ∧ ¬ G.Adj v x := by
    simpa [T] using hx
  by_cases hclique : G.IsClique (T : Set V)
  · obtain ⟨S, hST, hS⟩ := exists_subset_card_eq (s := T) (n := 3) (by omega)
    exact ⟨S, hS, fun _ hx _ hy hne => hclique (hST hx) (hST hy) hne,
      fun _ hx => nonneighbor (hST hx)⟩
  · obtain ⟨a, b, hab, hnab⟩ := G.not_isClique_iff.mp hclique
    let a' : U := ⟨a.val, (nonneighbor a.property).1⟩
    let b' : U := ⟨b.val, (nonneighbor b.property).1⟩
    have hab' : a' ≠ b' := fun he => hab (Subtype.ext (congrArg (fun x : U => x.val) he))
    have hab_mem := missing_mem hab' hnab
    have hS : (T.erase a.val).card = 3 := by
      rw [card_erase_of_mem a.property, hT]
    refine ⟨T.erase a.val, hS, ?_, fun _ hx => nonneighbor (mem_erase.mp hx).2⟩
    intro x hx y hy hxy
    obtain ⟨hxa, hxT⟩ := mem_erase.mp hx
    obtain ⟨hya, hyT⟩ := mem_erase.mp hy
    by_contra hnxy
    let x' : U := ⟨x, (nonneighbor hxT).1⟩
    let y' : U := ⟨y, (nonneighbor hyT).1⟩
    have hxy' : x' ≠ y' := fun he => hxy (congrArg Subtype.val he)
    have he := card_le_one.mp hmissing.le _ (missing_mem hxy' hnxy) _ hab_mem
    rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨_, h⟩
    · exact hxa (congrArg Subtype.val h)
    · exact hya (congrArg Subtype.val h)

private theorem triangle_goodCut_of_order_seven
    (hn : Fintype.card V = 7) (hm : G.edgeFinset.card = 16) {v : V} {S : Finset V}
    (hS : S.card = 3) (hclique : G.IsClique (S : Set V))
    (havoid : ∀ x ∈ S, x ≠ v ∧ ¬ G.Adj v x) : GoodCut G S := by
  have hvol : volume G S ≤ 15 := by
    calc
      volume G S ≤ ∑ _x ∈ S, 5 := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hxv, hnvx⟩ := havoid x hx
        have hsub : G.neighborFinset x ⊆ (univ.erase x).erase v := by
          intro y hy
          have hxy := (G.mem_neighborFinset x y).mp hy
          exact mem_erase.mpr ⟨fun hyv => hnvx (hyv ▸ hxy.symm), by simp [hxy.ne.symm]⟩
        have hcard := card_le_card hsub
        rwa [G.card_neighborFinset_eq_degree,
          card_erase_of_mem (by simp [hxv.symm]), card_erase_of_mem (mem_univ x),
          card_univ, hn] at hcard
      _ = 15 := by simp [hS]
  have hint : internal G S = 3 := by
    unfold internal
    have he := congrArg (fun K : SimpleGraph ↑(S : Set V) => Nat.card K.edgeSet)
      (induce_eq_top.mpr hclique)
    simp only [Nat.card_eq_fintype_card, card_edgeSet] at he
    have hcard : Fintype.card ↑(S : Set V) = S.card :=
      (Fintype.card_congr (Equiv.refl (↑(S : Set V)))).trans (Fintype.card_coe S)
    rw [he, card_edgeFinset_top_eq_card_choose_two, hcard, hS]
    decide
  apply (goodCut_iff_of_volume_le G (by omega)).mpr
  refine ⟨card_pos.mp (by omega), ⟨v, mem_compl.mpr ?_⟩, by omega⟩
  exact fun hv => (havoid v hv).1 rfl

/-- The seven-vertex, sixteen-edge case with minimum degree two has a good cut. -/
private theorem goodCut_of_order_seven_of_minDegree_two
    (hn : Fintype.card V = 7) (hm : G.edgeFinset.card = 16) (hd : G.minDegree = 2) :
    ∃ S : Finset V, GoodCut G S := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  obtain ⟨S, hS, hclique, havoid⟩ :=
    exists_triangle_of_order_seven_degree_two G hn hm v (hv.symm.trans hd)
  exact ⟨S, triangle_goodCut_of_order_seven G hn hm hS hclique havoid⟩

end ConductanceUpper

namespace ConductanceUpper

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem goodCut_pair {x y : V} (hxy : G.Adj x y)
    (hcard : 2 < Fintype.card V)
    (hhalf : G.degree x + G.degree y ≤ G.edgeFinset.card)
    (hseven : G.degree x + G.degree y ≤ 7) :
    GoodCut G ({x, y} : Finset V) := by
  have hne := hxy.ne
  have hvol : volume G ({x, y} : Finset V) = G.degree x + G.degree y := by
    simp [volume, hne]
  have hx : (G.neighborFinset x).filter (· ∈ ({x, y} : Finset V)) = {y} := by
    ext z
    simp only [mem_filter, mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl⟩
      · exact (G.loopless.irrefl _ hz).elim
      · rfl
    · rintro rfl
      exact ⟨hxy, Or.inr rfl⟩
  have hy : (G.neighborFinset y).filter (· ∈ ({x, y} : Finset V)) = {x} := by
    ext z
    simp only [mem_filter, mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl⟩
      · rfl
      · exact (G.loopless.irrefl _ hz).elim
    · rintro rfl
      exact ⟨hxy.symm, Or.inl rfl⟩
  have hint := internal_twice G ({x, y} : Finset V)
  rw [Finset.sum_pair hne, hx, hy] at hint
  simp only [card_singleton] at hint
  refine (goodCut_iff_of_volume_le G (hvol.trans_le hhalf)).2 ⟨⟨x, by simp⟩, ?_, ?_⟩
  · rw [← Finset.card_pos, Finset.card_compl]
    simp [hne]
    omega
  · omega

omit [DecidableEq V] in
private theorem eq_top_of_card_three_of_min_degree_two
    (hn : Fintype.card V = 3) (hdeg : ∀ x, 2 ≤ G.degree x) :
    G = ⊤ := by
  apply (eq_top_iff_forall_isUniversal).2
  intro x
  apply (G.degree_eq_card_sub_one x).1
  have hlt := G.degree_lt_card_verts x
  have hmin := hdeg x
  omega

private theorem false_of_card_four_of_no_goodCut
    (hn : Fintype.card V = 4) (h : ¬ ∃ S, GoodCut G S)
    (hdeg : ∀ x, 2 ≤ G.degree x) :
    False := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmin := G.le_minDegree_of_forall_le_degree 2 hdeg
  have hdensity := twice_edges_ge_half_volume_density G h hdeg
  have hm : 6 ≤ G.edgeFinset.card := by omega
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨y, hxy⟩ := (G.degree_pos_iff_exists_adj x).1 (by have := hdeg x; omega)
  have hx := G.degree_lt_card_verts x
  have hy := G.degree_lt_card_verts y
  exact h ⟨{x, y}, goodCut_pair G hxy (by omega) (by omega) (by omega)⟩

private theorem eq_top_of_card_five_of_no_goodCut
    (hn : Fintype.card V = 5) (h : ¬ ∃ S, GoodCut G S)
    (hdeg : ∀ x, 2 ≤ G.degree x) :
    G = ⊤ := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmin := G.le_minDegree_of_forall_le_degree 2 hdeg
  have hdensity := twice_edges_ge_half_volume_density G h hdeg
  have hm : 9 ≤ G.edgeFinset.card := by omega
  apply eq_top_iff_forall_ne_adj.2
  intro x y hxy
  by_contra hmissing
  have hx : G.degree x < Fintype.card V - 1 :=
    (G.degree_lt_card_sub_one x).2 fun hu => hmissing (hu hxy)
  obtain ⟨z, hxz⟩ := (G.degree_pos_iff_exists_adj x).1 (by have := hdeg x; omega)
  have hz := G.degree_lt_card_verts z
  exact h ⟨{x, z}, goodCut_pair G hxz (by omega) (by omega) (by omega)⟩

end ConductanceUpper

namespace ConductanceUpper

open Finset SimpleGraph
open scoped BigOperators

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev Without (a : V) := ↥(({a} : Set V)ᶜ)

private theorem degree_induce_without_leaf {a b : V} (hab : G.Adj a b)
    (hunique : ∀ v, G.Adj a v → v = b) (x : Without a) :
    G.degree x.val = (G.induce ({a}ᶜ : Set V)).degree x + if x.val = b then 1 else 0 := by
  classical
  by_cases hxb : x.val = b
  · have ha : a ∈ G.neighborFinset x.val := by
      rw [hxb]
      exact (G.mem_neighborFinset _ _).2 hab.symm
    have hfilter : G.neighborFinset x.val ∩ (({a} : Set V)ᶜ).toFinset =
        (G.neighborFinset x.val).erase a := by
      ext v
      simp [and_comm]
    have h := congrArg Finset.card
      (SimpleGraph.map_neighborFinset_induce (G := G) (s := ({a}ᶜ : Set V)) x)
    rw [card_map, card_neighborFinset_eq_degree, hfilter, card_erase_of_mem ha,
      card_neighborFinset_eq_degree] at h
    have hpos := (G.degree_pos_iff_exists_adj x.val).2 ⟨a, (G.mem_neighborFinset _ _).1 ha⟩
    rw [ite_eq_left hxb]
    omega
  · have hsub : G.neighborSet x.val ⊆ ({a}ᶜ : Set V) := by
      intro y hy
      change y ≠ a
      intro hy_eq
      subst y
      exact hxb (hunique _ (show G.Adj x.val a from hy).symm)
    have h := SimpleGraph.degree_induce_of_neighborSet_subset (G := G) (v := x) hsub
    simpa only [ite_eq_right hxb, Nat.add_zero] using h.symm

/-- A cut in the induced graph after deleting a leaf lifts to a cut in the original graph. -/
private theorem goodCut_lift_of_degree_eq_one {a : V} (ha : G.degree a = 1)
    (hcut : ∃ S, GoodCut (G.induce ({a}ᶜ : Set V)) S) : ∃ T, GoodCut G T := by
  classical
  obtain ⟨b, hab, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
  let H := G.induce ({a}ᶜ : Set V)
  let b' : Without a := ⟨b, hab.ne.symm⟩
  let e : Without a ↪ V := Function.Embedding.subtype (· ∈ ({a}ᶜ : Set V))
  obtain ⟨S, hs, hsc, hcut, hb⟩ :
      ∃ S : Finset (Without a), S.Nonempty ∧ Sᶜ.Nonempty ∧
        7 * crossing H S ≤ 5 * min (volume H S) (volume H Sᶜ) ∧ b' ∉ S := by
    obtain ⟨S, hs, hsc, hcut⟩ := hcut
    by_cases hb : b' ∈ S
    · refine ⟨Sᶜ, hsc, by simpa only [compl_compl] using hs, ?_,
        fun h => mem_compl.mp h hb⟩
      rw [crossing_compl, compl_compl, min_comm]
      exact hcut
    · exact ⟨S, hs, hsc, hcut, hb⟩
  let T := S.map e
  have hmem (x : Without a) : x.val ∈ T ↔ x ∈ S := mem_map' e
  have hleaf (A : Finset (Without a)) : a ∉ A.map e := by
    intro h
    obtain ⟨x, _, hxa⟩ := mem_map.mp h
    exact x.property hxa
  have hbT : b ∉ T := fun h => hb ((hmem b').1 h)
  have hcompl : Tᶜ = insert a (Sᶜ.map e) := by
    ext v
    by_cases hva : v = a
    · subst v
      exact iff_of_true (mem_compl.mpr (hleaf S)) (mem_insert_self _ _)
    · let x : Without a := ⟨v, hva⟩
      change x.val ∈ Tᶜ ↔ x.val ∈ insert a (Sᶜ.map e)
      rw [mem_compl, hmem, mem_insert, or_iff_right hva]
      exact mem_compl.symm.trans (mem_map' e).symm
  have hcross : crossing H S = crossing G T := by
    unfold crossing
    apply card_bij (fun p _ => (p.1.val, p.2.val))
    · rintro ⟨x, y⟩ hp
      simp only [mem_filter, mem_product, mem_compl] at hp ⊢
      exact ⟨⟨(hmem x).2 hp.1.1, fun hy => hp.1.2 ((hmem y).1 hy)⟩, hp.2⟩
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · rintro ⟨x, y⟩ hp
      simp only [mem_filter, mem_product, mem_compl] at hp
      have hxa : x ≠ a := fun h => hleaf S (show a ∈ T from h ▸ hp.1.1)
      have hya : y ≠ a := by
        intro h
        subst y
        exact hbT ((hunique x hp.2.symm) ▸ hp.1.1)
      let x' : Without a := ⟨x, hxa⟩
      let y' : Without a := ⟨y, hya⟩
      refine ⟨(x', y'), ?_, rfl⟩
      simp only [mem_filter, mem_product, mem_compl]
      exact ⟨⟨(hmem x').1 hp.1.1, fun hy => hp.1.2 ((hmem y').2 hy)⟩, hp.2⟩
  have hmap (A : Finset (Without a)) :
      volume G (A.map e) = volume H A + if b' ∈ A then 1 else 0 := by
    rw [volume, sum_map]
    calc
      (∑ x ∈ A, G.degree (e x)) =
          ∑ x ∈ A, (H.degree x + if x = b' then 1 else 0) := by
        apply sum_congr rfl
        intro x _
        change G.degree x.val = H.degree x + (if x = b' then 1 else 0)
        rw [degree_induce_without_leaf G hab hunique x]
        by_cases h : x = b'
        · subst x
          simp only [H, b']
        · have hval : x.val ≠ b := fun hval => h (Subtype.ext hval)
          simp only [ite_eq_right h, ite_eq_right hval, H]
      _ = _ := by simp only [sum_add_distrib, Finset.sum_ite_eq', volume]
  have hvol : volume G T = volume H S := by
    simpa only [ite_eq_right hb, Nat.add_zero] using hmap S
  have hvolc : volume G Tᶜ = volume H Sᶜ + 2 := by
    rw [hcompl, volume, sum_insert (hleaf Sᶜ), ha]
    change 1 + volume G (Sᶜ.map e) = volume H Sᶜ + 2
    rw [hmap, ite_eq_left (mem_compl.mpr hb)]
    omega
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := hsc
  refine ⟨T, ⟨x.val, (hmem x).2 hx⟩, ⟨y.val, ?_⟩, ?_⟩
  · exact mem_compl.mpr fun hyT => (mem_compl.mp hy) ((hmem y).1 hyT)
  · rw [← hcross, hvol, hvolc]
    apply hcut.trans
    apply Nat.mul_le_mul_left
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans (by omega))

private theorem star_of_universal_of_no_other_edges {c : V} (hc : G.IsUniversal c)
    (hedge : ∀ ⦃x y⦄, G.Adj x y → x = c ∨ y = c) : IsStar G := by
  refine ⟨c, fun x y => ⟨fun h => ?_, ?_⟩⟩
  · rcases hedge h with rfl | rfl
    · exact Or.inl ⟨rfl, h.ne.symm⟩
    · exact Or.inr ⟨rfl, h.ne⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact hc h.symm
    · exact (hc h.symm).symm

private theorem star_of_card_two (hdeg : ∀ x, 0 < G.degree x) (hcard : Fintype.card V = 2) :
    IsStar G := by
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp hpos
  have hc : G.IsUniversal c := (G.degree_eq_card_sub_one c).1 (by
    have := G.degree_lt_card_verts c
    have := hdeg c
    omega)
  have hrest : (({c} : Finset V)ᶜ).card ≤ 1 := by
    simp [Finset.card_compl, hcard]
  apply star_of_universal_of_no_other_edges G hc
  intro x y hxy
  by_cases hx : x = c
  · exact Or.inl hx
  · right
    by_contra hy
    exact hxy.ne (Finset.card_le_one_iff.mp hrest
      (mem_compl.mpr (notMem_singleton.mpr hx))
      (mem_compl.mpr (notMem_singleton.mpr hy)))

private theorem star_of_induced_star_at_neighbor {a b : V}
    (hab : G.Adj a b) (hunique : ∀ v, G.Adj a v → v = b) (c : Without a)
    (hcenter : ∀ x y : Without a, (G.induce ({a}ᶜ : Set V)).Adj x y ↔
      (x = c ∧ y ≠ c) ∨ (y = c ∧ x ≠ c)) (hbc : b = c.val) : IsStar G := by
  apply star_of_universal_of_no_other_edges G (c := c.val)
  · intro x hcx
    by_cases hxa : x = a
    · subst x
      exact hbc ▸ hab.symm
    · let x' : Without a := ⟨x, hxa⟩
      exact (hcenter c x').2 (Or.inl ⟨rfl, fun h => hcx (congrArg Subtype.val h).symm⟩)
  · intro x y hxy
    by_cases hxa : x = a
    · subst x
      exact Or.inr ((hunique y hxy).trans hbc)
    by_cases hya : y = a
    · subst y
      exact Or.inl ((hunique x hxy.symm).trans hbc)
    let x' : Without a := ⟨x, hxa⟩
    let y' : Without a := ⟨y, hya⟩
    rcases (hcenter x' y').1 hxy with ⟨hx, _⟩ | ⟨hy, _⟩
    · exact Or.inl (congrArg Subtype.val hx)
    · exact Or.inr (congrArg Subtype.val hy)

private theorem volume_leaf_pair {a b : V} (ha : G.degree a = 1) (hab : G.Adj a b) :
    volume G {a, b} = G.degree b + 1 := by
  rw [volume, sum_insert (by simpa using hab.ne), sum_singleton, ha, Nat.add_comm]

private theorem crossing_leaf_pair {a b : V} (ha : G.degree a = 1) (hab : G.Adj a b) :
    crossing G {a, b} = G.degree b - 1 := by
  have hfilter (x y : V) (hxy : G.Adj x y) :
      (G.neighborFinset x).filter (· ∈ ({x, y} : Finset V)) = {y} := by
    ext v
    simp only [mem_filter, mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h, rfl | hv⟩
      · exact (h.ne rfl).elim
      · exact hv
    · rintro rfl
      exact ⟨hxy, Or.inr rfl⟩
  have hi := internal_twice G ({a, b} : Finset V)
  rw [sum_insert (by simpa using hab.ne), sum_singleton, hfilter a b hab] at hi
  have hf : (G.neighborFinset b).filter (· ∈ ({a, b} : Finset V)) = {a} := by
    simpa only [pair_comm a b] using hfilter b a hab.symm
  rw [hf, card_singleton, card_singleton] at hi
  have hv := volume_eq_twice_internal_add_crossing G ({a, b} : Finset V)
  rw [volume_leaf_pair G ha hab, hi] at hv
  omega

private theorem star_or_goodCut_of_neighbor_degree_two {a b : V}
    (ha : G.degree a = 1) (hab : G.Adj a b) (hunique : ∀ v, G.Adj a v → v = b)
    (hb : G.degree b = 2) (hdeg : ∀ x, 0 < G.degree x) (hcard : 3 ≤ Fintype.card V) :
    IsStar G ∨ ∃ T, GoodCut G T := by
  let T : Finset V := {a, b}
  have hT : T.card = 2 := by simp [T, hab.ne]
  have hTc : Tᶜ.card = Fintype.card V - 2 := by rw [Finset.card_compl, hT]
  by_cases hsmall : Fintype.card V = 3
  · left
    have hbUniversal : G.IsUniversal b := (G.degree_eq_card_sub_one b).1 (by omega)
    apply star_of_universal_of_no_other_edges G hbUniversal
    intro x y hxy
    by_cases hxa : x = a
    · subst x
      exact Or.inr (hunique y hxy)
    by_cases hya : y = a
    · subst y
      exact Or.inl (hunique x hxy.symm)
    by_cases hxb : x = b
    · exact Or.inl hxb
    · right
      by_contra hyb
      have hrest : Tᶜ.card ≤ 1 := by omega
      exact hxy.ne (Finset.card_le_one_iff.mp hrest
        (by simp [T, hxa, hxb] : x ∈ Tᶜ) (by simp [T, hya, hyb] : y ∈ Tᶜ))
  · right
    have hvolc : 2 ≤ volume G Tᶜ := by
      calc
        2 ≤ Tᶜ.card := by omega
        _ = ∑ _x ∈ Tᶜ, (1 : ℕ) := by simp
        _ ≤ volume G Tᶜ := sum_le_sum fun x _ => hdeg x
    refine ⟨T, ⟨a, by simp [T]⟩, card_pos.mp (by omega), ?_⟩
    have hvol : volume G T = 3 := by rw [show T = {a, b} from rfl, volume_leaf_pair G ha hab, hb]
    have hcross : crossing G T = 1 := by
      rw [show T = {a, b} from rfl, crossing_leaf_pair G ha hab, hb]
    have hmin : 2 ≤ min (volume G T) (volume G Tᶜ) := le_min (by omega) hvolc
    rw [hcross]
    omega

private theorem goodCut_of_universal_on {T : Finset V} {b : V} (hb : b ∈ T)
    (hadj : ∀ v ∈ T, b ≠ v → G.Adj b v) (hproper : T.card < Fintype.card V)
    (hvol : volume G T ≤ G.edgeFinset.card) (hbound : volume G T ≤ 7 * (T.card - 1)) :
    GoodCut G T := by
  have hc : (G.induce (T : Set V)).Connected := by
    apply Connected.of_isUniversal (v := (⟨b, hb⟩ : ↥(T : Set V)))
    intro v hv
    exact hadj v.val v.property (fun h => hv (Subtype.ext h))
  have hinternal := internal_add_one_ge_card G hc
  have hcomp : Tᶜ.Nonempty := card_pos.mp (by rw [Finset.card_compl]; omega)
  exact (goodCut_iff_of_volume_le G hvol).2 ⟨⟨b, hb⟩, hcomp, by omega⟩

private theorem goodCut_of_induced_clique {a b : V} (ha : G.degree a = 1)
    (hab : G.Adj a b) (hunique : ∀ v, G.Adj a v → v = b)
    (htop : G.induce ({a}ᶜ : Set V) = ⊤)
    (hsize : Fintype.card (Without a) = 3 ∨ Fintype.card (Without a) = 5) :
    ∃ T, GoodCut G T := by
  classical
  let H := G.induce ({a}ᶜ : Set V)
  let b' : Without a := ⟨b, hab.ne.symm⟩
  have hcard : Fintype.card (Without a) = Fintype.card V - 1 := by
    rw [Fintype.card_compl_set, Set.card_singleton]
  have hcomplete : ∀ x : Without a, H.IsUniversal x :=
    eq_top_iff_forall_isUniversal.mp htop
  have hdegree (x : Without a) :
      G.degree x.val = Fintype.card (Without a) - 1 + if x.val = b then 1 else 0 := by
    rw [degree_induce_without_leaf G hab hunique x]
    rw [(H.degree_eq_card_sub_one x).2 (hcomplete x)]
  have hdegree_b : G.degree b = Fintype.card (Without a) - 1 + 1 := by
    simpa [b'] using hdegree b'
  have hedges : H.edgeFinset.card = (Fintype.card (Without a)).choose 2 := by
    have he := congrArg (fun K : SimpleGraph (Without a) => Nat.card K.edgeSet) htop
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      card_edgeFinset_top_eq_card_choose_two] using he
  have hdelete : H.edgeFinset.card = G.edgeFinset.card - 1 := by
    exact (G.card_edgeFinset_induce_compl_singleton a).trans
      ((G.card_edgeFinset_deleteIncidenceSet a).trans (congrArg (G.edgeFinset.card - ·) ha))
  rcases hsize with hthree | hfive
  · have he : G.edgeFinset.card = 4 := by
      rw [hthree, show (3 : ℕ).choose 2 = 3 by decide] at hedges
      omega
    have hv : volume G {a, b} = 4 := by
      rw [volume_leaf_pair G ha hab, hdegree_b, hthree]
    have hc : ({a, b} : Finset V).card = 2 := by simp [hab.ne]
    refine ⟨{a, b}, goodCut_of_universal_on G (b := b) (by simp) ?_
      (by omega) (by omega) (by omega)⟩
    intro v hvT hbv
    rcases mem_insert.mp hvT with rfl | hvT
    · exact hab.symm
    · exact (hbv (mem_singleton.mp hvT).symm).elim
  · have : Nontrivial (Without a) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw⟩ := exists_ne b'
    have hwa : w.val ≠ a := w.property
    have hwb : w.val ≠ b := fun he => hw (Subtype.ext he)
    have he : G.edgeFinset.card = 11 := by
      rw [hfive, show (5 : ℕ).choose 2 = 10 by decide] at hedges
      omega
    have hbw : G.Adj b w.val := hcomplete b' hw.symm
    have hwdeg : G.degree w.val = 4 := by rw [hdegree, hfive, ite_eq_right hwb]
    let T : Finset V := {a, b, w.val}
    have haT : a ∉ ({b, w.val} : Finset V) := by simp [hab.ne, hwa.symm]
    have hbT : b ∉ ({w.val} : Finset V) := by simpa using hwb.symm
    have hc : T.card = 3 := by
      change (insert a (insert b ({w.val} : Finset V))).card = 3
      rw [card_insert_of_notMem haT, card_insert_of_notMem hbT, card_singleton]
    have hv : volume G T = 10 := by
      change (∑ x ∈ insert a (insert b {w.val}), G.degree x) = 10
      rw [sum_insert haT, sum_insert hbT, sum_singleton, ha, hdegree_b, hfive, hwdeg]
      decide
    refine ⟨T, goodCut_of_universal_on G (b := b) (by simp [T]) ?_
      (by omega) (by omega) (by omega)⟩
    intro v hvT hbv
    rcases mem_insert.mp hvT with rfl | hvT
    · exact hab.symm
    rcases mem_insert.mp hvT with rfl | hvT
    · exact (hbv rfl).elim
    · rw [mem_singleton.mp hvT]
      exact hbw

/-- The minimum-degree-two classification supplies the remaining case of the upper gap. -/
private theorem upperGap_of_minDegreeTwo
    (hcore : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], 2 ≤ Fintype.card W → (∀ x, 2 ≤ H.degree x) →
      (¬ ∃ S, GoodCut H S) → H = ⊤ ∧ (Fintype.card W = 3 ∨ Fintype.card W = 5)) :
    UpperGapTheorem G := by
  suffices aux : ∀ n (W : Type u) [Fintype W] [DecidableEq W] (K : SimpleGraph W)
      [DecidableRel K.Adj], Fintype.card W = n → UpperGapTheorem K from
    aux (Fintype.card V) V G rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ K _ hcard
    unfold UpperGapTheorem
    intro hdeg htwo
    classical
    by_cases hcut : ∃ S, GoodCut K S
    · exact Or.inl hcut
    by_cases hsmall : Fintype.card W = 2
    · exact Or.inr (Or.inl (star_of_card_two K hdeg hsmall))
    by_cases hleaf : ∃ a, K.degree a = 1
    · obtain ⟨a, ha⟩ := hleaf
      obtain ⟨b, hab, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
      let H := K.induce ({a}ᶜ : Set W)
      let b' : Without a := ⟨b, hab.ne.symm⟩
      have hcardH : Fintype.card (Without a) = Fintype.card W - 1 := by
        rw [Fintype.card_compl_set, Set.card_singleton]
      have htwoH : 2 ≤ Fintype.card (Without a) := by omega
      have hlt : Fintype.card (Without a) < n := by omega
      have : Nonempty W := ⟨a⟩
      have : Nontrivial (Without a) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hconnH : H.Connected :=
        (connected_of_no_goodCut K hcut).induce_compl_singleton_of_degree_eq_one ha
      have hdegH (x : Without a) : 0 < H.degree x :=
        hconnH.preconnected.degree_pos_of_nontrivial x
      rcases ih (Fintype.card (Without a)) hlt (Without a) H rfl hdegH htwoH with
        hcutH | hstarH | ⟨htop, hsize⟩
      · exact (hcut (goodCut_lift_of_degree_eq_one K ha hcutH)).elim
      · obtain ⟨c, hc⟩ := hstarH
        by_cases hbc : b = c.val
        · exact Or.inr (Or.inl (star_of_induced_star_at_neighbor K hab hunique c hc hbc))
        · have hb'c : b' ≠ c := fun h => hbc (congrArg Subtype.val h)
          have hdegreeH : H.degree b' = 1 := by
            apply degree_eq_one_iff_existsUnique_adj.mpr
            refine ⟨c, (hc b' c).2 (Or.inr ⟨rfl, hb'c⟩), ?_⟩
            intro x hx
            exact ((hc b' x).1 hx).elim (fun h => (hb'c h.1).elim) And.left
          have hdegreeK : K.degree b = 2 := by
            have h := degree_induce_without_leaf K hab hunique b'
            change K.degree b = H.degree b' + (if b = b then 1 else 0) at h
            simpa [hdegreeH] using h
          rcases star_or_goodCut_of_neighbor_degree_two K ha hab hunique hdegreeK hdeg
            (by omega) with hstar | hcutK
          · exact Or.inr (Or.inl hstar)
          · exact (hcut hcutK).elim
      · exact (hcut (goodCut_of_induced_clique K ha hab hunique htop hsize)).elim
    · exact Or.inr (Or.inr (hcore K htwo (fun x => by
        have hx := hdeg x
        have hne : K.degree x ≠ 1 := fun h => hleaf ⟨x, h⟩
        omega) hcut))

end ConductanceUpper

namespace ConductanceUpper

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

local notation "n" => Fintype.card V
local notation "m" => G.edgeFinset.card

/-- With minimum degree at least two, the only graphs without a good cut are
the complete graphs on three or five vertices. -/
private theorem classify_of_minDegreeTwo
    (hn : 2 ≤ n) (hdeg : ∀ v, 2 ≤ G.degree v) (hcut : ¬ ∃ S, GoodCut G S) :
    G = ⊤ ∧ (n = 3 ∨ n = 5) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn₃ : 3 ≤ n := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hlower := hdeg v
    have hupper := G.degree_lt_card_verts v
    omega
  by_cases hthree : n = 3
  · exact ⟨eq_top_of_card_three_of_min_degree_two G hthree hdeg, Or.inl hthree⟩
  by_cases hfour : n = 4
  · exact (false_of_card_four_of_no_goodCut G hfour hcut hdeg).elim
  by_cases hfive : n = 5
  · exact ⟨eq_top_of_card_five_of_no_goodCut G hfive hcut hdeg, Or.inr hfive⟩
  have horder : (6 ≤ n ∧ n % 2 = 0) ∨ (9 ≤ n ∧ n % 2 = 1) ∨
      (n = 7 ∧ 17 ≤ m) := by
    by_cases hseven : n = 7
    · have hmin := G.le_minDegree_of_forall_le_degree 2 hdeg
      have hdensity := twice_edges_ge_half_volume_density G hcut hdeg
      have hm₁₆ : 16 ≤ m := by omega
      by_cases hm : m = 16
      · have hmin₂ : G.minDegree = 2 := by omega
        exact (hcut (goodCut_of_order_seven_of_minDegree_two G hseven hm hmin₂)).elim
      · exact Or.inr (Or.inr ⟨hseven, by omega⟩)
    · omega
  exact (hcut (exists_goodCut_of_sorted_pairing_bound G hn
    (sorted_slot_arithmetic G hcut hdeg horder))).elim

private theorem upperGap : UpperGapTheorem G :=
  upperGap_of_minDegreeTwo G (fun H => classify_of_minDegreeTwo H)

end ConductanceUpper

namespace ConductanceUpper

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of crossing edges divided by the smaller of the two degree sums. -/
def rationalConductance (S : Finset V) : Rat :=
  (crossing G S : Rat) / (min (volume G S) (volume G Sᶜ) : Rat)

/-- Both sides of the vertex split are nonempty. -/
def NontrivialSplit (S : Finset V) : Prop := S.Nonempty ∧ Sᶜ.Nonempty

private theorem rationalConductance_le_iff_goodCut
    (hdeg : ∀ v, 0 < G.degree v) {S : Finset V}
    (hS : NontrivialSplit S) :
    rationalConductance G S ≤ 5 / 7 ↔ GoodCut G S := by
  have volume_pos {T : Finset V} (hT : T.Nonempty) : 0 < volume G T := by
    obtain ⟨v, hv⟩ := hT
    exact Finset.sum_pos' (fun x _ => Nat.zero_le (G.degree x)) ⟨v, hv, hdeg v⟩
  have hmin : 0 < min (volume G S) (volume G Sᶜ) :=
    lt_min (volume_pos hS.1) (volume_pos hS.2)
  have hden : 0 < (min (volume G S) (volume G Sᶜ) : Rat) := by
    exact_mod_cast hmin
  unfold rationalConductance GoodCut
  rw [div_le_iff₀ hden, div_mul_eq_mul_div, le_div_iff₀ (by decide : (0 : Rat) < 7),
    mul_comm (crossing G S : Rat) 7]
  constructor
  · intro h
    exact ⟨hS.1, hS.2, by exact_mod_cast h⟩
  · rintro ⟨_, _, h⟩
    exact_mod_cast h

end ConductanceUpper

namespace ConductanceUpper

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem star_volume_of_center_notMem {c : V}
    (hAdj : ∀ x y, G.Adj x y ↔ (x = c ∧ y ≠ c) ∨ (y = c ∧ x ≠ c))
    {S : Finset V} (hc : c ∉ S) : volume G S = S.card := by
  have hDegree (x : V) (hx : x ∈ S) : G.degree x = 1 := by
    have hxc : x ≠ c := fun h => hc (h ▸ hx)
    have hNeighbors : G.neighborFinset x = {c} := by
      ext y
      simp [hAdj, hxc]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNeighbors, card_singleton]
  unfold volume
  rw [Finset.sum_const_nat hDegree, Nat.mul_one]

private theorem star_crossing_of_center_notMem {c : V}
    (hAdj : ∀ x y, G.Adj x y ↔ (x = c ∧ y ≠ c) ∨ (y = c ∧ x ≠ c))
    {S : Finset V} (hc : c ∉ S) : crossing G S = S.card := by
  have hProduct :
      ((S ×ˢ Sᶜ).filter fun p : V × V => G.Adj p.1 p.2) = S ×ˢ {c} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_compl, mem_singleton, hAdj]
    constructor
    · rintro ⟨⟨hx, _⟩, h | h⟩
      · exact (hc (h.1 ▸ hx)).elim
      · exact ⟨hx, h.1⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨⟨hx, hc⟩, Or.inr ⟨rfl, fun h => hc (h ▸ hx)⟩⟩
  rw [crossing, hProduct, card_product, card_singleton, Nat.mul_one]

private theorem star_crossing_eq_min_volume (hStar : IsStar G) (S : Finset V) :
    crossing G S = min (volume G S) (volume G Sᶜ) := by
  obtain ⟨c, hAdj⟩ := hStar
  have hLe (T : Finset V) : crossing G T ≤ volume G T := by
    rw [volume_eq_twice_internal_add_crossing]
    omega
  by_cases hc : c ∈ S
  · have hc' : c ∉ Sᶜ := by simpa using hc
    have hEq : crossing G S = volume G Sᶜ := by
      rw [← crossing_compl G S, star_crossing_of_center_notMem G hAdj hc',
        star_volume_of_center_notMem G hAdj hc']
    rw [← hEq, min_eq_right (hLe S)]
  · have hEq : crossing G S = volume G S := by
      rw [star_crossing_of_center_notMem G hAdj hc, star_volume_of_center_notMem G hAdj hc]
    rw [← hEq, min_eq_left]
    simpa only [crossing_compl] using hLe Sᶜ

private theorem rationalConductance_star (hStar : IsStar G) {S : Finset V}
    (hS : NontrivialSplit S) : rationalConductance G S = 1 := by
  have hPos : 0 < crossing G S := by
    obtain ⟨c, hAdj⟩ := hStar
    by_cases hc : c ∈ S
    · have hc' : c ∉ Sᶜ := by simpa using hc
      rw [← crossing_compl G S, star_crossing_of_center_notMem G hAdj hc']
      exact card_pos.mpr hS.2
    · rw [star_crossing_of_center_notMem G hAdj hc]
      exact card_pos.mpr hS.1
  have hRat : (0 : Rat) < crossing G S := by exact_mod_cast hPos
  unfold rationalConductance
  rw [← Nat.cast_min, ← star_crossing_eq_min_volume G hStar S, div_self (ne_of_gt hRat)]

private theorem crossing_top (S : Finset V) :
    crossing (⊤ : SimpleGraph V) S = S.card * Sᶜ.card := by
  unfold crossing
  rw [filter_true_of_mem, card_product]
  rintro ⟨x, y⟩ hp
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  simpa using (fun h : x = y => (mem_compl.mp hy) (h ▸ hx))

private theorem volume_top (S : Finset V) :
    volume (⊤ : SimpleGraph V) S = S.card * (Fintype.card V - 1) := by
  unfold volume
  apply Finset.sum_const_nat
  intro x _
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_top,
    card_compl, card_singleton]

private theorem rationalConductance_top (S : Finset V) :
    rationalConductance (⊤ : SimpleGraph V) S =
      ((S.card * Sᶜ.card : ℕ) : Rat) /
        ((min (S.card * (Fintype.card V - 1)) (Sᶜ.card * (Fintype.card V - 1)) : ℕ) : Rat) := by
  rw [rationalConductance, crossing_top, volume_top, volume_top, Nat.cast_min]

private theorem rationalConductance_K3 (hCard : Fintype.card V = 3) {S : Finset V}
    (hS : NontrivialSplit S) : rationalConductance (⊤ : SimpleGraph V) S = 1 := by
  have hLeft := card_pos.mpr hS.1
  have hRight := card_pos.mpr hS.2
  have hCompl := card_compl S
  have hSizes : (S.card = 1 ∧ Sᶜ.card = 2) ∨ (S.card = 2 ∧ Sᶜ.card = 1) := by omega
  rcases hSizes with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
    rw [rationalConductance_top, hCard, hA, hB] <;> norm_num

private theorem rationalConductance_K5 (hCard : Fintype.card V = 5) {S : Finset V}
    (hS : NontrivialSplit S) :
    rationalConductance (⊤ : SimpleGraph V) S =
      if min S.card Sᶜ.card = 1 then 1 else 3 / 4 := by
  have hLeft := card_pos.mpr hS.1
  have hRight := card_pos.mpr hS.2
  have hCompl := card_compl S
  have hSizes : (S.card = 1 ∧ Sᶜ.card = 4) ∨ (S.card = 2 ∧ Sᶜ.card = 3) ∨
      (S.card = 3 ∧ Sᶜ.card = 2) ∨ (S.card = 4 ∧ Sᶜ.card = 1) := by omega
  rcases hSizes with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
    rw [rationalConductance_top, hCard, hA, hB] <;> norm_num

private theorem exists_min_rationalConductance_K5 (hCard : Fintype.card V = 5) :
    ∃ S : Finset V, S.card = 2 ∧ NontrivialSplit S ∧
      rationalConductance (⊤ : SimpleGraph V) S = 3 / 4 ∧
      ∀ T, NontrivialSplit T →
        rationalConductance (⊤ : SimpleGraph V) S ≤ rationalConductance (⊤ : SimpleGraph V) T := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := V) (by omega)
  let S : Finset V := {a, b}
  have hLeft : S.card = 2 := by simp [S, hab]
  have hRight : Sᶜ.card = 3 := by rw [card_compl, hCard, hLeft]
  have hS : NontrivialSplit S :=
    ⟨card_pos.mp (by omega), card_pos.mp (by omega)⟩
  have hValue : rationalConductance (⊤ : SimpleGraph V) S = 3 / 4 := by
    rw [rationalConductance_K5 hCard hS, hLeft, hRight]
    norm_num
  refine ⟨S, hLeft, hS, hValue, ?_⟩
  intro T hT
  rw [hValue, rationalConductance_K5 hCard hT]
  split <;> norm_num

end ConductanceUpper

namespace ConductanceUpper

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [adjDec : DecidableRel G.Adj]

/-- No attained rational conductance minimum lies strictly between `5/7` and `3/4`.
The minimum is taken over nontrivial vertex splits, under positive degrees and at
least two vertices. -/
theorem no_attained_rational_min_in_open_gap
    (hdeg : ∀ v, 0 < G.degree v) (hcard : 2 ≤ Fintype.card V) :
    ¬ ∃ S, NontrivialSplit S ∧
      (∀ T, NontrivialSplit T → rationalConductance G S ≤ rationalConductance G T) ∧
      5 / 7 < rationalConductance G S ∧ rationalConductance G S < 3 / 4 := by
  rintro ⟨S, hS, hmin, hlo, hhi⟩
  rcases upperGap G hdeg hcard with hcut | hstar | ⟨htop, hsize⟩
  · obtain ⟨T, hT⟩ := hcut
    have hsplitT : NontrivialSplit T := ⟨hT.1, hT.2.1⟩
    have hbound : rationalConductance G S ≤ 5 / 7 :=
      (hmin T hsplitT).trans ((rationalConductance_le_iff_goodCut G hdeg hsplitT).2 hT)
    exact (not_lt_of_ge hbound) hlo
  · rw [rationalConductance_star G hstar hS] at hhi
    norm_num at hhi
  · subst G
    have hAdjDec : (‹DecidableRel (⊤ : SimpleGraph V).Adj›) =
        SimpleGraph.Top.adjDecidable V := Subsingleton.elim _ _
    have hhiTop :
        @rationalConductance V _ _ (⊤ : SimpleGraph V) (SimpleGraph.Top.adjDecidable V) S <
          3 / 4 := by
      exact (congrArg (fun dec => @rationalConductance V _ _ (⊤ : SimpleGraph V) dec S)
        hAdjDec) ▸ hhi
    rcases hsize with hthree | hfive
    · rw [rationalConductance_K3 hthree hS] at hhiTop
      norm_num at hhiTop
    · obtain ⟨T, _, _, hvalue, hminT⟩ := exists_min_rationalConductance_K5 hfive
      have hbound := hminT S hS
      rw [hvalue] at hbound
      exact (not_lt_of_ge hbound) hhiTop

end ConductanceUpper
