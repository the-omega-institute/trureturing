/- GID: D5/S3/Combinatorics/Graph/Conductance/ConnectedDensity
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A density bound from vertex orders with connected prefixes and suffixes. -/

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Logic.Equiv.Basic

/-! A graph without a good cut has connected sides around the half-volume threshold. -/

namespace ConductanceUpper

set_option linter.unusedSectionVars false

open Finset
open scoped BigOperators Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def volume (S : Finset V) : ℕ := ∑ v ∈ S, G.degree v

def internal (S : Finset V) : ℕ := (G.induce (S : Set V)).edgeFinset.card

def crossing (S : Finset V) : ℕ :=
  ((S ×ˢ Sᶜ).filter fun p : V × V => G.Adj p.1 p.2).card

def GoodCut (S : Finset V) : Prop :=
  S.Nonempty ∧ Sᶜ.Nonempty ∧ 7 * crossing G S ≤ 5 * min (volume G S) (volume G Sᶜ)

@[simp] private theorem volume_empty : volume G ∅ = 0 := by simp [volume]

@[simp] private theorem volume_univ : volume G univ = 2 * G.edgeFinset.card :=
  G.sum_degrees_eq_twice_card_edges

theorem volume_add_compl (S : Finset V) :
    volume G S + volume G Sᶜ = 2 * G.edgeFinset.card := by
  rw [← volume_univ G]
  exact sum_add_sum_compl S _

private theorem volume_mono {S T : Finset V} (h : S ⊆ T) : volume G S ≤ volume G T :=
  sum_le_sum_of_subset h

theorem crossing_compl (S : Finset V) : crossing G Sᶜ = crossing G S := by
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

theorem internal_twice (S : Finset V) :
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

theorem volume_eq_twice_internal_add_crossing (S : Finset V) :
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

theorem goodCut_iff_of_volume_le {S : Finset V} (hle : volume G S ≤ G.edgeFinset.card) :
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

theorem internal_add_one_ge_card {S : Finset V} (h : (G.induce (S : Set V)).Connected) :
    S.card ≤ internal G S + 1 := by
  have hh := h.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hh
  rw [show Fintype.card ↑(S : Set V) = S.card from
    (Fintype.card_congr (Equiv.refl (↑(S : Set V)))).trans (Fintype.card_coe S)] at hh
  exact hh

theorem crossing_le_card_of_boundary {S : Finset V} {v : V}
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

/-- A disconnected nonempty graph has a nontrivial cut with no crossing edges. -/
theorem exists_zero_crossing_of_not_connected [Nonempty V] (h : ¬ G.Connected) :
    ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ crossing G S = 0 := by
  classical
  by_contra hcut
  apply h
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
  exact hcut ⟨S, ⟨a, ha⟩, ⟨b, hb⟩, hc⟩

theorem connected_of_no_goodCut [Nonempty V] (h : ¬ ∃ S, GoodCut G S) : G.Connected := by
  by_contra hc
  obtain ⟨S, hS, hSc, hcross⟩ := exists_zero_crossing_of_not_connected G hc
  exact h ⟨S, hS, hSc, by simp [hcross]⟩

private theorem exists_neighbor_ne_of_two_le_degree {x v : V} (h : 2 ≤ G.degree x) :
    ∃ y, G.Adj x y ∧ y ≠ v := by
  by_contra! hn
  have hs : G.neighborFinset x ⊆ {v} := by
    intro y hy
    simpa using hn y ((G.mem_neighborFinset x y).mp hy)
  have := Finset.card_le_card hs
  simp only [card_singleton, SimpleGraph.card_neighborFinset_eq_degree] at this
  omega

/-- Deleting a vertex preserves preconnectedness if smaller connected sides with that
single boundary vertex are ruled out. -/
theorem preconnected_delete_of_no_small_single_boundary
    (hdeg : ∀ x, 2 ≤ G.degree x) (v : V)
    (hsmall : ∀ S : Finset V, Sᶜ.Nonempty → 2 ≤ S.card → volume G S ≤ G.edgeFinset.card →
      (G.induce (S : Set V)).Connected →
      (∀ x ∈ S, ∀ y ∉ S, G.Adj x y → y = v) → False) :
    (G.induce ((univ.erase v : Finset V) : Set V)).Preconnected := by
  let T : Finset V := univ.erase v
  let H := G.induce (T : Set V)
  intro a b
  by_contra hreach
  let C := H.connectedComponentMk a
  let D := H.connectedComponentMk b
  have hcd : C ≠ D := fun heq => hreach (ConnectedComponent.exact heq)
  suffices hcomponent : ∀ E : H.ConnectedComponent,
      volume G (componentVertices G E) ≤ G.edgeFinset.card → False by
    exact (one_volume_le_of_disjoint G (componentVertices_disjoint G hcd)).elim
      (hcomponent C) (hcomponent D)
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
  exact hsmall S ⟨v, hv⟩ hcard hvol (componentVertices_connected G E) hb

/-- The cut inequality and minimum degree two rule out an articulation vertex. -/
private theorem preconnected_delete_of_no_goodCut
    (h : ¬ ∃ S, GoodCut G S) (hdeg : ∀ x, 2 ≤ G.degree x) (v : V) :
    (G.induce ((univ.erase v : Finset V) : Set V)).Preconnected := by
  apply preconnected_delete_of_no_small_single_boundary G hdeg v
  intro S hc hcard hvol hconn hboundary
  exact h ⟨S, goodCut_of_connected_single_boundary G hc hcard hvol hconn hboundary⟩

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

/-- The connected prefix and suffix on either side of the half-volume pivot. -/
theorem exists_connected_half_volume_pivot [Nonempty V]
    (hdeg : ∀ x, 2 ≤ G.degree x) (hc : G.Preconnected)
    (hd : ∀ v, (G.induce ((univ.erase v : Finset V) : Set V)).Preconnected) :
    ∃ (A B : Finset V) (v : V), v ∉ A ∧ v ∉ B ∧
      (G.induce (A : Set V)).Connected ∧ (G.induce (B : Set V)).Connected ∧
      A.card + B.card + 1 = Fintype.card V ∧
      volume G A + volume G B + G.degree v = 2 * G.edgeFinset.card ∧
      volume G A ≤ G.edgeFinset.card ∧ volume G B ≤ G.edgeFinset.card := by
  classical
  let s : V := Classical.choice ‹Nonempty V›
  obtain ⟨t, hst, _⟩ := exists_neighbor_ne_of_two_le_degree G (v := s) (hdeg s)
  have hn : 3 ≤ Fintype.card V := by
    have htwo := hdeg s
    have hlt := G.degree_lt_card_verts s
    omega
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
  have hcard : (P (k + 1)).card + B.card = Fintype.card V := by
    calc
      (P (k + 1)).card + B.card = (P (k + 1) ∪ (P (k + 1))ᶜ).card := by
        rw [hcompl, card_union_of_disjoint disjoint_compl_right]
      _ = Fintype.card V := by simp
  rw [hinsert, card_insert_of_notMem hvP] at hcard
  exact ⟨P k, B, v, hvP, mem_compl.mp hvB, hAconn, hBconn, by omega, by omega,
    hbelow, hBvol.le⟩

/-- Equation (2) for a nonempty graph with minimum degree at least two and no good cut. -/
theorem twice_edges_ge_half_volume_density [Nonempty V]
    (h : ¬ ∃ S, GoodCut G S) (hdeg : ∀ x, 2 ≤ G.degree x) :
    7 * (Fintype.card V - 3) + G.minDegree + 2 ≤ 2 * G.edgeFinset.card := by
  obtain ⟨A, B, v, hvA, hvB, hA, hB, hcard, hvol, hAv, hBv⟩ :=
    exists_connected_half_volume_pivot G hdeg (connected_of_no_goodCut G h).preconnected
      (preconnected_delete_of_no_goodCut G h hdeg)
  have ha := high_of_no_goodCut G h (nonempty_coe_sort.mp hA.nonempty) ⟨v, mem_compl.mpr hvA⟩ hAv
  have hb := high_of_no_goodCut G h (nonempty_coe_sort.mp hB.nonempty) ⟨v, mem_compl.mpr hvB⟩ hBv
  have hAcard := internal_add_one_ge_card G hA
  have hBcard := internal_add_one_ge_card G hB
  have hδ := G.minDegree_le_degree v
  omega

end ConductanceUpper
