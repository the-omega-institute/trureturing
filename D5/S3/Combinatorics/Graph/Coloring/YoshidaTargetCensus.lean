/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus
   mirror-E: none(waiver:in-source-census-certificate)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.DeleteEdges]
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus.six_edge_target_census_iff; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensusData.targetLabels
   digest: Classify the isolate-free six-edge graphs above order five. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensusData
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Normalization
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
# The six-edge graph census

Delete one edge and restrict to the remaining support. Reinsertion adds an edge between
old vertices, an edge to a new vertex, or a disjoint edge. At each stage a table gives
an explicit relabeling for every extension. A signature of each vertex's degree,
ordered triangle count, and multiset of neighbor tags distinguishes the final representatives.
-/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus

universe u

variable {V W : Type*}

set_option maxRecDepth 4096

private def Raw.adj (r : Raw) (a b : Nat) : Bool :=
  decide (a ≠ b) && (r.edges.contains (a, b) || r.edges.contains (b, a))

private theorem Raw.adj_comm (r : Raw) (a b : Nat) : r.adj a b = r.adj b a := by
  simp only [Raw.adj, ne_comm (a := a) (b := b), Bool.or_comm]

private def Raw.graph (r : Raw) : SimpleGraph (Fin r.order) where
  Adj a b := r.adj a.val b.val = true
  symm := ⟨fun {a b} h => (r.adj_comm a.val b.val) ▸ h⟩
  loopless := ⟨fun a => by simp [Raw.adj]⟩

instance (r : Raw) : DecidableRel r.graph.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = true))

/-- The old edges are internal to the stated vertex set. -/
private def Raw.Bounded (r : Raw) : Prop :=
  ∀ e ∈ r.edges, e.1 < r.order ∧ e.2 < r.order

private def Raw.checkBounded (r : Raw) : Bool :=
  r.edges.all fun (a, b) => a < r.order && b < r.order

private theorem Raw.bounded_of_check {r : Raw} (h : r.checkBounded = true) : r.Bounded := by
  rintro ⟨a, b⟩ hab
  simpa using List.all_eq_true.mp h (a, b) hab

private theorem Raw.adj_bounds {r : Raw} (hr : r.Bounded) {a b : Nat}
    (h : r.adj a b = true) : a < r.order ∧ b < r.order := by
  simp only [Raw.adj, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h.2 with h | h
  · exact hr (a, b) h
  · exact ⟨(hr (b, a) h).2, (hr (b, a) h).1⟩

private def Raw.add (r : Raw) (n a b : Nat) : Raw :=
  ⟨n, (a, b) :: r.edges⟩

private theorem Raw.add_adj (r : Raw) {n : Nat} (a b x y : Fin n) :
    (r.add n a.val b.val).graph.Adj x y ↔
      r.adj x.val y.val = true ∨ (SimpleGraph.edge a b).Adj x y := by
  simp only [Raw.graph, Raw.add, Raw.adj, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, List.contains_iff_mem, List.mem_cons, Prod.mk.injEq,
    SimpleGraph.edge_adj, Ne, Fin.ext_iff]
  tauto

/-- All legal edge extensions, with new vertices placed after the old ones. -/
private def extensions (r : Raw) : List Raw :=
  ((List.range r.order).flatMap fun b =>
    ((List.range b).filter fun a => !r.adj a b).map fun a => r.add r.order a b) ++
  ((List.range r.order).map fun a => r.add (r.order + 1) a r.order) ++
  [r.add (r.order + 2) r.order (r.order + 1)]

private theorem old_extension_mem (r : Raw) {a b : Nat} (hab : a < b) (hb : b < r.order)
    (h : r.adj a b = false) : r.add r.order a b ∈ extensions r := by
  have hm : a ∈ (List.range b).filter (fun a => !r.adj a b) := by simp [hab, h]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨b, List.mem_range.mpr hb, List.mem_map_of_mem hm⟩))

private theorem leaf_extension_mem (r : Raw) {a : Nat} (ha : a < r.order) :
    r.add (r.order + 1) a r.order ∈ extensions r :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr ha)))

private theorem disjoint_extension_mem (r : Raw) :
    r.add (r.order + 2) r.order (r.order + 1) ∈ extensions r :=
  List.mem_append_right _ (List.mem_singleton_self _)

/-- Four-bit digits store the images of the old vertex labels. -/
private def vertexImage (code a : Nat) : Nat := (code >>> (4 * a)) &&& 15

private def checkIso (r s : Raw) (code : Nat) : Bool :=
  (r.order == s.order) &&
  (List.range r.order).all fun b =>
    (vertexImage code b < s.order) &&
    (List.range b).all fun a =>
      (vertexImage code a != vertexImage code b) &&
      (r.adj a b == s.adj (vertexImage code a) (vertexImage code b))

private theorem iso_of_checkIso {r s : Raw} {code : Nat} (h : checkIso r s code = true) :
    Nonempty (r.graph ≃g s.graph) := by
  have h' := Bool.and_eq_true_iff.mp h
  have horder : r.order = s.order := by simpa using h'.1
  have col (b : Fin r.order) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp h'.2 b.val (List.mem_range.mpr b.isLt))
  let f (b : Fin r.order) : Fin s.order :=
    ⟨vertexImage code b.val, of_decide_eq_true (col b).1⟩
  have pair {a b : Fin r.order} (hab : a < b) :
      f a ≠ f b ∧ r.adj a.val b.val = s.adj (f a).val (f b).val := by
    have hp := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (col b).2 a.val (List.mem_range.mpr hab))
    refine ⟨fun he => ?_, by simpa [f] using hp.2⟩
    exact (show vertexImage code a.val ≠ vertexImage code b.val by simpa using hp.1)
      (congrArg Fin.val he)
  have hinj : Function.Injective f := by
    intro a b he
    rcases lt_trichotomy a b with hab | hab | hba
    · exact ((pair hab).1 he).elim
    · exact hab
    · exact ((pair hba).1 he.symm).elim
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simpa using horder⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := ?_ }⟩
  intro a b
  change s.adj (f a).val (f b).val = true ↔ r.adj a.val b.val = true
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [(pair hab).2]
  · simp [Raw.adj]
  · rw [s.adj_comm (f a).val (f b).val, r.adj_comm a.val b.val, (pair hba).2]

/-- Check lists in lockstep, including equality of their lengths. -/
private def checkAligned (check : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => check a b && checkAligned check as bs
  | _, _ => false

private theorem exists_of_checkAligned {check : α → β → Bool} {as : List α} {bs : List β}
    (h : checkAligned check as bs = true) {a : α} (ha : a ∈ as) :
    ∃ b ∈ bs, check a b = true := by
  induction as generalizing bs with
  | nil => simp at ha
  | cons x xs ih =>
    cases bs with
    | nil => simp [checkAligned] at h
    | cons y ys =>
      obtain ⟨hxy, hrest⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact ⟨y, List.mem_cons_self, hxy⟩
      · obtain ⟨b, hb, hc⟩ := ih hrest hmem
        exact ⟨b, List.mem_cons_of_mem _ hb, hc⟩

private def checkWitness (out : List Raw) (ext : Raw) (w : Witness) : Bool :=
  match out[w.index]? with
  | none => false
  | some dst => checkIso ext dst w.permutation

private def checkStage (roots out : List Raw) (rows : List (List Witness)) : Bool :=
  checkAligned (fun root => checkAligned (checkWitness out) (extensions root)) roots rows

private theorem extension_covered {roots out : List Raw} {rows : List (List Witness)}
    (h : checkStage roots out rows = true) {r ext : Raw} (hr : r ∈ roots)
    (he : ext ∈ extensions r) :
    ∃ dst ∈ out, Nonempty (ext.graph ≃g dst.graph) := by
  obtain ⟨ws, _, hws⟩ := exists_of_checkAligned h hr
  obtain ⟨w, _, hw⟩ := exists_of_checkAligned hws he
  cases hi : out[w.index]? with
  | none => simp [checkWitness, hi] at hw
  | some dst =>
    exact ⟨dst, List.mem_of_getElem? hi, iso_of_checkIso (by simpa [checkWitness, hi] using hw)⟩

/-- The vertex order given by the first character of a short graph6 record.
The census uses records with orders 6 through 12. -/
def graph6Order (label : String) : Nat :=
  (label.toList.headD '?').toNat - 63

private def graph6Mask (label : String) : Nat :=
  let bits := label.toList.tail.flatMap fun c =>
    [5, 4, 3, 2, 1, 0].map fun k => (c.toNat - 63).testBit k
  (BitVec.ofBoolListLE bits).toNat

/-- Decode using the repository's graph6 edge indexing and packed coloring. -/
private def decodeGraph6 (label : String) : Raw :=
  let n := graph6Order label
  let bits := YoshidaCycleProbe.packedColoring n (graph6Mask label)
  ⟨n, (List.finRange n).flatMap fun b =>
    ((List.finRange n).filter fun a => (a < b) && bits s(a, b)).map fun a => (a.val, b.val)⟩

/-- The graph decoded from a short graph6 record. The census uses only `targetLabels`,
whose payloads are in column-major order, with the high bit of each character read first. -/
def graph6Graph (label : String) : SimpleGraph (Fin (graph6Order label)) :=
  (decodeGraph6 label).graph

private theorem delete_support_compl {G : SimpleGraph V} (hG : G.support = Set.univ) (u v : V)
    {x : V} (hx : x ∉ (G.deleteEdges {s(u, v)}).support) : x = u ∨ x = v := by
  obtain ⟨y, hy⟩ := G.mem_support.mp (by rw [hG]; exact Set.mem_univ x)
  have he : s(x, y) = s(u, v) := by
    by_contra h
    exact hx (SimpleGraph.Adj.mem_support_left
      (SimpleGraph.deleteEdges_adj.mpr ⟨hy, h⟩))
  rcases Sym2.eq_iff.mp he with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- If every new label lies on the added edge, only the three enumerated forms can occur. -/
private theorem extension_mem_of_fresh (r : Raw) {k : Nat} {a b : Fin (r.order + k)}
    (hab : a < b) (hmiss : r.adj a.val b.val = false)
    (hfresh : ∀ i : Fin (r.order + k), r.order ≤ i.val → i = a ∨ i = b) :
    r.add (r.order + k) a.val b.val ∈ extensions r := by
  have hlt : a.val < b.val := hab
  have hk : k ≤ 2 := by
    by_contra h
    have h0 := hfresh ⟨r.order, by omega⟩ (Nat.le_refl _)
    have h1 := hfresh ⟨r.order + 1, by omega⟩ (show r.order ≤ r.order + 1 by omega)
    have h2 := hfresh ⟨r.order + 2, by omega⟩ (show r.order ≤ r.order + 2 by omega)
    simp only [Fin.ext_iff] at h0 h1 h2
    omega
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hb : b.val < r.order := by simpa only [Nat.add_zero] using b.isLt
    simpa using old_extension_mem r hlt hb hmiss
  · have h0 := hfresh ⟨r.order, by omega⟩ (Nat.le_refl _)
    simp only [Fin.ext_iff] at h0
    have hb : b.val = r.order := by have := b.isLt; omega
    simpa [hb] using leaf_extension_mem r (a := a.val) (by omega)
  · have h0 := hfresh ⟨r.order, by omega⟩ (Nat.le_refl _)
    have h1 := hfresh ⟨r.order + 1, by omega⟩ (show r.order ≤ r.order + 1 by omega)
    simp only [Fin.ext_iff] at h0 h1
    have ha : a.val = r.order := by have := a.isLt; have := b.isLt; omega
    have hb : b.val = r.order + 1 := by have := b.isLt; omega
    simpa [ha, hb] using disjoint_extension_mem r

/-- An isomorphism of the reduced graph extends to a legal one-edge extension. -/
private theorem reinsertion [Finite V] {G : SimpleGraph V} (hG : G.support = Set.univ)
    {u v : V} (huv : G.Adj u v) {r : Raw} (hr : r.Bounded)
    (f : r.graph ≃g (G.deleteEdges {s(u, v)}).induce (G.deleteEdges {s(u, v)}).support) :
    ∃ ext ∈ extensions r, Nonempty (ext.graph ≃g G) := by
  classical
  let := Fintype.ofFinite V
  let H := G.deleteEdges {s(u, v)}
  let k := Fintype.card (H.supportᶜ : Set V)
  let c : Fin k ≃ (H.supportᶜ : Set V) := (Fintype.equivFin _).symm
  let e : Fin (r.order + k) ≃ V :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr f.toEquiv c).trans (Equiv.Set.sumCompl H.support))
  have hold (i : Fin r.order) : e (i.castAdd k) = (f i).val := by
    simp [e]
  have hold' (i : Fin (r.order + k)) (hi : i.val < r.order) :
      e i = (f ⟨i.val, hi⟩).val := hold ⟨i.val, hi⟩
  have hfresh (i : Fin (r.order + k)) (hi : r.order ≤ i.val) : e i ∉ H.support := by
    let j : Fin k := ⟨i.val - r.order, by have := i.isLt; omega⟩
    have hj : Fin.natAdd r.order j = i := by
      apply Fin.ext
      change r.order + (i.val - r.order) = i.val
      omega
    rw [← hj]
    have h : e (Fin.natAdd r.order j) = (c j).val := by simp [e]
    rw [h]
    exact (c j).property
  have hadj (i j : Fin (r.order + k)) :
      H.Adj (e i) (e j) ↔ r.adj i.val j.val = true := by
    have hboth (hi : i.val < r.order) (hj : j.val < r.order) :
        H.Adj (e i) (e j) ↔ r.adj i.val j.val = true := by
      rw [hold' i hi, hold' j hj]
      exact f.map_adj_iff (v := ⟨i.val, hi⟩) (w := ⟨j.val, hj⟩)
    constructor
    · intro h
      have hi := not_le.mp (fun hn => hfresh i hn h.mem_support_left)
      have hj := not_le.mp (fun hn => hfresh j hn h.mem_support_right)
      exact (hboth hi hj).mp h
    · intro h
      obtain ⟨hi, hj⟩ := Raw.adj_bounds hr h
      exact (hboth hi hj).mpr h
  let a := min (e.symm u) (e.symm v)
  let b := max (e.symm u) (e.symm v)
  have hne : e.symm u ≠ e.symm v := e.symm.injective.ne huv.ne
  have hab : a < b := min_lt_max.mpr hne
  have hends : (e a = u ∧ e b = v) ∨ (e a = v ∧ e b = u) := by
    rcases le_total (e.symm u) (e.symm v) with h | h
    · exact Or.inl (by simp [a, b, min_eq_left h, max_eq_right h])
    · exact Or.inr (by simp [a, b, min_eq_right h, max_eq_left h])
  have hpair : s(e a, e b) = s(u, v) := Sym2.eq_iff.mpr hends
  have hmiss : r.adj a.val b.val = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact (SimpleGraph.deleteEdges_adj.mp ((hadj a b).mpr h)).2 (Set.mem_singleton_iff.mpr hpair)
  have hcover (i : Fin (r.order + k)) (hi : r.order ≤ i.val) : i = a ∨ i = b := by
    have h := delete_support_compl hG u v (hfresh i hi)
    rcases hends with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact h.imp (fun hu => e.injective (hu.trans ha.symm))
        (fun hv => e.injective (hv.trans hb.symm))
    · exact h.elim (fun hu => Or.inr (e.injective (hu.trans hb.symm)))
        (fun hv => Or.inl (e.injective (hv.trans ha.symm)))
  refine ⟨r.add (r.order + k) a.val b.val, extension_mem_of_fresh r hab hmiss hcover,
    ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩⟩
  intro i j
  change Fin (r.order + k) at i j
  change G.Adj (e i) (e j) ↔ (r.add (r.order + k) a.val b.val).graph.Adj i j
  have hadjEnds : G.Adj (e a) (e b) := by
    rcases hends with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simpa only [ha, hb] using huv
    · simpa only [ha, hb] using huv.symm
  have hrestore : G = H ⊔ SimpleGraph.edge (e a) (e b) := by
    have hle := (SimpleGraph.edge_le_iff (G := G)).mpr (Or.inr hadjEnds)
    simpa only [← SimpleGraph.deleteEdges_edgeSet,
      SimpleGraph.edgeSet_edge_of_ne hadjEnds.ne, hpair, H] using (sdiff_sup_cancel hle).symm
  rw [hrestore, SimpleGraph.sup_adj, hadj, Raw.add_adj]
  simp only [SimpleGraph.edge_adj, e.injective.eq_iff, Ne]

/-- Each stage covers every isolate-free graph with the indicated number of edges. -/
private def Covers (m : Nat) (roots : List Raw) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G.support = Set.univ → Nat.card G.edgeSet = m →
    ∃ r ∈ roots, Nonempty (G ≃g r.graph)

private theorem covers_zero : Covers.{u} 0 [⟨0, []⟩] := by
  classical
  intro V _ G hG h
  have hz : G = ⊥ := by
    apply SimpleGraph.edgeFinset_eq_empty.mp
    exact Finset.card_eq_zero.mp (by rwa [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at h)
  have noVerts (v : V) : False := by
    have hv : v ∈ G.support := by rw [hG]; exact Set.mem_univ v
    simp [hz] at hv
  have : IsEmpty V := ⟨noVerts⟩
  refine ⟨⟨0, []⟩, List.mem_singleton_self _, ⟨?_⟩⟩
  exact { toEquiv := Equiv.equivOfIsEmpty V (Fin 0), map_rel_iff' := fun {a} => isEmptyElim a }

private theorem covers_succ {m : Nat} {roots out : List Raw} {rows : List (List Witness)}
    (ih : Covers.{u} m roots) (hb : roots.all Raw.checkBounded = true)
    (hc : checkStage roots out rows = true) : Covers.{u} (m + 1) out := by
  classical
  intro V _ G hG hcount
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hcount
  have hsize : 0 < G.edgeFinset.card := by omega
  obtain ⟨edge, he⟩ := Finset.card_pos.mp hsize
  obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective edge
  change s(u, v) ∈ G.edgeFinset at he
  have huv : G.Adj u v := by simpa using he
  let H := G.deleteEdges {s(u, v)}
  have hH : Nat.card (H.induce H.support).edgeSet = m := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
    rw [SimpleGraph.card_edgeFinset_induce_support]
    have hdel : H.edgeFinset = G.edgeFinset.erase s(u, v) := by
      rw [← Finset.sdiff_singleton_eq_erase, ← SimpleGraph.edgeFinset_deleteEdges]
      ext q
      simp only [SimpleGraph.mem_edgeFinset, H, Finset.coe_singleton]
    rw [hdel, Finset.card_erase_of_mem he]
    omega
  have hI : (H.induce H.support).support = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y, hy⟩ := H.mem_support.mp x.property
    exact (H.induce H.support).mem_support.mpr ⟨⟨y, hy.mem_support_right⟩, hy⟩
  obtain ⟨r, hroot, ⟨f⟩⟩ := ih (H.induce H.support) hI hH
  have hbounded := Raw.bounded_of_check (List.all_eq_true.mp hb r hroot)
  obtain ⟨ext, hext, ⟨g⟩⟩ := reinsertion hG huv hbounded f.symm
  obtain ⟨dst, hdst, ⟨l⟩⟩ := extension_covered hc hroot hext
  exact ⟨dst, hdst, ⟨g.symm.trans l⟩⟩

open Finset

private def trianglePairs [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    Finset (V × V) :=
  ((G.neighborFinset a).product (G.neighborFinset a)).filter fun xy => G.Adj xy.1 xy.2

private def vertexTag [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) : Nat × Nat :=
  (G.degree a, (trianglePairs G a).card)

/-- Record each vertex's degree, ordered triangle count, and multiset of neighbor tags. -/
private def censusSignature [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Multiset ((Nat × Nat) × Multiset (Nat × Nat)) :=
  (univ : Finset V).val.map fun a =>
    (vertexTag G a, (G.neighborFinset a).val.map (vertexTag G))

private theorem censusSignature_eq_of_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : censusSignature G = censusSignature H := by
  have adj (a b : V) : H.Adj (e a) (e b) ↔ G.Adj a b := e.map_adj_iff
  have neighborMap (a : V) :
      (G.neighborFinset a).map e.toEquiv.toEmbedding = H.neighborFinset (e a) := by
    ext y
    obtain ⟨y, rfl⟩ := e.toEquiv.surjective y
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    exact (adj a y).symm
  let p := e.toEquiv.prodCongr e.toEquiv
  have triangleMap (a : V) : (trianglePairs G a).map p.toEmbedding = trianglePairs H (e a) := by
    ext z
    obtain ⟨⟨x, y⟩, rfl⟩ := p.surjective z
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    change (x, y) ∈ trianglePairs G a ↔
      (e.toEquiv x, e.toEquiv y) ∈ trianglePairs H (e.toEquiv a)
    simp [trianglePairs, adj, SimpleGraph.mem_neighborFinset]
  have tag (a : V) : vertexTag G a = vertexTag H (e a) := by
    refine Prod.ext (e.degree_eq a).symm ?_
    change (trianglePairs G a).card = (trianglePairs H (e a)).card
    rw [← triangleMap, Finset.card_map]
  have tagNeighbors (a : V) : (G.neighborFinset a).val.map (vertexTag G) =
      (H.neighborFinset (e a)).val.map (vertexTag H) := by
    rw [← neighborMap, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => tag x
  unfold censusSignature
  rw [← Finset.map_univ_equiv e.toEquiv, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => Prod.ext (tag a) (tagNeighbors a)

private def Raw.signature (r : Raw) : Multiset ((Nat × Nat) × Multiset (Nat × Nat)) :=
  censusSignature r.graph

private theorem pairwise_nonisomorphic_of_signature {roots : List Raw}
    (h : (roots.map Raw.signature).Nodup) :
    roots.Pairwise (fun r s => ¬ Nonempty (r.graph ≃g s.graph)) :=
  (List.pairwise_map.mp h).imp fun hne ⟨e⟩ => hne (censusSignature_eq_of_iso e)

private def checkRoot (m : Nat) (r : Raw) : Bool :=
  (r.graph.edgeFinset.card == m) &&
  (List.finRange r.order).all fun a =>
    (List.finRange r.order).any fun b => r.adj a.val b.val

private theorem root_of_check {m : Nat} {r : Raw} (h : checkRoot m r = true) :
    r.graph.support = Set.univ ∧ Nat.card r.graph.edgeSet = m := by
  obtain ⟨hm, hs⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨Set.eq_univ_of_forall ?_, ?_⟩
  · intro a
    obtain ⟨b, _, hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp hs a (List.mem_finRange a))
    exact r.graph.mem_support.mpr ⟨b, hb⟩
  · rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
    simpa using hm

/-- Also check that each listed root is hit and that every row has an in-range index. -/
private def checkOutputIndices (rows : List (List Witness)) (size : Nat) : Bool :=
  let indices := rows.flatten.map Witness.index
  (indices.all fun i => i < size) && (List.range size).all indices.contains

/-- Check enumeration counts together with the aligned permutation, root, and index checks. -/
private def checkCensusStage (m : Nat) (roots next : List Raw) (rows : List (List Witness))
    (rootCount nextCount rowCount : Nat) : Bool :=
  (roots.length == rootCount) && (next.length == nextCount) &&
    ((roots.map fun r => (extensions r).length).sum == rowCount) &&
    roots.all Raw.checkBounded && next.all (checkRoot (m + 1)) &&
    checkOutputIndices rows next.length && checkStage roots next rows

private theorem checked1 : checkCensusStage 0 roots0 roots1 rows1 1 1 1 = true := by decide
private theorem checked2 : checkCensusStage 1 roots1 roots2 rows2 1 2 3 = true := by decide
private theorem checked3 : checkCensusStage 2 roots2 roots3 rows3 2 5 14 = true := by decide
private theorem checked4 : checkCensusStage 3 roots3 roots4 rows4 5 11 52 = true := by decide
set_option maxHeartbeats 1000000 in
-- This stage checks 174 permutations.
private theorem checked5 : checkCensusStage 4 roots4 roots5 rows5 11 26 174 = true := by decide
set_option maxHeartbeats 4000000 in
-- This stage checks 546 permutations and the final 68 roots.
private theorem checked6 : checkCensusStage 5 roots5 roots6 rows6 26 68 546 = true := by decide

private theorem covers_checked_stage {m : Nat} {roots next : List Raw} {rows : List (List Witness)}
    {a b c : Nat} (ih : Covers.{u} m roots)
    (h : checkCensusStage m roots next rows a b c = true) : Covers.{u} (m + 1) next := by
  simp only [checkCensusStage, Bool.and_eq_true] at h
  exact covers_succ ih h.1.1.1.2 h.2

private theorem covers6 : Covers.{u} 6 roots6 :=
  covers_checked_stage (covers_checked_stage (covers_checked_stage
    (covers_checked_stage (covers_checked_stage (covers_checked_stage
      covers_zero checked1) checked2) checked3) checked4) checked5) checked6

set_option maxHeartbeats 1000000 in
-- Decode and compare all 62 graph6 records.
/-- Compare the decoded labelled lists, including their order, with the filtered final roots. -/
private theorem filtered_roots_eq_targets :
    roots6.filter (fun r => 5 < r.order) = targetLabels.map decodeGraph6 ∧
    targetLabels.length = 62 ∧
    ([6, 7, 8, 9, 10, 11, 12].map fun n =>
      (targetLabels.filter fun label => graph6Order label == n).length) =
      [15, 20, 15, 7, 3, 1, 1] := by
  decide

private theorem target_properties {label : String} (h : label ∈ targetLabels) :
    (graph6Graph label).support = Set.univ ∧
    Nat.card (graph6Graph label).edgeSet = 6 ∧ 5 < graph6Order label := by
  have h' : decodeGraph6 label ∈ roots6.filter (fun r => 5 < r.order) := by
    rw [filtered_roots_eq_targets.1]
    exact List.mem_map_of_mem h
  obtain ⟨hroot, horder⟩ := List.mem_filter.mp h'
  have hvalid := checked6
  simp only [checkCensusStage, Bool.and_eq_true] at hvalid
  obtain ⟨hfree, hedge⟩ := root_of_check (List.all_eq_true.mp hvalid.1.1.2 _ hroot)
  exact ⟨hfree, hedge, by simpa [decodeGraph6] using of_decide_eq_true horder⟩

/-- The finite simple graphs with full support, six edges, and order above five are precisely
those isomorphic to a decoded representative from the graph6 census. -/
theorem six_edge_target_census_iff {V : Type u} [Fintype V] (G : SimpleGraph V) :
    (G.support = Set.univ ∧ Nat.card G.edgeSet = 6 ∧ 5 < Fintype.card V) ↔
    ∃ label ∈ targetLabels, Nonempty (G ≃g graph6Graph label) := by
  constructor
  · rintro ⟨hf, hcount, horder⟩
    obtain ⟨r, hr, ⟨e⟩⟩ := covers6 G hf hcount
    have hcard : Fintype.card V = r.order := by simpa using Fintype.card_congr e.toEquiv
    have hm : r ∈ roots6.filter (fun r => 5 < r.order) :=
      List.mem_filter.mpr ⟨hr, by simpa [← hcard] using horder⟩
    rw [filtered_roots_eq_targets.1] at hm
    obtain ⟨label, hlabel, rfl⟩ := List.mem_map.mp hm
    exact ⟨label, hlabel, ⟨e⟩⟩
  · rintro ⟨label, hm, ⟨e⟩⟩
    obtain ⟨hf, hcount, horder⟩ := target_properties hm
    refine ⟨Set.eq_univ_of_forall ?_, (Nat.card_congr e.mapEdgeSet).trans hcount, ?_⟩
    · intro a
      have ha : e a ∈ (graph6Graph label).support := by rw [hf]; exact Set.mem_univ _
      obtain ⟨b, hb⟩ := (graph6Graph label).mem_support.mp ha
      exact G.mem_support.mpr ⟨e.symm b, e.map_adj_iff.mp (by simpa using hb)⟩
    · have hcard : Fintype.card V = graph6Order label := by
        simpa using Fintype.card_congr e.toEquiv
      rwa [hcard]

set_option maxHeartbeats 4000000 in
-- Compare the computed multisets of vertex signatures.
/-- The vertex signatures separate the representatives at every stage. -/
private theorem signatures_distinct :
    (roots0.map Raw.signature).Nodup ∧ (roots1.map Raw.signature).Nodup ∧
    (roots2.map Raw.signature).Nodup ∧ (roots3.map Raw.signature).Nodup ∧
    (roots4.map Raw.signature).Nodup ∧ (roots5.map Raw.signature).Nodup ∧
    (roots6.map Raw.signature).Nodup :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The list of graph6 census representatives is pairwise nonisomorphic. -/
theorem targets_pairwise_nonisomorphic :
    targetLabels.Pairwise (fun a b => ¬ Nonempty (graph6Graph a ≃g graph6Graph b)) := by
  have h : (targetLabels.map decodeGraph6).Pairwise
      (fun r s => ¬ Nonempty (r.graph ≃g s.graph)) := by
    rw [← filtered_roots_eq_targets.1]
    exact (pairwise_nonisomorphic_of_signature signatures_distinct.2.2.2.2.2.2).sublist
      List.filter_sublist
  exact List.pairwise_map.mp h

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus
