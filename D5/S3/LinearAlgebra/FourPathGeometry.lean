/- GID: D5/S3/LinearAlgebra/FourPathGeometry
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/FourPathGeometry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count four-path edges and transport paths through edge deletion, quotient and subdivision. -/

import D5.S3.LinearAlgebra.SparsePositiveSpn
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin

/-!
# Four-path geometry

UNCOMPILED source draft. The native four-path model supplies its edge count,
nonbridge deletion, and transport through graph quotient and subdivision.
-/

open Matrix
open scoped BigOperators

namespace D5.S3.LinearAlgebra.Copositive

noncomputable section

universe u w

section GraphPaths

variable {V : Type u} [Fintype V]

/-- An exact union of four internally disjoint, distinct simple paths joining
common distinct endpoints. Edges and vertices of the graph are exhausted by
the paths. Edge disjointness in particular excludes repeated length-one paths. -/
structure FourPaths (G : SimpleGraph V) (s t : V) where
  hubs_ne : s ≠ t
  path : Fin 4 → G.Path s t
  vertex_cover : ∀ v : V, ∃ i : Fin 4, v ∈ (path i : G.Walk s t).support
  edge_cover : ∀ e ∈ G.edgeSet, ∃ i : Fin 4, e ∈ (path i : G.Walk s t).edges
  internal_disjoint : ∀ i j : Fin 4, i ≠ j → ∀ x : V,
    x ∈ (path i : G.Walk s t).support → x ∈ (path j : G.Walk s t).support →
    x = s ∨ x = t
  edge_disjoint : ∀ i j : Fin 4, i ≠ j →
    (path i : G.Walk s t).edges.Disjoint (path j : G.Walk s t).edges

namespace FourPaths

variable {G : SimpleGraph V} {s t : V} (P : FourPaths G s t)

/-- The underlying native walk of the selected simple path. -/
def walk (i : Fin 4) : G.Walk s t := P.path i

theorem walk_isPath (i : Fin 4) : (P.walk i).IsPath := (P.path i).property

theorem walk_length_pos (i : Fin 4) : 0 < (P.walk i).length := by
  rw [← SimpleGraph.Walk.not_nil_iff_lt_length]
  intro h
  exact P.hubs_ne (SimpleGraph.Walk.Nil.eq h)

/-- A graph represented by four paths is connected. -/
theorem connected (P : FourPaths G s t) : G.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable).mpr
  refine ⟨s, fun w => ?_⟩
  obtain ⟨i, hi⟩ := P.vertex_cover w
  obtain ⟨p, q, _⟩ := (P.walk i).mem_support_iff_exists_append.mp hi
  exact p.reachable

private def internalVertices [DecidableEq V] (i : Fin 4) : Finset V :=
  ((P.walk i).support.toFinset.erase s).erase t

def pathEdges [DecidableEq V] (i : Fin 4) : Finset (Sym2 V) :=
  (P.walk i).edges.toFinset

private theorem card_internal_add_one [DecidableEq V] (i : Fin 4) :
    (P.internalVertices i).card + 1 = (P.walk i).length := by
  have hs : s ∈ (P.walk i).support.toFinset := List.mem_toFinset.mpr (P.walk i).start_mem_support
  have ht : t ∈ (P.walk i).support.toFinset.erase s :=
    Finset.mem_erase.mpr ⟨P.hubs_ne.symm, List.mem_toFinset.mpr (P.walk i).end_mem_support⟩
  have hc : (P.walk i).support.toFinset.card = (P.walk i).length + 1 := by
    rw [List.toFinset_card_of_nodup (P.walk_isPath i).support_nodup, SimpleGraph.Walk.length_support]
  have h1 := Finset.card_erase_add_one hs
  have h2 := Finset.card_erase_add_one ht
  change (((P.walk i).support.toFinset.erase s).erase t).card + 1 = (P.walk i).length
  omega

private theorem card_pathEdges [DecidableEq V] (i : Fin 4) :
    (P.pathEdges i).card = (P.walk i).length := by
  rw [pathEdges, List.toFinset_card_of_nodup (P.walk_isPath i).isTrail.edges_nodup,
    SimpleGraph.Walk.length_edges]

private theorem internal_disjoint_finset [DecidableEq V] :
    ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint P.internalVertices := by
  intro i _ j _ hij
  rw [Finset.disjoint_left]
  intro x hx hy
  have hx' := Finset.mem_erase.mp hx
  have hx'' := Finset.mem_erase.mp hx'.2
  have hy' := Finset.mem_erase.mp hy
  have hy'' := Finset.mem_erase.mp hy'.2
  rcases P.internal_disjoint i j hij x (List.mem_toFinset.mp hx''.2)
      (List.mem_toFinset.mp hy''.2) with h | h
  · exact hx''.1 h
  · exact hx'.1 h

theorem edge_disjoint_finset [DecidableEq V] :
    ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint P.pathEdges := by
  intro i _ j _ hij
  rw [Finset.disjoint_left]
  intro e he hf
  exact (List.disjoint_left.mp (P.edge_disjoint i j hij))
    (List.mem_toFinset.mp he) (List.mem_toFinset.mp hf)

/-- The four-path union has precisely two more edges than vertices. -/
theorem card_edges (P : FourPaths G s t) : Nat.card G.edgeSet = Fintype.card V + 2 := by
  classical
  let I : Finset V := Finset.univ.biUnion P.internalVertices
  have hs : s ∉ I := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 rfl
  have ht : t ∉ I := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_erase.mp hi).1 rfl
  have hu : insert s (insert t I) = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, Finset.mem_insert]
    by_cases hxs : x = s
    · exact Or.inl hxs
    by_cases hxt : x = t
    · exact Or.inr (Or.inl hxt)
    obtain ⟨i, hi⟩ := P.vertex_cover x
    exact Or.inr (Or.inr (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_erase.mpr ⟨hxt,
        Finset.mem_erase.mpr ⟨hxs, List.mem_toFinset.mpr hi⟩⟩⟩))
  have hI : I.card + 2 = Fintype.card V := by
    have hsn : s ∉ insert t I := by simp [P.hubs_ne, hs]
    have hh := congrArg Finset.card hu
    rw [Finset.card_insert_of_notMem hsn, Finset.card_insert_of_notMem ht, Finset.card_univ] at hh
    omega
  have hIsum : I.card = ∑ i : Fin 4, (P.internalVertices i).card :=
    Finset.card_biUnion P.internal_disjoint_finset
  have hEs : Finset.univ.biUnion P.pathEdges = G.edgeFinset := by
    ext e
    rw [Finset.mem_biUnion, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨i, _, hi⟩
      exact (P.walk i).edges_subset_edgeSet (List.mem_toFinset.mp hi)
    · intro he
      obtain ⟨i, hi⟩ := P.edge_cover e he
      exact ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hi⟩
  have hEsum : G.edgeFinset.card = ∑ i : Fin 4, (P.pathEdges i).card := by
    rw [← hEs, Finset.card_biUnion P.edge_disjoint_finset]
  have hsum : (∑ i : Fin 4, (P.internalVertices i).card) + 4 =
      ∑ i : Fin 4, (P.walk i).length := by
    calc
      _ = ∑ i : Fin 4, ((P.internalVertices i).card + 1) := by simp [Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl (fun i _ => P.card_internal_add_one i)
  simp_rw [P.card_pathEdges] at hEsum
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  omega

private theorem no_shared_tail (i j : Fin 4) (hij : i ≠ j) :
    (P.walk i).support.tail.Disjoint (P.walk j).reverse.support.tail := by
  rw [List.disjoint_left]
  intro x hx hy
  have hxs : x ≠ s := by
    have hn := (P.walk_isPath i).support_nodup
    rw [← (P.walk i).cons_tail_support, List.nodup_cons] at hn
    exact fun h => hn.1 (h ▸ hx)
  have hxt : x ≠ t := by
    have hn := (P.walk_isPath j).reverse.support_nodup
    rw [← (P.walk j).reverse.cons_tail_support, List.nodup_cons] at hn
    exact fun h => hn.1 (h ▸ hy)
  have hx' : x ∈ (P.walk i).support := List.mem_of_mem_tail hx
  have hy' : x ∈ (P.walk j).support := by
    have hh := List.mem_of_mem_tail hy
    simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hh
  exact (P.internal_disjoint i j hij x hx' hy').elim hxs hxt

private theorem length_one_or_other_long (i j : Fin 4) (hij : i ≠ j) :
    1 < (P.walk i).length ∨ 1 < (P.walk j).length := by
  by_contra h
  push_neg at h
  have heq : P.walk i = P.walk j := SimpleGraph.Walk.eq_of_length_le_one h.1 h.2
  have hlen : (P.walk i).edges.length ≠ 0 := by
    rw [SimpleGraph.Walk.length_edges]
    exact (P.walk_length_pos i).ne'
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil (l := (P.walk i).edges) (by
    intro hn
    exact hlen (by simp [hn]))
  exact (List.disjoint_left.mp (P.edge_disjoint i j hij)) he (heq ▸ he)

/-- Every edge in a four-path union belongs to a cycle. -/
theorem no_bridge (P : FourPaths G s t) (e : Sym2 V) (he : e ∈ G.edgeSet) : ¬ G.IsBridge e := by
  intro hbridge
  obtain ⟨i, hi⟩ := P.edge_cover e he
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, i ≠ j := by
    by_cases h : i = 0
    · refine ⟨1, ?_⟩
      simp [h]
    · exact ⟨0, h⟩
  have hl : 1 < (P.walk i).length ∨ 1 < (P.walk j).reverse.length := by
    simpa only [SimpleGraph.Walk.length_reverse] using P.length_one_or_other_long i j hj
  have hc := (P.walk_isPath i).isCycle_append (P.walk_isPath j).reverse
    (P.no_shared_tail i j hj) hl
  have hec : e ∈ ((P.walk i).append (P.walk j).reverse).edges := by
    rw [SimpleGraph.Walk.edges_append, List.mem_append]
    exact Or.inl hi
  exact hbridge.notMem_edges_of_isCycle hc hec

/-- Removing any one edge leaves a connected support graph with edge surplus
one. The smaller support is SPN, including all possible zero matrix entries. -/
theorem spn_delete_edge (P : FourPaths G s t) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    SPNGraph (G.deleteEdges {e}) := by
  classical
  let H := G.deleteEdges ({e} : Set (Sym2 V))
  have hconn : H.Connected := P.connected.preconnected.connected_deleteEdges_of_not_isBridge (P.no_bridge e he)
  have hE : H.edgeFinset = G.edgeFinset.erase e := by
    ext x
    simp [H, SimpleGraph.edgeSet_deleteEdges, Finset.mem_erase, and_comm]
  have hcardE := Finset.card_erase_add_one (SimpleGraph.mem_edgeFinset.mpr he)
  have hcard := P.card_edges
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hcard
  apply SPNGraph.of_connected_edge_bound H hconn
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, hE]
  omega

/-- A COP matrix supported on the four paths with a zero on any graph edge
is SPN. The diagonal and the entries on all other edges remain arbitrary. -/
theorem spn_of_zero_edge (P : FourPaths G s t) {A : Matrix V V ℝ} (hA : COP A) (hSupp : SupportedOn G A)
    {i j : V} (hij : G.Adj i j) (hz : A i j = 0) : SPN A := by
  apply P.spn_delete_edge s(i, j) (SimpleGraph.mem_edgeSet.mpr hij) A _ hA
  intro x y hxy hn
  by_cases hadj : G.Adj x y
  · have he : s(x, y) = s(i, j) := by
      by_contra hne
      exact hn (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, by simpa using hne⟩)
    rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]
      exact hz
    · rw [hx, hy, hA.isHermitian.isSymm.apply i j]
      exact hz
  · exact hSupp x y hxy hadj

end FourPaths

end GraphPaths

section QuotientWalks

variable {V : Type u} {W : Type w} {G : SimpleGraph V} (f : V → W) [DecidableEq W]

/-- Push a walk through a graph map, omitting exactly those steps whose two
images agree. This is a walk in the native simple graph image. -/
private def quotientWalk {u v : V} : G.Walk u v → (G.map f).Walk (f u) (f v)
  | .nil => .nil
  | .cons (u := a) (v := b) h p =>
    if hab : f a = f b then (quotientWalk f p).copy hab.symm rfl
    else .cons (SimpleGraph.map_adj_apply' h hab) (quotientWalk f p)

private theorem mem_quotientWalk_support {u v : V} (p : G.Walk u v) (z : W) :
    z ∈ (quotientWalk f p).support ↔ ∃ a ∈ p.support, f a = z := by
  induction p with
  | nil => simp [quotientWalk, eq_comm]
  | @cons a b c hab p ih =>
    by_cases he : f a = f b
    · simp only [quotientWalk, dif_pos he, SimpleGraph.Walk.support_copy, ih,
        SimpleGraph.Walk.support_cons, List.mem_cons]
      constructor
      · rintro ⟨x,hx,hfx⟩
        exact ⟨x,Or.inr hx,hfx⟩
      · rintro ⟨x,hx,hfx⟩
        rcases hx with rfl | hx
        · exact ⟨b,p.start_mem_support,he.symm.trans hfx⟩
        · exact ⟨x,hx,hfx⟩
    · simp only [quotientWalk, dif_neg he, SimpleGraph.Walk.support_cons, List.mem_cons, ih]
      constructor
      · rintro (hh | ⟨x,hx,hfx⟩)
        · exact ⟨a,Or.inl rfl,hh.symm⟩
        · exact ⟨x,Or.inr hx,hfx⟩
      · rintro ⟨x,hx,hfx⟩
        rcases hx with rfl | hx
        · exact Or.inl hfx.symm
        · exact Or.inr ⟨x,hx,hfx⟩

private theorem mem_quotientWalk_edges {u v : V} (p : G.Walk u v) (e : Sym2 W) :
    e ∈ (quotientWalk f p).edges ↔
      ∃ e' ∈ p.edges, ¬ (e'.map f).IsDiag ∧ e'.map f = e := by
  induction p with
  | nil => simp [quotientWalk]
  | @cons a b c hab p ih =>
    by_cases he : f a = f b
    · simp only [quotientWalk, dif_pos he, SimpleGraph.Walk.edges_copy, ih,
        SimpleGraph.Walk.edges_cons, List.mem_cons]
      constructor
      · rintro ⟨d,hd,hnd,hm⟩
        exact ⟨d,Or.inr hd,hnd,hm⟩
      · rintro ⟨d,hd,hnd,hm⟩
        rcases hd with rfl | hd
        · exact (hnd (by simp [he])).elim
        · exact ⟨d,hd,hnd,hm⟩
    · simp only [quotientWalk, dif_neg he, SimpleGraph.Walk.edges_cons, List.mem_cons, ih]
      constructor
      · rintro (hh | ⟨d,hd,hnd,hm⟩)
        · exact ⟨s(a,b),Or.inl rfl,by simpa using he,by simpa using hh.symm⟩
        · exact ⟨d,Or.inr hd,hnd,hm⟩
      · rintro ⟨d,hd,hnd,hm⟩
        rcases hd with rfl | hd
        · exact Or.inl (by simpa using hm.symm)
        · exact Or.inr ⟨d,hd,hnd,hm⟩

/-- A simple path remains simple under a graph map when every collision of two
distinct vertices of the path occurs on an edge of that path. -/
private theorem quotientWalk_isPath {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hcol : ∀ a b : V, a ∈ p.support → b ∈ p.support → a ≠ b → f a=f b → s(a,b) ∈ p.edges) :
    (quotientWalk f p).IsPath := by
  induction p with
  | nil => simp [quotientWalk]
  | @cons a b c hab p ih =>
    have hpTail : p.IsPath := hp.of_cons
    have hnot : a ∉ p.support := by
      have h := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons,List.nodup_cons] at h
      exact h.1
    have htail : ∀ x y : V, x ∈ p.support → y ∈ p.support → x ≠ y → f x=f y → s(x,y) ∈ p.edges := by
      intro x y hx hy hxy hfx
      have h := hcol x y (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hx)
        (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hy) hxy hfx
      rw [SimpleGraph.Walk.edges_cons,List.mem_cons] at h
      rcases h with h | h
      · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (hnot hx).elim
        · exact (hnot hy).elim
      · exact h
    have hq := ih hpTail htail
    by_cases he : f a=f b
    · rw [quotientWalk,dif_pos he]
      apply (SimpleGraph.Walk.isPath_def _).mpr
      rw [SimpleGraph.Walk.support_copy]
      exact hq.support_nodup
    · rw [quotientWalk,dif_neg he]
      apply (SimpleGraph.Walk.isPath_def _).mpr
      rw [SimpleGraph.Walk.support_cons,List.nodup_cons]
      refine ⟨?_,hq.support_nodup⟩
      intro ha
      obtain ⟨x,hx,hfx⟩ := (mem_quotientWalk_support f p (f a)).mp ha
      have hne : a ≠ x := fun h => hnot (h.symm ▸ hx)
      have hedge := hcol a x (by simp) (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hx)
        hne hfx.symm
      have hnext := hp.eq_snd_of_mem_edges hedge
      have hxEq : x=b := hnext
      exact he (hfx.symm.trans (congrArg f hxEq))

end QuotientWalks

section ThetaQuotient

variable {V : Type u} {W : Type w} {G : SimpleGraph V} {s t : V}

namespace FourPaths

def map_fourPaths (P : FourPaths G s t) (f : V → W)
    (hf : Function.Surjective f) (hhubs : f s ≠ f t)
    (hpath : ∀ k : Fin 4, ∀ a b : V, a ∈ (P.walk k).support → b ∈ (P.walk k).support →
      a ≠ b → f a=f b → s(a,b) ∈ (P.walk k).edges)
    (hint : ∀ i j : Fin 4, i ≠ j → ∀ a b : V, a ∈ (P.walk i).support →
      b ∈ (P.walk j).support → f a=f b → f a=f s ∨ f a=f t)
    (hedge : ∀ e e' : Sym2 V, e ∈ G.edgeSet → e' ∈ G.edgeSet →
      ¬ (e.map f).IsDiag → e.map f=e'.map f → e=e') :
    FourPaths (G.map f) (f s) (f t) := by
  classical
  let q (k : Fin 4) := quotientWalk f (P.walk k)
  refine ⟨hhubs, (fun k => ⟨q k, quotientWalk_isPath f (P.walk k) (P.walk_isPath k) (hpath k)⟩), ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨x,rfl⟩ := hf w
    obtain ⟨k,hk⟩ := P.vertex_cover x
    exact ⟨k,(mem_quotientWalk_support f (P.walk k) (f x)).mpr ⟨x,hk,rfl⟩⟩
  · intro e he
    obtain ⟨a,b⟩ := e
    have hab := SimpleGraph.mem_edgeSet.mp he
    obtain ⟨hne,x,y,hxy,hx,hy⟩ := (SimpleGraph.map_adj' f G a b).mp hab
    obtain ⟨k,hk⟩ := P.edge_cover _ (SimpleGraph.mem_edgeSet.mpr hxy)
    refine ⟨k,(mem_quotientWalk_edges f (P.walk k) s(a,b)).mpr ?_⟩
    exact ⟨s(x,y),hk,by simpa [hx,hy] using hne,by simp [hx,hy]⟩
  · intro i j hij w hi hj
    obtain ⟨a,ha,hfa⟩ := (mem_quotientWalk_support f (P.walk i) w).mp hi
    obtain ⟨b,hb,hfb⟩ := (mem_quotientWalk_support f (P.walk j) w).mp hj
    simpa [hfa] using hint i j hij a b ha hb (hfa.trans hfb.symm)
  · intro i j hij
    rw [List.disjoint_left]
    intro e hi hj
    obtain ⟨a,ha,hna,hfa⟩ := (mem_quotientWalk_edges f (P.walk i) e).mp hi
    obtain ⟨b,hb,_,hfb⟩ := (mem_quotientWalk_edges f (P.walk j) e).mp hj
    have heq := hedge a b ((P.walk i).edges_subset_edgeSet ha)
      ((P.walk j).edges_subset_edgeSet hb) hna (hfa.trans hfb.symm)
    exact (List.disjoint_left.mp (P.edge_disjoint i j hij)) ha (heq.symm ▸ hb)

end FourPaths

end ThetaQuotient

section EdgeSubdivision

variable {V : Type u} {G : SimpleGraph V} (u v : V)

/-- Subdivide the undirected edge uv once, using `none` as the fresh vertex
and `some` for the old vertex set. -/
def subdivideEdge (G : SimpleGraph V) (u v : V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some x | some x, none => x=u ∨ x=v
    | some x, some y => G.Adj x y ∧ s(x,y) ≠ s(u,v)
  symm.symm a b h := by
    cases a <;> cases b <;> simp_all [Sym2.eq_swap, SimpleGraph.adj_symm]
  loopless.irrefl a := by cases a <;> simp

variable {u v}

private def subdividedWalk [DecidableEq V] {a b : V} (p : G.Walk a b) :
    (subdivideEdge G u v).Walk (some a) (some b) :=
  match p with
  | .nil => .nil
  | .cons (u := x) (v := y) h q =>
    if he : s(x,y)=s(u,v) then
      .cons (by rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩;
                exact Or.inl hx; exact Or.inr hx)
        (.cons (by rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩;
                    exact Or.inr hy; exact Or.inl hy) (subdividedWalk q))
    else .cons ⟨h,he⟩ (subdividedWalk q)

private theorem some_mem_subdivided_support [DecidableEq V] {a b : V}
    (p : G.Walk a b) (x : V) :
    some x ∈ (subdividedWalk (u := u) (v := v) p).support ↔ x ∈ p.support := by
  induction p with
  | nil => simp [subdividedWalk]
  | @cons a b c h p ih =>
    by_cases he : s(a,b)=s(u,v) <;> simp [subdividedWalk,he,ih]

private theorem none_mem_subdivided_support [DecidableEq V] {a b : V}
    (p : G.Walk a b) :
    none ∈ (subdividedWalk (u := u) (v := v) p).support ↔ s(u,v) ∈ p.edges := by
  induction p with
  | nil => simp [subdividedWalk]
  | @cons a b c h p ih =>
    by_cases he : s(a,b)=s(u,v) <;> simp [subdividedWalk,he,Ne.symm,ih]

private theorem old_edge_mem_subdivided [DecidableEq V] {a b : V}
    (p : G.Walk a b) (x y : V) :
    s(some x,some y) ∈ (subdividedWalk (u := u) (v := v) p).edges ↔
      s(x,y) ∈ p.edges ∧ s(x,y) ≠ s(u,v) := by
  induction p with
  | nil => simp [subdividedWalk]
  | @cons a b c h p ih =>
    by_cases he : s(a,b)=s(u,v)
    · simp only [subdividedWalk, dif_pos he, SimpleGraph.Walk.edges_cons,List.mem_cons,ih]
      simp only [Sym2.eq_iff, Option.some.injEq, Option.some_ne_none, false_and,
        Option.none_ne_some, or_false, false_or]
      grind [Sym2.eq_iff]
    · simp only [subdividedWalk,dif_neg he,SimpleGraph.Walk.edges_cons,List.mem_cons,ih]
      grind [Sym2.eq_iff, Option.some.injEq]

private theorem new_edge_mem_subdivided [DecidableEq V] {a b : V}
    (p : G.Walk a b) (x : V) :
    s(none,some x) ∈ (subdividedWalk (u := u) (v := v) p).edges ↔
      s(u,v) ∈ p.edges ∧ (x=u ∨ x=v) := by
  induction p with
  | nil => simp [subdividedWalk]
  | @cons a b c h p ih =>
    by_cases he : s(a,b)=s(u,v)
    · simp only [subdividedWalk,dif_pos he,SimpleGraph.Walk.edges_cons,List.mem_cons,ih]
      grind [Sym2.eq_iff, Option.some.injEq, Option.some_ne_none, Option.none_ne_some]
    · simp only [subdividedWalk,dif_neg he,SimpleGraph.Walk.edges_cons,List.mem_cons,ih]
      grind [Sym2.eq_iff, Option.some.injEq, Option.some_ne_none, Option.none_ne_some]

private theorem subdividedWalk_isPath [DecidableEq V] {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) : (subdividedWalk (u := u) (v := v) p).IsPath := by
  induction p with
  | nil => simp [subdividedWalk]
  | @cons a b c hab p ih =>
    have htail := ih hp.of_cons
    have ha : a ∉ p.support := by
      have h := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons,List.nodup_cons] at h
      exact h.1
    have hn : some a ∉ (subdividedWalk (u := u) (v := v) p).support :=
      fun h => ha ((some_mem_subdivided_support p a).mp h)
    by_cases he : s(a,b)=s(u,v)
    · have hnone : none ∉ (subdividedWalk (u := u) (v := v) p).support := by
        intro hmem
        have h := hp.isTrail.edges_nodup
        rw [SimpleGraph.Walk.edges_cons,List.nodup_cons] at h
        exact h.1 (he.symm ▸ (none_mem_subdivided_support p).mp hmem)
      apply (SimpleGraph.Walk.isPath_def _).mpr
      simp only [subdividedWalk,dif_pos he,SimpleGraph.Walk.support_cons,List.nodup_cons,List.mem_cons]
      exact ⟨by simpa using hn,hnone,htail.support_nodup⟩
    · apply (SimpleGraph.Walk.isPath_def _).mpr
      simp only [subdividedWalk,dif_neg he,SimpleGraph.Walk.support_cons,List.nodup_cons]
      exact ⟨hn,htail.support_nodup⟩

variable {s t : V}

namespace FourPaths

/-- Subdividing any edge of a four-path union gives another four-path union
on the full enlarged vertex type. The native walk construction inserts the
new vertex in exactly the path containing the subdivided edge. -/
def subdivide (P : FourPaths G s t) (hEdge : G.Adj u v) :
    FourPaths (subdivideEdge G u v) (some s) (some t) := by
  classical
  let q (k : Fin 4) := subdividedWalk (u := u) (v := v) (P.walk k)
  refine ⟨fun h => P.hubs_ne (Option.some.inj h),
    (fun k => ⟨q k,subdividedWalk_isPath (P.walk k) (P.walk_isPath k)⟩), ?_, ?_, ?_, ?_⟩
  · intro w
    cases w with
    | none =>
      obtain ⟨k,hk⟩ := P.edge_cover _ (SimpleGraph.mem_edgeSet.mpr hEdge)
      exact ⟨k,(none_mem_subdivided_support (P.walk k)).mpr hk⟩
    | some w =>
      obtain ⟨k,hk⟩ := P.vertex_cover w
      exact ⟨k,(some_mem_subdivided_support (P.walk k) w).mpr hk⟩
  · intro e he
    obtain ⟨a,b⟩ := e
    have h := SimpleGraph.mem_edgeSet.mp he
    cases a with
    | none =>
      cases b with
      | none => exact False.elim h
      | some b =>
        obtain ⟨k,hk⟩ := P.edge_cover _ (SimpleGraph.mem_edgeSet.mpr hEdge)
        exact ⟨k,(new_edge_mem_subdivided (P.walk k) b).mpr ⟨hk,h⟩⟩
    | some a =>
      cases b with
      | none =>
        obtain ⟨k,hk⟩ := P.edge_cover _ (SimpleGraph.mem_edgeSet.mpr hEdge)
        refine ⟨k,?_⟩
        rw [Sym2.eq_swap]
        exact (new_edge_mem_subdivided (P.walk k) a).mpr ⟨hk,h⟩
      | some b =>
        have hh : G.Adj a b ∧ s(a,b) ≠ s(u,v) := h
        obtain ⟨k,hk⟩ := P.edge_cover _ (SimpleGraph.mem_edgeSet.mpr hh.1)
        exact ⟨k,(old_edge_mem_subdivided (P.walk k) a b).mpr ⟨hk,hh.2⟩⟩
  · intro i j hij w hi hj
    cases w with
    | none =>
      exact ((List.disjoint_left.mp (P.edge_disjoint i j hij))
        ((none_mem_subdivided_support (P.walk i)).mp hi)
        ((none_mem_subdivided_support (P.walk j)).mp hj)).elim
    | some w =>
      exact (P.internal_disjoint i j hij w ((some_mem_subdivided_support (P.walk i) w).mp hi)
        ((some_mem_subdivided_support (P.walk j) w).mp hj)).imp (congrArg some) (congrArg some)
  · intro i j hij
    rw [List.disjoint_left]
    intro e hi hj
    obtain ⟨a,b⟩ := e
    cases a with
    | none =>
      cases b with
      | none =>
        have he := (q i).edges_subset_edgeSet hi
        exact (SimpleGraph.mem_edgeSet.mp he).ne rfl
      | some b =>
        exact (List.disjoint_left.mp (P.edge_disjoint i j hij))
          ((new_edge_mem_subdivided (P.walk i) b).mp hi).1
          ((new_edge_mem_subdivided (P.walk j) b).mp hj).1
    | some a =>
      cases b with
      | none =>
        rw [Sym2.eq_swap] at hi hj
        exact (List.disjoint_left.mp (P.edge_disjoint i j hij))
          ((new_edge_mem_subdivided (P.walk i) a).mp hi).1
          ((new_edge_mem_subdivided (P.walk j) a).mp hj).1
      | some b =>
        exact (List.disjoint_left.mp (P.edge_disjoint i j hij))
          ((old_edge_mem_subdivided (P.walk i) a b).mp hi).1
          ((old_edge_mem_subdivided (P.walk j) a b).mp hj).1

end FourPaths

end EdgeSubdivision

end

end D5.S3.LinearAlgebra.Copositive
