/- GID: D5/S3/Combinatorics/Graph/Polynomials/Mizukai/GraphCertificates
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/Mizukai/GraphCertificates
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Algebra.MvPolynomial.Basic, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Basic, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Polynomials/Mizukai/OpenComparison.mizukai_open_comparison; instance=D5/S3/Combinatorics/Graph/Polynomials/Mizukai/GraphCertificates.gCertificate
   digest: Finite graph certificates for Mizukai's comparison. -/

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset

/-! # Finite graph certificates for Mizukai's comparison -/

open SimpleGraph Relation
open scoped BigOperators

set_option maxHeartbeats 200000
set_option maxRecDepth 1000
set_option maxSynthPendingDepth 1

namespace MizukaiNegami

private def selected {V L : Type*} (edges : L → Sym2 V) (S : Finset L) : Set (Sym2 V) :=
  {e | ∃ i ∈ S, edges i = e}

private theorem reachable_of_edge {V : Type*} {s : Set (Sym2 V)} {u v : V}
    (h : s(u, v) ∈ s) : (fromEdgeSet s).Reachable u v := by
  rw [reachable_fromEdgeSet_eq_reflTransGen_toRel]
  exact ReflTransGen.single h

-- A surjection with connected fibers induces a bijection on components.
private theorem card_project {V W : Type*} (s : Set (Sym2 V)) (q : V → W)
    (surj : Function.Surjective q)
    (fiber : ∀ ⦃u v⦄, q u = q v → (fromEdgeSet s).Reachable u v) :
    Nat.card (fromEdgeSet s).ConnectedComponent =
      Nat.card (fromEdgeSet (Sym2.map q '' s)).ConnectedComponent := by
  have forward {u v : V} (h : (fromEdgeSet s).Reachable u v) :
      (fromEdgeSet (Sym2.map q '' s)).Reachable (q u) (q v) := by
    rw [reachable_fromEdgeSet_eq_reflTransGen_toRel] at h ⊢
    exact h.lift q fun x y hxy => ⟨s(x, y), hxy, rfl⟩
  have backward {a b : W} (h : (fromEdgeSet (Sym2.map q '' s)).Reachable a b) :
      ∀ u v, q u = a → q v = b → (fromEdgeSet s).Reachable u v := by
    rw [reachable_fromEdgeSet_eq_reflTransGen_toRel] at h
    induction h with
    | refl => exact fun _ _ hu hv => fiber (hu.trans hv.symm)
    | @tail b c _ hbc ih =>
      intro u v hu hv
      obtain ⟨e, he, heq⟩ := hbc
      revert he heq
      refine Sym2.ind ?_ e
      intro x y he heq
      change s(q x, q y) = s(b, c) at heq
      rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact (ih u x hu hx).trans ((reachable_of_edge he).trans (fiber (hy.trans hv.symm)))
      · exact (ih u y hu hy).trans ((reachable_of_edge he).symm.trans (fiber (hx.trans hv.symm)))
  let f : (fromEdgeSet s).ConnectedComponent →
      (fromEdgeSet (Sym2.map q '' s)).ConnectedComponent :=
    Quot.map q fun _ _ h => forward h
  exact Nat.card_congr (Equiv.ofBijective f
    ⟨fun c d => c.ind₂ (fun u v h => ConnectedComponent.sound
        (backward (ConnectedComponent.exact h) u v rfl rfl)) d,
      fun c => c.ind fun w => by
        obtain ⟨v, rfl⟩ := surj w
        exact ⟨(fromEdgeSet s).connectedComponentMk v, rfl⟩⟩)

private abbrev Vertex := Fin 7
private abbrev Label := Option (Fin 12)

private def core : Fin 12 → Sym2 Vertex :=
  ![s(0,1), s(0,2), s(0,3), s(0,4), s(0,6), s(1,2),
    s(1,3), s(1,5), s(1,6), s(2,3), s(2,4), s(4,5)]

def edges (extra : Sym2 Vertex) : Label → Sym2 Vertex := fun i => i.elim extra core

private def gExtra : Sym2 Vertex := s(4,6)
private def hExtra : Sym2 Vertex := s(3,5)

-- Both projections land in the contracted coordinates of H.
private def gProject : Vertex → Fin 6 := ![3,0,2,4,1,5,1]
private def hProject : Vertex → Fin 6 := ![0,1,2,3,4,3,5]

private def labelEquiv : Fin 12 ≃ Fin 12 where
  toFun := ![2,9,11,6,7,1,3,4,0,10,5,8]
  invFun := ![8,5,0,6,7,10,3,4,11,1,9,2]
  left_inv := by decide
  right_inv := by decide

private theorem projected_core (i : Fin 12) :
    Sym2.map gProject (core i) = Sym2.map hProject (core (labelEquiv i)) := by
  revert i
  decide

private theorem selected_without (extra : Sym2 Vertex) (S : Finset (Fin 12)) :
    selected (edges extra) (S.map Function.Embedding.some) = selected core S := by
  ext e
  simp [selected, edges, Finset.mem_map]

private theorem selected_with (extra : Sym2 Vertex) (S : Finset (Fin 12)) :
    selected (edges extra) S.insertNone = insert extra (selected core S) := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    cases i with
    | none => exact Set.mem_insert _ _
    | some i => exact Set.mem_insert_of_mem _ ⟨i, Finset.some_mem_insertNone.mp hi, rfl⟩
  · intro he
    rcases Set.mem_insert_iff.mp he with rfl | ⟨i, hi, rfl⟩
    · exact ⟨none, Finset.none_mem_insertNone, rfl⟩
    · exact ⟨some i, Finset.some_mem_insertNone.mpr hi, rfl⟩

private theorem card_contract (S : Finset (Fin 12)) (q : Vertex → Fin 6) (a b : Vertex)
    (surj : Function.Surjective q)
    (collapse : q a = q b)
    (fiber : ∀ u v, q u = q v → u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)) :
    Nat.card (fromEdgeSet (selected (edges s(a,b)) S.insertNone)).ConnectedComponent =
      Nat.card (fromEdgeSet (Sym2.map q '' selected core S)).ConnectedComponent := by
  rw [selected_with, card_project _ q surj]
  · have he : fromEdgeSet (Sym2.map q '' insert s(a,b) (selected core S)) =
        fromEdgeSet (Sym2.map q '' selected core S) := by
      ext u v
      simp only [fromEdgeSet_adj, Set.image_insert_eq, Set.mem_insert_iff, Sym2.map_mk,
        Sym2.eq_iff, collapse]
      aesop
    rw [he]
  · intro u v huv
    rcases fiber u v huv with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact reachable_of_edge (Set.mem_insert _ _)
    · exact (reachable_of_edge (Set.mem_insert _ _)).symm

private theorem projected_selected (S : Finset (Fin 12)) :
    Sym2.map gProject '' selected core S =
      Sym2.map hProject '' selected core (S.map labelEquiv.toEmbedding) := by
  ext e
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨core (labelEquiv i), ⟨_, Finset.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩,
      (projected_core i).symm⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨core i, ⟨i, hi, rfl⟩, projected_core i⟩

def state (extra : Sym2 Vertex) (S : Finset Label) : SimpleGraph Vertex :=
  fromEdgeSet (selected (edges extra) S)

private theorem count_with (S : Finset (Fin 12)) :
    Nat.card (state gExtra S.insertNone).ConnectedComponent =
      Nat.card (state hExtra (S.map labelEquiv.toEmbedding).insertNone).ConnectedComponent := by
  have gs : ∀ w : Fin 6, ∃ v : Vertex, gProject v = w := by decide
  have hs : ∀ w : Fin 6, ∃ v : Vertex, hProject v = w := by decide
  have gf : ∀ u v, gProject u = gProject v →
      u = v ∨ (u = 4 ∧ v = 6) ∨ (u = 6 ∧ v = 4) := by decide
  have hf : ∀ u v, hProject u = hProject v →
      u = v ∨ (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) := by decide
  unfold state gExtra hExtra
  rw [card_contract S gProject 4 6 gs (by decide) gf,
    card_contract _ hProject 3 5 hs (by decide) hf, projected_selected]

private noncomputable def term (extra : Sym2 Vertex) (S : Finset Label) :
    MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.X 0 ^ Nat.card (state extra S).ConnectedComponent *
    MvPolynomial.X 1 ^ S.card * MvPolynomial.X 2 ^ (13 - S.card)

/-- Mizukai's spanning-subgraph sum, with variables t, x, y at indices 0, 1, 2. -/
private noncomputable def negami (extra : Sym2 Vertex) : MvPolynomial (Fin 3) ℤ :=
  ∑ S ∈ (Finset.univ : Finset Label).powerset, term extra S

private def reindex (e : Fin 12 ≃ Fin 12) (S : Finset Label) : Finset Label :=
  if none ∈ S then (e.finsetCongr S.eraseNone).insertNone else S

private theorem reindex_inverse (e : Fin 12 ≃ Fin 12) (S : Finset Label) :
    reindex e.symm (reindex e S) = S := by
  by_cases h : none ∈ S
  · simp only [reindex, ite_eq_left h, Finset.none_mem_insertNone, ite_true,
      Finset.eraseNone_insertNone, ← Equiv.finsetCongr_symm, Equiv.symm_apply_apply,
      Finset.insertNone_eraseNone, Finset.insert_eq_of_mem h]
  · simp [reindex, h]

private def subsetEquiv : Finset Label ≃ Finset Label :=
  ⟨reindex labelEquiv, reindex labelEquiv.symm, reindex_inverse labelEquiv,
    reindex_inverse labelEquiv.symm⟩

private theorem negami_eq : negami gExtra = negami hExtra := by
  classical
  simp only [negami, Finset.powerset_univ]
  refine Fintype.sum_equiv subsetEquiv _ _ fun S => ?_
  by_cases h : none ∈ S
  · have hS : S.eraseNone.insertNone = S := by simp [Finset.insertNone_eraseNone, h]
    calc
      term gExtra S = term gExtra S.eraseNone.insertNone := congrArg _ hS.symm
      _ = term hExtra (subsetEquiv S) := by
        simp only [subsetEquiv, Equiv.coe_fn_mk, reindex, ite_eq_left h, Equiv.finsetCongr_apply,
          term, count_with, Finset.card_insertNone, Finset.card_map]
  · have hS : S.eraseNone.map Function.Embedding.some = S := by
      rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem h]
    change term gExtra S = term hExtra (reindex labelEquiv S)
    rw [reindex, ite_eq_right h, ← hS]
    simp only [term, state, selected_without]

/-- The same polynomial indexed by finite subsets of the graph's actual edge set. -/
noncomputable def graphNegami (G : SimpleGraph Vertex) : MvPolynomial (Fin 3) ℤ := by
  classical
  exact ∑ S : Finset G.edgeSet,
    MvPolynomial.X 0 ^ Nat.card (fromEdgeSet (selected Subtype.val S)).ConnectedComponent *
      MvPolynomial.X 1 ^ S.card * MvPolynomial.X 2 ^ (Nat.card G.edgeSet - S.card)

private theorem negami_eq_graphNegami (extra : Sym2 Vertex)
    (hinj : Function.Injective (edges extra)) (hloop : ∀ i, ¬ (edges extra i).IsDiag) :
    negami extra = graphNegami (state extra Finset.univ) := by
  classical
  let G := state extra Finset.univ
  have hmem (a : Sym2 Vertex) : a ∈ G.edgeSet ↔ ∃ i, edges extra i = a := by
    change a ∈ (fromEdgeSet (selected (edges extra) Finset.univ)).edgeSet ↔ _
    rw [edgeSet_fromEdgeSet]
    constructor
    · rintro ⟨⟨i, _, he⟩, _⟩
      exact ⟨i, he⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i, Finset.mem_univ _, rfl⟩, hloop i⟩
  let e : Label ≃ G.edgeSet := Equiv.ofBijective
    (fun i => ⟨edges extra i, (hmem _).mpr ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨a, ha⟩ => by
      obtain ⟨i, hi⟩ := (hmem a).mp ha
      exact ⟨i, Subtype.ext hi⟩⟩
  have hnum : Nat.card G.edgeSet = 13 := by
    rw [← Nat.card_congr e]
    simp [Label, Nat.card_eq_fintype_card]
  simp only [negami, Finset.powerset_univ, graphNegami]
  refine Fintype.sum_equiv e.finsetCongr _ _ fun S => ?_
  have hstate : selected Subtype.val (e.finsetCongr S) = selected (edges extra) S := by
    ext a
    simp only [Equiv.finsetCongr_apply, selected, Set.mem_ofPred_eq, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, he⟩
      exact ⟨i, hi, he⟩
    · rintro ⟨i, hi, he⟩
      exact ⟨e i, ⟨i, hi, rfl⟩, he⟩
  have hcard : (e.finsetCongr S).card = S.card := Finset.card_map _
  rw [hstate, hcard, show Nat.card (state extra Finset.univ).edgeSet = 13 from hnum]
  rfl

theorem graph_negami_eq :
    graphNegami (state gExtra Finset.univ) = graphNegami (state hExtra Finset.univ) := by
  have gInj : ∀ i j : Label, edges gExtra i = edges gExtra j → i = j := by decide
  have hInj : ∀ i j : Label, edges hExtra i = edges hExtra j → i = j := by decide
  rw [← negami_eq_graphNegami gExtra (fun _ _ => gInj _ _) (by decide),
    ← negami_eq_graphNegami hExtra (fun _ _ => hInj _ _) (by decide), negami_eq]

end MizukaiNegami

open SimpleGraph Relation

namespace MizukaiCompose

abbrev Vertex := MizukaiNegami.Vertex
abbrev Label := MizukaiNegami.Label
abbrev Endpoints := Vertex × Vertex

private def endpointsCore : Fin 12 → Endpoints :=
  ![(0,1), (0,2), (0,3), (0,4), (0,6), (1,2),
    (1,3), (1,5), (1,6), (2,3), (2,4), (4,5)]

def endpoints (extra : Endpoints) (i : Label) : Endpoints :=
  i.elim extra endpointsCore

def sym (p : Endpoints) : Sym2 Vertex := s(p.1, p.2)

theorem endpoints_eq (extra : Endpoints) (i : Label) :
    sym (endpoints extra i) = MizukaiNegami.edges (sym extra) i := by
  cases i with
  | none => rfl
  | some i =>
    exact (by decide : ∀ i, sym (endpointsCore i) = MizukaiNegami.core i) i

private def merge (f : Vertex → Vertex) (p : Endpoints) (v : Vertex) : Vertex :=
  if f v = f p.2 then f p.1 else f v

private def listEdges (es : List Endpoints) : Set (Sym2 Vertex) :=
  {e | ∃ p ∈ es, sym p = e}

private theorem listEdges_append_singleton (es : List Endpoints) (p : Endpoints) :
    listEdges (es ++ [p]) = insert (sym p) (listEdges es) := by
  ext e
  simp only [listEdges, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton, Set.mem_insert_iff]
  constructor
  · rintro ⟨q, hq | rfl, rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · exact ⟨p, Or.inr rfl, rfl⟩
    · exact ⟨q, Or.inl hq, rfl⟩

private theorem inserted_reachable {s : Set (Sym2 Vertex)} {a b : Vertex}
    (h : s(a,b) ∈ s) : (fromEdgeSet s).Reachable a b := by
  rw [reachable_fromEdgeSet_eq_reflTransGen_toRel]
  exact ReflTransGen.single h

private theorem merge_reachable {s : Set (Sym2 Vertex)} (f : Vertex → Vertex) (p : Endpoints)
    (hf : ∀ u v, f u = f v ↔ (fromEdgeSet s).Reachable u v) (u v : Vertex) :
    merge f p u = merge f p v ↔ (fromEdgeSet (insert (sym p) s)).Reachable u v := by
  have lift (u v) (h : (fromEdgeSet s).Reachable u v) :
      (fromEdgeSet (insert (sym p) s)).Reachable u v :=
    h.mono (fromEdgeSet_mono (Set.subset_insert _ _))
  have hEdge : (fromEdgeSet (insert (sym p) s)).Reachable p.1 p.2 :=
    inserted_reachable (Set.mem_insert _ _)
  have hmerge (u) : (fromEdgeSet (insert (sym p) s)).Reachable u
      (if f u = f p.2 then p.1 else u) := by
    split
    · rename_i h
      exact (lift _ _ ((hf _ _).mp h)).trans hEdge.symm
    · rfl
  constructor
  · intro h
    have hl : f (if f u = f p.2 then p.1 else u) =
        f (if f v = f p.2 then p.1 else v) := by
      simpa only [merge, apply_ite f] using h
    exact (hmerge u).trans ((lift _ _ ((hf _ _).mp hl)).trans (hmerge v).symm)
  · rw [reachable_fromEdgeSet_eq_reflTransGen_toRel]
    intro h
    induction h with
    | refl => rfl
    | @tail x y _ hxy ih =>
      apply ih.trans
      rcases Set.mem_insert_iff.mp hxy with hp | hp
      · have he : merge f p p.1 = merge f p p.2 := by
          by_cases hh : f p.1 = f p.2 <;> simp [merge, hh]
        rcases Sym2.eq_iff.mp hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · simpa [ha, hb] using he
        · simpa [ha, hb] using he.symm
      · have he := (hf x y).mpr (inserted_reachable hp)
        simp [merge, he]

private theorem fold_reachable (es : List Endpoints) (u v : Vertex) :
    es.foldl merge id u = es.foldl merge id v ↔ (fromEdgeSet (listEdges es)).Reachable u v := by
  induction es using List.reverseRecOn generalizing u v with
  | nil =>
    simp [listEdges, show fromEdgeSet (∅ : Set (Sym2 Vertex)) = ⊥ from fromEdgeSet_empty]
  | append_singleton es p ih =>
    rw [List.foldl_append, listEdges_append_singleton]
    exact merge_reachable _ _ ih u v

private def selectedList (extra : Endpoints) (S : Finset Label) : List Endpoints :=
  (List.ofFn (fun i : Fin 12 => (some i : Label)) ++ [none]).filterMap fun i =>
    if i ∈ S then some (endpoints extra i) else none

private theorem mem_labels (i : Label) :
    i ∈ List.ofFn (fun j : Fin 12 => (some j : Label)) ++ [none] := by
  cases i with
  | none => simp
  | some i => exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

private theorem selectedList_edges (extra : Endpoints) (S : Finset Label) :
    fromEdgeSet (listEdges (selectedList extra S)) = MizukaiNegami.state (sym extra) S := by
  unfold MizukaiNegami.state
  congr 1
  ext e
  change (∃ p ∈ selectedList extra S, sym p = e) ↔
    (∃ i ∈ S, MizukaiNegami.edges (sym extra) i = e)
  simp only [selectedList, List.mem_filterMap, mem_labels, true_and]
  constructor
  · rintro ⟨p, ⟨i, hi⟩, rfl⟩
    split at hi
    · cases hi
      exact ⟨i, ‹i ∈ S›, (endpoints_eq extra i).symm⟩
    · contradiction
  · rintro ⟨i, hi, h⟩
    exact ⟨endpoints extra i, ⟨i, ite_eq_left hi⟩, (endpoints_eq extra i).trans h⟩

private def computedRank (extra : Endpoints) (S : Finset Label) : ℕ :=
  7 - (Finset.univ.image ((selectedList extra S).foldl merge id)).card

noncomputable def graphRank (extra : Endpoints) (S : Finset Label) : ℕ :=
  7 - Nat.card (MizukaiNegami.state (sym extra) S).ConnectedComponent

private theorem count_image_eq_components (G : SimpleGraph Vertex) (f : Vertex → Vertex)
    (hf : ∀ u v, f u = f v ↔ G.Reachable u v) :
    (Finset.univ.image f).card = Nat.card G.ConnectedComponent := by
  let label (v : Vertex) : ↥(Finset.univ.image f) :=
    ⟨f v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
  let g : G.ConnectedComponent → ↥(Finset.univ.image f) :=
    Quot.lift label fun u v h => Subtype.ext ((hf u v).mpr h)
  have g_mk (v : Vertex) : g (G.connectedComponentMk v) = label v := rfl
  have hg : Function.Bijective g := by
    constructor
    · intro c d
      induction c using ConnectedComponent.ind with
      | _ u =>
        induction d using ConnectedComponent.ind with
        | _ v =>
          intro h
          exact ConnectedComponent.sound ((hf u v).mp (congrArg Subtype.val h))
    · intro ⟨a, ha⟩
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨G.connectedComponentMk v, g_mk v⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    (Nat.card_congr (Equiv.ofBijective g hg)).symm

private theorem computedRank_eq (extra : Endpoints) (S : Finset Label) :
    computedRank extra S = graphRank extra S := by
  unfold computedRank graphRank
  apply congrArg (7 - ·)
  apply count_image_eq_components
  have h := fold_reachable (selectedList extra S)
  rw [selectedList_edges] at h
  exact h

def gExtra : Endpoints := (4, 6)
def hExtra : Endpoints := (3, 5)

end MizukaiCompose

open SimpleGraph

namespace MizukaiCompose

private def labelRank (f : Vertex → Vertex) : ℕ :=
  7 - (Finset.univ.image f).card

private theorem labelRank_id : labelRank id = 0 := by decide

private theorem merge_rank (f : Vertex → Vertex) (p : Endpoints) :
    labelRank (merge f p) = labelRank f + if f p.1 = f p.2 then 0 else 1 := by
  by_cases h : f p.1 = f p.2
  · have he : merge f p = f := by
      funext v
      by_cases hv : f v = f p.2 <;> simp [merge, hv, h]
    simp [he, h]
  · have he : Finset.univ.image (merge f p) = (Finset.univ.image f).erase (f p.2) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨v, rfl⟩
        by_cases hv : f v = f p.2
        · exact ⟨by simpa [merge, hv] using h, p.1, by simp [merge, hv]⟩
        · exact ⟨by simp [merge, hv], v, by simp [merge, hv]⟩
      · rintro ⟨ha, v, rfl⟩
        exact ⟨v, by simp [merge, ha]⟩
    have hm : f p.2 ∈ Finset.univ.image f :=
      Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, rfl⟩
    have hb : (Finset.univ.image f).card ≤ 7 :=
      Finset.card_le_univ _
    have hc : 0 < (Finset.univ.image f).card := Finset.card_pos.mpr ⟨_, hm⟩
    simp only [labelRank, he, Finset.card_erase_of_mem hm, h, ite_false]
    omega

private theorem merge_coarser {f g : Vertex → Vertex} (p : Endpoints)
    (h : ∀ u v, g u = g v → f u = f v) :
    ∀ u v, merge g p u = merge g p v → merge f p u = merge f p v := by
  intro u v huv
  have same {x y} (hxy : f x = f y) : merge f p x = merge f p y := by simp [merge, hxy]
  have endpoints : merge f p p.1 = merge f p p.2 := by
    by_cases hh : f p.1 = f p.2 <;> simp [merge, hh]
  by_cases hu : g u = g p.2 <;> by_cases hv : g v = g p.2
  · exact (same (h _ _ hu)).trans (same (h _ _ hv)).symm
  · have he : g p.1 = g v := by simpa [merge, hu, hv] using huv
    exact (same (h _ _ hu)).trans (endpoints.symm.trans (same (h _ _ he)))
  · have he : g u = g p.1 := by simpa [merge, hu, hv] using huv
    exact (same (h _ _ he)).trans (endpoints.trans (same (h _ _ hv)).symm)
  · exact same (h _ _ (by simpa [merge, hu, hv] using huv))

private theorem fold_rank_le (es : List Endpoints) (f g : Vertex → Vertex)
    (h : ∀ u v, g u = g v → f u = f v) :
    labelRank (es.foldl merge f) + labelRank g ≤
      labelRank f + labelRank (es.foldl merge g) := by
  induction es generalizing f g with
  | nil => simp
  | cons p es ih =>
    have hstep := ih (merge f p) (merge g p) (merge_coarser p h)
    rw [merge_rank f p, merge_rank g p] at hstep
    simp only [List.foldl_cons]
    by_cases hg : g p.1 = g p.2
    · have hf := h _ _ hg
      simp [hg, hf] at hstep
      exact hstep
    · by_cases hf : f p.1 = f p.2 <;> simp [hf, hg] at hstep <;> omega

private theorem rank_list (es : List Endpoints) :
    labelRank (es.foldl merge id) =
      7 - Nat.card (fromEdgeSet (listEdges es)).ConnectedComponent :=
  congrArg (7 - ·) (count_image_eq_components _ _ (fold_reachable es))

private theorem listEdges_append (es fs : List Endpoints) :
    listEdges (es ++ fs) = listEdges es ∪ listEdges fs := by
  ext a
  simp only [listEdges, Set.mem_ofPred_eq, Set.mem_union, List.mem_append]
  constructor
  · rintro ⟨p, hp | hp, rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, Or.inl hp, rfl⟩
    · exact ⟨p, Or.inr hp, rfl⟩

private theorem state_union_lists (extra : Endpoints) (S T : Finset Label) :
    fromEdgeSet (listEdges (selectedList extra S ++ selectedList extra T)) =
      MizukaiNegami.state (sym extra) (S ∪ T) := by
  rw [listEdges_append, fromEdgeSet_union, selectedList_edges, selectedList_edges]
  unfold MizukaiNegami.state
  rw [← fromEdgeSet_union]
  congr 1
  ext a
  change (∃ i ∈ S, MizukaiNegami.edges (sym extra) i = a) ∨
    (∃ i ∈ T, MizukaiNegami.edges (sym extra) i = a) ↔
      ∃ i ∈ S ∪ T, MizukaiNegami.edges (sym extra) i = a
  simp only [Finset.mem_union]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, Or.inl hi, rfl⟩
    · exact ⟨i, Or.inr hi, rfl⟩
  · rintro ⟨i, hi | hi, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

theorem graphRank_subadd (extra : Endpoints) (S T : Finset Label) :
    graphRank extra (S ∪ T) ≤ graphRank extra S + graphRank extra T := by
  let es := selectedList extra S
  let fs := selectedList extra T
  have hl := fold_rank_le fs (es.foldl merge id) id (fun _ _ h => congrArg _ h)
  rw [labelRank_id, Nat.add_zero, ← List.foldl_append, rank_list, rank_list es, rank_list fs,
    state_union_lists, selectedList_edges, selectedList_edges] at hl
  exact hl

theorem graphRank_empty (extra : Endpoints) : graphRank extra ∅ = 0 := by
  rw [← computedRank_eq]
  change labelRank ((selectedList extra ∅).foldl merge id) = 0
  rw [show selectedList extra ∅ = [] by simp [selectedList]]
  exact labelRank_id

end MizukaiCompose

namespace MizukaiCompose

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def triangleList (extra : Finset Label) : Finset (Finset Label) :=
  {{some 0, some 1, some 5}, {some 0, some 2, some 6}, {some 0, some 4, some 8},
    {some 1, some 2, some 9}, {some 1, some 3, some 10}, {some 5, some 6, some 9}, extra}

def gTriangles : Finset (Finset Label) := triangleList {some 3, some 4, none}
def hTriangles : Finset (Finset Label) := triangleList {some 6, some 7, none}

def covered (ts : Finset (Finset Label)) : Finset Label := ts.biUnion id

structure TriangleCertificate (rank : Finset Label → ℕ) (ts : Finset (Finset Label)) : Prop where
  singleton (i : Label) : rank {i} = 1
  triples (T : Finset Label) : rank T = 2 ∧ T.card = 3 ↔ T ∈ ts
  insert_rank (T : Finset Label) (hT : T ∈ ts) (i : Label) (hi : i ∉ T) :
    rank (insert i T) = 3
  unique (T : Finset Label) (hT : T ∈ ts) (T' : Finset Label) (hT' : T' ∈ ts)
      (i j : Label) (hi : i ∉ T) (hj : j ∉ T')
      (h : insert i T = insert j T') : i = j ∧ T = T'

private def disjointProducts (ts : Finset (Finset Label)) : Finset (Label × Finset Label) :=
  (Finset.univ ×ˢ ts).filter fun p => p.1 ∉ p.2

private theorem mem_disjointProducts {ts : Finset (Finset Label)} {i : Label} {T : Finset Label} :
    (i,T) ∈ disjointProducts ts ↔ T ∈ ts ∧ i ∉ T := by simp [disjointProducts]

private def output (p : Label × Finset Label) : Finset Label := insert p.1 p.2

private def tripleCheck (extra : Endpoints) (ts : Finset (Finset Label)) : Prop :=
  ∀ T ∈ (Finset.univ : Finset Label).powersetCard 3, computedRank extra T = 2 ↔ T ∈ ts

private instance (extra : Endpoints) (ts : Finset (Finset Label)) :
    Decidable (tripleCheck extra ts) :=
  Finset.decidableDforallFinset

private def tripleSizes (ts : Finset (Finset Label)) : Prop :=
  ∀ T ∈ ts, T.card = 3

private instance (ts : Finset (Finset Label)) : Decidable (tripleSizes ts) :=
  Finset.decidableDforallFinset

private def productCheck (extra : Endpoints) (ts : Finset (Finset Label)) : Prop :=
  ∀ p ∈ disjointProducts ts, computedRank extra (output p) = 3

private instance (extra : Endpoints) (ts : Finset (Finset Label)) :
    Decidable (productCheck extra ts) :=
  Finset.decidableDforallFinset

private theorem certificate (extra : Endpoints) (ts : Finset (Finset Label))
    (hs : ∀ i : Label, computedRank extra {i} = 1) (ht : tripleCheck extra ts)
    (hc : tripleSizes ts) (hp : productCheck extra ts)
    (hu : ((disjointProducts ts).image output).card = (disjointProducts ts).card) :
    TriangleCertificate (graphRank extra) ts := by
  refine ⟨fun i => (computedRank_eq extra {i}).symm.trans (hs i), ?_, ?_, ?_⟩
  · intro T
    rw [← computedRank_eq]
    constructor
    · rintro ⟨hr, hcard⟩
      exact (ht T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩)).mp hr
    · intro hT
      exact ⟨(ht T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc T hT⟩)).mpr hT,
        hc T hT⟩
  · intro T hT i hi
    rw [← computedRank_eq]
    exact hp (i,T) (mem_disjointProducts.mpr ⟨hT, hi⟩)
  · intro T hT T' hT' i j hi hj h
    have eq := (Finset.card_image_iff.mp hu)
      (mem_disjointProducts.mpr ⟨hT, hi⟩) (mem_disjointProducts.mpr ⟨hT', hj⟩) h
    exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩

private theorem gTriples : tripleCheck gExtra gTriangles := by decide
private theorem hTriples : tripleCheck hExtra hTriangles := by decide

theorem gCertificate : TriangleCertificate (graphRank gExtra) gTriangles :=
  certificate _ _ (by decide) gTriples (by decide) (by decide) (by decide)

theorem hCertificate : TriangleCertificate (graphRank hExtra) hTriangles :=
  certificate _ _ (by decide) hTriples (by decide) (by decide) (by decide)

theorem gCovered : (covered gTriangles).card = 11 := by decide
theorem hCovered : (covered hTriangles).card = 12 := by decide

end MizukaiCompose
