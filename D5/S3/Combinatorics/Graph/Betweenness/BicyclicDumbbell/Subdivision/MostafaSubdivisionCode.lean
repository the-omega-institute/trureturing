/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaSubdivisionCode
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Construct finite subdivision graphs from endpoint and length data. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaSubdivisionCounts
import Mathlib.Data.List.OfFn

open SimpleGraph Finset
open scoped Sym2

namespace MostafaSubdivision

set_option linter.unusedSectionVars false

/-- A multigraph with k labelled core vertices and m labelled edges; each edge
has an assigned number of private subdivision vertices. -/
structure Code (k m : ℕ) where
  left : Fin m → Fin k
  right : Fin m → Fin k
  extra : Fin m → ℕ

namespace Code

variable {k m : ℕ} (c : Code k m)

abbrev Vertex := Fin k ⊕ (Σ i : Fin m, Fin (c.extra i))

def trace (i : Fin m) : List c.Vertex :=
  Sum.inl (c.left i) :: List.ofFn (fun j : Fin (c.extra i) => Sum.inr ⟨i,j⟩) ++
    [Sum.inl (c.right i)]

def edgeList (i : Fin m) : List (Sym2 c.Vertex) :=
  (c.trace i).zipWith (s(·, ·)) (c.trace i).tail

def graph : SimpleGraph c.Vertex where
  Adj x y := x ≠ y ∧ ∃ i, s(x,y) ∈ c.edgeList i
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel c.graph.Adj := fun x y => by
  change Decidable (x ≠ y ∧ ∃ i, s(x,y) ∈ c.edgeList i)
  infer_instance

end Code

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem list_support (s : Segment G) (hs : s.Valid) :
    s.walk.support = s.left :: s.walk.support.tail.dropLast ++ [s.right] := by
  rcases s with ⟨a,b,p⟩
  cases p with
  | nil => exfalso; exact Nat.not_lt_zero _ hs.1
  | cons h q =>
    have he := List.dropLast_append_getLast q.support_ne_nil
    rw [Walk.getLast_support] at he
    change a :: q.support = a :: q.support.dropLast ++ [b]
    rw [List.cons_append, he]

/-- Any subdivision collection with the exact partition and port conditions is
represented by a code with k core vertices and m edges. -/
theorem code_of_collection (S : Multiset (Segment G)) (hs : ValidCollection S)
    (he : S.bind Segment.edges = G.edgeFinset.val)
    (hc : ∀ s ∈ S, G.degree s.left ≠ 2 ∧ G.degree s.right ≠ 2)
    (hi : S.bind Segment.interiors = (univ.filter (fun v => G.degree v = 2)).val) :
    ∃ c : Code (univ.filter (fun v => G.degree v ≠ 2)).card S.card,
      ∃ e : c.graph ≃g G,
        (∀ i : Fin _, G.degree (e (Sum.inl i)) ≠ 2) ∧
        (∀ i (j : Fin (c.extra i)), G.degree (e (Sum.inr ⟨i,j⟩)) = 2) ∧
        (∀ i, (c.edgeList i).Nodup ∧ ∀ edge ∈ c.edgeList i, ¬ edge.IsDiag) ∧
        (∀ i j, i ≠ j → List.Disjoint (c.edgeList i) (c.edgeList j)) := by
  let core := {v : V // G.degree v ≠ 2}
  let ss := S.toList
  have hlen : ss.length = S.card := Multiset.length_toList S
  let seg (i : Fin S.card) : Segment G := ss.get (Fin.cast hlen.symm i)
  have hmem (i : Fin S.card) : seg i ∈ S := Multiset.mem_toList.mp (List.get_mem _ _)
  let inner (s : Segment G) := s.walk.support.tail.dropLast
  have hflat : (ss.flatMap inner : Multiset V) = (univ.filter (fun v => G.degree v = 2)).val := by
    rw [← hi, ← Multiset.coe_toList S]
    exact (Multiset.coe_bind ss inner).symm
  have hnodup : (ss.flatMap inner).Nodup := Multiset.coe_nodup.mp (hflat ▸ (univ.filter (fun v => G.degree v = 2)).nodup)
  obtain ⟨hn, hdis⟩ := List.nodup_flatMap.mp hnodup
  have hcorecard : Fintype.card core = (univ.filter (fun v => G.degree v ≠ 2)).card := by
    exact Fintype.card_of_subtype (univ.filter (fun v => G.degree v ≠ 2)) (fun v => by simp)
  let ec : core ≃ Fin (univ.filter (fun v => G.degree v ≠ 2)).card :=
    (Fintype.equivFin core).trans (finCongr hcorecard)
  let c : Code (univ.filter (fun v => G.degree v ≠ 2)).card S.card := {
    left := fun i => ec ⟨(seg i).left, (hc _ (hmem i)).1⟩
    right := fun i => ec ⟨(seg i).right, (hc _ (hmem i)).2⟩
    extra := fun i => (inner (seg i)).length }
  let f : c.Vertex → V := fun x => match x with
    | .inl a => (ec.symm a).val
    | .inr ⟨i,j⟩ => (inner (seg i)).get j
  have hdeg (i : Fin S.card) (j : Fin (c.extra i)) :
      G.degree ((inner (seg i)).get j) = 2 := by
    have hmem' : (inner (seg i)).get j ∈ ss.flatMap inner :=
      List.mem_flatMap.mpr ⟨seg i, Multiset.mem_toList.mpr (hmem i), List.get_mem _ _⟩
    have hms : (inner (seg i)).get j ∈ (ss.flatMap inner : Multiset V) := hmem'
    rw [hflat] at hms
    exact (mem_filter.mp hms).2
  have hdis' (i i' : Fin S.card) (hn : i ≠ i') :
      List.Disjoint (inner (seg i)) (inner (seg i')) := by
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact List.pairwise_iff_getElem.mp hdis i.val i'.val
        (by omega) (by omega) hlt
    · exact (List.pairwise_iff_getElem.mp hdis i'.val i.val
        (by omega) (by omega) hlt).symm
  have hinj : Function.Injective f := by
    intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (ec.symm.injective (Subtype.ext hxy))
      | inr b => rcases b with ⟨i,j⟩
                 have ha := (ec.symm a).property
                 change (ec.symm a).val = (inner (seg i)).get j at hxy
                 exact False.elim (ha (hxy.symm ▸ hdeg i j))
    | inr a =>
      rcases a with ⟨i,j⟩
      cases y with
      | inl b =>
        have hb := (ec.symm b).property
        change (inner (seg i)).get j = (ec.symm b).val at hxy
        exact False.elim (hb (hxy ▸ hdeg i j))
      | inr b =>
        rcases b with ⟨i',j'⟩
        by_cases h : i = i'
        · subst i'
          have heq : j = j' := by
            apply Fin.ext
            exact (hn (seg i) (Multiset.mem_toList.mpr (hmem i))).getElem_inj_iff.mp hxy
          subst j'
          rfl
        · change (inner (seg i)).get j = (inner (seg i')).get j' at hxy
          exact False.elim (List.disjoint_left.mp (hdis' i i' h) (List.get_mem _ j)
            (hxy.symm ▸ List.get_mem _ j'))
  have hsurj : Function.Surjective f := by
    intro v
    by_cases hv : G.degree v = 2
    · have h : v ∈ (ss.flatMap inner : Multiset V) := by rw [hflat]; simp [hv]
      obtain ⟨s,hms,hv'⟩ := List.mem_flatMap.mp (show v ∈ ss.flatMap inner from h)
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hms
      let i' : Fin S.card := Fin.cast hlen i
      have hs' : seg i' = s := by simpa [seg,i'] using hi
      have hn : v ∈ inner (seg i') := hs' ▸ hv'
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hn
      exact ⟨Sum.inr ⟨i',j⟩,hj⟩
    · exact ⟨Sum.inl (ec ⟨v,hv⟩), by simp [f]⟩
  have htrace (i : Fin S.card) : (c.trace i).map f = (seg i).walk.support := by
    rw [list_support (seg i) (hs _ (hmem i))]
    simp only [Code.trace, List.cons_append, List.map_cons, List.map_append, List.map_nil]
    have hl : f (Sum.inl (c.left i)) = (seg i).left := by simp [f,c]
    have hr : f (Sum.inl (c.right i)) = (seg i).right := by simp [f,c]
    rw [hl,hr]
    congr 1
    have hh : (List.ofFn (fun j : Fin (c.extra i) => Sum.inr ⟨i,j⟩)).map f = inner (seg i) := by
      rw [List.map_ofFn]
      exact List.ofFn_get (inner (seg i))
    rw [hh]
  have hmap (i : Fin S.card) :
      (c.edgeList i).map (Sym2.map f) = (seg i).walk.edges := by
    rw [Walk.edges_eq_zipWith_support, ← htrace]
    simp [Code.edgeList, List.map_zipWith, List.zipWith_map_left, List.zipWith_map_right, ← List.map_tail]
  have hE (a b : V) : G.Adj a b ↔ ∃ i, s(a,b) ∈ (seg i).walk.edges := by
    constructor
    · intro hab
      have h : s(a,b) ∈ S.bind Segment.edges := by rw [he]; simpa using hab
      obtain ⟨s,hm,hm'⟩ := Multiset.mem_bind.mp h
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (Multiset.mem_toList.mpr hm)
      refine ⟨Fin.cast hlen i, ?_⟩
      have hs' : seg (Fin.cast hlen i) = s := by simpa [seg] using hi
      rw [hs']
      exact hm'
    · rintro ⟨i,hi⟩
      exact (seg i).walk.adj_of_mem_edges hi
  have hrel (x y : c.Vertex) : c.graph.Adj x y ↔ G.Adj (f x) (f y) := by
    rw [hE]
    constructor
    · rintro ⟨_,i,hi⟩
      refine ⟨i,?_⟩
      rw [← hmap]
      exact List.mem_map.mpr ⟨s(x,y),hi,rfl⟩
    · rintro ⟨i,hi⟩
      have hadj := (seg i).walk.adj_of_mem_edges hi
      have hn : x ≠ y := by
        intro he
        subst y
        exact G.irrefl hadj
      refine ⟨hn,i,?_⟩
      rw [← hmap] at hi
      obtain ⟨edge,hm,hEq⟩ := List.mem_map.mp hi
      have heq : edge = s(x,y) := Sym2.map.injective hinj hEq
      rwa [heq] at hm
  let e : c.graph ≃g G := {
    toEquiv := Equiv.ofBijective f ⟨hinj,hsurj⟩
    map_rel_iff' := fun {x y} => (hrel x y).symm }
  have hflatE : (ss.flatMap (fun s => s.walk.edges) : Multiset (Sym2 V)) = G.edgeFinset.val := by
    rw [← he, ← Multiset.coe_toList S]
    exact (Multiset.coe_bind ss (fun s => s.walk.edges)).symm
  have hnE : (ss.flatMap (fun s => s.walk.edges)).Nodup :=
    Multiset.coe_nodup.mp (hflatE ▸ G.edgeFinset.nodup)
  obtain ⟨hnE, hdE⟩ := List.nodup_flatMap.mp hnE
  refine ⟨c,e, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (ec.symm i).property
  · exact hdeg
  · intro i
    refine ⟨List.Nodup.of_map (Sym2.map f) ?_, ?_⟩
    · rw [hmap]
      exact hnE (seg i) (Multiset.mem_toList.mpr (hmem i))
    · intro edge hm
      induction edge using Sym2.ind with
      | h x y =>
        have hadj : G.Adj (f x) (f y) := by
          apply (hE _ _).2
          refine ⟨i,?_⟩
          rw [← hmap]
          exact List.mem_map.mpr ⟨s(x,y),hm,rfl⟩
        simpa using fun hxy : x = y => hadj.ne (congrArg f hxy)
  · intro i j hij
    have hd : List.Disjoint (seg i).walk.edges (seg j).walk.edges := by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact List.pairwise_iff_getElem.mp hdE i.val j.val (by omega) (by omega) hlt
      · exact (List.pairwise_iff_getElem.mp hdE j.val i.val (by omega) (by omega) hlt).symm
    apply List.disjoint_left.mpr
    intro edge hi hj
    have h1 : Sym2.map f edge ∈ (seg i).walk.edges := by
      rw [← hmap]
      exact List.mem_map.mpr ⟨edge,hi,rfl⟩
    have h2 : Sym2.map f edge ∈ (seg j).walk.edges := by
      rw [← hmap]
      exact List.mem_map.mpr ⟨edge,hj,rfl⟩
    exact List.disjoint_left.mp hd h1 h2

/-- With a nonempty core, every connected bicyclic graph is isomorphic to
one of the length-coded subdivisions on k core vertices and k+1 edges. -/
theorem bicyclic_code (hG : G.Connected) (hcore : ∃ v, G.degree v ≠ 2)
    (hm : G.edgeFinset.card = Fintype.card V + 1) :
    ∃ c : Code (univ.filter (fun v => G.degree v ≠ 2)).card
        ((univ.filter (fun v => G.degree v ≠ 2)).card + 1),
      ∃ e : c.graph ≃g G,
        (∀ i : Fin _, G.degree (e (Sum.inl i)) ≠ 2) ∧
        (∀ i (j : Fin (c.extra i)), G.degree (e (Sum.inr ⟨i,j⟩)) = 2) ∧
        (∀ i, (c.edgeList i).Nodup ∧ ∀ edge ∈ c.edgeList i, ¬ edge.IsDiag) ∧
        (∀ i j, i ≠ j → List.Disjoint (c.edgeList i) (c.edgeList j)) := by
  obtain ⟨S,hs,he,hc,hi,_,hcard⟩ := bicyclic_subdivision hG hcore hm
  obtain ⟨c,e,hce,hie,hn,hd⟩ := code_of_collection S hs he hc hi
  rw [← hcard]
  exact ⟨c,e,hce,hie,hn,hd⟩

end
end MostafaSubdivision
