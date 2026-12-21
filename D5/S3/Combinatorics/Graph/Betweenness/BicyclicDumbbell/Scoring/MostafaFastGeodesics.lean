/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/MostafaFastGeodesics
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/MostafaFastCertificate
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Compute shortest-walk scores and prove equality with native betweenness. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaFiniteCertificate
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

open SimpleGraph Finset
open scoped BigOperators

namespace MostafaFastGeodesics

set_option linter.unusedSectionVars false

section Multiplicity

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem split_dist {s x t : V} {p : G.Walk s t}
    (hp : p.length = G.dist s t) (hx : x ∈ p.support) :
    (p.takeUntil x hx).length = G.dist s x ∧
    (p.dropUntil x hx).length = G.dist x t ∧ G.dist s x + G.dist x t = G.dist s t := by
  have h₁ := G.dist_le (p.takeUntil x hx)
  have h₂ := G.dist_le (p.dropUntil x hx)
  have h₃ := (p.takeUntil x hx).reachable.dist_triangle_left t
  have h₄ := congrArg SimpleGraph.Walk.length (p.take_spec hx)
  rw [Walk.length_append, hp] at h₄
  omega

private theorem shortest_takeUntil_end {s x : V} {p : G.Walk s x}
    (hp : p.length = G.dist s x) :
    p.takeUntil x p.end_mem_support = p := by
  have h := (split_dist G hp p.end_mem_support).2.1
  rw [dist_self] at h
  have hnil := (Walk.length_eq_zero_iff.mp h).eq_nil
  have hsplit := p.take_spec p.end_mem_support
  rw [hnil, Walk.append_nil] at hsplit
  exact hsplit

theorem throughCount_eq (x s t : V) :
    MostafaGeometry.throughCount G x s t =
      if G.dist s x + G.dist x t = G.dist s t then
        (G.finsetWalkLength (G.dist s x) s x).card *
          (G.finsetWalkLength (G.dist x t) x t).card else 0 := by
  unfold MostafaGeometry.throughCount MostafaGeometry.geodesics
  split_ifs with hadd
  · let a := G.finsetWalkLength (G.dist s x) s x
    let b := G.finsetWalkLength (G.dist x t) x t
    let c := (G.finsetWalkLength (G.dist s t) s t).filter fun p => x ∈ p.support
    change c.card = a.card * b.card
    rw [← Finset.card_product]
    symm
    apply Finset.card_bij (fun pq _ => pq.1.append pq.2)
    · intro pq hpq
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
      exact Finset.mem_filter.mpr
        ⟨mem_finsetWalkLength_iff.mpr (by
          rw [Walk.length_append, mem_finsetWalkLength_iff.mp hp,
            mem_finsetWalkLength_iff.mp hq, hadd]),
          Walk.support_subset_support_append_left _ _ pq.1.end_mem_support⟩
    · rintro ⟨p,q⟩ hpq ⟨p',q'⟩ hp'q' heq
      have hp := mem_finsetWalkLength_iff.mp (Finset.mem_product.mp hpq).1
      have hp' := mem_finsetWalkLength_iff.mp (Finset.mem_product.mp hp'q').1
      have hpe : p = p' := by
        have lhs := Walk.takeUntil_append_of_mem_left p q p.end_mem_support
        have rhs := Walk.takeUntil_append_of_mem_left p' q' p'.end_mem_support
        rw [shortest_takeUntil_end G hp] at lhs
        rw [shortest_takeUntil_end G hp'] at rhs
        have he := congrArg (fun z : {w : G.Walk s t // x ∈ w.support} =>
          z.1.takeUntil x z.2) (Subtype.ext heq :
            (⟨p.append q, Walk.support_subset_support_append_left _ _ p.end_mem_support⟩ :
              {w : G.Walk s t // x ∈ w.support}) =
            ⟨p'.append q', Walk.support_subset_support_append_left _ _ p'.end_mem_support⟩)
        change (p.append q).takeUntil x _ = (p'.append q').takeUntil x _ at he
        exact lhs.symm.trans (he.trans rhs)
      subst p'
      have hq : q = q' := by
        apply Walk.ext_support
        have hs := congrArg (fun w : G.Walk s t => w.support) heq
        simpa [Walk.support_append_eq_support_dropLast_append, List.append_cancel_left_eq] using hs
      exact Prod.ext rfl hq
    · intro p hp
      obtain ⟨hlen,hmem⟩ := Finset.mem_filter.mp hp
      have hs := split_dist G (mem_finsetWalkLength_iff.mp hlen) hmem
      exact ⟨(p.takeUntil x hmem, p.dropUntil x hmem),
        Finset.mem_product.mpr ⟨mem_finsetWalkLength_iff.mpr hs.1,
          mem_finsetWalkLength_iff.mpr hs.2.1⟩, p.take_spec hmem⟩
  · apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨hlen,hmem⟩ := Finset.mem_filter.mp hp
      exact hadd (split_dist G (mem_finsetWalkLength_iff.mp hlen) hmem).2.2

theorem adjMatrix_count (d : ℕ) (s t : V) :
    (G.adjMatrix ℕ ^ d) s t = (G.finsetWalkLength d s t).card := by
  rw [G.adjMatrix_pow_apply_eq_card_walk, G.card_set_walk_length_eq]
  rfl

end Multiplicity

section Evaluator

variable {V : Type*} [Fintype V] [LinearOrder V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

private def vertices (V : Type*) [Fintype V] [LinearOrder V] : List V :=
  (Finset.univ : Finset V).sort (· ≤ ·)

private theorem vertices_length : (vertices V).length = Fintype.card V := by
  simp [vertices]

private theorem mem_vertices (v : V) : v ∈ vertices V := by
  simp [vertices]

def vertexIndex (v : V) : Fin (Fintype.card V) :=
  ⟨(vertices V).idxOf v, vertices_length (V := V) ▸
    List.idxOf_lt_length_of_mem (mem_vertices v)⟩

private def vertexAt (i : Fin (Fintype.card V)) : V :=
  (vertices V)[i.val]'((vertices_length (V := V)).symm ▸ i.isLt)

private theorem vertexAt_index (v : V) : vertexAt (vertexIndex v) = v :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_vertices v))

abbrev Table (V : Type*) [Fintype V] (α : Type*) :=
  Vector (Vector α (Fintype.card V)) (Fintype.card V)

private def tabulate {α : Type*} (f : V → V → α) : Table V α :=
  Vector.ofFn fun i => Vector.ofFn fun j => f (vertexAt i) (vertexAt j)

def lookup {α : Type*} (a : Table V α) (s t : V) : α :=
  (a.get (vertexIndex s)).get (vertexIndex t)

@[simp] private theorem lookup_tabulate {α : Type*} (f : V → V → α) (s t : V) :
    lookup (tabulate f) s t = f s t := by
  change ((Vector.ofFn fun i => Vector.ofFn fun j => f (vertexAt i) (vertexAt j))[(vertexIndex s).val])[(vertexIndex t).val] = f s t
  simp only [Vector.getElem_ofFn, Fin.eta, vertexAt_index]

private def multiply (a b : Table V ℕ) : Table V ℕ :=
  tabulate fun s t => ∑ x : V, lookup a s x * lookup b x t

@[simp] private theorem lookup_multiply (a b : Table V ℕ) (s t : V) :
    lookup (multiply a b) s t = ∑ x : V, lookup a s x * lookup b x t := by
  simp [multiply]

private def layers : List (Table V ℕ) :=
  let adjacency := tabulate (fun s t => if G.Adj s t then 1 else 0)
  let identity := tabulate (fun s t : V => if s = t then 1 else 0)
  (List.replicate (Fintype.card V) ()).scanl (fun a _ => multiply a adjacency) identity

private theorem length_layers : (layers G).length = Fintype.card V + 1 := by
  simp [layers]

private theorem lookup_layers (i : ℕ) (hi : i < (layers G).length) (s t : V) :
    lookup (layers G)[i] s t = (G.adjMatrix ℕ ^ i) s t := by
  have hle : i ≤ Fintype.card V := by rw [length_layers G] at hi; omega
  unfold layers at hi ⊢
  dsimp only at hi ⊢
  simp only [List.getElem_scanl, List.take_replicate, min_eq_left hle]
  clear hi hle
  induction i generalizing t with
  | zero => simp [Matrix.one_apply]
  | succ i ih =>
    simp only [List.replicate_succ', List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, lookup_multiply, lookup_tabulate, pow_succ,
      Matrix.mul_apply, ih, SimpleGraph.adjMatrix_apply]

private def layerCount (ls : List (Table V ℕ)) (s t : V) (d : ℕ) : ℕ :=
  match ls[d]? with
  | none => 0
  | some a => lookup a s t

private def firstHit (ls : List (Table V ℕ)) (s t : V) : Option (ℕ × ℕ) :=
  let count := layerCount ls s t
  ((List.range (Fintype.card V)).find? fun d => decide (0 < count d)).map
    fun d => (d, count d)

private theorem layerCount_eq (s t : V) (d : ℕ) (hd : d < Fintype.card V) :
    layerCount (layers G) s t d = (G.finsetWalkLength d s t).card := by
  have h : d < (layers G).length := by rw [length_layers G]; omega
  simp only [layerCount, getElem?_pos (layers G) d h, lookup_layers G d h, adjMatrix_count G]

private theorem firstHit_eq (s t : V) :
    firstHit (layers G) s t =
      (MostafaBoundedGeodesics.firstWalkLength G s t).map
        (fun d => (d, (G.finsetWalkLength d s t).card)) := by
  have hfind : ((List.range (Fintype.card V)).find? fun d =>
      decide (0 < layerCount (layers G) s t d)) =
        MostafaBoundedGeodesics.firstWalkLength G s t := by
    unfold MostafaBoundedGeodesics.firstWalkLength
    exact List.find?_congr (fun d hd => by rw [layerCount_eq G s t d (List.mem_range.mp hd)])
  dsimp only [firstHit]
  rw [hfind]
  cases h : MostafaBoundedGeodesics.firstWalkLength G s t with
  | none => rfl
  | some d =>
    have hm : d ∈ List.range (Fintype.card V) := List.mem_of_find?_eq_some h
    simp [layerCount_eq G s t d (List.mem_range.mp hm)]

/-- Distance and multiplicity are stored together as the first positive layer. -/
def geodesicTable : Table V (Option (ℕ × ℕ)) :=
  let ls := layers G
  tabulate (firstHit ls)

theorem lookup_geodesicTable (s t : V) :
    lookup (geodesicTable G) s t =
      (MostafaBoundedGeodesics.firstWalkLength G s t).map
        (fun d => (d, (G.finsetWalkLength d s t).card)) := by
  simpa [geodesicTable] using firstHit_eq G s t

private def fraction (a : Table V (Option (ℕ × ℕ))) (x s t : V) : ℚ :=
  match lookup a s t, lookup a s x, lookup a x t with
  | some (d, c), some (e, p), some (f, q) =>
      if e + f = d then ((p * q : ℕ) : ℚ) / c else 0
  | _, _, _ => 0

private theorem fraction_eq (x s t : V) :
    fraction (geodesicTable G) x s t = MostafaGeometry.pathFraction G x s t := by
  classical
  by_cases hst : G.Reachable s t
  · by_cases hsx : G.Reachable s x
    · have hxt : G.Reachable x t := hsx.symm.trans hst
      simp only [fraction, lookup_geodesicTable, MostafaBoundedGeodesics.firstWalkLength_eq,
        ite_eq_left hst, ite_eq_left hsx, ite_eq_left hxt, Option.map_some,
        MostafaGeometry.pathFraction, MostafaGeometry.geodesics, throughCount_eq G]
      split_ifs <;> simp
    · have hz : MostafaGeometry.throughCount G x s t = 0 := by
        apply Finset.card_eq_zero.mpr
        exact Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
          hsx (p.takeUntil x (Finset.mem_filter.mp hp).2).reachable
      simp [fraction, lookup_geodesicTable, MostafaBoundedGeodesics.firstWalkLength_eq,
        hst, hsx, MostafaGeometry.pathFraction, hz]
  · have hz : (MostafaGeometry.geodesics G s t).card = 0 := by
      apply Finset.card_eq_zero.mpr
      exact Finset.eq_empty_iff_forall_notMem.mpr fun p _ => hst p.reachable
    simp [fraction, lookup_geodesicTable, MostafaBoundedGeodesics.firstWalkLength_eq, hst,
      MostafaGeometry.pathFraction, hz]

def scoreVectorFrom (a : Table V (Option (ℕ × ℕ))) : Vector ℚ (Fintype.card V) :=
  Vector.ofFn fun i =>
    let x := vertexAt i
    ∑ p ∈ MostafaGeometry.endpointPairs x, fraction a x p.1 p.2

/-- Compute all betweenness scores from a shared table of distances and counts. -/
def scoreVector : Vector ℚ (Fintype.card V) := scoreVectorFrom (geodesicTable G)

def fastScore (x : V) : ℚ := (scoreVector G).get (vertexIndex x)

theorem fastScore_eq_betweenness (x : V) :
    fastScore G x = MostafaSpearmanGraph.betweenness G x := by
  rw [MostafaSpearmanGraph.betweenness_eq_ordered]
  change (Vector.ofFn (fun i =>
    ∑ p ∈ MostafaGeometry.endpointPairs (vertexAt i),
      fraction (geodesicTable G) (vertexAt i) p.1 p.2))[(vertexIndex x).val] = _
  simp only [Vector.getElem_ofFn, Fin.eta, vertexAt_index]
  unfold MostafaGeometry.betweenness
  apply Finset.sum_congr rfl
  intro p _
  exact fraction_eq G x p.1 p.2

theorem fastScore_eq_score :
    fastScore G = MostafaBoundedGeodesics.score G :=
  funext fun x => (fastScore_eq_betweenness G x).trans
    (MostafaBoundedGeodesics.score_eq_betweenness G x).symm

end Evaluator
end MostafaFastGeodesics
