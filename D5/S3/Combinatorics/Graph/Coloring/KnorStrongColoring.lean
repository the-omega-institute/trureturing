/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorStrongColoring
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/KnorStrongColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strong six-colorability forces one of 45 planted cubic presentations at order ten. -/

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Strong edge coloring of cubic graphs

A color class in the strong edge conflict graph is an induced matching.
Counting the incidences crossing from its endpoints to their complement
bounds the size of every such class in a regular graph.
-/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor

open Finset
open scoped BigOperators

variable {V W : Type*}

/-- The strong edge conflict graph, with the original edges as vertices. -/
def conflict (G : SimpleGraph V) : SimpleGraph G.edgeSet where
  Adj e f := e ≠ f ∧ ∃ u ∈ e.val, ∃ v ∈ f.val, u = v ∨ G.Adj u v
  symm.symm := by
    rintro e f ⟨hne, u, hu, v, hv, h⟩
    exact ⟨hne.symm, v, hv, u, hu, h.elim (Or.inl ∘ Eq.symm) (fun ha => Or.inr ha.symm)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem mem_lineGraph_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (e : G.edgeSet) (u : V) :
    f u ∈ (f.lineGraph e).val ↔ u ∈ e.val := by
  change f u ∈ e.val.map f ↔ _
  rw [Sym2.mem_map]
  exact ⟨fun ⟨v, hv, he⟩ => f.injective he ▸ hv, fun hu => ⟨u, hu, rfl⟩⟩

/-- An isomorphism preserves strong edge conflicts. -/
def conflictIso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    conflict G ≃g conflict H where
  toEquiv := f.lineGraph.toEquiv
  map_rel_iff' := by
    intro e g
    change (conflict H).Adj (f.lineGraph e) (f.lineGraph g) ↔ (conflict G).Adj e g
    constructor
    · rintro ⟨hne, u, hu, v, hv, h⟩
      obtain ⟨x, rfl⟩ := f.surjective u
      obtain ⟨y, rfl⟩ := f.surjective v
      exact ⟨fun he => hne (congrArg _ he), x, (mem_lineGraph_iso f e x).1 hu,
        y, (mem_lineGraph_iso f g y).1 hv, h.elim (fun he => Or.inl (f.injective he))
          (Or.inr ∘ f.map_rel_iff.mp)⟩
    · rintro ⟨hne, u, hu, v, hv, h⟩
      exact ⟨fun he => hne (f.lineGraph.injective he), f u,
        (mem_lineGraph_iso f e u).2 hu, f v, (mem_lineGraph_iso f g v).2 hv,
        h.elim (Or.inl ∘ congrArg f) (Or.inr ∘ f.map_rel_iff.mpr)⟩

section Counting

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem card_cross (S T : Finset V) :
    #(Rel.interedges G.Adj S T) = ∑ u ∈ S, #((G.neighborFinset u) ∩ T) := by
  rw [Rel.interedges_eq_biUnion G.Adj, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro u _
    rw [Finset.card_map]
    congr 1
    ext v
    simp [and_comm]
  · intro u _ v _ huv
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_map]
    rintro p ⟨a, _, rfl⟩ ⟨b, _, h⟩
    exact huv (congrArg Prod.fst h).symm

omit [Fintype V] [DecidableEq V] in
private theorem card_cross_comm (S T : Finset V) :
    #(Rel.interedges G.Adj S T) = #(Rel.interedges G.Adj T S) := by
  refine Finset.card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hs, ht, ha⟩ := Rel.mem_interedges_iff.mp hp
    exact (Rel.mem_interedges_iff (x := p.swap)).mpr ⟨ht, hs, ha.symm⟩
  · intro p hp
    obtain ⟨ht, hs, ha⟩ := Rel.mem_interedges_iff.mp hp
    exact (Rel.mem_interedges_iff (x := p.swap)).mpr ⟨hs, ht, ha.symm⟩
  · simp
  · simp

variable {G}

/-- The vertices covered by a set of edges. -/
def endpoints (M : Finset G.edgeSet) : Finset V :=
  M.biUnion fun e => e.val.toFinset

omit [Fintype V] [DecidableRel G.Adj] in
private theorem mem_endpoints {M : Finset G.edgeSet} {u : V} :
    u ∈ endpoints M ↔ ∃ e ∈ M, u ∈ (e : G.edgeSet).val := by
  simp [endpoints, Sym2.mem_toFinset]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem separate_of_independent {M : Finset G.edgeSet}
    (hM : (conflict G).IsIndepSet (M : Set G.edgeSet)) {e f : G.edgeSet}
    (he : e ∈ M) (hf : f ∈ M) (hne : e ≠ f)
    {u v : V} (hu : u ∈ e.val) (hv : v ∈ f.val) :
    ¬ (u = v ∨ G.Adj u v) :=
  fun h => hM he hf hne ⟨hne, u, hu, v, hv, h⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem card_endpoints {M : Finset G.edgeSet}
    (hM : (conflict G).IsIndepSet (M : Set G.edgeSet)) :
    #(endpoints M) = 2 * #M := by
  unfold endpoints
  rw [Finset.card_biUnion]
  · simp [Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet (Subtype.property _)),
      Nat.mul_comm]
  · intro e he f hf hne
    exact Finset.disjoint_left.2 fun u hu hv =>
      separate_of_independent hM he hf hne (Sym2.mem_toFinset.mp hu)
        (Sym2.mem_toFinset.mp hv) (Or.inl rfl)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem exists_unique_internal_neighbor {M : Finset G.edgeSet}
    (hM : (conflict G).IsIndepSet (M : Set G.edgeSet))
    {u : V} (hu : u ∈ endpoints M) :
    ∃! v, v ∈ endpoints M ∧ G.Adj u v := by
  obtain ⟨e, he, heu⟩ := mem_endpoints.mp hu
  have hends : ∃ v, e.val = s(u, v) := Sym2.mem_iff_exists.mp heu
  obtain ⟨v, hv⟩ := hends
  have huv : G.Adj u v := by
    have := e.property
    rwa [hv, SimpleGraph.mem_edgeSet] at this
  have hv' : v ∈ e.val := by simp [hv]
  refine ⟨v, ⟨mem_endpoints.mpr ⟨e, he, hv'⟩, huv⟩, fun w hw => ?_⟩
  obtain ⟨f, hf, hwf⟩ := mem_endpoints.mp hw.1
  have hef : e = f := by
    by_contra hne
    exact separate_of_independent hM he hf hne heu hwf (Or.inr hw.2)
  subst f
  have hw' : w ∈ s(u, v) := hv ▸ hwf
  exact (Sym2.mem_iff.mp hw').resolve_left hw.2.ne.symm

private theorem internal_neighbors_card {M : Finset G.edgeSet}
    (hM : (conflict G).IsIndepSet (M : Set G.edgeSet))
    {u : V} (hu : u ∈ endpoints M) :
    #(G.neighborFinset u ∩ endpoints M) = 1 := by
  obtain ⟨v, hv, huniq⟩ := exists_unique_internal_neighbor hM hu
  apply Finset.card_eq_one.mpr
  refine ⟨v, ?_⟩
  ext w
  simpa [and_comm] using (show w ∈ endpoints M ∧ G.Adj u w ↔ w = v from
    ⟨fun hw => huniq _ hw, fun hw => hw.symm ▸ hv⟩)

private theorem neighbors_split (u : V) (S : Finset V) :
    #(G.neighborFinset u ∩ S) + #(G.neighborFinset u ∩ Sᶜ) = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree (v := u)]
  rw [← Finset.card_union_of_disjoint]
  · simp [← Finset.inter_union_distrib_left]
  · exact Finset.disjoint_left.2 fun x hx hy =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp hy).2) (Finset.mem_inter.mp hx).2

private theorem cubic_cross_eq {M : Finset G.edgeSet}
    (hG : G.IsRegularOfDegree 3)
    (hM : (conflict G).IsIndepSet (M : Set G.edgeSet)) :
    #(Rel.interedges G.Adj (endpoints M) (endpoints M)ᶜ) = 2 * #(endpoints M) := by
  rw [card_cross]
  calc
    _ = ∑ _u ∈ endpoints M, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro u hu
      have hsplit := neighbors_split (G := G) u (endpoints M)
      rw [internal_neighbors_card hM hu, hG u] at hsplit
      omega
    _ = _ := by simp [Nat.mul_comm]

/-- An induced matching of size s in a cubic graph of order n has 10s ≤ 3n. -/
theorem cubic_inducedMatching_bound {M : Finset G.edgeSet}
    (hG : G.IsRegularOfDegree 3)
    (hM : (conflict G).IsIndepSet (M : Set G.edgeSet)) :
    10 * #M ≤ 3 * Fintype.card V := by
  let S := endpoints M
  have hS : #S = 2 * #M := card_endpoints hM
  have hcard := Finset.card_compl S
  have hle := Finset.card_le_univ S
  have hcross := cubic_cross_eq hG hM
  change #(Rel.interedges G.Adj S Sᶜ) = 2 * #S at hcross
  have hub : #(Rel.interedges G.Adj S Sᶜ) ≤ 3 * #Sᶜ := by
    rw [card_cross_comm, card_cross]
    calc
      _ ≤ ∑ _v ∈ Sᶜ, (3 : ℕ) := by
        apply Finset.sum_le_sum
        intro v _
        exact (Finset.card_le_card Finset.inter_subset_left).trans_eq
          ((G.card_neighborFinset_eq_degree (v := v)).trans (hG v))
      _ = _ := by simp [Nat.mul_comm]
  omega

private theorem cubic_compl_independent {M : Finset G.edgeSet}
    (hG : G.IsRegularOfDegree 3)
    (hM : (conflict G).IsIndepSet (M : Set G.edgeSet))
    (hsat : 10 * #M = 3 * Fintype.card V) :
    ∀ u ∈ (endpoints M)ᶜ, ∀ v ∈ (endpoints M)ᶜ, ¬ G.Adj u v := by
  let S := endpoints M
  have hS : #S = 2 * #M := card_endpoints hM
  have hc := Finset.card_compl S
  have hle := Finset.card_le_univ S
  have hcross := cubic_cross_eq hG hM
  change #(Rel.interedges G.Adj S Sᶜ) = 2 * #S at hcross
  have hsum : (∑ v ∈ Sᶜ, #(G.neighborFinset v ∩ S)) = 3 * #Sᶜ := by
    rw [← card_cross, card_cross_comm]
    omega
  have hlocal (v : V) : #(G.neighborFinset v ∩ S) ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq
      ((G.card_neighborFinset_eq_degree (v := v)).trans (hG v))
  have hfull (v : V) (hv : v ∈ Sᶜ) : #(G.neighborFinset v ∩ S) = 3 := by
    by_contra h
    have hlt := Finset.sum_lt_sum (fun i _ => hlocal i)
      (show ∃ i ∈ Sᶜ, #(G.neighborFinset i ∩ S) < 3 from
        ⟨v, hv, lt_of_le_of_ne (hlocal v) h⟩)
    rw [hsum] at hlt
    simp [Nat.mul_comm] at hlt
  intro u hu v hv huv
  have hsplit := neighbors_split (G := G) u S
  rw [hfull u hu, hG u] at hsplit
  have hpos : 0 < #(G.neighborFinset u ∩ Sᶜ) :=
    Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hv⟩⟩
  omega

private theorem exists_three_independent {G : SimpleGraph (Fin 10)}
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3)
    (hc : (conflict G).Colorable 6) :
    ∃ M : Finset G.edgeSet, #M = 3 ∧ (conflict G).IsIndepSet (M : Set G.edgeSet) := by
  classical
  obtain ⟨c⟩ := hc
  let M (i : Fin 6) : Finset G.edgeSet := Finset.univ.filter (fun e => c e = i)
  have hind (i : Fin 6) : (conflict G).IsIndepSet (M i : Set G.edgeSet) := by
    intro e he f hf _ hef
    simp only [Finset.mem_coe, M, Finset.mem_filter, Finset.mem_univ, true_and] at he hf
    exact c.valid hef (he.trans hf.symm)
  have hthree (i : Fin 6) : #(M i) ≤ 3 := by
    have hbound := cubic_inducedMatching_bound hG (hind i)
    simp only [Fintype.card_fin] at hbound
    omega
  have hedges : #G.edgeFinset = 15 := by
    have h := G.sum_degrees_eq_twice_card_edges
    simp only [hG.degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    omega
  have hsum : (∑ i : Fin 6, #(M i)) = 15 := by
    rw [show (∑ i : Fin 6, #(M i)) = Fintype.card G.edgeSet from
      (Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
        (by simp)).symm]
    exact G.card_edgeSet.trans hedges
  by_contra! h
  have hle : (∑ i : Fin 6, #(M i)) ≤ ∑ _i : Fin 6, (2 : ℕ) :=
    Finset.sum_le_sum fun i _ => by
      have hne : #(M i) ≠ 3 := fun he => h (M i) he (hind i)
      have hi := hthree i
      omega
  simp [hsum] at hle

end Counting

/-- The first summand consists of subdividers, the second of the four original vertices. -/
abbrev PlantedVertex := Fin 6 ⊕ Fin 4

/-- Subdivide the six edges of a loopless multigraph, then pair the subdividers. -/
def plantedGraph (m : Fin 6 → Fin 6) (p : Fin 6 → Finset (Fin 4)) :
    SimpleGraph PlantedVertex where
  Adj
    | .inl i, .inl j => i ≠ j ∧ (m i = j ∨ m j = i)
    | .inl i, .inr j => j ∈ p i
    | .inr j, .inl i => j ∈ p i
    | .inr _, .inr _ => False
  symm.symm := by
    rintro (i | i) (j | j) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h
  loopless := ⟨by rintro (i | i) h; exacts [h.1 rfl, h]⟩

instance plantedDecidable (m : Fin 6 → Fin 6) (p : Fin 6 → Finset (Fin 4)) :
    DecidableRel (plantedGraph m p).Adj
  | .inl _, .inl _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))
  | .inl _, .inr _ => inferInstanceAs (Decidable (_ ∈ _))
  | .inr _, .inl _ => inferInstanceAs (Decidable (_ ∈ _))
  | .inr _, .inr _ => isFalse id

private theorem card_filter_eq_of_equiv {α β : Type*} [Fintype α] [Fintype β]
    {P : α → Prop} {Q : β → Prop} [DecidablePred P] [DecidablePred Q]
    (e : α ≃ β) (h : ∀ a, Q (e a) ↔ P a) :
    #(Finset.univ.filter P) = #(Finset.univ.filter Q) := by
  refine Finset.card_nbij' e e.symm ?_ ?_ ?_ ?_
  · simp [Set.MapsTo, h]
  · simp [Set.MapsTo, ← h]
  · simp [Set.LeftInvOn]
  · simp [Set.LeftInvOn]

private theorem exists_planted (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) (hc : (conflict G).Colorable 6) :
    ∃ (m : Fin 6 → Fin 6) (p : Fin 6 → Finset (Fin 4)),
      Function.Involutive m ∧ (∀ i, m i ≠ i) ∧ (∀ i, #(p i) = 2) ∧
      (∀ j, #(univ.filter fun i => j ∈ p i) = 3) ∧
      Nonempty (plantedGraph m p ≃g G) := by
  classical
  obtain ⟨M, hMcard, hM⟩ := exists_three_independent hG hc
  let S := endpoints M
  have hS : #S = 6 := by simp [S, card_endpoints hM, hMcard]
  have hT : #Sᶜ = 4 := by simp [Finset.card_compl, hS]
  have hind := cubic_compl_independent hG hM (by simp [hMcard])
  let l : Fin 6 ≃ S := Fintype.equivOfCardEq (by simp [hS])
  let r : Fin 4 ≃ ↥(Sᶜ) := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hT])
  let e : PlantedVertex ≃ Fin 10 :=
    (Equiv.sumCongr l r).trans
      ((Equiv.sumCongr (Equiv.refl S) (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)).trans
        (Equiv.sumCompl fun x => x ∈ S))
  have el (i : Fin 6) : e (.inl i) = (l i).val := rfl
  have er (j : Fin 4) : e (.inr j) = (r j).val := rfl
  have hl (i : Fin 6) : e (.inl i) ∈ S := (l i).property
  have hr (j : Fin 4) : e (.inr j) ∈ Sᶜ := (r j).property
  have hpartner (i : Fin 6) : ∃! j, G.Adj (e (.inl i)) (e (.inl j)) := by
    obtain ⟨v, hv, huniq⟩ := exists_unique_internal_neighbor hM (hl i)
    obtain ⟨j, hj⟩ := l.surjective ⟨v, hv.1⟩
    have hvj : e (.inl j) = v := congrArg Subtype.val hj
    refine ⟨j, by change G.Adj (e (.inl i)) (e (.inl j)); rw [hvj]; exact hv.2, fun k hk => ?_⟩
    apply Sum.inl_injective
    apply e.injective
    exact (huniq _ ⟨hl k, hk⟩).trans hvj.symm
  let m (i : Fin 6) : Fin 6 := (hpartner i).choose
  have hm (i j : Fin 6) : G.Adj (e (.inl i)) (e (.inl j)) ↔ m i = j :=
    ⟨fun h => ((hpartner i).choose_spec.2 _ h).symm,
      fun h => h ▸ (hpartner i).choose_spec.1⟩
  have hi (i : Fin 6) : m i ≠ i := fun h => ((hm i i).mpr h).ne rfl
  have hinv : Function.Involutive m := fun i =>
    (hm (m i) i).mp (((hm i (m i)).mpr rfl).symm)
  let p (i : Fin 6) : Finset (Fin 4) :=
    univ.filter fun j => G.Adj (e (.inl i)) (e (.inr j))
  have hp (i : Fin 6) : #(p i) = 2 := by
    have hcross : #(G.neighborFinset (e (.inl i)) ∩ Sᶜ) = 2 := by
      have h := neighbors_split (G := G) (e (.inl i)) S
      rw [internal_neighbors_card hM (hl i), hG.degree_eq] at h
      omega
    have htransport := card_filter_eq_of_equiv r
      (P := fun j => G.Adj (e (.inl i)) (e (.inr j)))
      (Q := fun v => G.Adj (e (.inl i)) v.val) (by intro; rfl)
    have hmap : (univ.filter fun v : ↥(Sᶜ) => G.Adj (e (.inl i)) v.val).map
        ⟨Subtype.val, Subtype.val_injective⟩ = G.neighborFinset (e (.inl i)) ∩ Sᶜ := by
      ext v
      simp [and_comm]
    rw [← hmap, Finset.card_map] at hcross
    exact htransport.trans hcross
  have hq (j : Fin 4) : #(univ.filter fun i => j ∈ p i) = 3 := by
    have hall : G.neighborFinset (e (.inr j)) ⊆ S := by
      intro u hu
      by_contra hn
      exact hind _ (hr j) _ (Finset.mem_compl.mpr hn) ((G.mem_neighborFinset _ _).mp hu)
    have htransport := card_filter_eq_of_equiv l
      (P := fun i => j ∈ p i) (Q := fun v => G.Adj (e (.inr j)) v.val)
      (by
        intro i
        rw [← el]
        rw [show j ∈ p i ↔ G.Adj (e (.inl i)) (e (.inr j)) from by simp only [p,
          Finset.mem_filter, Finset.mem_univ, true_and]]
        exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩)
    have hmap : (univ.filter fun v : S => G.Adj (e (.inr j)) v.val).map
        ⟨Subtype.val, Subtype.val_injective⟩ = G.neighborFinset (e (.inr j)) := by
      ext v
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨x, _, h, he⟩ => he ▸ h, fun h => ⟨v, hall ((G.mem_neighborFinset _ _).mpr h), h, rfl⟩⟩
    have hdeg := hG.degree_eq (e (.inr j))
    rw [← G.card_neighborFinset_eq_degree, ← hmap, Finset.card_map] at hdeg
    exact htransport.trans hdeg
  refine ⟨m, p, hinv, hi, hp, hq, ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩⟩
  rintro (i | i) (j | j)
  · change G.Adj (e (.inl i)) (e (.inl j)) ↔ i ≠ j ∧ (m i = j ∨ m j = i)
    rw [hm]
    exact ⟨fun h => ⟨fun h' => hi i (h.trans h'.symm), Or.inl h⟩,
      fun h => h.2.elim id (fun h' => h' ▸ hinv j)⟩
  · simp [plantedGraph, p]
  · change G.Adj (e (.inr i)) (e (.inl j)) ↔ i ∈ p j
    rw [show i ∈ p j ↔ G.Adj (e (.inl j)) (e (.inr i)) from by
      simp only [p, Finset.mem_filter, Finset.mem_univ, true_and]]
    exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
  · exact iff_false_intro (hind _ (hr i) _ (hr j))

/-- The six edges of the complete graph on four vertices, in opposite pairs. -/
def pairVertices : Fin 6 → Finset (Fin 4) :=
  ![{0, 1}, {2, 3}, {0, 2}, {1, 3}, {0, 3}, {1, 2}]

/-- The three multigraph patterns have opposite multiplicities 300, 210 and 111. -/
def pattern : Fin 3 → Fin 6 → Finset (Fin 4) :=
  ![fun i => pairVertices (![0, 0, 0, 1, 1, 1] i),
    fun i => pairVertices (![0, 0, 1, 1, 2, 3] i),
    pairVertices]

private theorem pairVertices_inj : Function.Injective pairVertices := by decide

private theorem exists_pairVertices (p : Finset (Fin 4)) (hp : #p = 2) :
    ∃ t, pairVertices t = p := by
  obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp hp
  exact (show ∀ x y : Fin 4, x ≠ y → ∃ t, pairVertices t = {x, y} from by decide) x y hne

private def oppositeCounts (a b c : Fin 4) : Fin 6 → ℕ :=
  ![a.val, a.val, b.val, b.val, c.val, c.val]

private theorem normalize_oppositeCounts (a b c : Fin 4)
    (h : a.val + b.val + c.val = 3) :
    ∃ q : Equiv.Perm (Fin 4), ∃ k : Fin 3, ∀ t : Fin 6,
      oppositeCounts a b c t =
        #(univ.filter fun i : Fin 6 => (pattern k i).map q.toEmbedding = pairVertices t) := by
  revert a b c
  decide +kernel

private theorem exists_pattern_equiv (p : Fin 6 → Finset (Fin 4))
    (hp : ∀ i, #(p i) = 2) (hq : ∀ j, #(univ.filter fun i => j ∈ p i) = 3) :
    ∃ (k : Fin 3) (s : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4)),
      ∀ i, (pattern k i).map q.toEmbedding = p (s i) := by
  classical
  choose label hlabel using fun i => exists_pairVertices (p i) (hp i)
  let n (t : Fin 6) := #(univ.filter fun i => label i = t)
  have hdegree (j : Fin 4) : (∑ t ∈ univ.filter (fun t => j ∈ pairVertices t), n t) = 3 := by
    unfold n
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlabel]
    exact hq j
  have h0 : n 0 + n 2 + n 4 = 3 := by
    have ht : univ.filter (fun t => (0 : Fin 4) ∈ pairVertices t) = {0, 2, 4} := by decide
    simpa [ht, add_assoc, Finset.sum_insert] using hdegree 0
  have h1 : n 0 + n 3 + n 5 = 3 := by
    have ht : univ.filter (fun t => (1 : Fin 4) ∈ pairVertices t) = {0, 3, 5} := by decide
    simpa [ht, add_assoc, Finset.sum_insert] using hdegree 1
  have h2 : n 1 + n 2 + n 5 = 3 := by
    have ht : univ.filter (fun t => (2 : Fin 4) ∈ pairVertices t) = {1, 2, 5} := by decide
    simpa [ht, add_assoc, Finset.sum_insert] using hdegree 2
  have h3 : n 1 + n 3 + n 4 = 3 := by
    have ht : univ.filter (fun t => (3 : Fin 4) ∈ pairVertices t) = {1, 3, 4} := by decide
    simpa [ht, add_assoc, Finset.sum_insert] using hdegree 3
  have ha : n 1 = n 0 := by omega
  have hb : n 3 = n 2 := by omega
  have hc : n 5 = n 4 := by omega
  let a : Fin 4 := ⟨n 0, by omega⟩
  let b : Fin 4 := ⟨n 2, by omega⟩
  let c : Fin 4 := ⟨n 4, by omega⟩
  obtain ⟨q, k, hk⟩ := normalize_oppositeCounts a b c h0
  have hcounts (t : Fin 6) : n t = oppositeCounts a b c t := by
    fin_cases t <;> first | rfl | exact ha | exact hb | exact hc
  let P (i : Fin 6) := (pattern k i).map q.toEmbedding
  have hfib (u : Finset (Fin 4)) :
      #(univ.filter fun i => P i = u) = #(univ.filter fun i => p i = u) := by
    by_cases hu : #u = 2
    · obtain ⟨t, rfl⟩ := exists_pairVertices u hu
      rw [← hk t, ← hcounts t]
      unfold n
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hlabel i]
      exact pairVertices_inj.eq_iff.symm
    · suffices hP : ∀ i, #(P i) = 2 by
        have hleft (i : Fin 6) : P i ≠ u := fun he => hu (he ▸ hP i)
        have hright (i : Fin 6) : p i ≠ u := fun he => hu (he ▸ hp i)
        simp [hleft, hright]
      intro i
      rw [Finset.card_map]
      exact (show ∀ k i, #(pattern k i) = 2 from by decide) k i
  let ef (u : Finset (Fin 4)) : {i // P i = u} ≃ {i // p i = u} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hfib])
  refine ⟨k, Equiv.ofFiberEquiv ef, q, fun i => ?_⟩
  exact (Equiv.ofFiberEquiv_map ef i).symm

private def transportMatching (s : Equiv.Perm (Fin 6)) (m : Fin 6 → Fin 6) (i : Fin 6) :=
  s.symm (m (s i))

private theorem transportMatching_involutive (s : Equiv.Perm (Fin 6)) {m : Fin 6 → Fin 6}
    (hm : Function.Involutive m) : Function.Involutive (transportMatching s m) := by
  intro i
  simp [transportMatching, hm (s i)]

private theorem transportMatching_fixedPointFree (s : Equiv.Perm (Fin 6)) {m : Fin 6 → Fin 6}
    (hm : ∀ i, m i ≠ i) : ∀ i, transportMatching s m i ≠ i :=
  fun i h => hm (s i) (by simpa [transportMatching] using congrArg s h)

private def patternIso {m : Fin 6 → Fin 6} {p : Fin 6 → Finset (Fin 4)} {k : Fin 3}
    (s : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 4))
    (h : ∀ i, (pattern k i).map q.toEmbedding = p (s i)) :
    plantedGraph (transportMatching s m) (pattern k) ≃g plantedGraph m p where
  toEquiv := Equiv.sumCongr s q
  map_rel_iff' := by
    rintro (i | i) (j | j)
    · change (s i ≠ s j ∧ (m (s i) = s j ∨ m (s j) = s i)) ↔
        (i ≠ j ∧ (transportMatching s m i = j ∨ transportMatching s m j = i))
      simp only [ne_eq, s.injective.eq_iff, transportMatching, Equiv.symm_apply_eq]
    · change q j ∈ p (s i) ↔ j ∈ pattern k i
      rw [← h i]
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    · change q i ∈ p (s j) ↔ i ∈ pattern k j
      rw [← h j]
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    · rfl

/-- The fifteen fixed-point-free involutions on the subdividers. -/
def matching : Fin 15 → Fin 6 → Fin 6 :=
  ![![1, 0, 3, 2, 5, 4], ![1, 0, 4, 5, 2, 3], ![1, 0, 5, 4, 3, 2],
    ![2, 3, 0, 1, 5, 4], ![2, 4, 0, 5, 1, 3], ![2, 5, 0, 4, 3, 1],
    ![3, 2, 1, 0, 5, 4], ![3, 4, 5, 0, 1, 2], ![3, 5, 4, 0, 2, 1],
    ![4, 2, 1, 5, 0, 3], ![4, 3, 5, 1, 0, 2], ![4, 5, 3, 2, 0, 1],
    ![5, 2, 1, 4, 3, 0], ![5, 3, 4, 1, 2, 0], ![5, 4, 3, 2, 1, 0]]

private theorem matching_exhaustive_perm :
    ∀ m : Equiv.Perm (Fin 6), (∀ i, m (m i) = i ∧ m i ≠ i) →
      ∃ j, ∀ i, matching j i = m i := by
  decide +kernel

private theorem matching_exhaustive (m : Fin 6 → Fin 6) (hm : Function.Involutive m)
    (hf : ∀ i, m i ≠ i) : ∃ j, matching j = m := by
  let e : Equiv.Perm (Fin 6) := ⟨m, m, hm, hm⟩
  obtain ⟨j, hj⟩ := matching_exhaustive_perm e (fun i => ⟨hm i, hf i⟩)
  exact ⟨j, funext hj⟩

/-- A cubic graph on ten vertices with a strong six-coloring is one of the 45
presentations obtained from the three opposite-pair patterns and fifteen matchings. -/
theorem orderTen_planted_classification (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) (hc : (conflict G).Colorable 6) :
    ∃ (k : Fin 3) (j : Fin 15), Nonempty (plantedGraph (matching j) (pattern k) ≃g G) := by
  obtain ⟨m, p, hinv, hf, hp, hq, ⟨f⟩⟩ := exists_planted G hG hc
  obtain ⟨k, s, q, h⟩ := exists_pattern_equiv p hp hq
  obtain ⟨j, hj⟩ := matching_exhaustive _ (transportMatching_involutive s hinv)
    (transportMatching_fixedPointFree s hf)
  exact ⟨k, j, ⟨hj ▸ (patternIso s q h).trans f⟩⟩

end D5.S3.Combinatorics.Graph.Coloring.Knor
