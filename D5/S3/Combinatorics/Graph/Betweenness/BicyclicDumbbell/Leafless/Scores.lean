/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/Scores
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Relate geodesic traffic through a vertex to its betweenness. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.Transport

open SimpleGraph Finset MostafaGeometry
open scoped BigOperators Sym2

namespace MostafaWedge

noncomputable section

variable {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [Fintype V] [DecidableRel H.Adj] [DecidableRel G.Adj]

/-- All distinct unordered pairs in a set of vertices. -/
def pairsWithin (A : Set V) : Finset (Sym2 V) := by
  classical
  exact univ.filter fun e => ¬e.IsDiag ∧ ∀ z ∈ e, z ∈ A

theorem mem_pairsWithin {A : Set V} {a b : V} :
    s(a, b) ∈ pairsWithin A ↔ a ≠ b ∧ a ∈ A ∧ b ∈ A := by
  classical
  simp [pairsWithin]

def endpointWeight (G : SimpleGraph V) [DecidableRel G.Adj] (v a b : V) : ℚ := by
  classical
  exact if a = v ∨ b = v then 0 else pathFraction G v a b

/-- The native geodesic fraction, with zero weight when the scored vertex is an endpoint. -/
def weight (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Sym2 V → ℚ := by
  classical
  refine Sym2.lift ⟨endpointWeight G v, fun a b => ?_⟩
  simp [endpointWeight, (or_comm : a = v ∨ b = v ↔ b = v ∨ a = v), pathFraction_swap (G := G) v a b]

theorem weight_mk (v a b : V) :
    weight G v s(a, b) = endpointWeight G v a b := rfl

theorem native_eq_sum_weight (v : V) :
    MostafaSpearmanGraph.betweenness G v = ∑ e ∈ pairsWithin (Set.univ : Set V), weight G v e := by
  classical
  unfold MostafaSpearmanGraph.betweenness
  calc
    _ = ∑ e ∈ pairsWithin (Set.univ : Set V) with v ∉ e, weight G v e := by
      apply Finset.sum_congr
      · ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [mem_filter, mk_mem_sym2_iff, mem_erase, mem_univ, and_true,
            Sym2.mk_isDiag_iff, mem_pairsWithin, Set.mem_univ, and_self, Sym2.mem_iff]
          tauto
      · intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have h := (mem_filter.mp he).2
          rw [Sym2.mem_iff] at h
          rw [weight_mk, endpointWeight, ite_eq_right (fun hn => h (hn.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)))]
          rfl
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro e _
      induction e using Sym2.ind with
      | _ a b =>
        by_cases he : v ∈ s(a, b)
        · rw [ite_eq_right (not_not_intro he), weight_mk, endpointWeight]
          rw [Sym2.mem_iff] at he
          exact (ite_eq_left (he.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm))).symm
        · rw [ite_eq_left he]

theorem sum_pairsWithin_transport (f : U → V) (hf : Function.Injective f)
    (A : Set V) (hA : Set.range f = A) (g : Sym2 U → ℚ) (k : Sym2 V → ℚ)
    (hweight : ∀ a b, g s(a, b) = k s(f a, f b)) :
    (∑ e ∈ pairsWithin (Set.univ : Set U), g e) = ∑ e ∈ pairsWithin A, k e := by
  classical
  refine sum_bij (fun e _ => Sym2.map f e) ?_ (fun _ _ _ _ h => Sym2.map.injective hf h) ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hn := (mem_pairsWithin.mp he).1
      exact mem_pairsWithin.mpr ⟨fun h => hn (hf h), hA ▸ ⟨a, rfl⟩, hA ▸ ⟨b, rfl⟩⟩
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hne, ha, hb⟩ := mem_pairsWithin.mp he
      obtain ⟨a', rfl⟩ := hA.symm ▸ ha
      obtain ⟨b', rfl⟩ := hA.symm ▸ hb
      exact ⟨s(a', b'), mem_pairsWithin.mpr ⟨fun h => hne (congrArg f h), trivial, trivial⟩, rfl⟩
  · intro e _
    induction e using Sym2.ind with
    | _ a b => exact hweight a b

theorem weight_transport (f : U → V) (hf : Function.Injective f) (x a b : U)
    (heq : (by classical exact pathFraction H x a b = pathFraction G (f x) (f a) (f b))) :
    weight H x s(a, b) = weight G (f x) s(f a, f b) := by
  classical
  simp only [weight_mk, endpointWeight, hf.eq_iff, heq]

theorem native_iso (e : H ≃g G) (x : U) :
    MostafaSpearmanGraph.betweenness H x = MostafaSpearmanGraph.betweenness G (e x) := by
  classical
  rw [native_eq_sum_weight, native_eq_sum_weight]
  exact sum_pairsWithin_transport e e.injective Set.univ
    (Set.range_eq_univ.mpr e.surjective) _ _ (fun a b =>
      weight_transport e e.injective x a b (fraction_iso e x a b))

/-- The within-subgraph contribution to native betweenness is exactly the isolated
subgraph's native score when no shortest walk between its vertices leaves it. -/
theorem native_subgraph_contribution (S : G.Subgraph) [Fintype S.verts]
    [DecidableRel S.coe.Adj] (x : S.verts) (hc : S.coe.Preconnected)
    (hstay : ∀ (a b : S.verts), ∀ p : G.Walk a.val b.val, (by classical exact p ∈ geodesics G a.val b.val) →
      p.toSubgraph ≤ S) :
    MostafaSpearmanGraph.betweenness S.coe x =
      ∑ e ∈ pairsWithin S.verts, weight G x.val e := by
  classical
  let : DecidableEq S.verts := Classical.decEq _
  rw [native_eq_sum_weight]
  exact sum_pairsWithin_transport Subtype.val Subtype.val_injective _ Subtype.range_coe _ _
    (fun a b => weight_transport Subtype.val Subtype.val_injective x a b
      (fraction_subgraph S x a b (hc a b) (hstay a b)))

theorem weight_nonneg (v : V) (e : Sym2 V) : 0 ≤ weight G v e := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    rw [weight_mk, endpointWeight]
    split
    · exact le_rfl
    · unfold pathFraction
      positivity

theorem weight_le_one (hG : G.Connected) (v a b : V) : weight G v s(a, b) ≤ 1 := by
  classical
  rw [weight_mk, endpointWeight]
  split
  · norm_num
  · have hpos : (0 : ℚ) < (geodesics G a b).card := by
      exact_mod_cast geodesics_card_pos hG a b
    rw [pathFraction, div_le_iff₀ hpos, one_mul]
    exact_mod_cast card_filter_le _ _

theorem weight_eq_one (hG : G.Connected) {v a b : V}
    (ha : a ≠ v) (hb : b ≠ v) (hh : ∀ w : G.Walk a b, v ∈ w.support) :
    weight G v s(a, b) = 1 := by
  classical
  have hpos : (0 : ℚ) < (geodesics G a b).card := by
    exact_mod_cast geodesics_card_pos hG a b
  rw [weight_mk, endpointWeight, ite_eq_right (not_or.mpr ⟨ha, hb⟩), pathFraction, throughCount,
    filter_true_of_mem (fun w _ => hh w), div_self hpos.ne']

theorem weight_eq_zero_of_avoids {v a b : V}
    (h : ∀ w ∈ (by classical exact geodesics G a b), v ∉ (w : G.Walk a b).support) :
    weight G v s(a, b) = 0 := by
  classical
  have hn : throughCount G v a b = 0 := by
    unfold throughCount
    rw [filter_false_of_mem h, card_empty]
  simp [weight_mk, endpointWeight, pathFraction, hn]

end

end MostafaWedge
