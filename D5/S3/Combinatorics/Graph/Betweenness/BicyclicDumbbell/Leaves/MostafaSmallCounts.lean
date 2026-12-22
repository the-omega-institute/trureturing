/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaSmallCounts
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Reduce the small-order estimates to exceptional degree profiles. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leaves.MostafaLeafGraph

open SimpleGraph Finset MostafaPerfectReversal MostafaUnicyclic
open scoped BigOperators

namespace MostafaLeaf

noncomputable section

variable {V : Type*} [Fintype V]

def exceptionalHubs (d : V → ℕ) : Finset V :=
  univ.filter fun v => 4 ≤ d v

@[simp] theorem mem_exceptionalHubs {d : V → ℕ} {v : V} :
    v ∈ exceptionalHubs d ↔ 4 ≤ d v := by simp [exceptionalHubs]

/-- Each hub costs one unit of excess degree, and each exceptional hub
costs at least one further unit. -/
theorem exceptional_hub_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, 0 < G.degree v)
    (hm : G.edgeFinset.card = Fintype.card V + 1) :
    (hubs (fun v => G.degree v)).card + (exceptionalHubs (fun v => G.degree v)).card ≤ (leaves (fun v => G.degree v)).card + 2 := by
  classical
  have hlocal (v : V) :
      2 + (if 3 ≤ G.degree v then 1 else 0) + (if 4 ≤ G.degree v then 1 else 0) ≤
        G.degree v + (if G.degree v = 1 then 1 else 0) := by
    have := hd v
    split_ifs <;> omega
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun v _ => hlocal v)
  simp only [sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one,
    card_univ, G.sum_degrees_eq_twice_card_edges, hm] at hsum
  simp only [hubs, exceptionalHubs, leaves]
  omega

theorem exceptional_hubs_subset (d : V → ℕ) : exceptionalHubs d ⊆ hubs d := by
  intro v hv
  exact mem_hubs _ _ |>.mpr (by have := mem_exceptionalHubs.mp hv; omega)

/-- If all hubs have degree three, the entire excess is accounted for by the hub count. -/
theorem no_exceptional_hub_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, 0 < G.degree v)
    (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hk : (exceptionalHubs (fun v => G.degree v)).card = 0) :
    (hubs (fun v => G.degree v)).card = (leaves (fun v => G.degree v)).card + 2 := by
  classical
  have hlocal (v : V) :
      2 + (if 3 ≤ G.degree v then 1 else 0) =
        G.degree v + (if G.degree v = 1 then 1 else 0) := by
    have := hd v
    have hv : G.degree v < 4 := by
      by_contra! h
      have hv' : v ∈ exceptionalHubs (fun w : V => G.degree w) := mem_exceptionalHubs.mpr h
      have hc := card_pos.mpr ⟨v, hv'⟩
      omega
    split_ifs <;> omega
  have hsum := sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => hlocal v)
  simp only [sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one,
    card_univ, G.sum_degrees_eq_twice_card_edges, hm] at hsum
  simp only [hubs, leaves]
  omega

variable [LinearOrder V]

/-- Any discordant hub-hub pair must use an exceptional hub (the larger degree).
For each such endpoint there are at most H-1 choices. -/
theorem discordant_upper_bound_exceptional (d : V → ℕ) (b : V → ℚ)
    (hd : ∀ v, 0 < d v) (hs : ScoreClasses d b) :
    discordant d b ≤ (positiveTwos d b).card * (hubs d).card +
      (exceptionalHubs d).card * ((hubs d).card - 1) := by
  classical
  let E := ((hubs d) ×ˢ (exceptionalHubs d)).filter fun p => p.1 ≠ p.2
  let Q := (positiveTwos d b ×ˢ hubs d) ∪ E
  have hcard : E.card = (exceptionalHubs d).card * ((hubs d).card - 1) := by
    have hsub := exceptional_hubs_subset d
    have hsplit : E ∪ ((exceptionalHubs d).image fun v => (v,v)) =
        hubs d ×ˢ exceptionalHubs d := by
      ext p
      simp only [E, mem_union, mem_filter, mem_product, mem_image]
      constructor
      · rintro (⟨hp, _⟩ | ⟨v,hv,rfl⟩)
        · exact hp
        · exact ⟨hsub hv, hv⟩
      · intro hp
        by_cases he : p.1 = p.2
        · right
          exact ⟨p.2, hp.2, Prod.ext he.symm rfl⟩
        · exact Or.inl ⟨hp, he⟩
    have hdis : Disjoint E ((exceptionalHubs d).image fun v => (v,v)) := by
      simp only [Finset.disjoint_left, E, mem_filter, mem_image]
      rintro p ⟨_, hn⟩ ⟨v, _, rfl⟩
      exact hn rfl
    have h := congrArg Finset.card hsplit
    rw [card_union_of_disjoint hdis, card_image_of_injective _ (fun a b he => congrArg Prod.fst he),
      card_product] at h
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm]
    omega
  have hsubset :
      (univ.filter fun p : V × V => d p.1 < d p.2 ∧ b p.2 < b p.1) ⊆ Q := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    have hpos := (hs.nonnegative p.2).trans_lt hp.2
    have hnotleaf : d p.1 ≠ 1 := fun hl => hpos.ne' (hs.leaf_zero _ hl)
    have hh1 := hd p.1
    have hh2 : 3 ≤ d p.2 := by omega
    simp only [Q, E, mem_union, mem_filter, mem_product, mem_positiveTwos, mem_hubs,
      mem_exceptionalHubs]
    by_cases ht : d p.1 = 2
    · exact Or.inl ⟨⟨ht, hpos⟩, hh2⟩
    · exact Or.inr ⟨⟨by omega, by omega⟩, fun h => hp.1.ne (congrArg d h)⟩
  rw [discordant_degree_ordered]
  calc
    _ ≤ Q.card := card_le_card hsubset
    _ ≤ (positiveTwos d b ×ˢ hubs d).card + E.card := card_union_le _ _
    _ = _ := by rw [card_product, hcard]

end
end MostafaLeaf
