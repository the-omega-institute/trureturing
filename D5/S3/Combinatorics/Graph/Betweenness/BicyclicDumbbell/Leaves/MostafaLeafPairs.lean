/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaLeafPairs
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Bound degree and betweenness pair counts using leaves and high-degree vertices. -/

import D5.S3.Combinatorics.Graph.Betweenness.MostafaPerfectReversal

open Finset MostafaPerfectReversal MostafaUnicyclic

namespace MostafaLeaf

noncomputable section

section Classes

variable {V : Type*} [Fintype V]

def positiveTwos (d : V → ℕ) (b : V → ℚ) : Finset V :=
  univ.filter fun v => d v = 2 ∧ 0 < b v

def zeroTwos (d : V → ℕ) (b : V → ℚ) : Finset V :=
  univ.filter fun v => d v = 2 ∧ b v = 0

@[simp] theorem mem_positiveTwos {d : V → ℕ} {b : V → ℚ} {v : V} :
    v ∈ positiveTwos d b ↔ d v = 2 ∧ 0 < b v := by simp [positiveTwos]

@[simp] theorem mem_zeroTwos {d : V → ℕ} {b : V → ℚ} {v : V} :
    v ∈ zeroTwos d b ↔ d v = 2 ∧ b v = 0 := by simp [zeroTwos]

end Classes

variable {V : Type*} [LinearOrder V]

private def vertexOrdered (p : V × V) : V × V :=
  (min p.1 p.2, max p.1 p.2)

private theorem vertexOrdered_swap (p : V × V) :
    vertexOrdered p.swap = vertexOrdered p := by
  simp [vertexOrdered, min_comm, max_comm]

private theorem vertexOrdered_eq (p : V × V) (h : p.1 ≤ p.2) :
    vertexOrdered p = p := by simp [vertexOrdered, min_eq_left h, max_eq_right h]

private theorem vertexOrdered_cases (p : V × V) :
    vertexOrdered p = p ∨ vertexOrdered p = p.swap := by
  rcases le_total p.1 p.2 with h | h
  · exact Or.inl (vertexOrdered_eq p h)
  · exact Or.inr ((vertexOrdered_swap p).symm.trans (vertexOrdered_eq p.swap h))

private theorem vertexOrdered_lt (p : V × V) (h : p.1 ≠ p.2) :
    (vertexOrdered p).1 < (vertexOrdered p).2 := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · rwa [vertexOrdered_eq p hlt.le]
  · rwa [← vertexOrdered_swap p, vertexOrdered_eq p.swap hlt.le]

private def degreeOrdered (d : V → ℕ) (p : V × V) : V × V :=
  if d p.1 < d p.2 then p else p.swap

private theorem degreeOrdered_vertexOrdered (d : V → ℕ) (p : V × V)
    (hd : d p.1 < d p.2) : degreeOrdered d (vertexOrdered p) = p := by
  rcases vertexOrdered_cases p with h | h
  · simp [degreeOrdered, h, hd]
  · simp [degreeOrdered, h, hd.not_gt]

omit [LinearOrder V] in
private theorem comparison_swap (d : V → ℕ) (b : V → ℚ) (p : V × V) :
    comparison d b p.swap = comparison d b p := by
  unfold comparison
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

variable [Fintype V]

/-- Passing from the vertex order to increasing degree preserves the count of
pairs of a given nonzero comparison sign. -/
private theorem card_comparison_degree_ordered (d : V → ℕ) (b : V → ℚ)
    (ok : ℚ → Prop) [DecidablePred ok] (hzero : ¬ ok 0) :
    (pairs.filter (fun p : V × V => ok (comparison d b p))).card =
      (univ.filter fun p : V × V => d p.1 < d p.2 ∧ ok (comparison d b p)).card := by
  symm
  have hmem (p : V × V) :
      p ∈ (univ.filter fun p : V × V => d p.1 < d p.2 ∧ ok (comparison d b p)) ↔
        d p.1 < d p.2 ∧ ok (comparison d b p) := by simp
  have htarget (p : V × V) :
      p ∈ pairs.filter (fun p : V × V => ok (comparison d b p)) ↔
        p.1 < p.2 ∧ ok (comparison d b p) := by simp [pairs]
  refine card_bij (fun p _ => vertexOrdered p) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hd, hok⟩ := (hmem p).mp hp
    refine (htarget _).mpr ⟨vertexOrdered_lt p (fun h => hd.ne (congrArg d h)), ?_⟩
    rcases vertexOrdered_cases p with h | h
    · rwa [h]
    · rwa [h, comparison_swap]
  · intro p hp q hq he
    simpa only [degreeOrdered_vertexOrdered d p ((hmem p).mp hp).1,
      degreeOrdered_vertexOrdered d q ((hmem q).mp hq).1]
      using congrArg (degreeOrdered d) he
  · intro p hp
    obtain ⟨hv, hok⟩ := (htarget p).mp hp
    have hne : d p.1 ≠ d p.2 := by
      intro he
      apply hzero
      simpa [comparison, he] using hok
    rcases lt_or_gt_of_ne hne with hd | hd
    · exact ⟨p, (hmem p).mpr ⟨hd, hok⟩, vertexOrdered_eq p hv.le⟩
    · exact ⟨p.swap, (hmem p.swap).mpr ⟨hd, by rwa [comparison_swap]⟩,
        (vertexOrdered_swap p).trans (vertexOrdered_eq p hv.le)⟩

theorem concordant_degree_ordered (d : V → ℕ) (b : V → ℚ) :
    concordant d b =
      (univ.filter fun p : V × V => d p.1 < d p.2 ∧ b p.1 < b p.2).card := by
  unfold concordant
  rw [card_comparison_degree_ordered d b (0 < ·) (lt_irrefl 0)]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and]
  apply and_congr_right
  intro hd
  have hd' : (d p.1 : ℚ) - d p.2 < 0 := sub_neg.mpr (by exact_mod_cast hd)
  simp [comparison, mul_pos_iff, hd', not_lt_of_ge hd'.le, sub_neg]

theorem discordant_degree_ordered (d : V → ℕ) (b : V → ℚ) :
    discordant d b =
      (univ.filter fun p : V × V => d p.1 < d p.2 ∧ b p.2 < b p.1).card := by
  unfold discordant
  rw [card_comparison_degree_ordered d b (· < 0) (lt_irrefl 0)]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and]
  apply and_congr_right
  intro hd
  have hd' : (d p.1 : ℚ) - d p.2 < 0 := sub_neg.mpr (by exact_mod_cast hd)
  simp [comparison, mul_neg_iff, hd', not_lt_of_ge hd'.le, sub_pos]

/-- Concordant pairs include leaf–positive-degree-two pairs and all pairs
from a zero-score low-degree vertex to a hub. -/
theorem concordant_lower_bound (d : V → ℕ) (b : V → ℚ) (hs : ScoreClasses d b) :
    (leaves d).card * (positiveTwos d b).card +
        ((leaves d).card + (zeroTwos d b).card) * (hubs d).card ≤ concordant d b := by
  classical
  let LP := leaves d ×ˢ positiveTwos d b
  let LZH := (leaves d ∪ zeroTwos d b) ×ˢ hubs d
  have hLZ : Disjoint (leaves d) (zeroTwos d b) := by
    simp only [Finset.disjoint_left, mem_leaves, mem_zeroTwos]
    intro v hv hz
    omega
  have hdis : Disjoint LP LZH := by
    simp only [LP, LZH, Finset.disjoint_left, mem_product, mem_union,
      mem_leaves, mem_hubs, mem_positiveTwos, mem_zeroTwos]
    intro p hp hq
    have := hp.2.1
    have := hq.2
    omega
  have hsubset : LP ∪ LZH ⊆
      univ.filter (fun p : V × V => d p.1 < d p.2 ∧ b p.1 < b p.2) := by
    intro p hp
    simp only [LP, LZH, mem_union, mem_product, mem_leaves, mem_hubs,
      mem_positiveTwos, mem_zeroTwos] at hp
    simp only [mem_filter, mem_univ, true_and]
    rcases hp with ⟨hl, htwo, hpos⟩ | ⟨hl | ⟨htwo, hz⟩, hh⟩
    · exact ⟨by omega, by rwa [hs.leaf_zero _ hl]⟩
    · exact ⟨by omega, by simpa [hs.leaf_zero _ hl] using hs.hub_positive _ hh⟩
    · exact ⟨by omega, by simpa [hz] using hs.hub_positive _ hh⟩
  rw [concordant_degree_ordered]
  simpa only [card_union_of_disjoint hdis, LP, LZH, card_product, card_union_of_disjoint hLZ]
    using card_le_card hsubset

/-- Discordant pairs have a positive-score degree-two endpoint and a hub,
or have two hubs as endpoints. -/
theorem discordant_upper_bound (d : V → ℕ) (b : V → ℚ) (hd : ∀ v, 0 < d v)
    (hs : ScoreClasses d b) :
    discordant d b ≤ (positiveTwos d b).card * (hubs d).card +
      (hubs d).card * ((hubs d).card - 1) / 2 := by
  classical
  let HH := ((hubs d) ×ˢ (hubs d)).filter fun p => d p.1 < d p.2
  let HH' := ((hubs d) ×ˢ (hubs d)).filter fun p => p.1 < p.2
  have hHH : HH.card ≤ HH'.card := by
    refine card_le_card_of_injOn vertexOrdered ?_ ?_
    · intro p hp
      change p ∈ HH at hp
      obtain ⟨hp, hd⟩ := mem_filter.mp hp
      change vertexOrdered p ∈ HH'
      refine mem_filter.mpr ⟨?_, vertexOrdered_lt p (fun h => hd.ne (congrArg d h))⟩
      rcases vertexOrdered_cases p with h | h
      · rwa [h]
      · rw [h]
        exact mem_product.mpr ⟨(mem_product.mp hp).2, (mem_product.mp hp).1⟩
    · intro p hp q hq he
      have hp' := (mem_filter.mp (show p ∈ HH from hp)).2
      have hq' := (mem_filter.mp (show q ∈ HH from hq)).2
      simpa only [degreeOrdered_vertexOrdered d p hp', degreeOrdered_vertexOrdered d q hq']
        using congrArg (degreeOrdered d) he
  have hsubset :
      (univ.filter fun p : V × V => d p.1 < d p.2 ∧ b p.2 < b p.1) ⊆
        (positiveTwos d b ×ˢ hubs d) ∪ HH := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    have hpos := (hs.nonnegative p.2).trans_lt hp.2
    have hnotleaf : d p.1 ≠ 1 := fun hl => hpos.ne' (hs.leaf_zero _ hl)
    have hh1 := hd p.1
    have hh2 : 3 ≤ d p.2 := by omega
    simp only [HH, mem_union, mem_filter, mem_product, mem_positiveTwos, mem_hubs]
    by_cases ht : d p.1 = 2
    · exact Or.inl ⟨⟨ht, hpos⟩, hh2⟩
    · exact Or.inr ⟨⟨by omega, hh2⟩, hp.1⟩
  rw [discordant_degree_ordered, ← Nat.choose_two_right]
  calc
    _ ≤ ((positiveTwos d b ×ˢ hubs d) ∪ HH).card := card_le_card hsubset
    _ ≤ (positiveTwos d b ×ˢ hubs d).card + HH.card := card_union_le _ _
    _ ≤ (positiveTwos d b).card * (hubs d).card + (hubs d).card.choose 2 := by
      rw [card_product, ← card_product_filter_lt (s := hubs d)]
      exact Nat.add_le_add_left hHH _

end
end MostafaLeaf
