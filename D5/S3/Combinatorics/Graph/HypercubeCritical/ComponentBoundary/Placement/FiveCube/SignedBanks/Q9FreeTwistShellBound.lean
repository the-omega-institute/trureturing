import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FreeTwistSingleton
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FiveAxisFibreCapacity

/-! One free flip sends a distance-four support into the distance-three and
distance-five layers, whose combined cardinality is eleven. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9FreeTwistShellBound

open Finset
open BalancedCriticalSpectrum (Q flip_adj)
open Q9ModThreeTransverseCompression (freeTwist freeTwist_support_card_of_singleton)
open private freeAction_apply freeSignAction_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression

local notation "flip" => BalancedCriticalSpectrum.flip
local notation "𝔽₃" => ZMod 3

private theorem flip_of_distance_four : ∀ (x y : Q 5) (i : Fin 5),
    hammingDist x (flip y i) = 4 → hammingDist x y = 3 ∨ hammingDist x y = 5 := by
  decide +kernel

private theorem outer_layers_card : ∀ x : Q 5,
    (univ.filter fun y => hammingDist x y = 3 ∨ hammingDist x y = 5).card = 11 := by
  decide +kernel

private theorem exists_flip_of_nonzero {f : Q 5 → 𝔽₃} {y : Q 5}
    (hy : freeTwist f y ≠ 0) : ∃ i : Fin 5, f (flip y i) ≠ 0 := by
  by_contra! h
  apply hy
  rw [freeTwist, Module.End.mul_apply, freeAction_apply]
  simp only [freeSignAction_apply, h, mul_zero, sum_const_zero]

private theorem pair_distance_of_shell : ∀ (x u v : Q 5),
    u ≠ v → hammingDist x u = 4 → hammingDist x v = 4 → hammingDist u v = 2 := by
  decide +kernel

private theorem pair_neighbourhood_card : ∀ (u v : Q 5), hammingDist u v = 2 →
    (univ.filter fun z => hammingDist z u = 1 ∨ hammingDist z v = 1).card = 8 := by
  decide +kernel

private theorem card_freeTwist_le_eight {f : Q 5 → 𝔽₃} (x : Q 5)
    (hf : ∀ y, f y ≠ 0 → hammingDist x y = 4)
    (hcard : (univ.filter fun y => f y ≠ 0).card = 2) :
    (univ.filter fun y => freeTwist f y ≠ 0).card ≤ 8 := by
  obtain ⟨u, v, huv, he⟩ := card_eq_two.mp hcard
  have hf' (y : Q 5) : f y ≠ 0 ↔ y = u ∨ y = v := by
    have hmem : y ∈ (univ.filter fun y => f y ≠ 0) ↔ f y ≠ 0 := by simp
    rw [he, mem_insert, mem_singleton] at hmem
    exact hmem.symm
  have hd := pair_distance_of_shell x u v huv
    (hf u ((hf' u).mpr (Or.inl rfl))) (hf v ((hf' v).mpr (Or.inr rfl)))
  have hsub : (univ.filter fun y => freeTwist f y ≠ 0) ⊆
      univ.filter (fun y => hammingDist y u = 1 ∨ hammingDist y v = 1) := by
    intro y hy
    obtain ⟨i, hi⟩ := exists_flip_of_nonzero (mem_filter.mp hy).2
    have ha := flip_adj y i
    rcases (hf' (flip y i)).mp hi with heq | heq
    · exact mem_filter.mpr ⟨mem_univ _, Or.inl (heq ▸ ha)⟩
    · exact mem_filter.mpr ⟨mem_univ _, Or.inr (heq ▸ ha)⟩
  exact (card_le_card hsub).trans_eq (pair_neighbourhood_card u v hd)

/-- If the nonzero sites lie on a distance-four shell, the free twist has
at most eleven nonzero sites. -/
theorem card_freeTwist_le_eleven {f : Q 5 → 𝔽₃} (x : Q 5)
    (hf : ∀ y, f y ≠ 0 → hammingDist x y = 4) :
    (univ.filter fun y => freeTwist f y ≠ 0).card ≤ 11 := by
  have hsub : (univ.filter fun y => freeTwist f y ≠ 0) ⊆
      univ.filter (fun y => hammingDist x y = 3 ∨ hammingDist x y = 5) := by
    intro y hy
    obtain ⟨i, hi⟩ := exists_flip_of_nonzero (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _, flip_of_distance_four x y i (hf _ hi)⟩
  exact (card_le_card hsub).trans_eq (outer_layers_card x)

/-- Opposing nonempty distance-four supports occupy at most six sites together.
After the signed free twist they occupy at most sixteen. -/
theorem joint_free_capacity {f g : Q 5 → 𝔽₃}
    (hf : (univ.filter fun u => f u ≠ 0).Nonempty)
    (hg : (univ.filter fun u => g u ≠ 0).Nonempty)
    (hcross : ∀ u v, f u ≠ 0 → g v ≠ 0 → hammingDist u v = 4) :
    (univ.filter fun u => f u ≠ 0).card + (univ.filter fun u => g u ≠ 0).card ≤ 6 ∧
      (univ.filter fun u => freeTwist f u ≠ 0).card +
        (univ.filter fun u => freeTwist g u ≠ 0).card ≤ 16 := by
  let F := univ.filter fun u => f u ≠ 0
  let G := univ.filter fun u => g u ≠ 0
  have hcard := Q9FiveAxisFibreCapacity.cross_distance_four_card_bound F G hf hg
    (fun u hu v hv => hcross u v (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  refine ⟨hcard.2.2.1, ?_⟩
  have hpF : 0 < F.card := card_pos.mpr hf
  have hpG : 0 < G.card := card_pos.mpr hg
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  have hF (w : Q 5) (hw : f w ≠ 0) : hammingDist v w = 4 := by
    rw [hammingDist_comm]
    exact hcross w v hw (mem_filter.mp hv).2
  have hG (w : Q 5) (hw : g w ≠ 0) : hammingDist u w = 4 :=
    hcross u w (mem_filter.mp hu).2 hw
  by_cases h₁ : F.card = 1
  · obtain ⟨x, hx⟩ := card_eq_one.mp h₁
    have := freeTwist_support_card_of_singleton (f := f) hx
    have := card_freeTwist_le_eleven u hG
    omega
  by_cases h₂ : G.card = 1
  · obtain ⟨x, hx⟩ := card_eq_one.mp h₂
    have := freeTwist_support_card_of_singleton (f := g) hx
    have := card_freeTwist_le_eleven v hF
    omega
  have htwoF : F.card = 2 :=
    le_antisymm (hcard.2.2.2.2 (by omega)) (by omega)
  have htwoG : G.card = 2 :=
    le_antisymm (hcard.2.2.2.1 (by omega)) (by omega)
  exact Nat.add_le_add (card_freeTwist_le_eight v hF htwoF)
    (card_freeTwist_le_eight u hG htwoG)

#print axioms joint_free_capacity

end Q9FreeTwistShellBound
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
