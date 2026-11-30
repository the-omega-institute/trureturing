/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9SeparatedParityBanks
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two nonempty separated parity banks have at most twelve slots in total. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9TransverseEdgeProfile

/-! Closed stars bound the two separated banks in the parity quotient. -/

set_option autoImplicit false

namespace Q9SeparatedParityBanks

open Finset
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MonochromaticProfiles
  (Mask maskFlip cubeMask)

private def closed (p : Mask) : Finset Mask :=
  insert p (univ.image (maskFlip p))

private theorem closed_card : ∀ p : Mask, (closed p).card = 5 := by decide

private theorem closed_pair : ∀ p q : Mask, p ≠ q →
    8 ≤ (closed p ∪ closed q).card := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
-- The finite kernel check ranges over three four-bit masks.
private theorem closed_triple : ∀ p q r : Mask, p ≠ q → p ≠ r → q ≠ r →
    10 ≤ (closed p ∪ closed q ∪ closed r).card := by decide +kernel

private theorem closed_symmetric : ∀ p q : Mask, q ∈ closed p → p ∈ closed q := by decide

private theorem outside_closed_bounds (A B : Finset Mask)
    (h : ∀ p ∈ A, Disjoint (closed p) B) (hA : A.Nonempty) :
    B.card ≤ 11 ∧ (2 ≤ A.card → B.card ≤ 8) ∧ (3 ≤ A.card → B.card ≤ 6) := by
  have hsub (p : Mask) (hp : p ∈ A) : closed p ⊆ univ \ B := by
    intro q hq
    exact mem_sdiff.mpr ⟨mem_univ _, fun hqb => disjoint_left.mp (h p hp) hq hqb⟩
  have hdiff : (univ \ B).card = 16 - B.card := by
    rw [card_sdiff_of_subset (subset_univ B), card_univ]
    rfl
  constructor
  · obtain ⟨p, hp⟩ := hA
    have hc := card_le_card (hsub p hp)
    rw [closed_card, hdiff] at hc
    omega
  constructor
  · intro h2
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (show 1 < A.card by omega)
    have hc := (closed_pair p q hpq).trans (card_le_card (union_subset (hsub p hp) (hsub q hq)))
    rw [hdiff] at hc
    omega
  · intro h3
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.mp (show 2 < A.card by omega)
    have hc := (closed_triple p q r hpq hpr hqr).trans
      (card_le_card (union_subset (union_subset (hsub p hp) (hsub q hq)) (hsub r hr)))
    rw [hdiff] at hc
    omega

/-- Two nonempty four-cube sets with no common site or adjacent pair
jointly occupy at most twelve sites. -/
theorem separated_banks_card_add_le_twelve (A B : Finset Mask)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ p ∈ A, Disjoint (closed p) B) : A.card + B.card ≤ 12 := by
  have h' : ∀ q ∈ B, Disjoint (closed q) A := by
    intro q hq
    refine disjoint_left.mpr (fun p hp hpa => ?_)
    exact disjoint_left.mp (h p hpa) (closed_symmetric q p hp) hq
  obtain ⟨b11, b8, b6⟩ := outside_closed_bounds A B h hA
  obtain ⟨a11, a8, a6⟩ := outside_closed_bounds B A h' hB
  omega

open D5.S3.Combinatorics.Graph.HypercubeCritical
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open BalancedCriticalSpectrum (Q)
open Q9IsotropicHuang (parity)
open Q9TransverseEdgeProfile (bank mem_bank)
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private hammingDist_free_of_same_pattern from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
open private even_diff_of_parity_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.HuangUnitSupportGap
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

set_option maxRecDepth 8000 in
private theorem drop_head_le : ∀ u v : Q 5,
    hammingDist u v ≤ hammingDist (u ∘ (Fin.succ : Fin 4 → Fin 5))
      (v ∘ (Fin.succ : Fin 4 → Fin 5)) + 1 := by decide +kernel

private theorem closed_distance {p q : Mask} (hp : q ∈ closed p) :
    hammingDist (cubeMask p) (cubeMask q) ≤ 1 := by
  rcases mem_insert.mp hp with rfl | hp
  · simp
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    rw [decode_flip, BalancedCriticalSpectrum.flip_adj]

open Classical in
/-- In a five-axis fibre separated opposite parity banks jointly occupy at
most twelve positions when both banks are nonempty. -/
theorem fibre_chosen_foreign_add_le_twelve {C D : Finset (Q 9)}
    (b : Bool) (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9) (p : Q 4)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hC : (bank C g b p).Nonempty) (hD : (bank D g (!b) p).Nonempty) :
    (bank C g b p).card + (bank D g (!b) p).card ≤ 12 := by
  let proj (x : Q 9) : Mask := cubeMask.symm ((x ∘ e) ∘ Fin.succ)
  have hdist {X Y : Finset (Q 9)} {s t : Bool} {x y : Q 9}
      (hx : x ∈ bank X g s p) (hy : y ∈ bank Y g t p) :
      hammingDist x y ≤ hammingDist (cubeMask (proj x)) (cubeMask (proj y)) + 1 := by
    rw [hammingDist_free_of_same_pattern g e hcover
      ((mem_bank.mp hx).2.2.trans (mem_bank.mp hy).2.2.symm)]
    simpa [proj] using drop_head_le (x ∘ e) (y ∘ e)
  have hinj (X : Finset (Q 9)) (t : Bool) : Set.InjOn proj ↑(bank X g t p) := by
    intro x hx y hy heq
    have hd := hdist hx hy
    rw [heq, hammingDist_self] at hd
    have hp : parity x = parity y := (mem_bank.mp hx).2.1.trans (mem_bank.mp hy).2.1.symm
    have hev := even_diff_of_parity_eq x y hp
    change Even (hammingDist x y) at hev
    obtain ⟨k, hk⟩ := hev
    apply hammingDist_eq_zero.mp
    omega
  have hcross : ∀ u ∈ (bank C g b p).image proj,
      Disjoint (closed u) ((bank D g (!b) p).image proj) := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    refine disjoint_left.mpr fun v hv hD' => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hD'
    have hsmall := hdist hx hy
    have hcl := closed_distance hv
    have hfar := hsep x (mem_bank.mp hx).1 y (mem_bank.mp hy).1
    have hxy : x ≠ y := by
      intro he
      rw [he, hammingDist_self] at hfar
      omega
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    have hp : parity (BalancedCriticalSpectrum.flip x i) = parity y := by
      rw [parity_flip, (mem_bank.mp hx).2.1, (mem_bank.mp hy).2.1]
    have hev := even_diff_of_parity_eq _ _ hp
    change Even (hammingDist (BalancedCriticalSpectrum.flip x i) y) at hev
    obtain ⟨k, hk⟩ := hev
    have hflip := CubicContactDistance.hamming_flip_of_ne hi
    omega
  have h := separated_banks_card_add_le_twelve ((bank C g b p).image proj)
    ((bank D g (!b) p).image proj) (hC.image _) (hD.image _) hcross
  rw [card_image_of_injOn (hinj C b), card_image_of_injOn (hinj D (!b))] at h
  exact h

open Classical in
/-- A foreign opposite point costs one extra unit in the joint capacity of an
exposed pure fibre. -/
theorem exposed_joint_add_foreign_le_twenty_nine {C D : Finset (Q 9)}
    (b : Bool) (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9) (p : Q 4)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hC : (bank C g b p).Nonempty)
    (hTotal : (bank C g b p).card + (bank C g (!b) p).card +
      (bank D g (!b) p).card ≤ 17)
    (hJoint : 2 * (bank C g b p).card + (bank C g (!b) p).card +
      (bank D g (!b) p).card ≤ 29) :
    2 * (bank C g b p).card + (bank C g (!b) p).card +
      2 * (bank D g (!b) p).card ≤ 29 := by
  by_cases hD : (bank D g (!b) p).Nonempty
  · have h := fibre_chosen_foreign_add_le_twelve b g e p hcover hsep hC hD
    omega
  · have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hD)
    omega

#print axioms fibre_chosen_foreign_add_le_twelve
#print axioms exposed_joint_add_foreign_le_twenty_nine

end Q9SeparatedParityBanks
