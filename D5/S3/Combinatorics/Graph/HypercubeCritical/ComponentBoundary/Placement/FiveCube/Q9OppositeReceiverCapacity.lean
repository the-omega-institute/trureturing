/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9OppositeReceiverCapacity
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Separation excludes opposite-parity slots by free stars and transverse matchings. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9TransverseEdgeProfile
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

/-! Chosen vertices on either endpoint exclude opposite slots of the other
component by the free and transverse coordinate actions. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OppositeReceiverCapacity

open Finset
open HuangThreeColumnIntegrality (neighbors common_neighbors_card_le_two)
open CoordinateHalves.BinaryCubeKernelSupport (cubeFinsetEquiv cubeFinsetEquiv_flip)
open BalancedCriticalSpectrum (Q flip)
open BalancedCubeComponentBoundary (flip_injective)
open Q9FibreTransverseDegree (parityBank)
open Q9TransverseEdgeProfile (bank bank_eq_parityBank mem_bank flip_mem_bank)
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

open Classical in
/-- Along a transverse matching, a chosen vertex of one component and its
opposite-parity neighbour in the other component cannot both be selected. -/
theorem transverse_disjoint_capacity (C D : Finset (Q 9)) (g : Fin 4 ↪ Fin 9)
    (e : Fin 5 ↪ Fin 9) (hcover : ∀ l, l ∉ univ.map e ↔ ∃ a, g a = l)
    (b : Bool) (p : Q 4) (i : Fin 4)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y) :
    (bank C g b p).card + (bank D g (!b) (flip p i)).card ≤ 16 := by
  let q := flip p i
  let H := bank univ g (!b) q
  let X := (bank C g b p).image (fun x => flip x (g i))
  let Y := bank D g (!b) q
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) q
  have hH : H.card = 16 := by
    change (bank univ g (!b) q).card = 16
    rw [bank_eq_parityBank univ g e hcover (!b) q hz]
    exact five_axis_parity_fibre_card e z (!b)
  have hX : X ⊆ H := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨_, hpar, hproj⟩ := mem_bank.mp hx
    exact flip_mem_bank (mem_bank.mpr ⟨mem_univ x, hpar, hproj⟩) (mem_univ _)
  have hY : Y ⊆ H := fun y hy =>
    mem_bank.mpr ⟨mem_univ y, (mem_bank.mp hy).2⟩
  have hDis : Disjoint X Y := disjoint_left.mpr fun y hy hy' => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have h := hsep x (mem_bank.mp hx).1 _ (mem_bank.mp hy').1
    rw [BalancedCriticalSpectrum.flip_adj] at h
    omega
  have hFlip : Function.Involutive (fun x : Q 9 => flip x (g i)) :=
    fun x => BalancedCriticalSpectrum.flip_flip x (g i)
  have hsize := card_le_card (union_subset hX hY)
  rw [card_union_of_disjoint hDis, hH, card_image_of_injective _ hFlip.injective] at hsize
  exact hsize

open Classical in
/-- One chosen point excludes its five free neighbours from the opposite
parity bank of the other component in the same fibre. -/
theorem free_star_opposite_capacity (C D : Finset (Q 9)) (g : Fin 4 ↪ Fin 9)
    (e : Fin 5 ↪ Fin 9) (hcover : ∀ l, l ∉ univ.map e ↔ ∃ a, g a = l)
    (b : Bool) (q : Q 4) (hx : (bank C g b q).Nonempty)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y) :
    (bank D g (!b) q).card ≤ 11 := by
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) q
  rw [bank_eq_parityBank C g e hcover b q hz] at hx
  rw [bank_eq_parityBank D g e hcover (!b) q hz]
  obtain ⟨x, hxi⟩ := hx
  obtain ⟨hxc, hxf, hxp⟩ := mem_parityBank.mp hxi
  let A := univ.map e
  let H := parityBank univ A z (!b)
  let N := A.image (flip x)
  have hH : H.card = 16 := five_axis_parity_fibre_card e z (!b)
  have hN : N.card = 5 := by
    rw [show N = A.image (flip x) from rfl, card_image_of_injective _ (flip_injective x)]
    simp [A]
  have hNH : N ⊆ H := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    exact mem_parityBank.mpr ⟨mem_univ _, fun l hl =>
      (flip_same_fibre ha l hl).trans (hxf l hl), by rw [parity_flip, hxp]⟩
  have hsub : parityBank D A z (!b) ⊆ H \ N := by
    intro y hy
    obtain ⟨hyd, hyf, hyp⟩ := mem_parityBank.mp hy
    refine mem_sdiff.mpr ⟨mem_parityBank.mpr ⟨mem_univ _, hyf, hyp⟩, ?_⟩
    rintro hyN
    obtain ⟨a, _, rfl⟩ := mem_image.mp hyN
    have h := hsep x hxc _ hyd
    rw [BalancedCriticalSpectrum.flip_adj] at h
    omega
  have hcap := card_le_card hsub
  rw [card_sdiff_of_subset hNH, hH, hN] at hcap
  exact hcap

open Classical in
/-- Two chosen free stars exclude eight foreign opposite positions, and
three exclude at least nine, even when their pairwise intersections overlap. -/
theorem free_stars_opposite_capacity (C D : Finset (Q 9)) (g : Fin 4 ↪ Fin 9)
    (e : Fin 5 ↪ Fin 9) (hcover : ∀ i, i ∉ univ.map e ↔ ∃ a, g a = i)
    (b : Bool) (p : Q 4)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y) :
    (2 ≤ (bank C g b p).card → (bank D g (!b) p).card ≤ 8) ∧
    (3 ≤ (bank C g b p).card → (bank D g (!b) p).card ≤ 7) := by
  let A := univ.map e
  let X := bank C g b p
  let Y := bank D g (!b) p
  let H := bank univ g (!b) p
  let N (x : Q 9) := A.image (flip x)
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
  have hH : H.card = 16 := by
    change (bank univ g (!b) p).card = 16
    rw [bank_eq_parityBank univ g e hcover (!b) p hz]
    exact five_axis_parity_fibre_card e z (!b)
  have hY : Y ⊆ H := fun y hy => mem_bank.mpr ⟨mem_univ _, (mem_bank.mp hy).2⟩
  have hN (x) : (N x).card = 5 := by
    rw [show N x = A.image (flip x) from rfl, card_image_of_injective _ (flip_injective x)]
    simp [A]
  have havoid {x} (hx : x ∈ X) : N x ⊆ H \ Y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    obtain ⟨hxC, hpar, hproj⟩ := mem_bank.mp hx
    refine mem_sdiff.mpr ⟨mem_bank.mpr ⟨mem_univ _, by rw [parity_flip, hpar], ?_⟩, ?_⟩
    · funext a
      exact (flip_same_fibre hi (g a) ((hcover _).mpr ⟨a, rfl⟩)).trans (congrFun hproj a)
    · intro hyD
      have hh := hsep x hxC _ (mem_bank.mp hyD).1
      rw [BalancedCriticalSpectrum.flip_adj] at hh
      omega
  have hinter {x y : Q 9} (hxy : x ≠ y) : (N x ∩ N y).card ≤ 2 := by
    let enc := cubeFinsetEquiv 9
    have hmem {u v} (hv : v ∈ N u) : enc v ∈ neighbors (enc u) := by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨i, mem_univ _, (cubeFinsetEquiv_flip u i).symm⟩
    have hsub : (N x ∩ N y).map enc.toEmbedding ⊆ neighbors (enc x) ∩ neighbors (enc y) := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
      exact mem_inter.mpr ⟨hmem (mem_inter.mp hw).1, hmem (mem_inter.mp hw).2⟩
    simpa only [card_map] using (card_le_card hsub).trans
      (common_neighbors_card_le_two (enc.injective.ne hxy))
  have hpair {x y : Q 9} (hxy : x ≠ y) : 8 ≤ (N x ∪ N y).card := by
    have heq := card_union_add_card_inter (N x) (N y)
    have h := hinter hxy
    rw [hN, hN] at heq
    omega
  have hdiff : (H \ Y).card = 16 - Y.card := by rw [card_sdiff_of_subset hY, hH]
  have hY16 := card_le_card hY
  rw [hH] at hY16
  constructor
  · intro h
    change 2 ≤ X.card at h
    change Y.card ≤ 8
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < X.card by omega)
    have hc := (hpair hxy).trans (card_le_card (union_subset (havoid hx) (havoid hy)))
    rw [hdiff] at hc
    omega
  · intro h
    change 3 ≤ X.card at h
    change Y.card ≤ 7
    obtain ⟨x, hx, y, hy, w, hw, hxy, hxw, hyw⟩ :=
      two_lt_card.mp (show 2 < X.card by omega)
    have hBound : ((N x ∪ N y) ∩ N w).card ≤ 4 := by
      rw [union_inter_distrib_right]
      exact (card_union_le _ _).trans (by
        have h₁ := hinter hxw
        have h₂ := hinter hyw
        omega)
    have heq := card_union_add_card_inter (N x ∪ N y) (N w)
    rw [hN] at heq
    have h₈ := hpair hxy
    have h₉ : 9 ≤ ((N x ∪ N y) ∪ N w).card := by omega
    have hc := h₉.trans (card_le_card (union_subset (union_subset (havoid hx) (havoid hy)) (havoid hw)))
    rw [hdiff] at hc
    omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OppositeReceiverCapacity
