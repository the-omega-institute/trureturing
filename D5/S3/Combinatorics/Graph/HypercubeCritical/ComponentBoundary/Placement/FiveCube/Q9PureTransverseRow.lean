/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9PureTransverseRow
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An empty chosen bank couples its two nonempty transverse neighbours. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9DescendingEdgeParity

/-! Pure transverse rows couple adjacent chosen-parity banks. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.PureTransverseRow

open Finset
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (directions mem_directions)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private flip_parity balanced_neighbour_parity indicator from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9DescendingEdgeParity

open Classical in
theorem card_directions_ne_one {D : Finset (Q 9)}
    (hr : ((D5.S3.Combinatorics.Graph.Hypercube.hypercube 9).induce
      (D : Set (Q 9))).IsRegularOfDegree 3)
    (hb : BalancedCriticalSpectrum.IsBalanced D)
    (hdeg : ∀ x ∈ D, (directions D x).card = 3) (x : Q 9) :
    (directions D x).card ≠ 1 := by
  intro h1
  by_cases hx : x ∈ D
  · have h3 := hdeg x hx
    omega
  · have h := balanced_neighbour_parity hr hb x
    rw [h1] at h
    simp [indicator, hx] at h

open Classical in
/-- A pure row cannot have one mixed neighbour. If it has two, the chosen
banks coincide after transport along the two coordinate flips. -/
theorem empty_bank_row_coupling {D : Finset (Q 9)} {b : Bool} (g : Fin 4 ↪ Fin 9)
    (project : Q 9 → Q 4)
    (htrans : ∀ x i, project (flip x (g i)) = flip (project x) i)
    (hfree : ∀ x j, j ∉ univ.map g → project (flip x j) = project x)
    (hno : ∀ x, (directions D x).card ≠ 1) (p : Q 4) :
    let bank (q : Q 4) :=
      (D.filter (fun x => cubeParity x = b)).filter (fun x => project x = q)
    let R := univ.filter (fun i : Fin 4 => (bank (flip p i)).Nonempty)
    bank p = ∅ → R.card ≠ 1 ∧
      ∀ i j, i ≠ j → R = {i, j} →
        (bank (flip p i)).image (fun x => flip x (g i)) =
        (bank (flip p j)).image (fun x => flip x (g j)) := by
  intro bank R hzero
  have hbank (q : Q 4) (y : Q 9) :
      y ∈ bank q ↔ y ∈ D ∧ cubeParity y = b ∧ project y = q := by
    simp [bank, and_assoc]
  have transport (i : Fin 4) (x : Q 9) :
      x ∈ (bank (flip p i)).image (fun y => flip y (g i)) ↔
        cubeParity x = !b ∧ project x = p ∧ g i ∈ directions D x := by
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hyD, hyb, hyp⟩ := (hbank _ _).mp hy
      exact ⟨by simp [flip_parity, hyb], by rw [htrans, hyp, BalancedCriticalSpectrum.flip_flip],
        (mem_directions D _ _).mpr (by simpa only [BalancedCriticalSpectrum.flip_flip] using hyD)⟩
    · rintro ⟨hx, hp, hi⟩
      apply mem_image.mpr
      refine ⟨flip x (g i), (hbank _ _).mpr ⟨(mem_directions D x (g i)).mp hi,
        by simp [flip_parity, hx], by simp [htrans, hp]⟩, BalancedCriticalSpectrum.flip_flip x (g i)⟩
  have hsub (x : Q 9) (hx : cubeParity x = !b) (hp : project x = p) :
      directions D x ⊆ R.map g := by
    intro j hj
    have hyD := (mem_directions D x j).mp hj
    have hyb : cubeParity (flip x j) = b := by simp [flip_parity, hx]
    by_cases hgj : j ∈ univ.map g
    · obtain ⟨i, _, rfl⟩ := mem_map.mp hgj
      refine mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, flip x (g i), ?_⟩, rfl⟩
      exact (hbank _ _).mpr ⟨hyD, hyb, by rw [htrans, hp]⟩
    · have hmem := (hbank p _).mpr ⟨hyD, hyb, (hfree x j hgj).trans hp⟩
      exact (show False from by simpa [hzero] using hmem).elim
  constructor
  · intro hR
    obtain ⟨i, hi⟩ := card_eq_one.mp hR
    have hiR : i ∈ R := by simp [hi]
    obtain ⟨y, hy⟩ := (mem_filter.mp hiR).2
    let x := flip y (g i)
    have hx := (transport i x).mp (mem_image_of_mem _ hy)
    have hcard := card_le_card (hsub x hx.1 hx.2.1)
    rw [card_map, hR] at hcard
    exact hno x (by have := card_pos.mpr ⟨_, hx.2.2⟩; omega)
  · have coupled (i j : Fin 4) (hR : R = {i, j})
        {x : Q 9} (hx : cubeParity x = !b) (hp : project x = p)
        (hi : g i ∈ directions D x) : g j ∈ directions D x := by
      by_contra hj
      have hs := hsub x hx hp
      rw [hR] at hs
      have hsingle : directions D x = {g i} := by
        ext l
        constructor
        · intro hl
          obtain ⟨k, hk, he⟩ := mem_map.mp (hs hl)
          rcases mem_insert.mp hk with rfl | hk
          · exact mem_singleton.mpr he.symm
          · obtain rfl := mem_singleton.mp hk
            exact (hj (he.symm ▸ hl)).elim
        · intro hl
          obtain rfl := mem_singleton.mp hl
          exact hi
      exact hno x (by simp [hsingle])
    intro i j _ hR
    ext x
    rw [transport, transport]
    constructor
    · rintro ⟨hx, hp, hi⟩
      exact ⟨hx, hp, coupled i j hR hx hp hi⟩
    · rintro ⟨hx, hp, hj⟩
      exact ⟨hx, hp, coupled j i (hR.trans (pair_comm i j)) hx hp hj⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.PureTransverseRow
