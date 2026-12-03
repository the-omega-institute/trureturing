/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9ExposedFibreEdgeCapacity
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: The parity size and exposed hole count bound the free edges of a five-axis fibre. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FiveAxisExcessCycles

/-! Free-edge caps for a five-axis parity fibre facing the other component. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

open Finset
open BalancedCriticalSpectrum (Q flip)
open BalancedCubeComponentBoundary (directions)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (freeEdges restrictToFibre sameFibre)
open Q9MinimumDistanceOperator (minimumDisplacements)
open private freeEdges_le_degree_sum flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private even even_bounds wordPoint wordPoint_injOn wordPoint_surj wordPoint_sameFibre
  wordPoint_mem_even from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FiveAxisExcessCycles

open Classical in
private theorem five_axis_parity_fibre_card (e : Fin 5 ↪ Fin 9) (z : Q 9) (b : Bool) :
    ((restrictToFibre univ (univ.map e) z).filter (fun x => parity x = b)).card = 16 := by
  let base := if parity z = b then z else flip z (e 0)
  have hpar : parity base = b := by
    cases hz : parity z <;> cases b <;> simp [base, hz, parity_flip]
  have hbase : sameFibre (univ.map e) z base := by
    by_cases h : parity z = b
    · simp [base, h, sameFibre]
    · have h0 : e 0 ∈ univ.map e := mem_map.mpr ⟨0, mem_univ _, rfl⟩
      simpa only [base, if_neg h] using (flip_same_fibre (z := z) h0)
  have heven : even.toFinset.card = 16 := by decide
  rw [← heven]
  symm
  refine card_bij (fun w _ => wordPoint e base w) ?_ ?_ ?_
  · intro w hw
    have hw' := List.mem_toFinset.mp hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun k hk =>
      (wordPoint_sameFibre e base w hk).trans (hbase k hk)⟩,
      ((wordPoint_mem_even e base (even_bounds w hw')).mp hw').trans hpar⟩
  · intro w hw v hv he
    exact wordPoint_injOn e base (even_bounds w (List.mem_toFinset.mp hw))
      (even_bounds v (List.mem_toFinset.mp hv)) he
  · intro x hx
    obtain ⟨hxF, hxB⟩ := mem_filter.mp hx
    have hxbase (k : Fin 9) (hk : k ∉ univ.map e) : x k = base k :=
      ((mem_filter.mp hxF).2 k hk).trans (hbase k hk).symm
    obtain ⟨w, hw, rfl⟩ := wordPoint_surj e base x hxbase
    exact ⟨w, List.mem_toFinset.mpr ((wordPoint_mem_even e base hw).mpr
      (hxB.trans hpar.symm)), rfl⟩

open private few_holes_bound_with_missing_centres from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity

open Classical in
/-- The exact hole count in the parity fibre facing the other component
gives both the linear edge bound and the sharper caps at two and five holes. -/
theorem adjacent_fibre_exposed_edge_capacity {C D : Finset (Q 9)} (b : Bool) {x : Q 9}
    (hx : x ∈ C) (hp : parity x = b)
    (hsep : ∀ u ∈ C, ∀ v ∈ D, 2 ≤ hammingDist u v)
    (e : Fin 5 ↪ Fin 9) {i j k : Fin 9}
    (hi : i ∉ univ.map e) (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hbal : BalancedCriticalSpectrum.IsBalanced D)
    (hdeg : ∀ v ∈ D, (directions D v).card ≤ 3) :
    let y := flip x i
    let A := univ.map e
    let L := (restrictToFibre D A y).filter (fun v => parity v = b)
    let H := (restrictToFibre univ A y).filter (fun v => parity v = b ∧ v ∉ D)
    let E := (freeEdges D L A).card
    H.card = 16 - L.card ∧ E + 6 ≤ 5 * H.card ∧
      E ≤ (if H.card = 2 then 3 else if H.card = 5 then 16
        else min (5 * H.card - 6) (3 * (16 - H.card))) := by
  intro y A L H E
  let F := (restrictToFibre univ A y).filter (fun v => parity v = b)
  have hF : F.card = 16 := five_axis_parity_fibre_card e y b
  have hL : F.filter (fun v => v ∈ D) = L := by
    ext v
    simp [F, L, restrictToFibre, and_comm, and_assoc]
  have hH : F.filter (fun v => v ∉ D) = H := by
    ext v
    simp [F, H, restrictToFibre, and_assoc]
  have hsplit := card_filter_add_card_filter_not (s := F) (fun v => v ∈ D)
  rw [hL, hH, hF] at hsplit
  have hdegree : E ≤ 3 * L.card :=
    freeEdges_le_degree_sum (fun v hv => hdeg v (mem_filter.mp (mem_filter.mp hv).1).1)
  have hgrade : E ≤ 3 * (16 - H.card) := by omega
  have hlinear : E + 6 ≤ 5 * H.card :=
    Q9PureFibreEdgeCapacity.adjacent_fibre_hole_edge_capacity
      b hx hp hsep e hi hj hk hjk hmj hmk hbal hdeg
  refine ⟨by omega, hlinear, ?_⟩
  by_cases h2 : H.card = 2
  · have hne (l : Fin 9) (hl : l ∈ A) : i ≠ l := fun he => hi (he.symm ▸ hl)
    obtain ⟨hy, hpar, hjD, hkD⟩ :=
      Q9InactiveContactFibre.adjacent_fibre_missing_centre b hx hp hsep
        (hne j hj) (hne k hk) hmj hmk
    have hmiss : 2 ≤ (A.filter (fun l => flip y l ∉ D)).card :=
      one_lt_card_iff.mpr ⟨j, k, mem_filter.mpr ⟨hj, hjD⟩, mem_filter.mpr ⟨hk, hkD⟩, hjk⟩
    have hb := few_holes_bound_with_missing_centres D A (by simp [A]) y b hdeg {y}
      (by simpa using hy) (by simpa using
        (And.intro (show sameFibre A y y from fun _ _ => rfl) (And.intro hpar hmiss)))
      (show H.card ≤ 3 by omega)
    change E + 3 * ({y} : Finset (Q 9)).card ≤ 6 * (H.card - 1) at hb
    simp only [card_singleton, mul_one] at hb
    simp only [if_pos h2]
    omega
  by_cases h5 : H.card = 5
  · have hb := Q9FiveAxisExcessCycles.adjacent_fibre_four_five_hole_capacity
      b hx hp hsep e hi hj hk hjk hmj hmk hbal hdeg (Or.inr h5)
    simpa only [if_neg h2, if_pos h5] using hb.2 h5
  rw [if_neg h2, if_neg h5]
  exact le_min (by omega) hgrade

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
