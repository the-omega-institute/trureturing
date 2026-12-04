/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9TwinThreePartnerContact
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9TwinThreePartnerContact
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: Both midpoint rows of a common twin three-partner contact select the same high axis. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9DegreeThreeContactOrbit
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9CoherentExteriorFragment

/-! Two midpoint rows about a common low-pair contact must choose the same high
axis by the negative Huang square. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace OpposingStars.Q9TwinThreePartnerContact

open Finset
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q IsBalanced flip flip_adj)
open BalancedCubeComponentBoundary (directions mem_directions)
open BalancedCubeGirth (flip_comm)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9DegreeThreeContactOrbit (exterior_midpoint_directions)
open Q9CoherentExteriorFragment (no_two_neighbor_pair_at_both_corners)
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter

open Classical in
set_option maxHeartbeats 800000 in
/-- The two midpoint rows of a realized contact select the same remaining
partner. Only the two local partner bounds are needed; the whole mask family
need not be the two-subsets of one four-set. -/
theorem exterior_midpoints_choose_same_high_axis
    {C D : Finset (Q 9)} {β : Bool} {x : Q 9} {a b p q : Fin 9}
    (hsep : ∀ u ∈ C, ∀ v ∈ D, 2 ≤ hammingDist u v)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (haPart : ∀ k, ({a, k} : Finset (Fin 9)) ∈ minimumDisplacements C D β 2 →
      k ∈ ({b, p, q} : Finset (Fin 9)))
    (hbPart : ∀ k, ({b, k} : Finset (Fin 9)) ∈ minimumDisplacements C D β 2 →
      k ∈ ({a, p, q} : Finset (Fin 9)))
    (hxpar : parity x = β) (hx : x ∈ C) (hy : flip (flip x a) b ∈ D) :
    ∃ r ∈ ({p, q} : Finset (Fin 9)),
      directions D (flip x a) = {b, r} ∧ directions D (flip x b) = {a, r} := by
  classical
  have pair_eq {S : Finset (Fin 9)} {u v : Fin 9} (huv : u ≠ v)
      (hc : S.card = 2) (hu : u ∈ S) (hv : v ∈ S) : S = {u, v} := by
    have hsub : ({u, v} : Finset (Fin 9)) ⊆ S := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    exact (eq_of_subset_of_card_le hsub (by rw [hc, card_pair huv])).symm
  have outside {v : Q 9} {k : Fin 9} (hv : flip v k ∈ D) : v ∉ C := by
    intro hvC
    have hd := hsep v hvC (flip v k) hv
    have hone : hammingDist v (flip v k) = 1 := flip_adj v k
    omega
  -- A mixed selection forces the forbidden two opposite two-neighbor rows.
  have mixed {r s : Fin 9} (hbr : b ≠ r)
      (hpart : ∀ k, ({a, k} : Finset (Fin 9)) ∈ minimumDisplacements C D β 2 →
        k ∈ ({b, r, s} : Finset (Fin 9)))
      (har : flip (flip x a) r ∈ D) (hbs : flip (flip x b) s ∈ D) : False := by
    have hba : flip (flip x b) a ∈ D := flip_comm x a b ▸ hy
    obtain ⟨hsub, hc⟩ := exterior_midpoint_directions (A := {b, r, s}) card_le_three hpart
      hsep hrC hbC hxpar hx hba
    have hsnot : s ∉ directions C (flip x b) := by
      intro hs
      simpa using hsep _ ((mem_directions C _ s).mp hs) _ hbs
    have hsub' : directions C (flip x b) ⊆ ({b, r} : Finset (Fin 9)) := by
      intro k hk
      have hk' : k = b ∨ k = r ∨ k = s := by simpa using hsub hk
      rcases hk' with rfl | rfl | rfl
      · simp
      · simp
      · exact (hsnot hk).elim
    have hB : directions C (flip x b) = {b, r} :=
      eq_of_subset_of_card_le hsub' (by rw [card_pair hbr, hc])
    have hbrC : flip (flip x b) r ∈ C :=
      (mem_directions C _ r).mp (by rw [hB]; simp)
    have hra : flip (flip x r) a ∈ D := flip_comm x a r ▸ har
    have hrc := (exterior_midpoint_directions (A := {b, r, s}) card_le_three hpart
      hsep hrC hbC hxpar hx hra).2
    have hR : directions C (flip x r) = {b, r} := pair_eq hbr hrc
      ((mem_directions C _ b).mpr (flip_comm x b r ▸ hbrC))
      ((mem_directions C _ r).mpr (by simpa only [BalancedCriticalSpectrum.flip_flip] using hx))
    have hbad := no_two_neighbor_pair_at_both_corners (h := flip x b)
      hrC hbC hbr (outside hba) hB
      (by simpa only [BalancedCriticalSpectrum.flip_flip] using outside hra)
    exact hbad (by simpa only [BalancedCriticalSpectrum.flip_flip] using hR)
  let y := flip (flip x a) b
  have hyp : parity y = β := by
    simp only [y, parity_flip, Bool.not_not, hxpar]
  have hyD : y ∈ D := hy
  have hback : flip (flip y b) a ∈ C := by
    simpa only [y, BalancedCriticalSpectrum.flip_flip] using hx
  have hback' : flip (flip y a) b ∈ C := flip_comm y b a ▸ hback
  have hya : flip y a = flip x b := by
    dsimp only [y]
    rw [flip_comm (flip x a) b a, BalancedCriticalSpectrum.flip_flip]
  have hsep' : ∀ u ∈ D, ∀ v ∈ C, 2 ≤ hammingDist u v := by
    intro u hu v hv
    rw [hammingDist_comm]
    exact hsep v hv u hu
  have haPart' (k : Fin 9)
      (hk : ({a, k} : Finset (Fin 9)) ∈ minimumDisplacements D C β 2) :
      k ∈ ({b, p, q} : Finset (Fin 9)) := by
    rw [minimumDisplacements_swap_two D C β] at hk
    exact haPart k hk
  have hbPart' (k : Fin 9)
      (hk : ({b, k} : Finset (Fin 9)) ∈ minimumDisplacements D C β 2) :
      k ∈ ({a, p, q} : Finset (Fin 9)) := by
    rw [minimumDisplacements_swap_two D C β] at hk
    exact hbPart k hk
  obtain ⟨hA, hAc⟩ : directions D (flip x a) ⊆ ({b, p, q} : Finset (Fin 9)) ∧
      (directions D (flip x a)).card = 2 := by
    have hmid := exterior_midpoint_directions (A := {b, p, q}) card_le_three haPart'
      hsep' hrD hbD hyp hyD hback
    simpa only [y, BalancedCriticalSpectrum.flip_flip] using hmid
  obtain ⟨hB, hBc⟩ : directions D (flip x b) ⊆ ({a, p, q} : Finset (Fin 9)) ∧
      (directions D (flip x b)).card = 2 := by
    have hmid := exterior_midpoint_directions (A := {a, p, q}) card_le_three hbPart'
      hsep' hrD hbD hyp hyD hback'
    simpa only [hya] using hmid
  obtain ⟨r, hr, hrb⟩ := exists_mem_ne (s := directions D (flip x a)) (by rw [hAc]; decide) b
  obtain ⟨s, hs, hsa⟩ := exists_mem_ne (s := directions D (flip x b)) (by rw [hBc]; decide) a
  have hrhigh : r = p ∨ r = q := by
    simpa only [mem_insert, mem_singleton, hrb, false_or] using hA hr
  have hshigh : s = p ∨ s = q := by
    simpa only [mem_insert, mem_singleton, hsa, false_or] using hB hs
  have hrs : r = s := by
    by_contra hne
    have hpart : ∀ k, ({a, k} : Finset (Fin 9)) ∈ minimumDisplacements C D β 2 →
        k ∈ ({b, r, s} : Finset (Fin 9)) := by
      rcases hrhigh with rfl | rfl <;> rcases hshigh with rfl | rfl
      · exact (hne rfl).elim
      · exact haPart
      · intro k hk
        simpa only [Finset.pair_comm] using haPart k hk
      · exact (hne rfl).elim
    exact mixed (Ne.symm hrb) hpart
      ((mem_directions D _ r).mp hr) ((mem_directions D _ s).mp hs)
  subst s
  refine ⟨r, by simpa only [mem_insert, mem_singleton] using hrhigh, ?_, ?_⟩
  · exact pair_eq (Ne.symm hrb) hAc ((mem_directions D _ b).mpr hy) hr
  · exact pair_eq (Ne.symm hsa) hBc
      ((mem_directions D _ a).mpr (flip_comm x a b ▸ hy)) hs

end OpposingStars.Q9TwinThreePartnerContact
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
