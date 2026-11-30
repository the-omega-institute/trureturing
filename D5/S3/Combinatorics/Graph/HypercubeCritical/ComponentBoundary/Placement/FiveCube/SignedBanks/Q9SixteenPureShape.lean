/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9SixteenPureShape
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The normalized geometry of a fully pure layout lies in one of six transverse colour orbits. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureOrbitCover

/-! Every fully pure candidate lies in one of the six modularly feasible
transverse colour orbits. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixteenPureShape

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9ChosenBankTransport (chosenSupport incoming incoming_card_ne_one)
open Q9ModThreeRowCovariance (RowSupported rowSupported_chosenSupport rowSupported_map_iff)
open Q9SixteenPureModularRepresentatives (remaining mem_remaining)
open Q9SixteenPureOrbitCover (NoUniqueCut exists_representative)
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

local notation "flip" => BalancedCriticalSpectrum.flip

open Classical in
private theorem no_unique_cut {R B : Finset (Q 9)} {top : Bool} {S : Finset Mask}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced R)
    (hs : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3) (hd : IsBalanced B)
    (hR : chosenSupport R top = S.map cubeMask.toEmbedding)
    (hB : chosenSupport B top = (univ \ S).map cubeMask.toEmbedding) : NoUniqueCut S := by
  intro p _
  by_cases hp : p ∈ S
  · have ha : cubeMask p ∉ chosenSupport B top := by rw [hB]; simp [hp]
    have heq :
        ((univ : Finset (Fin 4)).filter fun i => (maskFlip p i ∈ S) ≠ (p ∈ S)) =
          incoming (chosenSupport B top) (cubeMask p) := by
      ext i
      rw [hB]
      simp [hp, incoming, ← decode_flip]
    rw [heq]
    exact incoming_card_ne_one hs hd ha
  · have ha : cubeMask p ∉ chosenSupport R top := by rw [hR]; simpa
    have heq :
        ((univ : Finset (Fin 4)).filter fun i => (maskFlip p i ∈ S) ≠ (p ∈ S)) =
          incoming (chosenSupport R top) (cubeMask p) := by
      ext i
      rw [hR]
      simp [hp, incoming, ← decode_flip]
    rw [heq]
    exact incoming_card_ne_one hr hb ha

private theorem map_compl (E : Mask ≃ Mask) (S : Finset Mask) :
    (univ \ S).map E.toEmbedding = univ \ S.map E.toEmbedding := by
  ext p
  simp

private theorem map_composed (E : Mask ≃ Mask) (P : Finset Mask) :
    (P.map E.toEmbedding).map cubeMask.toEmbedding =
      (P.map cubeMask.toEmbedding).map
        (((cubeMask.symm.trans E).trans cubeMask).toEmbedding) := by
  simp only [map_map]
  congr 1
  ext p
  simp

open Classical in
/-- Both normalized colours obey one of the six remaining transverse profiles.
The relabeling and colour exchange are explicit for transport of the geometry. -/
theorem normalized_candidate {R B : Finset (Q 9)} {top : Bool} {S : Finset Mask}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced R)
    (hs : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3) (hd : IsBalanced B)
    (hR : chosenSupport R top = S.map cubeMask.toEmbedding)
    (hB : chosenSupport B top = (univ \ S).map cubeMask.toEmbedding)
    (h0 : (0 : Mask) ∉ S) (hlo : 5 ≤ S.card) (hhi : S.card ≤ 11) :
    ∃ (P : Finset Mask) (E : Mask ≃ Mask) (π : Equiv.Perm (Fin 4)) (swap : Bool),
      P ∈ remaining ∧
      (∀ p i, E (maskFlip p i) = maskFlip (E p) (π i)) ∧
      S = (if swap then univ \ P else P).map E.toEmbedding := by
  obtain ⟨P, E, π, swap, hP, hE, hS⟩ :=
    exists_representative h0 hlo hhi (no_unique_cut hr hb hs hd hR hB)
  let g := (cubeMask.symm.trans E).trans cubeMask
  have hg : ∀ p i, g (flip p i) = flip (g p) (π i) := by
    intro p i
    obtain ⟨q, rfl⟩ := cubeMask.surjective p
    simp only [← decode_flip, g, Equiv.trans_apply, Equiv.symm_apply_apply, hE]
  have hrow (T : Finset Mask) (h : RowSupported ((T.map E.toEmbedding).map cubeMask.toEmbedding)) :
      RowSupported (T.map cubeMask.toEmbedding) := by
    rw [map_composed] at h
    exact (rowSupported_map_iff g π hg _).mp h
  have hRrow := rowSupported_chosenSupport (b := top) hr hb
  have hBrow := rowSupported_chosenSupport (b := top) hs hd
  rw [hR, hS] at hRrow
  rw [hB, hS, ← map_compl E] at hBrow
  refine ⟨P, E, π, swap, mem_remaining hP ?_ ?_, hE, hS⟩
  · cases swap
    · exact hrow P (by simpa using hRrow)
    · exact hrow P (by simpa using hBrow)
  · cases swap
    · exact hrow (univ \ P) (by simpa using hBrow)
    · exact hrow (univ \ P) (by simpa using hRrow)

#print axioms normalized_candidate

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixteenPureShape
