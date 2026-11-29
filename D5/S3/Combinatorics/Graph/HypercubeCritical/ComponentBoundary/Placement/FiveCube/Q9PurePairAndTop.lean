/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9PurePairAndTop
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local cubic parity equations exclude this transverse fibre layout. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisjointPurePair

/-! Exclusion of a normalized monochromatic pure pair. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.CubeStarParity

open Finset
open scoped symmDiff BigOperators
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (directions flip_injective mem_directions)
open private Mask next rowDegree rowDegree_eq row_odd_excludes_singleton row_opposite_xor
  oddBank from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticStarRows
open private oddBank_star_card cubic_full_star_forces_four equality_of_top_paired_banks_impossible from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticStarCompletion
open private two_present_banks_eq from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisjointPurePair
open private oddBank_full_star from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticStarRows

open Classical in
private theorem xor_card_balance (S T : Finset (Q 5)) :
    (S ∆ T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have hS := card_sdiff_add_card_eq_card (inter_subset_left : S ∩ T ⊆ S)
  have hT := card_sdiff_add_card_eq_card (inter_subset_left : T ∩ S ⊆ T)
  rw [sdiff_inter_self_left] at hS hT
  rw [inter_comm T S] at hT
  have hdis : Disjoint (S \ T) (T \ S) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  change ((S \ T) ∪ (T \ S)).card + 2 * (S ∩ T).card = S.card + T.card
  rw [card_union_of_disjoint hdis]
  omega

open Classical in
theorem no_pair_and_top_shape (B R : Mask → Finset (Q 5))
    (hPure : ∀ p ∈ ({0,1,2,3,4,8,15} : Finset Mask), B p = ∅)
    (hParity : ∀ p u, u ∈ R p ↔ Odd (rowDegree B p u))
    (hReg : ∀ p u, u ∈ R p → rowDegree B p u = 3)
    (hChosen : ∀ p u, u ∈ B p → rowDegree R p u = 3)
    (hA : (B 5).card = 3) (hB : (B 6).card = 3)
    (c : Q 5) (I : Finset (Fin 5)) (hI : I.card = 3)
    (hE : B 12 = I.image (flip c))
    (d : Q 5) (J : Finset (Fin 5)) (hJ : J.card = 4)
    (hG : B 7 = J.image (flip d))
    (r s : Q 5) (hF : B 13 = univ.image (flip r)) (hH : B 14 = univ.image (flip s))
    (hCommon : r ≠ s → (B 13 ∩ B 14).card ≤ 2)
    (hSum : (∑ p : Mask, (R p).card) = 33) : False := by
  have hn := row_odd_excludes_singleton B R hParity hReg
  have hp0 := hPure 0 (by decide)
  have hp1 := hPure 1 (by decide)
  have hp2 := hPure 2 (by decide)
  have hp3 := hPure 3 (by decide)
  have hp4 := hPure 4 (by decide)
  have hp8 := hPure 8 (by decide)
  have hp15 := hPure 15 (by decide)
  have hp5eq : B 5 = B 9 := two_present_banks_eq _ _ fun u => by
    have h := hn 1 u
    rw [rowDegree_eq] at h
    change (directions (B 1) u).card +
      ((if u ∈ B 0 then 1 else 0) + (if u ∈ B 3 then 1 else 0) +
       (if u ∈ B 5 then 1 else 0) + (if u ∈ B 9 then 1 else 0)) ≠ 1 at h
    simpa [directions, hp0, hp1, hp3] using h
  have hp6eq : B 6 = B 10 := two_present_banks_eq _ _ fun u => by
    have h := hn 2 u
    rw [rowDegree_eq] at h
    change (directions (B 2) u).card +
      ((if u ∈ B 3 then 1 else 0) + (if u ∈ B 0 then 1 else 0) +
       (if u ∈ B 6 then 1 else 0) + (if u ∈ B 10 then 1 else 0)) ≠ 1 at h
    simpa [directions, hp0, hp2, hp3] using h
  have hp7eq : B 7 = B 11 := two_present_banks_eq _ _ fun u => by
    have h := hn 3 u
    rw [rowDegree_eq] at h
    change (directions (B 3) u).card +
      ((if u ∈ B 2 then 1 else 0) + (if u ∈ B 1 then 1 else 0) +
       (if u ∈ B 7 then 1 else 0) + (if u ∈ B 11 then 1 else 0)) ≠ 1 at h
    simpa [directions, hp1, hp2, hp3] using h

  let A := B 5
  let C := B 6
  let G := B 7
  let E := B 12
  let F := B 13
  let H := B 14
  have hFcard : F.card = 5 := by
    change (B 13).card = 5
    rw [hF, card_image_of_injective _ (flip_injective r), card_univ, Fintype.card_fin]
  have hHcard : H.card = 5 := by
    change (B 14).card = 5
    rw [hH, card_image_of_injective _ (flip_injective s), card_univ, Fintype.card_fin]
  have hGcard : G.card = 4 := by
    change (B 7).card = 4
    rw [hG, card_image_of_injective _ (flip_injective d), hJ]
  have hEcard : E.card = 3 := by
    change (B 12).card = 3
    rw [hE, card_image_of_injective _ (flip_injective c), hI]
  have hdiff : F ∆ H ⊆ G := by
    intro u hu
    by_contra hnot
    have h := hn 15 u
    rw [rowDegree_eq] at h
    change (directions (B 15) u).card +
      ((if u ∈ B 14 then 1 else 0) + (if u ∈ B 13 then 1 else 0) +
       (if u ∈ B 11 then 1 else 0) + (if u ∈ B 7 then 1 else 0)) ≠ 1 at h
    rw [hp15, ← hp7eq] at h
    rcases mem_symmDiff.mp hu with ⟨hf,hh⟩ | ⟨hh,hf⟩
    · simpa [directions, show u ∈ B 13 from hf, show u ∉ B 14 from hh,
        show u ∉ B 7 from hnot] using h
    · simpa [directions, show u ∉ B 13 from hf, show u ∈ B 14 from hh,
        show u ∉ B 7 from hnot] using h
  have hFH : F = H := by
    by_contra hne
    have hr : r ≠ s := fun he => hne (hF.trans (he ▸ hH.symm))
    have hcap := hCommon hr
    have hle := card_le_card hdiff
    have hbal := xor_card_balance F H
    change (F ∩ H).card ≤ 2 at hcap
    omega
  have hp14eq : B 14 = B 13 := hFH.symm
  have hOdd0 : oddBank (∅ : Finset (Q 5)) = ∅ := by
    ext u
    simp [oddBank, directions]
  have botRight (S : Finset (Q 5)) : S ∆ (∅ : Finset (Q 5)) = S := symmDiff_bot _
  have botLeft (S : Finset (Q 5)) : (∅ : Finset (Q 5)) ∆ S = S := bot_symmDiff _
  have self (S : Finset (Q 5)) : S ∆ S = ∅ := symmDiff_self _
  let A' := oddBank A ∆ G ∆ F
  let C' := oddBank C ∆ G ∆ F
  let G' := oddBank G ∆ A ∆ C
  let L := A ∆ C ∆ E
  have hR0 : R 0 = ∅ := by
    have h := row_opposite_xor B R hParity 0
    change R 0 = oddBank (B 0) ∆ (B 1 ∆ B 2 ∆ B 4 ∆ B 8) at h
    rw [hp0, hp1, hp2, hp4, hp8, hOdd0, self] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h
  have hR1 : R 1 = ∅ := by
    have h := row_opposite_xor B R hParity 1
    change R 1 = oddBank (B 1) ∆ (B 0 ∆ B 3 ∆ B 5 ∆ B 9) at h
    rw [hp1, hp0, hp3, ← hp5eq, hOdd0] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h
  have hR2 : R 2 = ∅ := by
    have h := row_opposite_xor B R hParity 2
    change R 2 = oddBank (B 2) ∆ (B 3 ∆ B 0 ∆ B 6 ∆ B 10) at h
    rw [hp2, hp0, hp3, ← hp6eq, hOdd0] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h
  have hR3 : R 3 = ∅ := by
    have h := row_opposite_xor B R hParity 3
    change R 3 = oddBank (B 3) ∆ (B 2 ∆ B 1 ∆ B 7 ∆ B 11) at h
    rw [hp3, hp1, hp2, ← hp7eq, hOdd0] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h
  have hR4 : R 4 = L := by
    have h := row_opposite_xor B R hParity 4
    change R 4 = oddBank (B 4) ∆ (B 5 ∆ B 6 ∆ B 0 ∆ B 12) at h
    rw [hp4, hp0, hOdd0] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h
  have hR5 : R 5 = A' := by
    have h := row_opposite_xor B R hParity 5
    change R 5 = oddBank (B 5) ∆ (B 4 ∆ B 7 ∆ B 1 ∆ B 13) at h
    rw [hp4, hp1] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h
  have hR6 : R 6 = C' := by
    have h := row_opposite_xor B R hParity 6
    change R 6 = oddBank (B 6) ∆ (B 7 ∆ B 4 ∆ B 2 ∆ B 14) at h
    rw [hp4, hp2, hp14eq] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h
  have hR7 : R 7 = G' := by
    have h := row_opposite_xor B R hParity 7
    change R 7 = oddBank (B 7) ∆ (B 6 ∆ B 5 ∆ B 3 ∆ B 15) at h
    rw [hp3, hp15] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h
  have hR8 : R 8 = L := by
    have h := row_opposite_xor B R hParity 8
    change R 8 = oddBank (B 8) ∆ (B 9 ∆ B 10 ∆ B 12 ∆ B 0) at h
    rw [hp8, hp0, ← hp5eq, ← hp6eq, hOdd0] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h
  have hR9 : R 9 = A' := by
    have h := row_opposite_xor B R hParity 9
    change R 9 = oddBank (B 9) ∆ (B 8 ∆ B 11 ∆ B 13 ∆ B 1) at h
    rw [hp8, hp1, ← hp5eq, ← hp7eq] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h
  have hR10 : R 10 = C' := by
    have h := row_opposite_xor B R hParity 10
    change R 10 = oddBank (B 10) ∆ (B 11 ∆ B 8 ∆ B 14 ∆ B 2) at h
    rw [hp8, hp2, ← hp6eq, ← hp7eq, hp14eq] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h
  have hR11 : R 11 = G' := by
    have h := row_opposite_xor B R hParity 11
    change R 11 = oddBank (B 11) ∆ (B 10 ∆ B 9 ∆ B 15 ∆ B 3) at h
    rw [hp3, hp15, ← hp5eq, ← hp6eq, ← hp7eq] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h
  have hR12 : R 12 = oddBank E := by
    have h := row_opposite_xor B R hParity 12
    change R 12 = oddBank (B 12) ∆ (B 13 ∆ B 14 ∆ B 8 ∆ B 4) at h
    rw [hp4, hp8, hp14eq] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h
  have hR13 : R 13 = ({r} : Finset (Q 5)) ∆ E := by
    have h := row_opposite_xor B R hParity 13
    change R 13 = oddBank (B 13) ∆ (B 12 ∆ B 15 ∆ B 9 ∆ B 5) at h
    rw [hp15, ← hp5eq, hF, oddBank_full_star r (by decide : Odd 5)] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h
  have hR14 : R 14 = ({r} : Finset (Q 5)) ∆ E := by
    have h := row_opposite_xor B R hParity 14
    change R 14 = oddBank (B 14) ∆ (B 15 ∆ B 12 ∆ B 10 ∆ B 6) at h
    rw [hp15, ← hp6eq, hp14eq, hF, oddBank_full_star r (by decide : Odd 5)] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h
  have hR15 : R 15 = ∅ := by
    have h := row_opposite_xor B R hParity 15
    change R 15 = oddBank (B 15) ∆ (B 14 ∆ B 13 ∆ B 11 ∆ B 7) at h
    rw [hp15, hp14eq, ← hp7eq, hOdd0] at h
    simpa only [botLeft, botRight, self, symmDiff_symmDiff_cancel_right, A, C, G, E, F,
      A', C', G', L, symmDiff_comm (B 6) (B 5), symmDiff_assoc] using h

  have hrE : r ∈ E := by
    by_contra hnot
    have hrR : r ∈ R 13 := by
      rw [hR13]
      exact mem_symmDiff.mpr (Or.inl ⟨mem_singleton_self _,hnot⟩)
    have h := hReg 13 r hrR
    have hdir : directions (B 13) r = univ := by
      rw [hF]
      ext i
      simp only [mem_directions, mem_univ, iff_true]
      exact mem_image_of_mem _ (mem_univ _)
    unfold rowDegree at h
    rw [hdir, card_univ, Fintype.card_fin] at h
    omega
  have hX : ({r} : Finset (Q 5)) ∆ E = E.erase r := by
    ext u
    by_cases he : u = r
    · subst u
      simp [mem_symmDiff, hrE]
    · simp [mem_symmDiff, he, and_comm]
  have hErest : (E.erase r).card = 2 := by rw [card_erase_of_mem hrE, hEcard]
  have hEO : (oddBank E).card = 7 := by
    change (oddBank (B 12)).card = 7
    rw [hE, oddBank_star_card, hI]
  have hGO : (oddBank G).card = 4 := by
    change (oddBank (B 7)).card = 4
    rw [hG, oddBank_star_card, hJ]
  have hrI : r ∈ I.image (flip c) := by simpa only [E, hE] using hrE
  obtain ⟨i, hi, hri⟩ := mem_image.mp hrI
  have hKeto (X : Finset (Q 5)) (hx : ∀ u ∈ F,
      (directions (E.erase r) u).card + (if u ∈ oddBank E then 1 else 0) +
        (if u ∈ X then 2 else 0) = 3) : X ∩ F = F.erase c := by
    have hF' : F = univ.image (flip (flip c i)) := hF.trans (congrArg (fun x : Q 5 => univ.image (flip x)) hri.symm)
    rw [hF']
    apply cubic_full_star_forces_four c I hI hi X
    intro u hu
    have h := hx u (hF'.symm ▸ hu)
    have hE' : E = I.image (flip c) := hE
    rwa [hE', ← hri] at h
  have h13K : A' ∩ F = F.erase c := by
    apply hKeto
    intro u hu
    have h := hChosen 13 u (by exact hu)
    rw [rowDegree_eq] at h
    change (directions (R 13) u).card +
      ((if u ∈ R 12 then 1 else 0) + (if u ∈ R 15 then 1 else 0) +
       (if u ∈ R 9 then 1 else 0) + (if u ∈ R 5 then 1 else 0)) = 3 at h
    rw [hR13, hR12, hR15, hR9, hR5, hX] at h
    by_cases hA' : u ∈ A' <;> by_cases hO : u ∈ oddBank E <;>
      simp [hA',hO] at h ⊢ <;> omega
  have h14K : C' ∩ F = F.erase c := by
    apply hKeto
    intro u hu
    have h := hChosen 14 u (by change u ∈ H; rwa [← hFH])
    rw [rowDegree_eq] at h
    change (directions (R 14) u).card +
      ((if u ∈ R 15 then 1 else 0) + (if u ∈ R 12 then 1 else 0) +
       (if u ∈ R 10 then 1 else 0) + (if u ∈ R 6 then 1 else 0)) = 3 at h
    rw [hR14, hR15, hR12, hR10, hR6, hX] at h
    by_cases hA' : u ∈ C' <;> by_cases hO : u ∈ oddBank E <;>
      simp [hA',hO] at h ⊢ <;> omega

  have hK4 : (F.erase c).card = 4 := by
    have hcF : c ∈ F := by
      change c ∈ B 13
      rw [hF, ← hri]
      exact mem_image.mpr ⟨i, mem_univ _, BalancedCriticalSpectrum.flip_flip c i⟩
    rw [card_erase_of_mem hcF, hFcard]
  have hLnonempty : L.Nonempty := by
    have hab := xor_card_balance A C
    have he := xor_card_balance (A ∆ C) E
    change A.card = 3 at hA
    change C.card = 3 at hB
    change L.card + _ = _ at he
    exact card_pos.mp (by omega)
  have hG2 : 2 ≤ G'.card := by
    have hGpos : 0 < G'.card := by
      by_contra hnot
      have hz : G' = ∅ := card_eq_zero.mp (by omega)
      have hpos : G.Nonempty := card_pos.mp (by omega)
      obtain ⟨u,hu⟩ := hpos
      have h := hChosen 7 u hu
      rw [rowDegree_eq] at h
      change (directions (R 7) u).card +
        ((if u ∈ R 6 then 1 else 0) + (if u ∈ R 5 then 1 else 0) +
         (if u ∈ R 3 then 1 else 0) + (if u ∈ R 15 then 1 else 0)) = 3 at h

      rw [hR7, hz, hR3, hR15] at h
      by_cases hA' : u ∈ R 5 <;> by_cases hB' : u ∈ R 6 <;>
        simp [directions, hA', hB'] at h
    have ha := xor_card_balance (oddBank G) A
    have hb := xor_card_balance (oddBank G ∆ A) C
    change A.card = 3 at hA
    change C.card = 3 at hB
    change G'.card + _ = _ at hb
    omega
  have hTotal : 33 = 7 + 4 + 2 * (A'.card + C'.card + G'.card + L.card) := by
    have hUniv : (univ : Finset Mask) = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15} := by decide
    rw [hUniv] at hSum
    rw [sum_insert (by decide : (0 : Mask) ∉ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15} : Finset Mask))] at hSum
    rw [sum_insert (by decide : (1 : Mask) ∉ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15} : Finset Mask))] at hSum
    rw [sum_insert (by decide : (2 : Mask) ∉ ({3,4,5,6,7,8,9,10,11,12,13,14,15} : Finset Mask))] at hSum
    rw [sum_insert (by decide : (3 : Mask) ∉ ({4,5,6,7,8,9,10,11,12,13,14,15} : Finset Mask))] at hSum
    rw [sum_insert (by decide : (4 : Mask) ∉ ({5,6,7,8,9,10,11,12,13,14,15} : Finset Mask))] at hSum
    rw [sum_insert (by decide : (5 : Mask) ∉ ({6,7,8,9,10,11,12,13,14,15} : Finset Mask))] at hSum
    rw [sum_insert (by decide : (6 : Mask) ∉ ({7,8,9,10,11,12,13,14,15} : Finset Mask))] at hSum
    rw [sum_insert (by decide : (7 : Mask) ∉ ({8,9,10,11,12,13,14,15} : Finset Mask))] at hSum
    rw [sum_insert (by decide : (8 : Mask) ∉ ({9,10,11,12,13,14,15} : Finset Mask))] at hSum
    rw [sum_insert (by decide : (9 : Mask) ∉ ({10,11,12,13,14,15} : Finset Mask))] at hSum
    rw [sum_insert (by decide : (10 : Mask) ∉ ({11,12,13,14,15} : Finset Mask))] at hSum
    rw [sum_insert (by decide : (11 : Mask) ∉ ({12,13,14,15} : Finset Mask))] at hSum
    rw [sum_insert (by decide : (12 : Mask) ∉ ({13,14,15} : Finset Mask))] at hSum
    rw [sum_insert (by decide : (13 : Mask) ∉ ({14,15} : Finset Mask))] at hSum

    rw [sum_pair (by decide : (14 : Mask) ≠ 15)] at hSum
    rw [hR0,hR1,hR2,hR3,hR4,hR5,hR6,hR7,hR8,hR9,hR10,hR11,hR12,
      hR13,hR14,hR15,hX,hEO,hErest,card_empty] at hSum
    omega
  exact equality_of_top_paired_banks_impossible A C G F A' C' G' L (F.erase c)
    rfl rfl rfl hGO h13K h14K hK4 hLnonempty hG2 hTotal


end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.CubeStarParity
