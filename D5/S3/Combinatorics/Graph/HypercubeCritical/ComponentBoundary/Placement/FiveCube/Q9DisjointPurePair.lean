/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisjointPurePair
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local cubic parity equations exclude this transverse fibre layout. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticStarCompletion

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
open private no_disjoint_pure_pair from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticStarCompletion

open Classical in
private theorem two_present_banks_eq (X Y : Finset (Q 5))
    (h : ∀ u : Q 5, ((if u ∈ X then 1 else 0) + (if u ∈ Y then 1 else 0) : ℕ) ≠ 1) :
    X = Y := by
  ext u
  have hu := h u
  by_cases hx : u ∈ X <;> by_cases hy : u ∈ Y <;> simp [hx,hy] at hu ⊢

open Classical in
/-- Opposite completion of the top and the two paired banks rules out the
disjoint pair of extra pure weight-two patterns. -/
theorem no_disjoint_pair_rows (B R : Mask → Finset (Q 5))
    (hPure : ∀ p ∈ ({0,1,2,3,4,8,12} : Finset Mask), B p = ∅)
    (hParity : ∀ p u, u ∈ R p ↔ Odd (rowDegree B p u))
    (hReg : ∀ p u, u ∈ R p → rowDegree B p u = 3)
    (hChosen : ∀ p u, u ∈ B p → rowDegree R p u = 3)
    (c : Q 5) (I : Finset (Fin 5)) (hTop : B 15 = I.image (flip c))
    (hProfile : I.card = 5 ∨ I.card = 3 ∧
      (∃ r : Q 5, B 7 = univ.image (flip r)) ∨ I.card = 3 ∧
      (∃ r : Q 5, B 13 = univ.image (flip r))) : False := by
  have hn := row_odd_excludes_singleton B R hParity hReg
  have hp0 := hPure 0 (by decide)
  have hp1 := hPure 1 (by decide)
  have hp2 := hPure 2 (by decide)
  have hp3 := hPure 3 (by decide)
  have hp4 := hPure 4 (by decide)
  have hp8 := hPure 8 (by decide)
  have hp12 := hPure 12 (by decide)
  have h59 : B 5 = B 9 := two_present_banks_eq _ _ fun u => by
    have h := hn 1 u
    rw [rowDegree_eq] at h
    change (directions (B 1) u).card +
      ((if u ∈ B 0 then 1 else 0) + (if u ∈ B 3 then 1 else 0) +
       (if u ∈ B 5 then 1 else 0) + (if u ∈ B 9 then 1 else 0)) ≠ 1 at h
    simpa [hp0,hp1,hp3,directions] using h
  have h610 : B 6 = B 10 := two_present_banks_eq _ _ fun u => by
    have h := hn 2 u
    rw [rowDegree_eq] at h
    change (directions (B 2) u).card +
      ((if u ∈ B 3 then 1 else 0) + (if u ∈ B 0 then 1 else 0) +
       (if u ∈ B 6 then 1 else 0) + (if u ∈ B 10 then 1 else 0)) ≠ 1 at h
    simpa [hp0,hp2,hp3,directions] using h
  have h56 : B 5 = B 6 := two_present_banks_eq _ _ fun u => by
    have h := hn 4 u
    rw [rowDegree_eq] at h
    change (directions (B 4) u).card +
      ((if u ∈ B 5 then 1 else 0) + (if u ∈ B 6 then 1 else 0) +
       (if u ∈ B 0 then 1 else 0) + (if u ∈ B 12 then 1 else 0)) ≠ 1 at h
    simpa [hp0,hp4,hp12,directions] using h
  have h711 : B 7 = B 11 := two_present_banks_eq _ _ fun u => by
    have h := hn 3 u
    rw [rowDegree_eq] at h
    change (directions (B 3) u).card +
      ((if u ∈ B 2 then 1 else 0) + (if u ∈ B 1 then 1 else 0) +
       (if u ∈ B 7 then 1 else 0) + (if u ∈ B 11 then 1 else 0)) ≠ 1 at h
    simpa [hp1,hp2,hp3,directions] using h
  have h1314 : B 13 = B 14 := two_present_banks_eq _ _ fun u => by
    have h := hn 12 u
    rw [rowDegree_eq] at h
    change (directions (B 12) u).card +
      ((if u ∈ B 13 then 1 else 0) + (if u ∈ B 14 then 1 else 0) +
       (if u ∈ B 8 then 1 else 0) + (if u ∈ B 4 then 1 else 0)) ≠ 1 at h
    simpa [hp12,hp8,hp4,directions] using h
  let X := B 7
  let Y := B 13
  let Z := B 15
  have botRight (S : Finset (Q 5)) : S ∆ (∅ : Finset (Q 5)) = S := symmDiff_bot _
  have botLeft (S : Finset (Q 5)) : (∅ : Finset (Q 5)) ∆ S = S := bot_symmDiff _
  have self (S : Finset (Q 5)) : S ∆ S = ∅ := symmDiff_self _
  have hR15 : R 15 = oddBank Z := by
    have h := row_opposite_xor B R hParity 15
    change R 15 = oddBank Z ∆ (B 14 ∆ B 13 ∆ B 11 ∆ B 7) at h
    rwa [← h1314, ← h711, self, botLeft, self, botRight] at h
  have hR7 : R 7 = oddBank X ∆ Z := by
    have h := row_opposite_xor B R hParity 7
    change R 7 = oddBank X ∆ (B 6 ∆ B 5 ∆ B 3 ∆ Z) at h
    rwa [← h56, self, hp3, botLeft, botLeft] at h
  have hR11 : R 11 = oddBank X ∆ Z := by
    have h := row_opposite_xor B R hParity 11
    change R 11 = oddBank (B 11) ∆ (B 10 ∆ B 9 ∆ Z ∆ B 3) at h
    rwa [← h711, ← h610, ← h59, ← h56, self, botLeft, hp3, botRight] at h
  have hR13 : R 13 = oddBank Y ∆ Z := by
    have h := row_opposite_xor B R hParity 13
    change R 13 = oddBank Y ∆ (B 12 ∆ Z ∆ B 9 ∆ B 5) at h
    rwa [hp12, botLeft, ← h59, symmDiff_symmDiff_cancel_right] at h
  have hR14 : R 14 = oddBank Y ∆ Z := by
    have h := row_opposite_xor B R hParity 14
    change R 14 = oddBank (B 14) ∆ (Z ∆ B 12 ∆ B 10 ∆ B 6) at h
    rwa [← h1314, hp12, botRight, ← h610, symmDiff_symmDiff_cancel_right] at h
  have hdegOpp (p : Mask) (u : Q 5) (hu : u ∈ R p) :
      (directions (B p) u).card ≤ 3 := by
    have h := hReg p u hu
    unfold rowDegree at h
    omega
  have hdegTop (u : Q 5) (hu : u ∈ Z) (S₁ S₂ : Finset (Q 5))
      (hX : S₁ = R 7 ∧ S₁ = R 11 ∨ S₁ = R 13 ∧ S₁ = R 14)
      (hY : S₂ = oddBank Z) :
      (directions S₂ u).card + (if u ∈ S₁ then 2 else 0) ≤ 3 := by
    have h := hChosen 15 u hu
    rw [rowDegree_eq] at h
    change (directions (R 15) u).card +
      ((if u ∈ R 14 then 1 else 0) + (if u ∈ R 13 then 1 else 0) +
       (if u ∈ R 11 then 1 else 0) + (if u ∈ R 7 then 1 else 0)) = 3 at h
    rw [hR15, ← hY] at h
    rcases hX with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
       rw [← h₁, ← h₂] at h <;> by_cases hum : u ∈ S₁ <;> simp [hum] at h ⊢ <;> omega
  have hFinish (V : Finset (Q 5)) (pv : Mask) (hVp : V = B pv)
      (hRV : R pv = oddBank V ∆ Z)
      (hBoth : (oddBank V ∆ Z = R 7 ∧ oddBank V ∆ Z = R 11) ∨
        (oddBank V ∆ Z = R 13 ∧ oddBank V ∆ Z = R 14))
      (h : I.card = 5 ∨ I.card = 3 ∧ ∃ r : Q 5, V = univ.image (flip r)) : False := by
    refine no_disjoint_pure_pair c I V h ?_ ?_ ?_
    · intro u hu
      rw [← hTop]
      apply hdegOpp 15
      rw [hR15, show Z = I.image (flip c) from hTop]
      exact hu
    · intro u hu
      rw [hVp]
      apply hdegOpp pv
      rwa [hRV, show Z = I.image (flip c) from hTop]
    · intro u hu
      have huZ : u ∈ Z := by rwa [show Z = I.image (flip c) from hTop]
      have hh := hdegTop u huZ (oddBank V ∆ Z) (oddBank Z) hBoth rfl
      simpa only [show Z = I.image (flip c) from hTop] using hh
  rcases hProfile with h5 | hX | hY
  · exact hFinish X 7 rfl hR7 (Or.inl ⟨hR7.symm,hR11.symm⟩) (Or.inl h5)
  · exact hFinish X 7 rfl hR7 (Or.inl ⟨hR7.symm,hR11.symm⟩) (Or.inr hX)
  · exact hFinish Y 13 rfl hR13 (Or.inr ⟨hR13.symm,hR14.symm⟩) (Or.inr hY)


end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.CubeStarParity
