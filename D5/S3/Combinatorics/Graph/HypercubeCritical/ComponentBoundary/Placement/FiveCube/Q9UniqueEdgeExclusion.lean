/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9UniqueEdgeExclusion
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Closed stars and free incidences exclude a unique opposite-colour edge in the eight-pure layout. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9UniqueEdgeDeficit
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9UniqueEdgeGeometry

/-! An exterior closed star or two-step path exceeds the available deficit.
In the remaining singleton-colour layout, the free edges exceed their capacity. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeGirth (adjacent_exists_flip)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9UniqueEdgeDeficit
open private closedPattern from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private flipNeighbors flipNeighbors_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureFibreCapacity

set_option maxHeartbeats 1000000 in
-- The proof combines the two exterior cuts with the final incidence budget.
open Classical in
/-- A unique opposite-colour pure edge would force a singleton colour, whose
majority component cannot meet its free-edge count. -/
theorem unique_opposite_edge_false_of_counts {P : Finset (Q 4)} (hP : P.card = 8)
    {colour : Q 4 → Bool} {u v : Q 4} (edge : UniqueOppositeEdge P colour u v)
    (chosen opposite free : Bool → Q 4 → ℕ) (d : Bool → ℕ) :
    let n := fun p => chosen false p + chosen true p
    let m := fun p => opposite false p + opposite true p
    let I := interiors P
    (∀ p ∈ P, chosen (!(colour p)) p = 0) →
    n u + n v ≤ 13 →
    (∑ p, n p) = 129 → (∑ p, m p) = 129 →
    (∀ p, n p + m p ≤ 17) →
    (∀ p, weight n m p ≤ jointCap P I p) →
    (∀ p, 3 * n p + m p + (∑ i : Fin 4, n (flip p i)) ≤
      64 + ∑ i : Fin 4, m (flip p i)) →
    (∀ p ∉ P, n p ≤ 6) →
    (∀ p ∉ P, n p = 6 → chosen false p = 5 ∨ chosen true p = 5) →
    (∀ s p i, chosen s p + opposite (!s) (flip p i) ≤ 16) →
    (∀ s p i, p ∉ P → flip p i ∈ P → colour (flip p i) = !s →
      chosen s p = 5 → n (flip p i) ≤ 8) →
    (∀ s p, free s p ≤ 3 * chosen s p) →
    (∀ s p, p ∉ P → chosen s p = 5 → free s p ≤ 12) →
    (∀ p ∈ P, p ∉ I → free (colour p) p + 5 * n p ≤ 74) →
    (∀ s, (∑ p, chosen s p) = 3 * d s) →
    (∀ s, (∑ p, free s p) = 5 * d s) →
    (∀ s, 11 ≤ d s) → d false + d true = 43 → False := by
  intro n m I hPure hBound hN hM hLocal hCap hCut hMixed hShape hCross hExpose hFree hFive
    hExposed hChosen hTotal hOrder hDir
  have h16 : Fintype.card (Q 4) = 16 := by decide
  have hIP : I ⊆ P := filter_subset _ _
  have hcol (p : Q 4) (hp : p ∈ P) : chosen (colour p) p = n p := by
    have h := hPure p hp
    cases hs : colour p <;> simp only [hs, Bool.not_false, Bool.not_true] at h ⊢ <;>
      dsimp only [n] <;> omega
  have hColourNe {x y : Q 4} (hne : colour x ≠ colour y) : colour y = !(colour x) :=
    Bool.eq_not_of_ne hne.symm
  have hflip {x y : Q 4} (h : hammingDist x y = 1) : ∃ i : Fin 4, flip x i = y := by
    obtain ⟨i, hi⟩ := adjacent_exists_flip (show (hypercube 4).Adj x y from h)
    exact ⟨i, hi.symm⟩
  have exterior {a b : Q 4} (e : UniqueOppositeEdge P colour a b) (hAB : n a + n b ≤ 13) :
      (I \ {a,b}) = ∅ ∧ (∑ p ∈ (univ : Finset (Q 4)) \ {a,b}, deficit P I n m p) ≤ 2 := by
    have hab : a ≠ b := fun h => e.opposite (congrArg colour h)
    let ε := 13 - (n a + n b)
    have hε : ε + (n a + n b) = 13 := by dsimp only [ε]; omega
    have hΔ := total_deficit h16 hP hIP hN hM hCap
    have hBudget := opposite_edge_external_deficit hab e.left_mem e.right_mem hε hLocal hCap hΔ
    apply no_external_interior_of_unique_opposite_edge hIP hLocal hCap hBudget
      (off_edge_interior_card_le_one e hP)
    intro z hz
    let L := flipNeighbors z
    have hStar := (unique_opposite_edge_closed_star e hz).1
    have hzL : z ∉ L := by
      intro hc
      obtain ⟨i, _, hi⟩ := mem_image.mp hc
      exact (BalancedCriticalSpectrum.flip_adj z i).ne hi.symm
    have hReindex (f : Q 4 → ℕ) : (∑ p ∈ L, f p) = ∑ i : Fin 4, f (flip z i) := by
      unfold L flipNeighbors
      rw [sum_image]
      exact fun _ _ _ _ hh => BalancedCubeComponentBoundary.flip_injective z hh
    refine ⟨L, flipNeighbors_card z, hzL, ?_, ?_, ?_⟩
    · exact fun p hp => (mem_sdiff.mp (hStar (mem_insert_of_mem hp))).1
    · intro p hp
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (hStar hp)).2⟩
    · simpa only [hReindex] using hCut z
  obtain ⟨hNoI, hBudget⟩ := exterior edge hBound
  have off_interior {a b z : Q 4} (hEmpty : I \ {a,b} = ∅)
      (hz : z ∈ P \ {a,b}) : z ∉ I := by
    intro hzI
    exact notMem_empty z (hEmpty ▸ mem_sdiff.mpr ⟨hzI, (mem_sdiff.mp hz).2⟩)
  have big {a b z : Q 4} (hEmpty : I \ {a,b} = ∅)
      (hExt : (∑ p ∈ (univ : Finset (Q 4)) \ {a,b}, deficit P I n m p) ≤ 2)
      (hz : z ∈ P \ {a,b}) : 10 ≤ n z :=
    (external_pure_lower_bounds hEmpty hz (hLocal z) (hCap z) hExt).2
  have hNoBoth (hLeft : ∃ x ∈ P \ {u,v}, colour x = colour u)
      (hRight : ∃ y ∈ P \ {u,v}, colour y ≠ colour u) : False := by
    obtain ⟨x, y, r, hx, hy, hxc, hyc, _, hr, hxr, hry⟩ :=
      exists_off_edge_opposite_two_step edge hP (fun _ h => off_interior hNoI h) hLeft hRight
    have hxP := (mem_sdiff.mp hx).1
    have hyP := (mem_sdiff.mp hy).1
    have hxycol : colour x ≠ colour y := fun h => hyc (h.symm.trans hxc)
    have hxyne : x ≠ y := fun h => hxycol (congrArg colour h)
    have hxrne : x ≠ r := fun h => hr (h ▸ hxP)
    have hyrne : y ≠ r := fun h => hr (h ▸ hyP)
    obtain ⟨ix, hix⟩ := hflip hxr
    obtain ⟨iy, hiy⟩ := hflip ((hammingDist_comm y r).trans hry)
    obtain ⟨irx, hirx⟩ := hflip ((hammingDist_comm r x).trans hxr)
    obtain ⟨iry, hiry⟩ := hflip hry
    have hxBound := hCross (colour x) x ix
    rw [hix, hcol x hxP] at hxBound
    have hyBound := hCross (colour y) y iy
    rw [hiy, hcol y hyP] at hyBound
    have hxBig := big hNoI hBudget hx
    have hyBig := big hNoI hBudget hy
    have hNoFive (s : Bool) : chosen s r ≠ 5 := by
      intro h5
      by_cases hcx : colour x = !s
      · have hcap := hExpose s r irx hr (hirx.symm ▸ hxP) (hirx.symm ▸ hcx) h5
        rw [hirx] at hcap
        exact (by omega : ¬ n x ≤ 8) hcap
      · have hcy : colour y = !s := by
          by_contra hcy
          have he := (Bool.eq_not_of_ne hcx).trans (Bool.eq_not_of_ne hcy).symm
          exact hxycol he
        have hcap := hExpose s r iry hr (hiry.symm ▸ hyP) (hiry.symm ▸ hcy) h5
        rw [hiry] at hcap
        exact (by omega : ¬ n y ≤ 8) hcap
    have hCapR : n r ≤ 5 := by
      by_contra h
      have hR6 := hMixed r hr
      exact (hShape r hr (by omega)).elim (hNoFive false) (hNoFive true)
    have hDef : 3 ≤ deficit P I n m x + deficit P I n m y + deficit P I n m r := by
      cases hxcol : colour x <;> cases hycol : colour y
      · exact (hxycol (hxcol.trans hycol.symm)).elim
      · rw [hxcol, Bool.not_false] at hxBound
        rw [hycol, Bool.not_true] at hyBound
        exact (midpoint_deficit_ge_three hxP hyP hr (hLocal x) (hLocal y) hCap rfl
          hxBound hyBound hCapR).2
      · rw [hxcol, Bool.not_true] at hxBound
        rw [hycol, Bool.not_false] at hyBound
        exact (midpoint_deficit_ge_three hyP hxP hr (hLocal y) (hLocal x) hCap rfl
          hyBound hxBound hCapR).2.trans_eq (by rw [Nat.add_comm (deficit P I n m y)])
      · exact (hxycol (hxcol.trans hycol.symm)).elim
    exact no_external_midpoint
      (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩)
      (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hy).2⟩)
      (mem_sdiff.mpr ⟨mem_univ _, fun h =>
        hr ((insert_subset edge.left_mem (singleton_subset_iff.mpr edge.right_mem)) h)⟩)
      hxyne hxrne hyrne hDef hBudget
  have singleton_case {a b : Q 4} (e : UniqueOppositeEdge P colour a b)
      (hAB : n a + n b ≤ 13) (hMinor : ∀ p ∈ P, p ≠ a → colour p ≠ colour a) : False := by
    let s := colour a
    let S := (univ : Finset (Q 4)) \ P
    let R := P \ {a,b}
    let X := S.filter (fun p => ∀ i : Fin 4, flip p i ∉ R)
    let ε := 13 - (n a + n b)
    let t := (∑ p ∈ P, slack n m p) + ∑ p ∈ S, deficit P I n m p
    have hab : a ≠ b := fun h => e.opposite (congrArg colour h)
    obtain ⟨hI, hExt⟩ := exterior e hAB
    have hX : X.card ≤ 1 :=
      single_minority_sparse_mixed_neighbours e hP hMinor (fun _ h => off_interior hI h)
    have hS : S.card = 8 := by
      rw [show S = univ \ P from rfl, card_sdiff_of_subset (subset_univ P), card_univ, h16, hP]
    have hR (q : Q 4) (hq : q ∈ R) : colour q = !s :=
      hColourNe ((hMinor q (mem_sdiff.mp hq).1
        (fun h => (mem_sdiff.mp hq).2 (by simp [h]))).symm)
    have hPair (p : Q 4) : chosen s p + chosen (!s) p = n p := by
      cases hs : s <;> simp [n, hs, Nat.add_comm]
    have hMinorFive : (fiveBanks S (chosen s)).card ≤ 1 := by
      refine minority_five_banks_card_le_one (adj := fun p q => hammingDist p q = 1)
        hX ?_ (fun _ h => big hI hExt h) ?_
      · intro p hp hpx
        have hFail : ¬ ∀ i : Fin 4, flip p i ∉ R := fun h =>
          hpx (mem_filter.mpr ⟨hp,h⟩)
        obtain ⟨i, hi⟩ := not_forall.mp hFail
        exact ⟨flip p i, of_not_not hi, BalancedCriticalSpectrum.flip_adj p i⟩
      · intro p hp q hq hadj h5
        obtain ⟨i, hi⟩ := hflip hadj
        subst q
        exact hExpose s p i (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).1 (hR _ hq) h5
    have hε : ε + (n a + n b) = 13 := by dsimp only [ε]; omega
    obtain ⟨hMixedCount, hPureCount⟩ :=
      single_minority_chosen_budgets h16 hP hab e.left_mem e.right_mem hε hN hM hLocal hCap
    have hMajFive : 5 ≤ (fiveBanks S (chosen (!s))).card + t := by
      refine majority_five_banks_add_slack hS hMinorFive ?_ ?_ ?_
      · intro p hp
        rw [hPair]
        exact hMixed p (mem_sdiff.mp hp).2
      · intro p hp hh
        rw [hPair] at hh
        have h := hShape p (mem_sdiff.mp hp).2 hh
        cases hs : s <;> simpa [hs, or_comm] using h
      · simpa only [hPair] using hMixedCount
    have hFreeMajor := majority_free_budget hP hab e.left_mem e.right_mem
      (show chosen (!s) a = 0 from hPure a e.left_mem)
      (fun p hp => (hR p hp) ▸ hcol p (mem_sdiff.mp hp).1)
      (fun p hp => (hR p hp) ▸ hExposed p (mem_sdiff.mp hp).1 (off_interior hI hp))
      (hFree (!s)) (fun p hp h => hFive (!s) p (mem_sdiff.mp hp).2 h)
      (hChosen (!s)) (hTotal (!s))
    have hDirections : d s + d (!s) = 43 := by
      cases hs : s <;> simpa [hs, Nat.add_comm] using hDir
    exact no_single_minority_of_free_budget hPureCount hMajFive hFreeMajor hDirections (hOrder s)
  by_cases hLeft : ∃ x ∈ P \ {u,v}, colour x = colour u
  · by_cases hRight : ∃ y ∈ P \ {u,v}, colour y ≠ colour u
    · exact hNoBoth hLeft hRight
    · apply singleton_case edge.symm (by omega)
      intro p hp hpv hpc
      have hpu : p ≠ u := fun h => edge.opposite (h ▸ hpc)
      have hpR : p ∈ P \ {u,v} := mem_sdiff.mpr ⟨hp, by simp [hpu,hpv]⟩
      exact hRight ⟨p, hpR, fun h => edge.opposite (h.symm.trans hpc)⟩
  · apply singleton_case edge hBound
    intro p hp hpu hpc
    have hpv : p ≠ v := fun h => edge.opposite (h ▸ hpc).symm
    exact hLeft ⟨p, mem_sdiff.mpr ⟨hp, by simp [hpu,hpv]⟩, hpc⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges
