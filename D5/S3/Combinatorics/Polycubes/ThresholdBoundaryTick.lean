/- GID: D5/S3/Combinatorics/Polycubes/ThresholdBoundaryTick
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdBoundaryTick
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Floor.Ring, mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Two-change threshold covers preserve the floored tick for odd radius at least three with at most radius plus five axes. -/

import D5.S3.Combinatorics.Polycubes.ThresholdRelaxedTick
import D5.S3.Combinatorics.Polycubes.ThresholdComplementRows
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card

/-! At the next axis count the nested carrier count exhausts the axes.
Complementary anchors then exclude the two parity minima. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdBoundaryTick

open Finset
open IntervalRowFiber IntervalThresholdObstruction MembershipParityFill
open IntervalGroupedScore GroupedFillTick ThresholdPairCarriers ThresholdPairOptima
open ThresholdComplementRows ThresholdRelaxedTick

private theorem nested_boundary_obstruction {k n r : ℕ}
    {w : Fin k → ℕ} {q target : ℕ} (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (width : k = r + 5) (rge : 3 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T)
    {A B C D : Finset (Fin k)} (aMin : minimalWinner w q A) (bMin : minimalWinner w q B)
    (cMin : minimalWinner w q C) (dMin : minimalWinner w q D) (acNe : A ≠ C)
    (acCost : carrierCost r A C = target) (bdCost : carrierCost r B D = target)
    (acParity : A.card % 2 = C.card % 2)
    (bParity : B.card % 2 ≠ A.card % 2) (dParity : D.card % 2 ≠ A.card % 2)
    (unions : A ∪ C ⊆ B ∪ D) (intersections : B ∩ D ⊂ A ∩ C) : False := by
  classical
  let K := B ∩ D
  let I := (A ∩ C) \ K
  let L := A \ C
  let R := C \ A
  have Ipos : 0 < I.card := by
    rw [card_pos]
    by_contra! h
    exact (Finset.ssubset_iff_subset_ne.mp intersections).2
      (subset_antisymm intersections.subset (sdiff_eq_empty_iff_subset.mp h))
  have Lpos : 0 < L.card := by
    rw [card_pos]
    by_contra! h
    exact cMin.2 A (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_eq_empty_iff_subset.mp h, acNe⟩) aMin.1
  have Rpos : 0 < R.card := by
    rw [card_pos]
    by_contra! h
    exact aMin.2 C (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_eq_empty_iff_subset.mp h, acNe.symm⟩) cMin.1
  have coreCard : I.card + K.card = (A ∩ C).card := card_sdiff_add_card_eq_card intersections.subset
  have aCard : L.card + (A ∩ C).card = A.card := card_sdiff_add_card_inter A C
  have cCard : R.card + (A ∩ C).card = C.card := by
    simpa only [inter_comm C A] using card_sdiff_add_card_inter C A
  have pairCount := card_union_add_card_inter A C
  have bdCard := card_sdiff_add_card_eq_card unions
  rw [card_pair_optima_of_nested_carriers unions intersections.subset (acCost.trans bdCost.symm)] at bdCard
  change r * I.card + (A ∪ C).card = (B ∪ D).card at bdCard
  have boundAxes : (B ∪ D).card ≤ k := by simpa using card_le_univ (B ∪ D)
  have iOne : I.card = 1 := by
    by_contra h
    have more : 2 ≤ I.card := by omega
    have mul := Nat.mul_le_mul_left r more
    omega
  rw [iOne, Nat.mul_one] at bdCard
  have cases : L.card + R.card = 2 ∨ L.card + R.card = 4 := by omega
  rcases cases with narrow | wide
  · have lOne : L.card = 1 := by omega
    have rOne : R.card = 1 := by omega
    obtain ⟨t, tEq⟩ := card_eq_one.mp iOne
    obtain ⟨x, xEq⟩ := card_eq_one.mp lOne
    obtain ⟨y, yEq⟩ := card_eq_one.mp rOne
    have tI : t ∈ I := by rw [tEq]; simp
    have xL : x ∈ L := by rw [xEq]; simp
    have yR : y ∈ R := by rw [yEq]; simp
    obtain ⟨tAC,tN⟩ := mem_sdiff.mp tI
    obtain ⟨xA,xC⟩ := mem_sdiff.mp xL
    obtain ⟨yC,yA⟩ := mem_sdiff.mp yR
    have xy : x ≠ y := fun e => xC (e.symm ▸ yC)
    have xt : x ≠ t := fun e => xC (e.symm ▸ (mem_inter.mp tAC).2)
    have yt : y ≠ t := fun e => yA (e.symm ▸ (mem_inter.mp tAC).1)
    have Ksub : K ⊆ A ∩ C := intersections.subset
    have xN : x ∉ K := fun h => xC (mem_inter.mp (Ksub h)).2
    have yN : y ∉ K := fun h => yA (mem_inter.mp (Ksub h)).1
    have xCover := unions (mem_union_left _ xA)
    have yCover := unions (mem_union_right _ yC)
    have tCover := unions (mem_union_left _ (mem_inter.mp tAC).1)
    have acEq : A ∩ C = K ∪ {t} := by
      have h := sdiff_union_of_subset Ksub
      change I ∪ K = _ at h
      rw [tEq, union_comm] at h
      exact h.symm
    have aEq : A = K ∪ {x,t} := by
      have h : L ∪ (A ∩ C) = A := sdiff_union_inter A C
      rw [xEq, acEq] at h
      rw [← h]
      ext i
      simp only [mem_union, mem_insert, mem_singleton]
      tauto
    have cEq : C = K ∪ {y,t} := by
      have h : R ∪ (A ∩ C) = C := by
        simpa only [inter_comm C A] using sdiff_union_inter C A
      rw [yEq, acEq] at h
      rw [← h]
      ext i
      simp only [mem_union, mem_insert, mem_singleton]
      tauto
    have oddB : Odd (B \ K).card := by
      have h := card_sdiff_add_card_eq_card (inter_subset_left : K ⊆ B)
      change (B \ K).card + K.card = B.card at h
      rw [Nat.odd_iff]
      omega
    have oddD : Odd (D \ K).card := by
      have h := card_sdiff_add_card_eq_card (inter_subset_right : K ⊆ D)
      change (D \ K).card + K.card = D.card at h
      rw [Nat.odd_iff]
      omega
    rcases mem_union.mp tCover with tB | tD
    · exact two_twinned_small_rows_impossible w q rows complete bound D B x y t xy xt yt
        (by simpa [K, inter_comm] using xN) (by simpa [K, inter_comm] using yN)
        (by simpa [K, inter_comm] using tN)
        (by simpa [union_comm] using xCover) (by simpa [union_comm] using yCover) tB
        (by simpa [K, inter_comm] using oddD) (by simpa [K, inter_comm] using oddB)
        (by rw [inter_comm]; exact aEq ▸ aMin) (by rw [inter_comm]; exact cEq ▸ cMin) dMin bMin
    · exact two_twinned_small_rows_impossible w q rows complete bound B D x y t xy xt yt
        xN yN tN xCover yCover tD oddB oddD (aEq ▸ aMin) (cEq ▸ cMin) bMin dMin
  · have noK : K.card = 0 := by omega
    have allBD : B ∪ D = univ := eq_of_subset_of_card_le (subset_univ _) (by simp; omega)
    have noBD : B ∩ D = ∅ := card_eq_zero.mp noK
    have dComp : D = Bᶜ := by
      ext j
      rw [mem_compl]
      constructor
      · intro jD jB
        have h := mem_inter.mpr ⟨jB,jD⟩
        rw [noBD] at h
        exact notMem_empty j h
      · intro jB
        have h : j ∈ B ∪ D := by rw [allBD]; simp
        exact (mem_union.mp h).resolve_left jB
    have costK : carrierCost r B D = k := by simp [carrierCost, allBD, noBD]
    have key : ∀ S T, minimalWinner w q S → minimalWinner w q T → k ≤ carrierCost r S T := by
      intro S T sm tm
      have result := minimum S T sm tm
      omega
    exact complementary_boundary_obstruction rows complete bound (by omega) (by omega) key
      aMin bMin cMin (dComp ▸ dMin) bParity (dComp ▸ dParity) acParity
      (by omega) (by omega) (by omega) (by omega)

/-- The real score recovers the grid tick through radius plus five axes. -/
theorem boundary_threshold_equal_floored_tick {k m r : ℕ}
    (w : Fin k → ℕ) (q D : ℕ)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (threshold : ∀ S, S ∈ M ↔ minimalWinner w q S)
    (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2)
    (rge : 3 ≤ r) (odd : r % 2 = 1) (rlarge : k ≤ r + 5) :
    ∃ s : ℝ, IsGreatest (realScores M r rows) s ∧
      rectangleTick D r M rows = some (⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + s) / 2⌋.toNat) := by
  apply threshold_equal_floored_tick_of_pair_exclusion w q D rows onto threshold bound odd
  intro target minimum existsOptima
  let R i := (rows i).val
  have complete (S : Finset (Fin k)) : minimalWinner w q S ↔ ∃ i, R i = S := by
    rw [← threshold]
    constructor
    · intro hS
      obtain ⟨i, hi⟩ := onto ⟨S, hS⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (rows i).property
  have lower := lower_bound_for_opposite_parity_minimal_winner_pairs
    (lower := r + 6) w q target R complete (axis_changes_of_group_changes rows bound)
    minimum existsOptima rge odd
    (fun A B C D ⟨aMin, bMin, cMin, dMin, aVal, bVal, acPar, bdPar, abPar⟩ acNe u i => by
      have narrower := threshold_narrow_radius_for_nested_pair_gap
        w q R complete (axis_changes_of_group_changes rows bound) A B C D acNe u i
        (aVal.trans bVal.symm) acPar abPar.symm (by simpa only [← bdPar] using abPar.symm)
        aMin bMin cMin dMin rge
      by_contra! small
      have width : k = r + 5 := by omega
      exact nested_boundary_obstruction R complete (axis_changes_of_group_changes rows bound)
        width rge minimum aMin bMin cMin dMin acNe aVal bVal acPar abPar.symm
        (by simpa only [← bdPar] using abPar.symm) u i)
  omega


end D5.S3.Combinatorics.Polycubes.ThresholdBoundaryTick
