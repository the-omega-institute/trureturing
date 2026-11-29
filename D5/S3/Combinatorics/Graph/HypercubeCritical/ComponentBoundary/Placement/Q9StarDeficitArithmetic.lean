/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9StarDeficitArithmetic
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Fin.VecNotation]
   utility: none
   digest: Hole and free-edge counts exclude a pure star among six pure fibres. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Lean.Elab.Tactic.Omega

/-! The local hole and free-edge counts exclude a pure star among six pure fibres. -/

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9StarDeficitArithmetic

/-- Free-edge cap of a pure boundary fibre with `h` holes. -/
def boundaryCap (h : Nat) : Nat :=
  if h = 2 then 3 else if h = 5 then 16
  else min (5 * h - 6) (3 * (16 - h))

private theorem boundaryCap_linear (h : Nat) (hh : 2 ≤ h) :
    boundaryCap h + 6 ≤ 5 * h := by
  by_cases hs : h ≤ 5
  · interval_cases h <;> decide
  · have hcap : boundaryCap h ≤ 5 * h - 6 := by
      simpa only [boundaryCap, ite_eq_right (show h ≠ 2 by omega),
        ite_eq_right (show h ≠ 5 by omega)] using
        (min_le_left (5 * h - 6) (3 * (16 - h)))
    omega

private abbrev sumFour (f : Fin 4 → Nat) : Nat := f 0 + f 1 + f 2 + f 3

private abbrev localBase (c t : Nat) : Nat := 9 * (16 - c) + 5 * t

private abbrev edgeUpper (t : Nat) (h : Fin 4 → Nat) : Nat :=
  min (3 * t) (sumFour (fun i => min (h i) t) - t)

/-- A bank with at least `a` outside holes spends at least `(6 - h i) * a` of the
available budget in the local inequality. -/
private abbrev eligible (c t : Nat) (h : Fin 4 → Nat) (a : Nat) : Finset (Fin 4) :=
  univ.filter (fun i => (6 - h i) * a ≤ 5 * sumFour h - localBase c t)

private abbrev rowObstruction (c t : Nat) (h : Fin 4 → Nat) : Prop :=
  ((eligible c t h 2).card < 2 ∧ edgeUpper t h < 2 * (16 - c)) ∨
  ((eligible c t h 3).card < 3 ∧ edgeUpper t h < 16 - c)

private def checkProfile (c q t : Nat) (h : Fin 4 → Nat) : Bool :=
  decide (localBase c t + sumFour (fun i => (6 - h i) * (h i - t)) ≤ 5 * sumFour h →
    65 ≤ edgeUpper t h + boundaryCap q + sumFour (fun i => boundaryCap (h i)) →
    rowObstruction c t h)

private abbrev totalLower (c q t : Nat) : Nat :=
  max ((localBase c t + 4) / 5) ((89 - (3 * t + boundaryCap q) + 4) / 5)

/-- At fixed total `H`, each range leaves at least two holes for every later bank. -/
private def checkTotal (c q t H : Nat) : Bool :=
  (List.range' 2 (H - 7)).all fun w =>
    (List.range' 2 (H - w - 5)).all fun x =>
      (List.range' 2 (H - w - x - 3)).all fun y =>
        checkProfile c q t ![w, x, y, H - (w + x + y)]

private def checkTotals (c q t : Nat) : Bool :=
  (List.range' (totalLower c q t) (28 - c - q - totalLower c q t)).all
    (checkTotal c q t)

private def checkAll : Bool :=
  (List.range' 5 7).all fun c =>
    (List.range' 2 3).all fun q =>
      (List.range 6).all fun t => checkTotals c q t

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Evaluate the bounded ordered four-fibre profiles.
private theorem checkAll_eq_true : checkAll = true := by
  decide +kernel

private theorem checkProfile_eq_true (c q t : Nat) (h : Fin 4 → Nat)
    (hc₀ : 5 ≤ c) (hc₁ : c ≤ 11) (hq₀ : 2 ≤ q) (hq₁ : q ≤ 4) (ht : t ≤ 5)
    (hh : ∀ i, 2 ≤ h i) (hlo : totalLower c q t ≤ sumFour h)
    (hhi : c + q + sumFour h ≤ 27) : checkProfile c q t h = true := by
  have hall := checkAll_eq_true
  unfold checkAll at hall
  have hc := List.all_eq_true.mp hall c (List.mem_range'_1.mpr ⟨hc₀, by omega⟩)
  have hq := List.all_eq_true.mp hc q (List.mem_range'_1.mpr ⟨hq₀, by omega⟩)
  have ht' := List.all_eq_true.mp hq t (List.mem_range.mpr (by omega))
  unfold checkTotals at ht'
  let H := sumFour h
  change totalLower c q t ≤ H at hlo
  change c + q + H ≤ 27 at hhi
  have hH : H ∈ List.range' (totalLower c q t) (28 - c - q - totalLower c q t) :=
    List.mem_range'_1.mpr ⟨hlo, by omega⟩
  have htotal := List.all_eq_true.mp ht' H hH
  unfold checkTotal at htotal
  have hsum : H = h 0 + h 1 + h 2 + h 3 := rfl
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  have h3 := hh 3
  have hw := List.all_eq_true.mp htotal (h 0)
    (List.mem_range'_1.mpr ⟨h0, by omega⟩)
  have hx := List.all_eq_true.mp hw (h 1) (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  have hy := List.all_eq_true.mp hx (h 2) (List.mem_range'_1.mpr ⟨h2, by omega⟩)
  have last : H - (h 0 + h 1 + h 2) = h 3 := by omega
  rw [last] at hy
  have vec : (![h 0, h 1, h 2, h 3] : Fin 4 → Nat) = h := by
    funext i
    fin_cases i <;> rfl
  exact vec ▸ hy

/-- The pointwise row relation forces at least `4-a` free neighbors per occupied point
when fewer than `a` banks have at least `a` holes outside the center bank. -/
theorem edgeLower_of_row {α : Type*} (L : Finset α) (r : α → Nat) (u : Fin 4 → Nat)
    (row : ∀ x ∈ L, 3 - r x ≤ (univ.filter (fun i => 3 - r x ≤ u i)).card)
    {a : Nat} (ha : 1 ≤ a) (hfew : (univ.filter (fun i => a ≤ u i)).card < a) :
    (4 - a) * L.card ≤ ∑ x ∈ L, r x := by
  have hpoint (x : α) (hx : x ∈ L) : 4 - a ≤ r x := by
    by_cases hax : a ≤ 3 - r x
    · have hsub : (univ.filter (fun i => 3 - r x ≤ u i)) ⊆
          (univ.filter (fun i => a ≤ u i)) := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ i, hax.trans (mem_filter.mp hi).2⟩
      exact ((not_le_of_gt hfew) (hax.trans ((row x hx).trans (card_le_card hsub)))).elim
    · omega
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using (sum_le_sum hpoint :
    (∑ _x ∈ L, (4 - a)) ≤ ∑ x ∈ L, r x)

/-- The incidence and edge budgets of a pure star in the six-pure branch are contradictory.
The row lower bound is needed only at thresholds two and three. -/
theorem no_pure_star (c q t e : Nat) (h u : Fin 4 → Nat)
    (hc : c ≤ 15) (hq : 2 ≤ q) (hh : ∀ i, 2 ≤ h i)
    (hbudget : c + q + (∑ i, h i) ≤ 27)
    (hdegree : e ≤ 3 * t)
    (hhits : e + t = ∑ i, (h i - u i))
    (hhitBound : ∀ i, h i - u i ≤ t)
    (hlocal : 9 * (16 - c) + 5 * t + (∑ i, (6 - h i) * u i) ≤ 5 * (∑ i, h i))
    (hglobal : 65 ≤ e + boundaryCap q + (∑ i, boundaryCap (h i)))
    (hrow : ∀ a : Nat, 1 ≤ a → a ≤ 3 →
      (univ.filter (fun i => a ≤ u i)).card < a → (4 - a) * (16 - c) ≤ e) : False := by
  have hcaps : sumFour (fun i => boundaryCap (h i)) + 24 ≤ 5 * sumFour h := by
    have h0 := boundaryCap_linear (h 0) (hh 0)
    have h1 := boundaryCap_linear (h 1) (hh 1)
    have h2 := boundaryCap_linear (h 2) (hh 2)
    have h3 := boundaryCap_linear (h 3) (hh 3)
    change boundaryCap (h 0) + boundaryCap (h 1) + boundaryCap (h 2) +
      boundaryCap (h 3) + 24 ≤ 5 * sumFour h
    unfold sumFour
    omega
  have hqcap := boundaryCap_linear q hq
  simp only [Fin.sum_univ_four] at hbudget hglobal
  have hl : localBase c t ≤ 5 * sumFour h := by
    simp only [Fin.sum_univ_four] at hlocal
    exact le_trans (Nat.le_add_right _ _) hlocal
  have hcq : 13 * c + 15 * q ≤ 173 := by
    dsimp only [localBase, sumFour] at hl hcaps
    omega
  have hct : 9 + 5 * q + 5 * t ≤ 4 * c := by
    dsimp only [localBase, sumFour] at hl
    omega
  have hlo : totalLower c q t ≤ sumFour h := by
    apply max_le
    · omega
    · dsimp only [sumFour] at hcaps ⊢
      omega
  have hcheck := checkProfile_eq_true c q t h (by omega) (by omega) hq
    (by omega) (by omega) hh hlo hbudget
  have hcharge : localBase c t + sumFour (fun i => (6 - h i) * (h i - t)) ≤
      5 * sumFour h := by
    have hsum : (∑ i, (6 - h i) * (h i - t)) ≤ ∑ i, (6 - h i) * u i :=
      sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by have := hhitBound i; omega)
    simp only [Fin.sum_univ_four] at hsum hlocal
    exact (Nat.add_le_add_left hsum _).trans hlocal
  have he : e ≤ edgeUpper t h := by
    have hsum : (∑ i, (h i - u i)) ≤ ∑ i, min (h i) t := by
      exact sum_le_sum (s := (univ : Finset (Fin 4))) fun i _ => le_min (Nat.sub_le _ _) (hhitBound i)
    rw [← hhits, Fin.sum_univ_four] at hsum
    exact le_min hdegree (Nat.le_sub_of_add_le hsum)
  have hscore : 65 ≤ edgeUpper t h + boundaryCap q +
      sumFour (fun i => boundaryCap (h i)) :=
    hglobal.trans (Nat.add_le_add_right (Nat.add_le_add_right he _) _)
  have hobs : rowObstruction c t h := by
    unfold checkProfile at hcheck
    exact (of_decide_eq_true hcheck) hcharge hscore
  have heligible (a : Nat) : (univ.filter (fun i => a ≤ u i)) ⊆ eligible c t h a := by
    intro i hi
    have ha := (mem_filter.mp hi).2
    have hsingle : (6 - h i) * u i ≤ ∑ j, (6 - h j) * u j :=
      single_le_sum (f := fun j : Fin 4 => (6 - h j) * u j)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hroom' := (Nat.add_le_add_left hsingle (localBase c t)).trans hlocal
    rw [Fin.sum_univ_four h] at hroom'
    have hroom := Nat.le_sub_of_add_le' hroom'
    exact mem_filter.mpr ⟨mem_univ i, (Nat.mul_le_mul_left _ ha).trans hroom⟩
  rcases hobs with ⟨hcount, hlt⟩ | ⟨hcount, hlt⟩
  · have hle := hrow 2 (by decide) (by decide) ((card_le_card (heligible 2)).trans_lt hcount)
    exact (not_le_of_gt hlt) (hle.trans he)
  · have hle := hrow 3 (by decide) (by decide) ((card_le_card (heligible 3)).trans_lt hcount)
    exact (not_le_of_gt hlt) (by simpa using hle.trans he)

#print axioms no_pure_star

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9StarDeficitArithmetic
