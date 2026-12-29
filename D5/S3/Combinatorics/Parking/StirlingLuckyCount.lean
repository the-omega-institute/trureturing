/- GID: D5/S3/Combinatorics/Parking/StirlingLuckyCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingLuckyCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Fintype.BigOperators]
   utility: none
   digest: An exact recurrence counts Stirling permutations by their number of lucky cars. -/

import D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum

/-
proof_shape: result: content
escape_witness: the verified update of the joint overflow vector and lucky count
under insertion of the maximum pair, followed by the weighted finite recurrence.
admission_basis: open-problem-resolution (issue #47988)
Direct frozen dependency: D5/S3/Combinatorics/StirlingLuckyDisplacementSpectrum
-/
namespace D5.S3.Combinatorics.Parking.StirlingLuckyCount.ParkingPrefix

private theorem mem_le_occBound {occ : List Nat} {p s : Nat} (hs : s ∈ occ) :
    s ≤ occBound occ p := by
  induction occ with
  | nil => cases hs
  | cons a rest ih =>
      rw [occBound, List.foldr_cons]
      rcases List.mem_cons.mp hs with h | h
      · subst s
        exact le_max_left _ _
      · exact le_trans (ih h) (le_max_right _ _)

/-- A vacant fuel endpoint rules out exhaustion at an occupied spot. -/
private theorem freeFrom_spec (occ : List Nat) (fuel start : Nat)
    (hEnd : start + fuel ∉ occ) :
    start ≤ freeFrom fuel occ start ∧ freeFrom fuel occ start ∉ occ ∧
      ∀ s, start ≤ s → s < freeFrom fuel occ start → s ∈ occ := by
  induction fuel generalizing start with
  | zero =>
      simp only [freeFrom, Nat.add_zero] at hEnd ⊢
      exact ⟨le_rfl, hEnd, fun _ h₁ h₂ => ((Nat.not_lt_of_ge h₁) h₂).elim⟩
  | succ fuel ih =>
      by_cases hStart : start ∈ occ
      · rw [freeFrom, ite_eq_left hStart]
        have hNext : start + 1 + fuel ∉ occ := by
          rwa [show start + 1 + fuel = start + (fuel + 1) by omega]
        obtain ⟨hLower, hVacant, hSkipped⟩ := ih (start + 1) hNext
        refine ⟨by omega, hVacant, ?_⟩
        intro s hs hs'
        by_cases h : s = start
        · simpa only [h] using hStart
        · exact hSkipped s (by omega) hs'
      · rw [freeFrom, ite_eq_right hStart]
        exact ⟨le_rfl, hStart, fun _ h₁ h₂ => ((Nat.not_lt_of_ge h₁) h₂).elim⟩

/-- The production search returns the least vacant spot at or above the preference. -/
private theorem firstFree_spec (occ : List Nat) (p : Nat) :
    p ≤ firstFree occ p ∧ firstFree occ p ∉ occ ∧
      ∀ s, p ≤ s → s < firstFree occ p → s ∈ occ := by
  apply freeFrom_spec
  intro hMem
  have hBound : p + (occBound occ p + 1) ≤ occBound occ p := mem_le_occBound hMem
  omega

/-- Equal occupied prefixes give equal visible assignments and equal updated prefixes.
    An assignment above the cutoff is represented by `none`. -/
private theorem firstFree_prefix_step {n p : Nat} {occ occ' : List Nat}
    (hAgree : ∀ s ≤ n, s ∈ occ ↔ s ∈ occ') :
    let a := firstFree occ p
    let b := firstFree occ' p
    ((if a ≤ n then some a else none) = (if b ≤ n then some b else none)) ∧
      (∀ s ≤ n, s ∈ a :: occ ↔ s ∈ b :: occ') := by
  dsimp only
  obtain ⟨hpa, haVacant, haSkipped⟩ := firstFree_spec occ p
  obtain ⟨hpb, hbVacant, hbSkipped⟩ := firstFree_spec occ' p
  have hba (ha : firstFree occ p ≤ n) : firstFree occ' p ≤ firstFree occ p := by
    by_contra! h
    exact haVacant ((hAgree _ ha).mpr (hbSkipped _ hpa h))
  have hab (hb : firstFree occ' p ≤ n) : firstFree occ p ≤ firstFree occ' p := by
    by_contra! h
    exact hbVacant ((hAgree _ hb).mp (haSkipped _ hpb h))
  by_cases ha : firstFree occ p ≤ n
  · have hb := le_trans (hba ha) ha
    have hEq := le_antisymm (hab hb) (hba ha)
    refine ⟨by rw [hEq], ?_⟩
    intro s hs
    simp only [List.mem_cons, hAgree s hs, hEq]
  · have hb : ¬ firstFree occ' p ≤ n := fun hb => ha (le_trans (hab hb) hb)
    refine ⟨by simp [ha, hb], ?_⟩
    intro s hs
    have hsa : s ≠ firstFree occ p := by omega
    have hsb : s ≠ firstFree occ' p := by omega
    simpa only [List.mem_cons, hsa, hsb, false_or] using hAgree s hs

/-- An above-cutoff preference has no visible assignment and leaves the prefix intact. -/
private theorem firstFree_above_prefix {n p : Nat} (occ : List Nat) (hp : n < p) :
    let a := firstFree occ p
    (if a ≤ n then some a else none) = none ∧
      (∀ s ≤ n, s ∈ a :: occ ↔ s ∈ occ) := by
  dsimp only
  have hLower := (firstFree_spec occ p).1
  have hAbove : ¬ firstFree occ p ≤ n := by omega
  refine ⟨by simp [hAbove], ?_⟩
  intro s hs
  have hsa : s ≠ firstFree occ p := by omega
  simp only [List.mem_cons, hsa, false_or]

end D5.S3.Combinatorics.Parking.StirlingLuckyCount.ParkingPrefix

namespace D5.S3.Combinatorics.Parking.StirlingLuckyCount

private theorem mem_le_order {n x : Nat} {w : List Nat}
    (h : IsStirling n w) (hx : x ∈ w) : x ≤ n := by
  have hpos := List.count_pos_iff.mpr hx
  rw [h.2.1 x] at hpos
  split at hpos <;> omega

/-- The two copies of the greatest letter are adjacent, and occur nowhere else. -/
private theorem stirling_max_pair_split {n : Nat} {w : List Nat}
    (h : IsStirling (n + 1) w) :
    ∃ u v : List Nat, w = u ++ [n + 1, n + 1] ++ v ∧
      n + 1 ∉ u ∧ n + 1 ∉ v := by
  have hc : w.count (n + 1) = 2 := by rw [h.2.1]; simp
  have hm : n + 1 ∈ w := List.count_pos_iff.mp (by omega)
  obtain ⟨u, tail, rfl, hu⟩ := List.eq_append_cons_of_mem hm
  simp only [List.count_append, List.count_eq_zero_of_not_mem hu,
    List.count_cons_self, Nat.zero_add] at hc
  have ht : n + 1 ∈ tail := List.count_pos_iff.mp (by omega)
  obtain ⟨middle, v, rfl⟩ := List.append_of_mem ht
  simp only [List.count_append, List.count_cons_self] at hc
  have hv : n + 1 ∉ v := List.not_mem_of_count_eq_zero (by omega)
  cases middle with
  | nil => exact ⟨u, v, List.append_assoc u [n + 1, n + 1] v |>.symm, hu, hv⟩
  | cons x xs =>
      exfalso
      have hsuffix : List.Sublist [n + 1] (xs ++ (n + 1) :: v) :=
        List.singleton_sublist.mpr List.mem_append_cons_self
      have hs : List.Sublist [n + 1, x, n + 1]
          (u ++ ((n + 1) :: x :: (xs ++ (n + 1) :: v))) :=
        ((hsuffix.cons_cons x).cons_cons (n + 1)).trans (List.sublist_append_right u _)
      have hx : x ∈ u ++ ((n + 1) :: x :: (xs ++ (n + 1) :: v)) :=
        hs.subset (by simp : x ∈ [n + 1, x, n + 1])
      exact h.2.2 (n + 1) x (mem_le_order h hx) hs

/-- Taking the prefix before the first maximum and dropping the pair recover the two parts. -/
private theorem stirling_max_pair_parts {n : Nat} {w u v : List Nat}
    (hw : w = u ++ [n + 1, n + 1] ++ v) (hu : n + 1 ∉ u) :
    w.takeWhile (fun x => x != n + 1) = u ∧
      (w.dropWhile (fun x => x != n + 1)).drop 2 = v := by
  have hp : ∀ x ∈ u, (x != n + 1) = true := by
    intro x hx
    have hne : x ≠ n + 1 := fun e => hu (e ▸ hx)
    simp [hne]
  rw [hw, List.append_assoc, List.takeWhile_append_of_pos hp,
    List.dropWhile_append_of_pos hp]
  simp

/-- Removing the adjacent maximum pair preserves the Stirling conditions at order `n`. -/
private theorem stirling_max_pair_remove {n : Nat} {u v : List Nat}
    (h : IsStirling (n + 1) (u ++ [n + 1, n + 1] ++ v)) :
    IsStirling n (u ++ v) := by
  have hs : List.Sublist (u ++ v) (u ++ [n + 1, n + 1] ++ v) := by
    rw [List.append_assoc]
    exact (List.sublist_append_right [n + 1, n + 1] v).append_left u
  refine ⟨?_, ?_, fun a b hb hpat => h.2.2 a b hb (hpat.trans hs)⟩
  · have hlen := h.1
    simp at hlen ⊢
    omega
  · intro x
    have hc := h.2.1 x
    by_cases hx : x = n + 1
    · subst x
      have hOutside : ¬ (1 ≤ n + 1 ∧ n + 1 ≤ n) := by omega
      simp only [hOutside, ↓reduceIte]
      have hInside : (if 1 ≤ n + 1 ∧ n + 1 ≤ n + 1 then (2 : Nat) else 0) = 2 := by simp
      rw [hInside] at hc
      simp only [List.count_append, List.count_cons_self, List.count_nil] at hc
      rw [List.count_append]
      omega
    · have hrange : (1 ≤ x ∧ x ≤ n + 1) ↔ (1 ≤ x ∧ x ≤ n) := by omega
      simpa [List.count_cons_of_ne (Ne.symm hx), hrange] using hc

private theorem no_max_pattern {m x : Nat} {u v : List Nat}
    (hu : m ∉ u) (hv : m ∉ v) :
    ¬ List.Sublist [m, x, m] (u ++ m :: m :: v) := by
  induction u with
  | nil =>
      intro hpat
      have hc : (m :: v).count m = 1 := by
        rw [List.count_cons_self, List.count_eq_zero_of_not_mem hv]
      cases hpat with
      | cons _ hskip =>
          have hp : List.Sublist [m, m] [m, x, m] :=
            ((List.Sublist.refl [m]).cons x).cons_cons m
          have hle := (hp.trans hskip).count_le m
          rw [hc] at hle
          simp at hle
      | cons_cons _ htail =>
          cases htail with
          | cons _ hskip => exact hv (hskip.subset (by simp))
          | cons_cons _ hlast => exact hv (List.singleton_sublist.mp hlast)
  | cons a u ih =>
      intro hpat
      have hne : m ≠ a := fun e => hu (by simp [e])
      apply ih (fun hm => hu (List.mem_cons_of_mem a hm))
      exact List.Sublist.of_cons_of_ne hne hpat

/-- Inserting a fresh maximum pair at any cut raises the Stirling order by one. -/
private theorem stirling_max_pair_insert {n : Nat} {u v : List Nat}
    (h : IsStirling n (u ++ v)) :
    IsStirling (n + 1) (u ++ [n + 1, n + 1] ++ v) := by
  have hcmax : (u ++ v).count (n + 1) = 0 := by rw [h.2.1]; simp
  have hmem := List.not_mem_of_count_eq_zero hcmax
  refine ⟨?_, ?_, ?_⟩
  · have hlen := h.1
    simp at hlen ⊢
    omega
  · intro x
    by_cases hx : x = n + 1
    · subst x
      have hInside : (if 1 ≤ n + 1 ∧ n + 1 ≤ n + 1 then (2 : Nat) else 0) = 2 := by simp
      rw [hInside]
      simp only [List.count_append, List.count_cons_self, List.count_nil] at hcmax ⊢
      omega
    · have hc := h.2.1 x
      have hrange : (1 ≤ x ∧ x ≤ n + 1) ↔ (1 ≤ x ∧ x ≤ n) := by omega
      simpa [List.count_cons_of_ne (Ne.symm hx), hrange] using hc
  · intro a b hb hpat
    by_cases ha : a = n + 1
    · subst a
      rw [List.append_assoc] at hpat
      exact no_max_pattern
        (fun hm => hmem (List.mem_append_left v hm))
        (fun hm => hmem (List.mem_append_right u hm)) hpat
    · have ha' : a ≤ n := by
        have hamem : a ∈ u ++ [n + 1, n + 1] ++ v := hpat.subset (by simp)
        simp [ha] at hamem
        exact mem_le_order h (List.mem_append.mpr hamem)
      have hb' : b ≠ n + 1 := by omega
      have hfiltered := hpat.filter (fun x => x != n + 1)
      have hself : (u ++ v).filter (fun x => x != n + 1) = u ++ v := by
        apply List.filter_eq_self.mpr
        intro x hx
        have hne : x ≠ n + 1 := fun e => hmem (e ▸ hx)
        simp [hne]
      have hstrip : (u ++ [n + 1, n + 1] ++ v).filter (fun x => x != n + 1) = u ++ v := by
        have hPair : ([n + 1, n + 1] : List Nat).filter (fun x => x != n + 1) = [] := by simp
        simp only [List.filter_append, hPair, List.append_nil]
        rw [← List.filter_append, hself]
      rw [hstrip] at hfiltered
      exact h.2.2 a b hb (by simpa [ha, hb'] using hfiltered)

end D5.S3.Combinatorics.Parking.StirlingLuckyCount
namespace D5.S3.Combinatorics.Parking.StirlingLuckyCount

private def beforeMax (n : Nat) (w : List Nat) : List Nat :=
  w.takeWhile (fun x => x != n + 1)

private def afterMax (n : Nat) (w : List Nat) : List Nat :=
  (w.dropWhile (fun x => x != n + 1)).drop 2

private theorem max_pair_reconstruct {n : Nat} {w : List Nat} (h : IsStirling (n + 1) w) :
    w = beforeMax n w ++ [n + 1, n + 1] ++ afterMax n w := by
  obtain ⟨u, v, hw, hu, _⟩ := stirling_max_pair_split h
  obtain ⟨hbefore, hafter⟩ := stirling_max_pair_parts hw hu
  change w = w.takeWhile (fun x => x != n + 1) ++ [n + 1, n + 1] ++
    (w.dropWhile (fun x => x != n + 1)).drop 2
  rw [hbefore, hafter]
  exact hw

private def removeMaxPair {n : Nat} (w : {w : List Nat // IsStirling (n + 1) w}) :
    {w : List Nat // IsStirling n w} × Fin (2 * n + 1) := by
  let u := beforeMax n w.val
  let v := afterMax n w.val
  have hsplit : IsStirling (n + 1) (u ++ [n + 1, n + 1] ++ v) :=
    max_pair_reconstruct w.property ▸ w.property
  have hremoved := stirling_max_pair_remove hsplit
  exact (⟨u ++ v, hremoved⟩, ⟨u.length, by
    have hlength : u.length + v.length = 2 * n := by
      simpa only [List.length_append] using hremoved.1
    omega⟩)

private def insertMaxPair {n : Nat} (p : {w : List Nat // IsStirling n w} × Fin (2 * n + 1)) :
    {w : List Nat // IsStirling (n + 1) w} :=
  ⟨p.1.val.take p.2.val ++ [n + 1, n + 1] ++ p.1.val.drop p.2.val,
    stirling_max_pair_insert (by simpa only [List.take_append_drop] using p.1.property)⟩

/-- Removing the largest pair records its cut in the smaller Stirling permutation.
The inverse inserts the pair at that cut, including the cuts at either end. -/
private def stirlingMaxPairEquiv (n : Nat) :
    {w : List Nat // IsStirling (n + 1) w} ≃
      ({w : List Nat // IsStirling n w} × Fin (2 * n + 1)) where
  toFun := removeMaxPair
  invFun := insertMaxPair
  left_inv := by
    intro w
    apply Subtype.ext
    let u := beforeMax n w.val
    let v := afterMax n w.val
    change (u ++ v).take u.length ++ [n + 1, n + 1] ++ (u ++ v).drop u.length = w.val
    rw [List.take_left, List.drop_left]
    exact (max_pair_reconstruct w.property).symm
  right_inv := by
    rintro ⟨w, j⟩
    let u := w.val.take j.val
    let v := w.val.drop j.val
    let next := u ++ [n + 1, n + 1] ++ v
    have hcount : w.val.count (n + 1) = 0 := by rw [w.property.2.1]; simp
    have hu : n + 1 ∉ u := fun h =>
      List.not_mem_of_count_eq_zero hcount (List.mem_of_mem_take h)
    obtain ⟨hbefore, hafter⟩ := stirling_max_pair_parts (rfl : next = u ++ [n + 1, n + 1] ++ v) hu
    change beforeMax n next = u at hbefore
    change afterMax n next = v at hafter
    apply Prod.ext
    · apply Subtype.ext
      change beforeMax n next ++ afterMax n next = w.val
      rw [hbefore, hafter]
      exact List.take_append_drop j.val w.val
    · apply Fin.ext
      change (beforeMax n next).length = j.val
      rw [hbefore]
      apply List.length_take_of_le
      have hcut := j.isLt
      rw [w.property.1]
      omega

/-- The inverse equivalence inserts the new maximum at the specified cut. -/
@[simp] private theorem stirlingMaxPairEquiv_symm_val (n : Nat)
    (w : {w : List Nat // IsStirling n w}) (j : Fin (2 * n + 1)) :
    ((stirlingMaxPairEquiv n).symm (w, j)).val =
      w.val.take j.val ++ [n + 1, n + 1] ++ w.val.drop j.val := rfl

end D5.S3.Combinatorics.Parking.StirlingLuckyCount

namespace D5.S3.Combinatorics.Parking.StirlingLuckyCount.VisibleTrace

open ParkingPrefix

/-- Keep the assigned spot exactly when it lies at or below the cutoff. -/
private def visible (n : Nat) (s : Nat) : Option Nat := if s ≤ n then some s else none

/-- Two lots that agree through the cutoff give identical visible traces for the same word. -/
private theorem parkAux_map_visible_eq {n : Nat} (w : List Nat) {occ occ' : List Nat}
    (hAgree : ∀ s ≤ n, s ∈ occ ↔ s ∈ occ') :
    (parkAux w occ).map (visible n) = (parkAux w occ').map (visible n) := by
  induction w generalizing occ occ' with
  | nil => rfl
  | cons p w ih =>
      obtain ⟨hHead, hNext⟩ := firstFree_prefix_step (p := p) hAgree
      exact congrArg₂ List.cons hHead (ih hNext)

/-- Inserting the new maximum pair inserts two invisible assignments at the same cut. -/
private theorem parkAux_insert_max_pair_visible (n : Nat) (u v occ : List Nat) :
    let trace := (parkAux (u ++ v) occ).map (visible n)
    (parkAux (u ++ [n + 1, n + 1] ++ v) occ).map (visible n) =
      trace.take u.length ++ [none, none] ++ trace.drop u.length := by
  induction u generalizing occ with
  | nil =>
      let a := firstFree occ (n + 1)
      let b := firstFree (a :: occ) (n + 1)
      obtain ⟨ha, hOccA⟩ := firstFree_above_prefix occ (Nat.lt_succ_self n)
      obtain ⟨hb, hOccB⟩ := firstFree_above_prefix (a :: occ) (Nat.lt_succ_self n)
      have ha' : visible n a = none := ha
      have hb' : visible n b = none := hb
      have hTail : (parkAux v (b :: a :: occ)).map (visible n) =
          (parkAux v occ).map (visible n) :=
        parkAux_map_visible_eq v (fun s hs => (hOccB s hs).trans (hOccA s hs))
      change visible n a :: visible n b :: (parkAux v (b :: a :: occ)).map (visible n) =
        none :: none :: (parkAux v occ).map (visible n)
      rw [ha', hb', hTail]
  | cons p u ih =>
      simpa only [List.cons_append, List.length_cons, parkAux, List.map_cons,
        List.take_succ_cons, List.drop_succ_cons] using
        congrArg (List.cons (visible n (firstFree occ p))) (ih (firstFree occ p :: occ))

end D5.S3.Combinatorics.Parking.StirlingLuckyCount.VisibleTrace

namespace D5.S3.Combinatorics.Parking.StirlingLuckyCount

/-- Clear the earliest true bit and preserve all other bits. -/
private def clearFirstOne : List Bool → List Bool
  | [] => []
  | true :: bs => false :: bs
  | false :: bs => false :: clearFirstOne bs

/-- An overflow takes the cutoff's successor exactly when that spot is vacant. -/
private theorem firstFree_eq_cutoff_succ_iff {n p : Nat} {occ : List Nat} (hp : p ≤ n + 1) :
    firstFree occ p = n + 1 ↔ n < firstFree occ p ∧ n + 1 ∉ occ := by
  obtain ⟨_, hVacant, hSkipped⟩ := ParkingPrefix.firstFree_spec occ p
  constructor
  · intro h
    rw [h] at hVacant ⊢
    exact ⟨Nat.lt_succ_self _, hVacant⟩
  · rintro ⟨hOverflow, hFree⟩
    have hUpper : firstFree occ p ≤ n + 1 := by
      by_contra! h
      exact hFree (hSkipped _ hp h)
    omega

/-- Raising the cutoff clears the first overflow bit if its successor is initially vacant.
    If the successor is already occupied, every bit is preserved. -/
private theorem parkAux_raise_cutoff {n : Nat} {w occ : List Nat}
    (hw : ∀ p ∈ w, p ≤ n + 1) :
    (parkAux w occ).map (fun s => decide (n + 1 < s)) =
      if n + 1 ∈ occ then (parkAux w occ).map (fun s => decide (n < s))
      else clearFirstOne ((parkAux w occ).map (fun s => decide (n < s))) := by
  induction w generalizing occ with
  | nil => simp [parkAux, clearFirstOne]
  | cons p w ih =>
      have hp := hw p (List.mem_cons_self)
      have ht : ∀ q ∈ w, q ≤ n + 1 := fun q hq => hw q (List.mem_cons_of_mem p hq)
      let s := firstFree occ p
      change
        decide (n + 1 < s) :: (parkAux w (s :: occ)).map (fun a => decide (n + 1 < a)) =
          if n + 1 ∈ occ then decide (n < s) :: (parkAux w (s :: occ)).map (fun a => decide (n < a))
          else clearFirstOne (decide (n < s) :: (parkAux w (s :: occ)).map (fun a => decide (n < a)))
      rw [ih (occ := s :: occ) ht]
      by_cases hOcc : n + 1 ∈ occ
      · have hOcc' := List.mem_cons_of_mem s hOcc
        have hNe : s ≠ n + 1 := by
          intro h
          have hsOcc : s ∈ occ := h.symm ▸ hOcc
          exact (ParkingPrefix.firstFree_spec occ p).2.1 hsOcc
        have hSame : (n + 1 < s) ↔ (n < s) := by omega
        simp [hOcc, hOcc', hSame]
      · by_cases hOverflow : n < s
        · have hEq : s = n + 1 := (firstFree_eq_cutoff_succ_iff hp).mpr ⟨hOverflow, hOcc⟩
          simp [hOcc, hEq, clearFirstOne]
        · have hBelow : ¬ n + 1 < s := by omega
          have hNe : n + 1 ≠ s := by omega
          have hOcc' : n + 1 ∉ s :: occ := by simp [hNe, hOcc]
          simp [hOcc, hOcc', hOverflow, hBelow, clearFirstOne]

/-- In an initially empty lot, raising the cutoff clears the first overflow bit. -/
private theorem spots_raise_cutoff {n : Nat} {w : List Nat} (hw : ∀ p ∈ w, p ≤ n + 1) :
    (spots w).map (fun s => decide (n + 1 < s)) =
      clearFirstOne ((spots w).map (fun s => decide (n < s))) := by
  simpa [spots] using (parkAux_raise_cutoff (occ := []) hw)

/-- The car with preference `n + 1` after `u` takes its preferred spot exactly when
    that spot was initially vacant and every car in `u` stayed at or below `n`. -/
private theorem parkAux_next_at_cutoff_succ_iff {n : Nat} {u v occ : List Nat}
    (hu : ∀ p ∈ u, p ≤ n + 1) :
    (parkAux (u ++ (n + 1) :: v) occ)[u.length]? = some (n + 1) ↔
      n + 1 ∉ occ ∧ ∀ s ∈ parkAux u occ, s ≤ n := by
  induction u generalizing occ with
  | nil =>
      have hLower := (ParkingPrefix.firstFree_spec occ (n + 1)).1
      have hOverflow : n < firstFree occ (n + 1) := by omega
      simpa [parkAux, hOverflow] using
        (firstFree_eq_cutoff_succ_iff (occ := occ) (p := n + 1) le_rfl)
  | cons p u ih =>
      have hp := hu p (List.mem_cons_self)
      have ht : ∀ q ∈ u, q ≤ n + 1 := fun q hq => hu q (List.mem_cons_of_mem p hq)
      simp only [List.cons_append, List.length_cons, parkAux, List.getElem?_cons_succ,
        ih ht, List.forall_mem_cons]
      simp only [List.mem_cons, not_or]
      have hEq := firstFree_eq_cutoff_succ_iff (occ := occ) hp
      rw [eq_comm (a := n + 1), hEq]
      constructor
      · rintro ⟨⟨hNotTaken, hVacant⟩, hTail⟩
        exact ⟨hVacant, Nat.le_of_not_gt (fun h => hNotTaken ⟨h, hVacant⟩), hTail⟩
      · rintro ⟨hVacant, hBelow, hTail⟩
        exact ⟨⟨fun h => Nat.not_lt_of_ge hBelow h.1, hVacant⟩, hTail⟩

/-- From an empty lot, a car with preference `n + 1` is lucky precisely when it is
    the first overflow above `n`. -/
private theorem spots_next_lucky_iff_first_overflow {n : Nat} {u v : List Nat}
    (hu : ∀ p ∈ u, p ≤ n + 1) :
    (spots (u ++ (n + 1) :: v))[u.length]? = some (n + 1) ↔
      ∀ s ∈ spots u, s ≤ n := by
  simpa [spots] using (parkAux_next_at_cutoff_succ_iff (v := v) (occ := []) hu)

end D5.S3.Combinatorics.Parking.StirlingLuckyCount

namespace D5.S3.Combinatorics.Parking.StirlingLuckyCount.LuckyTrace

open ParkingPrefix

/-- Lucky arrivals in a production trace with an arbitrary starting lot. -/
private def luckyFrom (w occ : List Nat) : Nat :=
  ((parkAux w occ).zipWith (fun s p => decide (s = p)) w).count true

/-- Occupancy after a run, in the order used by `parkAux`. -/
private def occupiedAfter (w occ : List Nat) : List Nat :=
  (parkAux w occ).reverseAux occ

private theorem firstFree_eq_preference (occ : List Nat) (p : Nat) :
    firstFree occ p = p ↔ p ∉ occ := by
  obtain ⟨hle, hfree, hfull⟩ := firstFree_spec occ p
  constructor
  · intro h
    rwa [h] at hfree
  · intro h
    by_contra! hne
    exact h (hfull p (le_refl _) (lt_of_le_of_ne hle (Ne.symm hne)))

private theorem luckyFrom_append (u v occ : List Nat) :
    luckyFrom (u ++ v) occ = luckyFrom u occ + luckyFrom v (occupiedAfter u occ) := by
  induction u generalizing occ with
  | nil => simp [luckyFrom, occupiedAfter, parkAux]
  | cons p ps ih =>
      simp only [List.cons_append, luckyFrom, parkAux, List.zipWith_cons_cons,
        List.count_cons, occupiedAfter, List.reverseAux_cons]
      have htail := ih (firstFree occ p :: occ)
      unfold luckyFrom occupiedAfter at htail
      omega

/-- Preferences at or below the cutoff have identical lucky decisions in matching prefixes. -/
private theorem luckyFrom_eq_of_prefix (n : Nat) (w occ occ' : List Nat)
    (bound : ∀ p ∈ w, p ≤ n)
    (agree : ∀ s ≤ n, s ∈ occ ↔ s ∈ occ') :
    luckyFrom w occ = luckyFrom w occ' := by
  induction w generalizing occ occ' with
  | nil => simp [luckyFrom, parkAux]
  | cons p ps ih =>
      have hp := bound p (by simp)
      have sameDecision : firstFree occ p = p ↔ firstFree occ' p = p := by
        rw [firstFree_eq_preference, firstFree_eq_preference, agree p hp]
      have sameTail := ih (firstFree occ p :: occ) (firstFree occ' p :: occ')
        (fun q hq => bound q (List.mem_cons_of_mem p hq)) (firstFree_prefix_step agree).2
      unfold luckyFrom at sameTail
      simp only [luckyFrom, parkAux, List.zipWith_cons_cons, List.count_cons, sameDecision,
        sameTail]

private theorem luckyFrom_pair (p : Nat) (occ : List Nat) :
    luckyFrom [p, p] occ = if p ∈ occ then 0 else 1 := by
  have secondOccupied : p ∈ firstFree occ p :: occ := by
    by_cases h : p ∈ occ
    · exact List.mem_cons_of_mem _ h
    · exact List.mem_cons.mpr (Or.inl ((firstFree_eq_preference occ p).mpr h).symm)
  simp only [luckyFrom, parkAux, List.zipWith_cons_cons, List.count_cons,
    firstFree_eq_preference, secondOccupied]
  by_cases h : p ∈ occ <;> simp [h]

/-- Inserting two high preferences changes the lucky count only through that pair. -/
private theorem luckyFrom_insert_pair (n : Nat) (u v occ : List Nat)
    (bound : ∀ q ∈ v, q ≤ n) :
    luckyFrom (u ++ [n + 1, n + 1] ++ v) occ =
      luckyFrom (u ++ v) occ + if n + 1 ∈ occupiedAfter u occ then 0 else 1 := by
  let p := n + 1
  let before := occupiedAfter u occ
  have high : n < p := by omega
  have agree : ∀ s ≤ n,
      s ∈ occupiedAfter [p, p] before ↔ s ∈ before := by
    intro s hs
    exact ((firstFree_above_prefix (firstFree before p :: before) high).2 s hs).trans
      ((firstFree_above_prefix before high).2 s hs)
  rw [List.append_assoc, luckyFrom_append, luckyFrom_append, luckyFrom_append]
  change luckyFrom u occ + (luckyFrom [p, p] before +
      luckyFrom v (occupiedAfter [p, p] before)) =
    (luckyFrom u occ + luckyFrom v before) + if p ∈ before then 0 else 1
  rw [luckyFrom_pair, luckyFrom_eq_of_prefix n v _ _ bound agree]
  omega

private theorem lucky_add_displaced (w occ : List Nat) :
    luckyFrom w occ + ((parkAux w occ).zipWith (fun s p => s - p) w).countP
      (fun d => d != 0) = w.length := by
  induction w generalizing occ with
  | nil => simp [luckyFrom, parkAux]
  | cons p ps ih =>
      have hle := (firstFree_spec occ p).1
      have htail := ih (firstFree occ p :: occ)
      unfold luckyFrom at htail
      have hz : firstFree occ p - p = 0 ↔ firstFree occ p = p := by omega
      simp only [luckyFrom, parkAux, List.zipWith_cons_cons, List.count_cons,
        List.countP_cons, List.length_cons]
      by_cases h : firstFree occ p = p
      · simp [h] at htail ⊢
        omega
      · have hne : firstFree occ p - p ≠ 0 := fun hzero => h (hz.mp hzero)
        simp [h, hne]
        omega

/-- Link the working lucky statistic to the existing displacement count. -/
private theorem luckyFrom_eq_length_sub_displaced (w : List Nat) :
    luckyFrom w [] = w.length - displaced w := by
  have h := lucky_add_displaced w []
  change luckyFrom w [] + displaced w = w.length at h
  omega

end D5.S3.Combinatorics.Parking.StirlingLuckyCount.LuckyTrace

namespace D5.S3.Combinatorics.Parking.StirlingLuckyCount.CountBridge

open LuckyTrace VisibleTrace

private def overflow (n : Nat) (w : List Nat) : List Bool :=
  (spots w).map (fun s => decide (n < s))

private def state (n : Nat) (w : List Nat) : List Bool × Nat :=
  (overflow n w, luckyFrom w [])

/-- Insert the two overflow arrivals and turn the first overflow into an in-range arrival. -/
private def step (old : List Bool × Nat) (cut : Nat) : List Bool × Nat :=
  let initial := old.1.take cut
  (clearFirstOne (initial ++ [true, true] ++ old.1.drop cut),
    old.2 + if true ∈ initial then 0 else 1)

private theorem visible_isNone (n s : Nat) :
    (visible n s).isNone = decide (n < s) := by
  unfold visible
  by_cases h : s ≤ n
  · simp [h, Nat.not_lt_of_ge h]
  · simp [h, Nat.lt_of_not_ge h]

private theorem overflow_insert_old_cutoff (n : Nat) (u v : List Nat) :
    overflow n (u ++ [n + 1, n + 1] ++ v) =
      (overflow n (u ++ v)).take u.length ++ [true, true] ++
        (overflow n (u ++ v)).drop u.length := by
  have h := congrArg (List.map Option.isNone) (parkAux_insert_max_pair_visible n u v [])
  simpa [overflow, spots, List.map_map, Function.comp_def, visible_isNone] using h

private theorem parkAux_take_prefix (u v occ : List Nat) :
    (parkAux (u ++ v) occ).take u.length = parkAux u occ := by
  induction u generalizing occ with
  | nil => simp [parkAux]
  | cons p ps ih => simp [parkAux, ih]

private theorem parkAux_next (u v occ : List Nat) (p : Nat) :
    (parkAux (u ++ p :: v) occ)[u.length]? = some (firstFree (occupiedAfter u occ) p) := by
  induction u generalizing occ with
  | nil => simp [parkAux, occupiedAfter]
  | cons q qs ih =>
      simp only [List.cons_append, List.length_cons, parkAux, List.getElem?_cons_succ,
        ih, occupiedAfter, List.reverseAux_cons]

private theorem no_prior_overflow_iff (n : Nat) (u v : List Nat)
    (bound : ∀ p ∈ u, p ≤ n) :
    (n + 1 ∉ occupiedAfter u []) ↔ true ∉ (overflow n (u ++ v)).take u.length := by
  have hPrefix : (overflow n (u ++ v)).take u.length = overflow n u := by
    simp only [overflow, ← List.map_take, spots, parkAux_take_prefix]
  have parked := spots_next_lucky_iff_first_overflow (v := v)
    (fun p hp => (bound p hp).trans (Nat.le_succ n))
  have hFree : firstFree (occupiedAfter u []) (n + 1) = n + 1 ↔
      n + 1 ∉ occupiedAfter u [] := by
    have spec := firstFree_eq_cutoff_succ_iff (occ := occupiedAfter u [])
      (Nat.le_refl (n + 1))
    have h := (ParkingPrefix.firstFree_spec (occupiedAfter u []) (n + 1)).1
    exact ⟨fun he => (spec.mp he).2, fun hv => spec.mpr ⟨by omega, hv⟩⟩
  rw [spots, parkAux_next, Option.some.injEq, hFree] at parked
  rw [hPrefix, parked]
  simp [overflow, List.mem_map]

/-- The verified update of the joint overflow and lucky state for every insertion cut. -/
private theorem state_insert_pair (n : Nat) (u v : List Nat)
    (bound : ∀ p ∈ u ++ v, p ≤ n) :
    state (n + 1) (u ++ [n + 1, n + 1] ++ v) = step (state n (u ++ v)) u.length := by
  have hNew : ∀ p ∈ u ++ [n + 1, n + 1] ++ v, p ≤ n + 1 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact (bound p (List.mem_append_left v hp)).trans (Nat.le_succ n)
      · have he : p = n + 1 := by simpa using hp
        omega
    · exact (bound p (List.mem_append_right u hp)).trans (Nat.le_succ n)
  apply Prod.ext
  · have raised : overflow (n + 1) (u ++ [n + 1, n + 1] ++ v) =
        clearFirstOne (overflow n (u ++ [n + 1, n + 1] ++ v)) := spots_raise_cutoff hNew
    exact raised.trans (congrArg clearFirstOne (overflow_insert_old_cutoff n u v))
  · change luckyFrom (u ++ [n + 1, n + 1] ++ v) [] = _
    rw [luckyFrom_insert_pair n u v [] (fun p hp => bound p (List.mem_append_right u hp))]
    dsimp only [state, step]
    have h := not_congr (no_prior_overflow_iff n u v (fun p hp => bound p (List.mem_append_left v hp)))
    rw [not_not, not_not] at h
    by_cases hp : n + 1 ∈ occupiedAfter u []
    · simp [hp, h.mp hp]
    · have hv : true ∉ (overflow n (u ++ v)).take u.length := fun hm => hp (h.mpr hm)
      simp [hp, hv]

end D5.S3.Combinatorics.Parking.StirlingLuckyCount.CountBridge

/-! The count step for issue #47988. A successor equivalence supplies each new object
exactly once. The transition law says its new state depends only on the old state and
cut. The old states may be list-valued, so only a finite cover of realized states is
needed. -/

open scoped BigOperators

namespace D5.S3.Combinatorics.Parking.StirlingLuckyCount.CountTransfer

/-- The number of objects with a given state. -/
private def stateCount {W S : Type*} [Fintype W] [DecidableEq S] (state : W → S) (s : S) : Nat :=
  (Finset.univ.filter (fun w => state w = s)).card

/-- Sum any additive observation of the new states using only the old state counts
and the update for each cut. The finite cover may contain states with zero count. -/
private theorem sum_state_cut {W W' C S T M : Type*}
    [Fintype W] [Fintype W'] [Fintype C] [DecidableEq S] [AddCommMonoid M]
    (e : W × C ≃ W') (oldState : W → S) (newState : W' → T)
    (step : S → C → T)
    (hstep : ∀ w c, newState (e (w, c)) = step (oldState w) c)
    (states : Finset S) (hcover : ∀ w, oldState w ∈ states) (weight : T → M) :
    (∑ w', weight (newState w')) =
      ∑ s ∈ states, ∑ c : C, stateCount oldState s • weight (step s c) := by
  rw [← e.sum_comp (fun w' => weight (newState w')), Fintype.sum_prod_type]
  simp only [hstep]
  rw [Finset.sum_comm, Finset.sum_comm (s := states)]
  apply Finset.sum_congr rfl
  intro c _
  calc
    (∑ w, weight (step (oldState w) c)) =
        ∑ s ∈ states, ∑ w ∈ Finset.univ.filter (fun w => oldState w = s),
          weight (step s c) :=
      (Finset.sum_fiberwise_of_maps_to' (fun w _ => hcover w) (fun s => weight (step s c))).symm
    _ = ∑ s ∈ states, stateCount oldState s • weight (step s c) := by
      simp only [Finset.sum_const, stateCount]

/-- Count all new objects passing a state test. Taking the test on just the lucky
coordinate gives the lucky-count distribution directly. -/
private theorem count_next_filter {W W' C S T : Type*}
    [Fintype W] [Fintype W'] [Fintype C] [DecidableEq S]
    (e : W × C ≃ W') (oldState : W → S) (newState : W' → T)
    (step : S → C → T)
    (hstep : ∀ w c, newState (e (w, c)) = step (oldState w) c)
    (states : Finset S) (hcover : ∀ w, oldState w ∈ states)
    (accept : T → Prop) [DecidablePred accept] :
    (Finset.univ.filter (fun w' => accept (newState w'))).card =
      ∑ s ∈ states, ∑ c : C, stateCount oldState s * (if accept (step s c) then 1 else 0) := by
  rw [Finset.card_filter]
  simpa only [Nat.nsmul_eq_mul] using
    sum_state_cut e oldState newState step hstep states hcover
      (fun t => if accept t then (1 : Nat) else 0)

/-- Exact recurrence at a target state. Each old state contributes its count once
per cut whose update reaches the target. A cover is always available as
`Finset.univ.image oldState`, witnessed by `Finset.mem_image_of_mem`. -/
private theorem count_next {W W' C S T : Type*}
    [Fintype W] [Fintype W'] [Fintype C] [DecidableEq S] [DecidableEq T]
    (e : W × C ≃ W') (oldState : W → S) (newState : W' → T)
    (step : S → C → T)
    (hstep : ∀ w c, newState (e (w, c)) = step (oldState w) c)
    (states : Finset S) (hcover : ∀ w, oldState w ∈ states) (target : T) :
    stateCount newState target =
      ∑ s ∈ states, ∑ c : C, stateCount oldState s * (if step s c = target then 1 else 0) :=
  count_next_filter e oldState newState step hstep states hcover (fun t => t = target)

private def stirlingWordCode (n : Nat) (w : {w : List Nat // IsStirling n w})
    (i : Fin (2 * n)) : Fin (n + 1) := by
  have hi : i.val < w.val.length := w.property.1.symm ▸ i.isLt
  let letter := w.val[i.val]'hi
  have hm : letter ∈ w.val := List.getElem_mem hi
  have hp := List.count_pos_iff.mpr hm
  rw [w.property.2.1 letter] at hp
  have hle : letter ≤ n := by split at hp <;> omega
  exact ⟨letter, Nat.lt_succ_of_le hle⟩

private theorem stirlingWordCode_injective (n : Nat) :
    Function.Injective (stirlingWordCode n) := by
  intro w v h
  apply Subtype.ext
  refine List.ext_getElem (w.property.1.trans v.property.1.symm) ?_
  intro i hi hj
  let j : Fin (2 * n) := ⟨i, w.property.1 ▸ hi⟩
  have hletter := congrArg (fun f : Fin (2 * n) → Fin (n + 1) => (f j).val) h
  exact hletter

/-- A finite enumeration of Stirling words, obtained by encoding the entries in a
fixed-length word over a finite alphabet. This can be used as a local instance. -/
@[instance_reducible]
private noncomputable def stirlingWordsFintype (n : Nat) : Fintype {w : List Nat // IsStirling n w} :=
  Fintype.ofInjective (stirlingWordCode n) (stirlingWordCode_injective n)

end D5.S3.Combinatorics.Parking.StirlingLuckyCount.CountTransfer

open scoped BigOperators

namespace D5.S3.Combinatorics.Parking.StirlingLuckyCount

open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open CountBridge CountTransfer LuckyTrace

private abbrev Word (n : Nat) := {w : List Nat // IsStirling n w}
private abbrev State := List Bool × Nat

noncomputable local instance (n : Nat) : Fintype (Word n) := stirlingWordsFintype n

private def wordState (n : Nat) (w : Word n) : State := state n w.val

/-- Finite distribution obtained by inserting the largest pair at every available cut. -/
noncomputable def distribution : Nat → State → Nat
  | 0, target => if target = ([], 0) then 1 else 0
  | n + 1, target =>
      ∑ bits : Fin (2 * n) → Bool, ∑ lucky : Fin (2 * n + 1), ∑ j : Fin (2 * n + 1),
        distribution n (List.ofFn bits, lucky.val) *
          (if step (List.ofFn bits, lucky.val) j.val = target then 1 else 0)

private theorem state_next (n : Nat) (w : Word n) (j : Fin (2 * n + 1)) :
    wordState (n + 1) ((stirlingMaxPairEquiv n).symm (w, j)) = step (wordState n w) j.val := by
  have bound : ∀ p ∈ w.val, p ≤ n := by
    intro p hp
    have hcount := List.count_pos_iff.mpr hp
    rw [w.property.2.1] at hcount
    split at hcount <;> omega
  rw [wordState, stirlingMaxPairEquiv_symm_val]
  have hj : j.val ≤ w.val.length := by
    have h := j.isLt
    rw [w.property.1]
    omega
  have hlen := List.length_take_of_le hj
  have h := state_insert_pair n (w.val.take j.val) (w.val.drop j.val) (by simpa using bound)
  simpa only [List.take_append_drop, hlen, wordState] using h

private theorem parkAux_length (w occ : List Nat) : (parkAux w occ).length = w.length := by
  induction w generalizing occ with
  | nil => rfl
  | cons p ps ih => simp [parkAux, ih]

private def stateOfCode (n : Nat) (code : (Fin (2 * n) → Bool) × Fin (2 * n + 1)) : State :=
  (List.ofFn code.1, code.2.val)

private theorem stateOfCode_injective (n : Nat) : Function.Injective (stateOfCode n) := by
  intro a b h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  exact Prod.ext (List.ofFn_injective ha) (Fin.ext hb)

private noncomputable def stateRange (n : Nat) : Finset State :=
  Finset.univ.map ⟨stateOfCode n, stateOfCode_injective n⟩

private theorem wordState_mem (n : Nat) (w : Word n) : wordState n w ∈ stateRange n := by
  have hl : (overflow n w.val).length = 2 * n := by
    simp [overflow, spots, parkAux_length, w.property.1]
  have hc : luckyFrom w.val [] < 2 * n + 1 := by
    rw [luckyFrom_eq_length_sub_displaced, w.property.1]
    omega
  let f : Fin (2 * n) → Bool := fun i => (overflow n w.val)[i.val]'(hl.symm ▸ i.isLt)
  rw [stateRange, Finset.mem_map]
  refine ⟨(f, ⟨luckyFrom w.val [], hc⟩), Finset.mem_univ _, ?_⟩
  apply Prod.ext
  · apply List.ext_getElem (by simp [stateOfCode, wordState, state, hl])
    intro i hi hj
    simp [stateOfCode, f, wordState, state]
  · rfl

private theorem zero_words : ∀ w : Word 0, w.val = [] := by
  intro w
  exact List.length_eq_zero_iff.mp (by simpa using w.property.1)

private instance : Unique (Word 0) where
  default := ⟨[], by
    simp [IsStirling]
    intro v hv he
    omega⟩
  uniq w := Subtype.ext (zero_words w)

/-- The recurrence counts every state of the production parking model exactly. -/
private theorem distribution_eq_count (n : Nat) (target : State) :
    distribution n target = stateCount (wordState n) target := by
  induction n generalizing target with
  | zero =>
      rw [distribution]
      classical
      have huniv : (Finset.univ : Finset (Word 0)) = {default} := Finset.univ_unique
      rw [stateCount, huniv, Finset.filter_singleton]
      have hs : wordState 0 (default : Word 0) = ([], 0) := rfl
      by_cases h : target = ([], 0)
      · simp [h, hs]
      · have hs' : wordState 0 (default : Word 0) ≠ target := fun he => h (he.symm.trans hs)
        simp [h, hs']
  | succ n ih =>
      rw [distribution]
      rw [count_next (stirlingMaxPairEquiv n).symm (wordState n) (wordState (n + 1))
        (fun s (j : Fin (2 * n + 1)) => step s j.val) (state_next n)
        (stateRange n) (wordState_mem n) target]
      simp only [stateRange, Finset.sum_map, ih]
      rw [Fintype.sum_prod_type]
      rfl

noncomputable def luckyCount (n k : Nat) : Nat :=
  (Finset.univ.filter (fun w : Word n => 2 * n - displaced w.val = k)).card

/-- Sum all overflow vectors with the prescribed number of lucky cars. -/
noncomputable def recurrenceCount (n k : Nat) : Nat :=
  if k ≤ 2 * n then ∑ bits : Fin (2 * n) → Bool, distribution n (List.ofFn bits, k) else 0

/-- The answer to the enumeration problem for every order and every lucky count. -/
theorem result (n k : Nat) : luckyCount n k = recurrenceCount n k := by
  classical
  have hStat (w : Word n) : (wordState n w).2 = 2 * n - displaced w.val := by
    change luckyFrom w.val [] = _
    rw [luckyFrom_eq_length_sub_displaced, w.property.1]
  unfold luckyCount recurrenceCount
  by_cases h : k ≤ 2 * n
  · simp only [h, ↓reduceIte]
    simp only [distribution_eq_count]
    have fiber := Finset.sum_fiberwise_of_maps_to'
      (fun w (_ : w ∈ (Finset.univ : Finset (Word n))) => wordState_mem n w)
      (fun s : State => if s.2 = k then (1 : Nat) else 0)
    simp only [Finset.sum_const, nsmul_eq_mul] at fiber
    rw [Finset.card_filter]
    simp only [← hStat]
    rw [← fiber]
    rw [stateRange, Finset.sum_map, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro bits _
    rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le h⟩]
    · simp [stateOfCode, stateCount]
      apply congrArg Finset.card
      ext w
      constructor <;> intro hw
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    · intro i _ hi
      have hne : (i : Nat) ≠ k := fun he => hi (Fin.ext he)
      simp [stateOfCode, hne]
    · simp
  · simp only [h, ↓reduceIte]
    rw [Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.mpr
    intro w _ hw
    omega

end D5.S3.Combinatorics.Parking.StirlingLuckyCount
