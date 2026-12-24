/- GID: D5/S3/Combinatorics/Hamming/PairedMaskHamming
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/PairedMaskHamming
   mirror-E: none(waiver:arbitrary-finite-row-carriers)
   anchors: []
   utility: none
   digest: Sharp cellwise Hamming distance with a paired mask histogram and two residual color totals. -/

import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Integer alignment on a square and completion on the common unmarked cells. -/

set_option autoImplicit false


namespace D5.S3.Combinatorics.Hamming.PairedMaskHamming

open Finset

variable {I : Type*} [Fintype I]

/-- Row types in left, right order. -/
abbrev Row := Bool × Bool

/-- The four counts of the ordered marked-cell masks. -/
def histogram (x : I × Bool → Bool) (r : Row) : ℕ :=
  ∑ i, if (x (i, false), x (i, true)) = r then 1 else 0

/-- The binary lower bound from the two columns and the split-row count. -/
def binaryBound (h g : Row → ℕ) : ℕ :=
  max
    (Nat.dist (h (true, false) + h (true, true)) (g (true, false) + g (true, true)) +
     Nat.dist (h (false, true) + h (true, true)) (g (false, true) + g (true, true)))
    (Nat.dist (h (true, false) + h (false, true)) (g (true, false) + g (false, true)))

private def vertex (s : Row) : ℕ → Row
  | 0 => s
  | 1 => if s.1 = s.2 then (!s.1, s.2) else (s.1, !s.2)
  | 2 => (!s.1, !s.2)
  | _ => if s.1 = s.2 then (s.1, !s.2) else (!s.1, s.2)

private def cumulative (h : Row → ℕ) (s : Row) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, h (vertex s j)

private def pathCost (h g : Row → ℕ) (s : Row) : ℕ :=
  ∑ k ∈ range 3, Nat.dist (cumulative h s (k+1)) (cumulative g s (k+1))

private def spread (a b c d : ℤ) : ℕ :=
  max (a+b-c-d).natAbs (max (a+c-b-d).natAbs (a+d-b-c).natAbs)

/-- A median of the four cumulative imbalances gives a path of cost at most the
maximum of the three pair-sum gaps. -/
private theorem median (a b c d : ℤ) :
    ∃ t : ℤ, (t = a ∨ t = b ∨ t = c ∨ t = d) ∧
      (a-t).natAbs + (b-t).natAbs + (c-t).natAbs + (d-t).natAbs ≤ spread a b c d := by
  wlog hab : a ≤ b generalizing a b
  · obtain ⟨t, ht, he⟩ := this b a (le_of_not_ge hab)
    refine ⟨t, by tauto, ?_⟩
    rw [add_comm (a-t).natAbs]
    unfold spread at he ⊢
    rw [add_comm a b, show a+c-b-d = -(b+d-a-c) by omega,
      show a+d-b-c = -(b+c-a-d) by omega, Int.natAbs_neg, Int.natAbs_neg, max_comm _ (b+c-a-d).natAbs]
    exact he
  wlog hcd : c ≤ d generalizing c d
  · obtain ⟨t, ht, he⟩ := this d c (le_of_not_ge hcd)
    refine ⟨t, by tauto, ?_⟩
    rw [add_assoc _ (c-t).natAbs, add_comm (c-t).natAbs, ← add_assoc]
    unfold spread at he ⊢
    rw [show a+b-c-d = a+b-d-c by omega, max_comm (a+c-b-d).natAbs]
    exact he
  wlog hac : a ≤ c generalizing a b c d
  · obtain ⟨t, ht, he⟩ := this c d hcd a b hab (le_of_not_ge hac)
    refine ⟨t, by tauto, ?_⟩
    rw [show (a-t).natAbs + (b-t).natAbs + (c-t).natAbs + (d-t).natAbs =
      (c-t).natAbs + (d-t).natAbs + (a-t).natAbs + (b-t).natAbs by omega]
    unfold spread at he ⊢
    rw [show a+b-c-d = -(c+d-a-b) by omega, Int.natAbs_neg,
      show a+c-b-d = c+a-d-b by omega, show a+d-b-c = -(c+b-d-a) by omega,
      Int.natAbs_neg]
    exact he
  rcases le_total b c with h | h
  · refine ⟨b, by simp, le_trans ?_ (le_max_left _ _)⟩
    omega
  · refine ⟨c, by simp, le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))⟩
    omega

private theorem dist_abs (a b : ℕ) : Nat.dist a b = ((a : ℤ)-b).natAbs := by
  unfold Nat.dist
  omega

/-- The four cyclic cuts correspond to the four possible median witnesses. -/
private theorem choose_cut (h g : Row → ℕ) (ht : ∑ r, h r = ∑ r, g r) :
    ∃ s, pathCost h g s ≤ binaryBound h g := by
  let a := (h (false, false) : ℤ) - g (false, false)
  let b := a + (h (true, false) : ℤ) - g (true, false)
  let c := b + (h (true, true) : ℤ) - g (true, true)
  obtain ⟨t, ht', hm⟩ := median 0 a b c
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at ht
  have hc : c = (g (false,true) : ℤ) - h (false,true) := by unfold c b a; omega
  let l := (h (true,false) : ℤ) + h (true,true) - g (true,false) - g (true,true)
  let r := (h (false,true) : ℤ) + h (true,true) - g (false,true) - g (true,true)
  let z := (h (true,false) : ℤ) + h (false,true) - g (true,false) - g (false,true)
  have hbound : binaryBound h g = max (l.natAbs + r.natAbs) z.natAbs := by
    simp only [binaryBound, dist_abs, l, r, z, Nat.cast_add]
    congr 2 <;> omega
  have bound : (0-t).natAbs + (a-t).natAbs + (b-t).natAbs + (c-t).natAbs ≤
      binaryBound h g := by
    rw [hbound]
    apply hm.trans
    unfold spread
    refine max_le (le_trans ?_ (le_max_left _ _)) (max_le
      (le_trans ?_ (le_max_right _ _)) (le_trans ?_ (le_max_left _ _)))
    · rw [show 0+a-b-c = r-l by unfold l r b a; omega]
      exact (Int.natAbs_sub_le r l).trans (by omega)
    · rw [show 0+b-a-c = z by unfold z b; omega]
    · rw [show 0+c-a-b = l+r by unfold l r b a; omega]
      exact Int.natAbs_add_le _ _
  rcases ht' with rfl | rfl | rfl | rfl
  · refine ⟨(false, false), ?_⟩
    simp [pathCost, cumulative, sum_range_succ, vertex, dist_abs]
    rw [show (h (false,false) : ℤ)-g (false,false) = a from rfl,
      show (h (false,false) : ℤ)+h (true,false)-(g (false,false)+g (true,false)) = b by unfold b a; omega,
      show (h (false,false) : ℤ)+h (true,false)+h (true,true)-
        (g (false,false)+g (true,false)+g (true,true)) = c by unfold c b a; omega]
    simpa using bound
  · refine ⟨(true, false), ?_⟩
    simp [pathCost, cumulative, sum_range_succ, vertex, dist_abs]
    rw [show (h (true,false) : ℤ)-g (true,false) = b-a by unfold b; omega,
      show (h (true,false) : ℤ)+h (true,true)-(g (true,false)+g (true,true)) = c-a by unfold c b; omega,
      show (h (true,false) : ℤ)+h (true,true)+h (false,true)-
        (g (true,false)+g (true,true)+g (false,true)) = 0-a by unfold a; omega]
    simpa [add_comm,add_left_comm,add_assoc] using bound
  · refine ⟨(true, true), ?_⟩
    simp [pathCost, cumulative, sum_range_succ, vertex, dist_abs]
    rw [show (h (true,true) : ℤ)-g (true,true) = c-b by unfold c; omega,
      show (h (true,true) : ℤ)+h (false,true)-(g (true,true)+g (false,true)) = 0-b by omega,
      show (h (true,true) : ℤ)+h (false,true)+h (false,false)-
        (g (true,true)+g (false,true)+g (false,false)) = a-b by unfold a b; omega]
    simpa [add_comm,add_left_comm,add_assoc] using bound
  · refine ⟨(false, true), ?_⟩
    simp [pathCost, cumulative, sum_range_succ, vertex, dist_abs]
    rw [show (h (false,true) : ℤ)-g (false,true) = 0-c by omega,
      show (h (false,true) : ℤ)+h (false,false)-(g (false,true)+g (false,false)) = a-c by unfold a; omega,
      show (h (false,true) : ℤ)+h (false,false)+h (true,false)-
        (g (false,true)+g (false,false)+g (true,false)) = b-c by unfold b a; omega]
    simpa [add_comm,add_left_comm,add_assoc] using bound

private def rowDist (a b : Row) : ℕ :=
  (if a.1 = b.1 then 0 else 1) + (if a.2 = b.2 then 0 else 1)

private def code (x : I × Bool → Bool) (i : I) : Row := (x (i, false), x (i, true))

private theorem dist_sum_rows (x y : I × Bool → Bool) :
    hammingDist x y = ∑ i, rowDist (code x i) (code y i) := by
  simp only [hammingDist, card_filter, Fintype.sum_prod_type, Fintype.sum_bool, code, rowDist]
  apply sum_congr rfl
  intro i _
  by_cases h : x (i,false) = y (i,false) <;> by_cases j : x (i,true) = y (i,true) <;> simp [h,j]

private theorem vertex_injective (s : Row) : Function.Injective (fun j : Fin 4 => vertex s j) := by
  revert s
  decide +kernel

private def rowIndex {n : ℕ} (h : Row → ℕ) (s : Row) (i : Fin n) : Fin 4 :=
  if (i : ℕ) < cumulative h s 1 then 0 else
  if (i : ℕ) < cumulative h s 2 then 1 else
  if (i : ℕ) < cumulative h s 3 then 2 else 3

private theorem path_distance_bound (s : Row) (a b : Fin 4) :
    rowDist (vertex s a) (vertex s b) ≤ ∑ k : Fin 3,
      if ((a : ℕ) ≤ (k : ℕ)) = ((b : ℕ) ≤ (k : ℕ)) then 0 else 1 := by
  revert s a b
  decide +kernel

private theorem cumulative_mono (h : Row → ℕ) (s : Row) (k l : ℕ) (hkl : k ≤ l) :
    cumulative h s k ≤ cumulative h s l :=
  sum_le_sum_of_subset_of_nonneg (range_mono hkl) fun _ _ _ => Nat.zero_le _

private theorem rowIndex_le_iff {n : ℕ} (h : Row → ℕ) (s : Row) (i : Fin n) (k : Fin 3) :
    (rowIndex h s i : ℕ) ≤ k.val ↔ i.val < cumulative h s (k.val+1) := by
  have h12 := cumulative_mono h s 1 2 (by decide)
  have h23 := cumulative_mono h s 2 3 (by decide)
  fin_cases k <;>
    simp only [Nat.reduceAdd, rowIndex, apply_ite Fin.val] <;>
    split_ifs <;> omega

private theorem card_lt_cut {n a : ℕ} (ha : a ≤ n) :
    (univ.filter (fun i : Fin n => i.val < a)).card = a := by
  simpa [Nat.min_eq_right ha] using (Fin.card_filter_val_lt (n := n) (m := a))

private theorem card_cut_dist {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (univ.filter (fun i : Fin n => ¬ (i.val < a ↔ i.val < b))).card = Nat.dist a b := by
  let u := univ.filter (fun i : Fin n => i.val < a)
  let v := univ.filter (fun i : Fin n => i.val < b)
  have hu : u.card = a := card_lt_cut ha
  have hv : v.card = b := card_lt_cut hb
  rcases le_total a b with hab | hba
  · have hs : u ⊆ v := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hi).2 hab⟩
    have he : univ.filter (fun i : Fin n => ¬ (i.val < a ↔ i.val < b)) = v \ u := by
      ext i
      simp only [v,u,mem_filter,mem_sdiff,mem_univ,true_and]
      omega
    rw [he,card_sdiff_of_subset hs,hv,hu,Nat.dist_eq_sub_of_le hab]
  · have hs : v ⊆ u := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hi).2 hba⟩
    have he : univ.filter (fun i : Fin n => ¬ (i.val < a ↔ i.val < b)) = u \ v := by
      ext i
      simp only [v,u,mem_filter,mem_sdiff,mem_univ,true_and]
      omega
    rw [he,card_sdiff_of_subset hs,hv,hu,Nat.dist_eq_sub_of_le_right hba]

private theorem cumulative_total (h : Row → ℕ) (s : Row) : cumulative h s 4 = ∑ r, h r := by
  rcases s with ⟨l,r⟩
  cases l <;> cases r <;>
    simp [cumulative,sum_range_succ,vertex,Fintype.sum_prod_type] <;> omega

private theorem cumulative_bounded {n : ℕ} (h : Row → ℕ) (hn : ∑ r, h r = n)
    (s : Row) (k : ℕ) (hk : k ≤ 4) : cumulative h s k ≤ n := by
  rw [← hn, ← cumulative_total h s]
  exact cumulative_mono h s k 4 hk

private theorem rowIndex_fiber {n : ℕ} (h : Row → ℕ) (hn : ∑ r, h r = n)
    (s : Row) (j : Fin 4) :
    (univ.filter (fun i : Fin n => rowIndex h s i = j)).card = h (vertex s j) := by
  let lo := univ.filter (fun i : Fin n => i.val < cumulative h s j.val)
  let hi := univ.filter (fun i : Fin n => i.val < cumulative h s (j.val+1))
  have he : univ.filter (fun i : Fin n => rowIndex h s i = j) = hi \ lo := by
    ext i
    simp only [hi,lo,mem_filter,mem_sdiff,mem_univ,true_and]
    have h12 := cumulative_mono h s 1 2 (by decide)
    have h23 := cumulative_mono h s 2 3 (by decide)
    have h0 : cumulative h s 0 = 0 := rfl
    have h4 : cumulative h s 4 = n := (cumulative_total h s).trans hn
    rw [← Fin.val_inj]
    fin_cases j <;>
      simp only [Nat.reduceAdd, rowIndex, apply_ite Fin.val, h0, h4] <;>
      split_ifs <;> omega
  have hsub : lo ⊆ hi := by
    intro i hi'
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi').2.trans_le
      (cumulative_mono h s j.val (j.val+1) (by omega))⟩
  rw [he,card_sdiff_of_subset hsub,card_lt_cut (cumulative_bounded h hn s _ (by omega)),
    card_lt_cut (cumulative_bounded h hn s _ (by omega)),cumulative,sum_range_succ]
  exact Nat.add_sub_cancel_left _ _

private def aligned {n : ℕ} (h : Row → ℕ) (s : Row) (i : Fin n × Bool) : Bool :=
  let r := vertex s (rowIndex h s i.1)
  if i.2 then r.2 else r.1

private theorem aligned_code {n : ℕ} (h : Row → ℕ) (s : Row) (i : Fin n) :
    code (aligned h s) i = vertex s (rowIndex h s i) := rfl

private theorem aligned_histogram {n : ℕ} (h : Row → ℕ) (hn : ∑ r, h r = n)
    (s : Row) : histogram (aligned (n := n) h s) = h := by
  funext r
  have hs : ∀ s r : Row, ∃ j : Fin 4, vertex s j = r := by decide +kernel
  obtain ⟨j, rfl⟩ := hs s r
  unfold histogram
  change (∑ i, if code (aligned h s) i = vertex s j then 1 else 0) = _
  simp only [aligned_code]
  have he (i : Fin n) : vertex s (rowIndex h s i) = vertex s j ↔ rowIndex h s i = j :=
    (vertex_injective s).eq_iff
  simp_rw [he]
  rw [sum_boole]
  exact rowIndex_fiber h hn s j

private theorem aligned_dist {n : ℕ} (h g : Row → ℕ) (hh : ∑ r, h r = n)
    (hg : ∑ r, g r = n) (s : Row) :
    hammingDist (aligned (n := n) h s) (aligned g s) ≤ pathCost h g s := by
  rw [dist_sum_rows]
  simp only [aligned_code]
  calc
    _ ≤ ∑ i : Fin n, ∑ k : Fin 3, if
        (((rowIndex h s i).val ≤ k.val) = ((rowIndex g s i).val ≤ k.val)) then 0 else 1 :=
      sum_le_sum fun i _ => path_distance_bound s (rowIndex h s i) (rowIndex g s i)
    _ = pathCost h g s := by
      rw [sum_comm]
      simp_rw [rowIndex_le_iff, eq_iff_iff, ← ite_not _ 1 0, sum_boole]
      unfold pathCost
      rw [← Fin.sum_univ_eq_sum_range (fun k => Nat.dist (cumulative h s (k+1)) (cumulative g s (k+1)))]
      exact sum_congr rfl fun k _ => by
        have hk := k.isLt
        apply card_cut_dist <;> apply cumulative_bounded <;> omega

private theorem row_sum (x : I × Bool → Bool) (f : Row → ℕ) :
    ∑ r, histogram x r * f r = ∑ i, f (code x i) := by
  simp only [histogram, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp [code]

private theorem sum_bound (a b : I → ℕ) :
    Nat.dist (∑ i, a i) (∑ i, b i) ≤ ∑ i, Nat.dist (a i) (b i) := by
  simp only [dist_abs, Nat.cast_sum, ← sum_sub_distrib]
  exact Int.natAbs_sum_le _ _

private def left (r : Row) : ℕ := if r.1 then 1 else 0
private def right (r : Row) : ℕ := if r.2 then 1 else 0
private def splitRow (r : Row) : ℕ := if r.1 = r.2 then 0 else 1

private theorem binary_lower (x y : I × Bool → Bool) :
    binaryBound (histogram x) (histogram y) ≤ hammingDist x y := by
  have hL (u : I × Bool → Bool) : histogram u (true,false) + histogram u (true,true) =
      ∑ i, left (code u i) := by
    rw [← row_sum]
    simp [Fintype.sum_prod_type, left, add_comm]
  have hR (u : I × Bool → Bool) : histogram u (false,true) + histogram u (true,true) =
      ∑ i, right (code u i) := by
    rw [← row_sum]
    simp [Fintype.sum_prod_type, right, add_comm]
  have hS (u : I × Bool → Bool) : histogram u (true,false) + histogram u (false,true) =
      ∑ i, splitRow (code u i) := by
    rw [← row_sum]
    simp [Fintype.sum_prod_type, splitRow]
  simp only [binaryBound, hL, hR, hS, dist_sum_rows]
  apply max_le
  · refine (Nat.add_le_add (sum_bound _ _) (sum_bound _ _)).trans ?_
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    exact (show ∀ a b : Row, Nat.dist (left a) (left b) + Nat.dist (right a) (right b) ≤
      rowDist a b by decide +kernel) _ _
  · refine (sum_bound _ _).trans ?_
    exact sum_le_sum fun i _ => (show ∀ a b : Row, Nat.dist (splitRow a) (splitRow b) ≤
      rowDist a b by decide +kernel) _ _

private theorem binary_attained (h g : Row → ℕ) (hh : ∑ r, h r = Fintype.card I)
    (hg : ∑ r, g r = Fintype.card I) :
    ∃ x y : I × Bool → Bool, histogram x = h ∧ histogram y = g ∧
      hammingDist x y = binaryBound h g := by
  obtain ⟨s, hs⟩ := choose_cut h g (hh.trans hg.symm)
  let e := Fintype.equivFin I
  let x := aligned (n := Fintype.card I) h s
  let y := aligned (n := Fintype.card I) g s
  have hist (z : Fin (Fintype.card I) × Bool → Bool) :
      histogram (z ∘ (e.prodCongr (Equiv.refl Bool))) = histogram z := by
    funext r
    exact e.sum_comp (fun j => if (z (j,false),z (j,true)) = r then 1 else 0)
  have hx := (hist x).trans (aligned_histogram h hh s)
  have hy := (hist y).trans (aligned_histogram g hg s)
  refine ⟨_, _, hx, hy, le_antisymm ?_ ?_⟩
  · simp only [hammingDist, card_filter, Function.comp_apply]
    rw [(e.prodCongr (Equiv.refl Bool)).sum_comp (fun i => if x i ≠ y i then 1 else 0)]
    rw [← card_filter]
    exact (aligned_dist h g hh hg s).trans hs
  · rw [← hx, ← hy]
    exact binary_lower _ _

/-- The two unmarked colors, in addition to the distinguished color `none`. -/
abbrev Color := Option Bool

/-- A summary records the mask histogram and the totals for `some true` and `some false`. -/
structure Summary where
  h : Row → ℕ
  K : ℕ
  O : ℕ

/-- The count of cells outside the distinguished color. -/
def freeCount (h : Row → ℕ) : ℕ :=
  2 * h (false,false) + h (true,false) + h (false,true)

/-- The two feasibility constraints for a row count. -/
def Feasible (n : ℕ) (s : Summary) : Prop :=
  (∑ r, s.h r) = n ∧ s.K + s.O = freeCount s.h

/-- The distinguished-color indicator of a table. -/
def mask {J : Type*} (x : J → Color) : J → Bool :=
  fun i => decide (x i = none)

/-- Count a single color over all cells. -/
def count {J : Type*} [Fintype J] (x : J → Color) (c : Color) : ℕ :=
  ∑ i, if x i = c then 1 else 0

/-- A table realizes exactly the prescribed histogram and the two totals. -/
def Realizes (x : I × Bool → Color) (s : Summary) : Prop :=
  histogram (mask x) = s.h ∧ count x (some true) = s.K ∧ count x (some false) = s.O

/-- Absolute difference of the two signed color imbalances. -/
def imbalance (k o k' o' : ℕ) : ℕ := Nat.dist (k + o') (k' + o)

/-- Optimal distance after completing two masks at distance `d`. -/
def completionBound (d k o k' o' : ℕ) : ℕ :=
  max d ((d + imbalance k o k' o') / 2)

/-- The sharp bound for two summaries. -/
def bound (s t : Summary) : ℕ :=
  completionBound (binaryBound s.h t.h) s.K s.O t.K t.O

private theorem free_histogram (x : I × Bool → Bool) :
    (∑ i, if x i = false then 1 else 0) = freeCount (histogram x) := by
  let f (r : Row) := (if r.1 = false then 1 else 0) + (if r.2 = false then 1 else 0)
  have he : freeCount (histogram x) = ∑ r, histogram x r * f r := by
    simp [freeCount, f, Fintype.sum_prod_type]
    omega
  rw [he, row_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, f, code, add_comm]

section Cells

variable {J : Type*} [Fintype J] [DecidableEq J]

private def free (x : J → Bool) : Finset J := univ.filter fun i => x i = false

omit [DecidableEq J] in
private theorem colors_total (x : J → Color) :
    count x (some true) + count x (some false) = (free (mask x)).card := by
  rw [free, card_filter, count, count, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    cases h : x i with
    | none => simp [mask,h]
    | some b => cases b <;> simp [mask,h]

private theorem free_distance (x y : J → Bool) :
    hammingDist x y = (free x).card + (free y).card - 2 * (free x ∩ free y).card := by
  have e : hammingDist x y + 2 * (free x ∩ free y).card = (free x).card + (free y).card := by
    unfold free
    rw [hammingDist, ← filter_and, card_filter, card_filter, card_filter, card_filter,
      mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by cases x i <;> cases y i <;> decide
  omega

private def paint (x : J → Bool) (b : Finset J) (i : J) : Color :=
  if x i then none else some (decide (i ∈ b))

private theorem paint_counts (x : J → Bool) (b : Finset J) (hb : b ⊆ free x) :
    mask (paint x b) = x ∧ count (paint x b) (some true) = b.card ∧
      count (paint x b) (some false) = (free x).card - b.card := by
  refine ⟨funext fun i => ?_, ?_, ?_⟩
  · cases h : x i <;> simp [paint,mask,h]
  · rw [count,sum_boole,Nat.cast_id]
    congr 1
    ext i
    have hi : i ∈ b → x i = false := fun h => (mem_filter.mp (hb h)).2
    by_cases h : i ∈ b
    · simp [paint,h,hi h]
    · simp [paint,h]
  · rw [count,sum_boole,Nat.cast_id,← card_sdiff_of_subset hb]
    congr 1
    ext i
    cases h : x i <;> simp [free,paint,h]

/-- Reserve as many shared cells as possible for the two colors, then fill the
remaining positions separately. -/
private theorem complete (x y : J → Bool) (k o k' o' : ℕ)
    (hx : k + o = (free x).card) (hy : k' + o' = (free y).card) :
    ∃ u v : J → Color, mask u = x ∧ mask v = y ∧
      count u (some true) = k ∧ count u (some false) = o ∧
      count v (some true) = k' ∧ count v (some false) = o' ∧
      hammingDist u v ≤ completionBound (hammingDist x y) k o k' o' := by
  let common := free x ∩ free y
  let m := min common.card (min k k')
  let n := min (common.card - m) (min o o')
  obtain ⟨b, hb, eb⟩ := exists_subset_card_eq (show m ≤ common.card from min_le_left _ _)
  obtain ⟨c, hc, ec⟩ := exists_subset_card_eq (show n ≤ (common \ b).card from by
    rw [card_sdiff_of_subset hb, eb]
    exact min_le_left _ _)
  have hc' : c ⊆ common := hc.trans sdiff_subset
  have b₁ : b ⊆ free x := hb.trans inter_subset_left
  have b₂ : b ⊆ free y := hb.trans inter_subset_right
  have c₁ : c ⊆ free x := hc'.trans inter_subset_left
  have c₂ : c ⊆ free y := hc'.trans inter_subset_right
  have hbc : Disjoint b c := disjoint_sdiff.mono_right hc
  have sb (s : Finset J) (hs : b ⊆ s) : b ⊆ s \ c :=
    fun i hi => mem_sdiff.mpr ⟨hs hi, fun h => disjoint_left.mp hbc hi h⟩
  obtain ⟨u, hu, hu', eu⟩ := exists_subsuperset_card_eq (sb (free x) b₁)
    (show b.card ≤ k by rw [eb]; unfold m; omega)
    (by rw [card_sdiff_of_subset c₁,ec]; unfold n; omega)
  obtain ⟨v, hv, hv', ev⟩ := exists_subsuperset_card_eq (sb (free y) b₂)
    (show b.card ≤ k' by rw [eb]; unfold m; omega)
    (by rw [card_sdiff_of_subset c₂,ec]; unfold n; omega)
  obtain ⟨mx, kx, ox⟩ := paint_counts x u (hu'.trans sdiff_subset)
  obtain ⟨my, ky, oy⟩ := paint_counts y v (hv'.trans sdiff_subset)
  refine ⟨paint x u, paint y v, mx, my, kx.trans eu, by omega, ky.trans ev, by omega, ?_⟩
  have hd : hammingDist (paint x u) (paint y v) ≤ (common \ (b ∪ c)).card + hammingDist x y := by
    rw [hammingDist, hammingDist]
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro i hi
    simp only [mem_filter,mem_univ,true_and] at hi
    by_cases he : x i = y i
    · have hx' : x i = false := by
        cases e : x i
        · rfl
        · exact (hi (by simp [paint,e,← he])).elim
      have hy' : y i = false := he.symm.trans hx'
      refine mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hx'⟩, mem_filter.mpr ⟨mem_univ _,hy'⟩⟩, ?_⟩)
      intro h
      rcases mem_union.mp h with p | p
      · exact hi (by simp [paint,hx',hy',hu p,hv p])
      · have nu : i ∉ u := fun e => (mem_sdiff.mp (hu' e)).2 p
        have nv : i ∉ v := fun e => (mem_sdiff.mp (hv' e)).2 p
        exact hi (by simp [paint,hx',hy',nu,nv])
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  rw [card_sdiff_of_subset (union_subset hb hc'),card_union_of_disjoint hbc,eb,ec] at hd
  have hf := free_distance x y
  change hammingDist x y = _ + _ - 2 * common.card at hf
  have hlx : common.card ≤ (free x).card := card_le_card inter_subset_left
  have hly : common.card ≤ (free y).card := card_le_card inter_subset_right
  have residue : common.card - (m + n) = common.card - (min k k' + min o o') := by
    dsimp only [m,n]
    omega
  rw [residue] at hd
  unfold completionBound imbalance Nat.dist
  omega


omit [DecidableEq J] in
private theorem completion_lower (u v : J → Color) :
    completionBound (hammingDist (mask u) (mask v))
      (count u (some true)) (count u (some false))
      (count v (some true)) (count v (some false)) ≤ hammingDist u v := by
  let val := fun c : Color => match c with
    | none => (0 : ℤ)
    | some true => 1
    | some false => -1
  have vals (x : J → Color) :
      (count x (some true) : ℤ) - count x (some false) = ∑ i, val (x i) := by
    simp only [count, Nat.cast_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    cases e : x i with
    | none => simp [val]
    | some b => cases b <;> simp [val]
  have im : imbalance (count u (some true)) (count u (some false))
      (count v (some true)) (count v (some false)) =
        (∑ i, (val (u i) - val (v i))).natAbs := by
    rw [sum_sub_distrib, ← vals, ← vals, imbalance, dist_abs]
    simp only [Nat.cast_add]
    congr 1
    omega
  have monotoneMask : hammingDist (mask u) (mask v) ≤ hammingDist u v :=
    hammingDist_comp_le_hammingDist (fun _ c => decide (c = none))
  have hpoint (i : J) :
      (if mask u i ≠ mask v i then 1 else 0) + (val (u i) - val (v i)).natAbs ≤
      2 * (if u i ≠ v i then 1 else 0) := by
    cases e : u i <;> cases f : v i
    all_goals simp [mask, val, e, f]
    all_goals rename_i x y
    all_goals cases x <;> cases y <;> decide
  have h := sum_le_sum (s := (univ : Finset J)) fun i _ => hpoint i
  rw [sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter] at h
  have ht := Int.natAbs_sum_le (univ : Finset J) (fun i => val (u i) - val (v i))
  rw [← im] at ht
  unfold completionBound
  exact max_le monotoneMask (by unfold hammingDist; omega)

end Cells

/-- For any two prescribed distinguished-color masks, the sharp completion bound
holds over all colorings with the given feasible unmarked color totals. -/
theorem fixed_mask_minimum {J : Type*} [Fintype J] (x y : J → Bool) (k o k' o' : ℕ)
    (hx : k + o = (∑ i, if x i = false then 1 else 0))
    (hy : k' + o' = (∑ i, if y i = false then 1 else 0)) :
    (∀ u v : J → Color, mask u = x → mask v = y →
      count u (some true) = k → count u (some false) = o →
      count v (some true) = k' → count v (some false) = o' →
      completionBound (hammingDist x y) k o k' o' ≤ hammingDist u v) ∧
    (∃ u v : J → Color, mask u = x ∧ mask v = y ∧
      count u (some true) = k ∧ count u (some false) = o ∧
      count v (some true) = k' ∧ count v (some false) = o' ∧
      hammingDist u v = completionBound (hammingDist x y) k o k' o') ∧
    2 ∣ hammingDist x y + imbalance k o k' o' := by
  classical
  have lower (u v : J → Color) (mx : mask u = x) (my : mask v = y)
      (uk : count u (some true) = k) (uo : count u (some false) = o)
      (vk : count v (some true) = k') (vo : count v (some false) = o') :
      completionBound (hammingDist x y) k o k' o' ≤ hammingDist u v := by
    simpa only [mx,my,uk,uo,vk,vo] using completion_lower u v
  rw [← card_filter] at hx hy
  refine ⟨lower, ?_, ?_⟩
  · obtain ⟨u,v,mx,my,uk,uo,vk,vo,hu⟩ := complete x y k o k' o' hx hy
    exact ⟨u,v,mx,my,uk,uo,vk,vo,hu.antisymm (lower u v mx my uk uo vk vo)⟩
  · change k + o = (free x).card at hx
    change k' + o' = (free y).card at hy
    rw [free_distance, ← hx, ← hy]
    have hl : (free x ∩ free y).card ≤ k + o := (card_le_card inter_subset_left).trans_eq hx.symm
    have hr : (free x ∩ free y).card ≤ k' + o' := (card_le_card inter_subset_right).trans_eq hy.symm
    unfold imbalance Nat.dist
    omega

/-- The binary mask problem on any finite row type, including the empty type. -/
theorem binary_minimum (h g : Row → ℕ) (hh : ∑ r, h r = Fintype.card I)
    (hg : ∑ r, g r = Fintype.card I) :
    (∀ x y : I × Bool → Bool, histogram x = h → histogram y = g →
      binaryBound h g ≤ hammingDist x y) ∧
    (∃ x y : I × Bool → Bool, histogram x = h ∧ histogram y = g ∧
      hammingDist x y = binaryBound h g) :=
  ⟨fun x y hx hy => hx ▸ hy ▸ binary_lower x y, binary_attained h g hh hg⟩

/-- The half-sum in the sharp formula is an integer on feasible summaries. -/
private theorem even_half_numerator (s t : Summary) {n : ℕ} (hs : Feasible n s)
    (ht : Feasible n t) : 2 ∣ binaryBound s.h t.h + imbalance s.K s.O t.K t.O := by
  obtain ⟨hs₁,hs₂⟩ := hs
  obtain ⟨ht₁,ht₂⟩ := ht
  simp only [freeCount, Fintype.sum_prod_type, Fintype.sum_bool] at hs₁ hs₂ ht₁ ht₂
  have sum_parity (a b : ℕ) : Nat.dist a b % 2 = (a+b) % 2 := by unfold Nat.dist; omega
  unfold binaryBound imbalance
  rw [max_def]
  split
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    simp only [sum_parity]
    omega
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod
      ((s.h (true,false) + s.h (true,true)).dist (t.h (true,false) + t.h (true,true)))]
    simp only [sum_parity]
    omega

/-- Every feasible pair of summaries has the stated attained sharp distance. -/
theorem minimum_distance (s t : Summary) (hs : Feasible (Fintype.card I) s)
    (ht : Feasible (Fintype.card I) t) :
    (∀ u v : I × Bool → Color, Realizes u s → Realizes v t → bound s t ≤ hammingDist u v) ∧
    (∃ u v : I × Bool → Color, Realizes u s ∧ Realizes v t ∧
      hammingDist u v = bound s t) ∧
    2 ∣ binaryBound s.h t.h + imbalance s.K s.O t.K t.O := by
  refine ⟨?_, ?_, even_half_numerator s t hs ht⟩
  · intro u v hu hv
    have hmask := (binary_minimum s.h t.h hs.1 ht.1).1 (mask u) (mask v) hu.1 hv.1
    have h := completion_lower u v
    rw [hu.2.1,hu.2.2,hv.2.1,hv.2.2] at h
    refine le_trans ?_ h
    unfold bound completionBound
    apply max_le_max hmask
    omega
  · obtain ⟨x,y,hx,hy,hd⟩ := (binary_minimum s.h t.h hs.1 ht.1).2
    have sx : s.K + s.O = ∑ i, if x i = false then 1 else 0 := by
      rw [free_histogram,hx]
      exact hs.2
    have sy : t.K + t.O = ∑ i, if y i = false then 1 else 0 := by
      rw [free_histogram,hy]
      exact ht.2
    obtain ⟨u,v,mx,my,uk,uo,vk,vo,he⟩ := (fixed_mask_minimum x y s.K s.O t.K t.O sx sy).2.1
    rw [hd] at he
    exact ⟨u,v,⟨mx ▸ hx,uk,uo⟩,⟨my ▸ hy,vk,vo⟩,he⟩

/-- Feasibility is equivalent to existence on the specified row carrier. -/
theorem feasible_iff (s : Summary) :
    Feasible (Fintype.card I) s ↔ ∃ u : I × Bool → Color, Realizes u s := by
  constructor
  · intro h
    obtain ⟨u,_,hu,_,_⟩ := (minimum_distance s s h h).2.1
    exact ⟨u,hu⟩
  · rintro ⟨u,hu⟩
    obtain ⟨hh,hk,ho⟩ := hu
    unfold Feasible
    rw [← hh, ← hk, ← ho]
    refine ⟨?_, ?_⟩
    · have e := row_sum (mask u) (fun _ => 1)
      simpa using e
    · exact (colors_total u).trans (by rw [free, card_filter, free_histogram])

#print axioms fixed_mask_minimum
#print axioms binary_minimum
#print axioms minimum_distance
#print axioms even_half_numerator
#print axioms feasible_iff

end D5.S3.Combinatorics.Hamming.PairedMaskHamming

