/- GID: D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments
   generality: I
   mirror-B: D5/B/S3/Combinatorics/ExtremalDensity/ChuFibonacciMoments
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Basic, mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Piecewise, mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Sigma, mathlib/module/Mathlib.Algebra.Order.Group.Abs, mathlib/module/Mathlib.Analysis.Real.Sqrt, mathlib/module/Mathlib.Data.Finset.Card, mathlib/module/Mathlib.Data.Finset.Max, mathlib/module/Mathlib.Data.Finset.Prod, mathlib/module/Mathlib.Data.Nat.Fib.Zeckendorf, mathlib/module/Mathlib.Order.Interval.Finset.Nat, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.NormNum, mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: Uniform first and second moment estimates for Fibonacci differences. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Combinatorics.ExtremalDensity.ChuFibonacciMoments

section

open Nat Finset
open scoped Classical

/-- The distinct positive Fibonacci values, as integers. Index 2 accounts for the value 1. -/
def PositiveFib (z : ℤ) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ z = (fib n : ℤ)

private theorem PositiveFib.pos {z : ℤ} (hz : PositiveFib z) : 0 < z := by
  obtain ⟨n, hn, rfl⟩ := hz
  exact_mod_cast fib_pos.2 (by omega : 0 < n)

private theorem fib_int_add_two (n : ℕ) :
    (fib (n + 2) : ℤ) = (fib n : ℤ) + (fib (n + 1) : ℤ) := by
  rw [fib_add_two, Nat.cast_add]

/-- A difference between nonconsecutive indices locates its upper endpoint in a single
half-open Fibonacci interval. -/
private theorem greatestFib_sub_of_gap {i j : ℕ} (hi : 2 ≤ i) (hgap : i + 2 ≤ j) :
    greatestFib (fib j - fib i) + 1 = j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have hle : fib i ≤ fib k := fib_mono (by omega)
  have hpos : 0 < fib i := fib_pos.2 (by omega)
  have hlo : fib (k + 1) ≤ fib (k + 2) - fib i := by
    rw [fib_add_two]
    omega
  have hhi : fib (k + 2) - fib i < fib (k + 2) := by
    have := fib_pos.2 (by omega : 0 < k + 2)
    omega
  have := Nat.le_greatestFib.2 hlo
  have := Nat.greatestFib_lt.2 hhi
  omega

/-- Pure Fibonacci differences with a gap of at least two indices determine both endpoints. -/
private theorem indices_eq_of_gap_sub_eq {i j k l : ℕ} (hi : 2 ≤ i) (hk : 2 ≤ k)
    (hij : i + 2 ≤ j) (hkl : k + 2 ≤ l) (h : fib j - fib i = fib l - fib k) :
    i = k ∧ j = l := by
  have h₁ := greatestFib_sub_of_gap hi hij
  have h₂ := greatestFib_sub_of_gap hk hkl
  rw [h] at h₁
  have hjl : j = l := by omega
  subst l
  have hfi : fib i ≤ fib j := fib_mono (by omega)
  have hfk : fib k ≤ fib j := fib_mono (by omega)
  have he : fib i = fib k := by omega
  exact ⟨fib_strictMonoOn.injOn hi hk he, rfl⟩

/-- The larger value in a positive difference is one of two explicit candidates.
The second candidate can occur only at a positive Fibonacci distance. -/
private theorem upper_index_of_pos_sub {i j : ℕ} {d : ℤ} (hi : 2 ≤ i)
    (hd : 0 < d) (h : (fib j : ℤ) - (fib i : ℤ) = d) :
    j = greatestFib d.toNat + 1 ∨
      (PositiveFib d ∧ j = greatestFib d.toNat + 2) := by
  have hij : i < j := by
    by_contra! hn
    have := fib_mono hn
    omega
  have hnat : d.toNat = fib j - fib i := by omega
  by_cases hgap : i + 2 ≤ j
  · left
    rw [hnat]
    exact (greatestFib_sub_of_gap hi hgap).symm
  have hsucc : j = i + 1 := by omega
  subst j
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hrec := fib_int_add_two k
  rw [show k + 1 + 1 = k + 2 by omega] at h ⊢
  have heq : d = (fib k : ℤ) := by omega
  rw [heq, Int.toNat_natCast]
  by_cases hk : k = 1
  · subst k
    left
    have hg : greatestFib 1 = 2 := by
      simpa only [fib_two] using (greatestFib_fib (n := 2) (by decide))
    rw [fib_one, hg]
  · right
    refine ⟨⟨k, by omega, rfl⟩, ?_⟩
    rw [greatestFib_fib hk]

/-- A fixed nonzero signed difference has at most two positive Fibonacci representations
and at most one when its absolute value is outside the positive Fibonacci values.
The formulation bounds any finite family indexed injectively by the representing pair. -/
private theorem card_signedDiff_le {α : Type*} (s : Finset α) (f g : α → ℤ) {d : ℤ}
    (hd : d ≠ 0)
    (hf : ∀ a ∈ s, PositiveFib (f a)) (hg : ∀ a ∈ s, PositiveFib (g a))
    (heq : ∀ a ∈ s, f a - g a = d)
    (hinj : Set.InjOn (fun a => (f a, g a)) s) :
    s.card ≤ if PositiveFib |d| then 2 else 1 := by
  classical
  have count_pos (d : ℤ) (hd : 0 < d) (f g : α → ℤ)
      (hf : ∀ a ∈ s, PositiveFib (f a)) (hg : ∀ a ∈ s, PositiveFib (g a))
      (heq : ∀ a ∈ s, f a - g a = d)
      (hinj : Set.InjOn (fun a => (f a, g a)) s) :
      s.card ≤ if PositiveFib d then 2 else 1 := by
    let n := greatestFib d.toNat
    let candidates : Finset ℤ :=
      if PositiveFib d then {(fib (n + 1) : ℤ), (fib (n + 2) : ℤ)} else {(fib (n + 1) : ℤ)}
    have hcard : s.card ≤ candidates.card := by
      refine card_le_card_of_injOn f ?_ ?_
      · intro a ha
        obtain ⟨j, _, hjval⟩ := hf a ha
        obtain ⟨i, hi, hival⟩ := hg a ha
        have hrepr := heq a ha
        rw [hjval, hival] at hrepr
        change f a ∈ candidates
        rcases upper_index_of_pos_sub hi hd hrepr with h | ⟨hpos, h⟩
        · rw [hjval, h]
          by_cases hpos : PositiveFib d <;> simp [candidates, n, hpos]
        · rw [hjval, h]
          simp [candidates, n, hpos]
      · intro a ha b hb h
        apply hinj ha hb
        have ha' := heq a ha
        have hb' := heq b hb
        exact Prod.ext h (by change g a = g b; omega)
    refine hcard.trans ?_
    by_cases h : PositiveFib d
    · simp only [candidates, h, ite_true]
      exact (card_insert_le _ _).trans (by simp)
    · simp [candidates, h]
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [abs_of_neg hd]
    apply count_pos (-d) (by omega) g f hg hf (fun a ha => by have := heq a ha; omega)
    intro a ha b hb h
    exact hinj ha hb (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  · rw [abs_of_pos hd]
    exact count_pos d hd f g hf hg heq hinj

private theorem zeckendorf_fib_add_of_lt {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) :
    zeckendorf (fib i + fib j) = if j = i + 1 then [i + 2] else [j, i] := by
  split_ifs with h
  · subst j
    rw [← fib_add_two]
    simp
  · have hgap : i + 2 ≤ j := by omega
    have hrep : List.IsZeckendorfRep [j, i] := by simp [List.IsZeckendorfRep, hi, hgap]
    simpa [Nat.add_comm] using zeckendorf_sum_fib hrep

/-- The sum determines its increasing pair of distinct positive Fibonacci summands. -/
private theorem fib_pair_eq_of_lt_of_add_eq {a b c d : ℤ}
    (ha : PositiveFib a) (hb : PositiveFib b) (hc : PositiveFib c) (hd : PositiveFib d)
    (hab : a < b) (hcd : c < d) (h : a + b = c + d) : a = c ∧ b = d := by
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  obtain ⟨k, hk, rfl⟩ := hc
  obtain ⟨l, hl, rfl⟩ := hd
  have hij : i < j := by
    by_contra! hn
    have := fib_mono hn
    omega
  have hkl : k < l := by
    by_contra! hn
    have := fib_mono hn
    omega
  have hnat : fib i + fib j = fib k + fib l := by omega
  have hz := congrArg zeckendorf hnat
  rw [zeckendorf_fib_add_of_lt hi hij, zeckendorf_fib_add_of_lt hk hkl] at hz
  split_ifs at hz with h₁ h₂ <;> simp_all

/-- A fixed sum has at most three ordered positive Fibonacci representations.
Each strict ordering contributes at most one, and the equal-summand case adds at most one. -/
private theorem card_sum_le {α : Type*} (s : Finset α) (f g : α → ℤ) (d : ℤ)
    (hf : ∀ a ∈ s, PositiveFib (f a)) (hg : ∀ a ∈ s, PositiveFib (g a))
    (heq : ∀ a ∈ s, f a + g a = d)
    (hinj : Set.InjOn (fun a => (f a, g a)) s) : s.card ≤ 3 := by
  classical
  let orderClass (a : α) : Fin 3 := if f a < g a then 0 else if g a < f a then 1 else 2
  calc
    s.card ≤ (univ : Finset (Fin 3)).card := by
      refine card_le_card_of_injOn orderClass (fun _ _ => mem_univ _) ?_
      intro a ha b hb hab
      apply hinj ha hb
      have hs : f a + g a = f b + g b := (heq a ha).trans (heq b hb).symm
      change orderClass a = orderClass b at hab
      rcases lt_trichotomy (f a) (g a) with hlt | he | hgt
      · have hlt' : f b < g b := by
          by_contra! hn
          by_cases hh : g b < f b <;> simp [orderClass, hlt, not_lt_of_ge hn, hh] at hab
        obtain ⟨h₁, h₂⟩ := fib_pair_eq_of_lt_of_add_eq
          (hf a ha) (hg a ha) (hf b hb) (hg b hb) hlt hlt' hs
        exact Prod.ext h₁ h₂
      · have he' : f b = g b := by
          rcases lt_trichotomy (f b) (g b) with hh | hh | hh
          · simp [orderClass, he, hh] at hab
          · exact hh
          · simp [orderClass, he, hh, not_lt_of_gt hh] at hab
        exact Prod.ext (by change f a = f b; omega) (by change g a = g b; omega)
      · have hgt' : g b < f b := by
          by_contra! hn
          by_cases hh : f b < g b <;>
            simp [orderClass, hgt, not_lt_of_gt hgt, not_lt_of_ge hn, hh] at hab
        obtain ⟨h₁, h₂⟩ := fib_pair_eq_of_lt_of_add_eq
          (hg a ha) (hf a ha) (hg b hb) (hf b hb) hgt hgt' (by omega)
        exact Prod.ext h₂ h₁
    _ = 3 := by simp

end

section

open Finset
open scoped BigOperators Classical

/-- Appendix B's new differences contributed by one integer. -/
def freshDiff (B : Finset ℤ) (x : ℤ) : Finset ℤ :=
  (B.image fun a => x - a) \ ((B ×ˢ B).image fun p => p.1 - p.2)

private theorem card_freshDiff_inter_le (B : Finset ℤ) (hB : ∀ b ∈ B, PositiveFib b)
    {x y : ℤ} (hxy : x ≠ y) :
    (freshDiff B x ∩ freshDiff B y).card ≤ if PositiveFib |x - y| then 2 else 1 := by
  classical
  have fib_of_mem {z d : ℤ} (hd : d ∈ freshDiff B z) : PositiveFib (z - d) := by
    obtain ⟨a, ha, h⟩ := mem_image.1 (mem_sdiff.1 hd).1
    have he : z - d = a := by omega
    rw [he]
    exact hB a ha
  refine card_signedDiff_le _ (x - ·) (y - ·) (sub_ne_zero.2 hxy)
    (fun d hd => fib_of_mem (mem_inter.1 hd).1)
    (fun d hd => fib_of_mem (mem_inter.1 hd).2) (fun d _ => by omega) ?_
  intro d _ e _ h
  have := congrArg Prod.fst h
  dsimp at this
  omega

/-- Adjacency at a strictly positive Fibonacci distance. -/
private def fibAdj (x y : ℤ) : Prop := PositiveFib |x - y|

private theorem fibAdj_comm (x y : ℤ) : fibAdj x y ↔ fibAdj y x := by
  unfold fibAdj
  rw [abs_sub_comm]

private theorem fibAdj_ne {x y : ℤ} (h : fibAdj x y) : x ≠ y := by
  intro he
  subst y
  have hp : 0 < |x - x| := PositiveFib.pos h
  simp at hp

private theorem card_commonFibNeighbors_le_of_lt (W : Finset ℤ) {x y : ℤ} (hxy : x < y) :
    (W.filter fun z => fibAdj x z ∧ fibAdj y z).card ≤ 7 := by
  classical
  let S := W.filter fun z => fibAdj x z ∧ fibAdj y z
  let L := S.filter (· < x)
  let M := S.filter (fun z => x < z ∧ z < y)
  let R := S.filter (y < ·)
  have adj₁ {z} (h : z ∈ S) : fibAdj x z := (mem_filter.1 h).2.1
  have adj₂ {z} (h : z ∈ S) : fibAdj y z := (mem_filter.1 h).2.2
  have hL : L.card ≤ 2 := by
    refine (card_signedDiff_le L (y - ·) (x - ·) (d := y - x) (by omega)
      ?_ ?_ (fun z _ => by omega) ?_).trans ?_
    · intro z hz
      have ⟨hzS, hzx⟩ := mem_filter.1 hz
      have h := adj₂ hzS
      simpa [fibAdj, abs_of_pos (by omega : 0 < y - z)] using h
    · intro z hz
      have ⟨hzS, hzx⟩ := mem_filter.1 hz
      have h := adj₁ hzS
      simpa [fibAdj, abs_of_pos (by omega : 0 < x - z)] using h
    · intro a _ b _ h
      have := congrArg Prod.fst h
      dsimp at this
      omega
    · split <;> omega
  have hM : M.card ≤ 3 := by
    refine card_sum_le M (· - x) (y - ·) (y - x) ?_ ?_ (fun z _ => by omega) ?_
    · intro z hz
      have ⟨hzS, hxz, _⟩ := mem_filter.1 hz
      have h := (fibAdj_comm x z).1 (adj₁ hzS)
      simpa [fibAdj, abs_of_pos (by omega : 0 < z - x)] using h
    · intro z hz
      have ⟨hzS, _, hzy⟩ := mem_filter.1 hz
      have h := adj₂ hzS
      simpa [fibAdj, abs_of_pos (by omega : 0 < y - z)] using h
    · intro a _ b _ h
      have := congrArg Prod.fst h
      dsimp at this
      omega
  have hR : R.card ≤ 2 := by
    refine (card_signedDiff_le R (· - x) (· - y) (d := y - x) (by omega)
      ?_ ?_ (fun z _ => by omega) ?_).trans ?_
    · intro z hz
      have ⟨hzS, hyz⟩ := mem_filter.1 hz
      have h := (fibAdj_comm x z).1 (adj₁ hzS)
      simpa [fibAdj, abs_of_pos (by omega : 0 < z - x)] using h
    · intro z hz
      have ⟨hzS, hyz⟩ := mem_filter.1 hz
      have h := (fibAdj_comm y z).1 (adj₂ hzS)
      simpa [fibAdj, abs_of_pos (by omega : 0 < z - y)] using h
    · intro a _ b _ h
      have := congrArg Prod.fst h
      dsimp at this
      omega
    · split <;> omega
  have hcover : S ⊆ (L ∪ M) ∪ R := by
    intro z hz
    have hxz := fibAdj_ne (adj₁ hz)
    have hyz := fibAdj_ne (adj₂ hz)
    simp only [mem_union, L, M, R, mem_filter, hz, true_and]
    omega
  have h₁ := card_le_card hcover
  have h₂ := card_union_le (L ∪ M) R
  have h₃ := card_union_le L M
  change S.card ≤ 7
  omega

private theorem card_commonFibNeighbors_le (W : Finset ℤ) {x y : ℤ} (hxy : x ≠ y) :
    (W.filter fun z => fibAdj x z ∧ fibAdj y z).card ≤ 7 := by
  classical
  rcases lt_or_gt_of_ne hxy with h | h
  · exact card_commonFibNeighbors_le_of_lt W h
  · simpa only [and_comm] using card_commonFibNeighbors_le_of_lt W h

/-- Squared bound on the count of ordered pairs at positive Fibonacci distance. -/
private theorem card_exceptionalPairs_sq_le (W : Finset ℤ) :
    (W.offDiag.filter fun p => fibAdj p.1 p.2).card ^ 2 ≤ 8 * W.card ^ 3 := by
  classical
  let indicator (x y : ℤ) : ℕ := if fibAdj x y then 1 else 0
  let degree (x : ℤ) : ℕ := ∑ y ∈ W, indicator x y
  have hsymm (x y : ℤ) : indicator x y = indicator y x := by
    simp only [indicator, fibAdj_comm x y]
  have hcodegree (x y : ℤ) :
      ∑ z ∈ W, indicator x z * indicator y z =
        (W.filter fun z => fibAdj x z ∧ fibAdj y z).card := by
    rw [card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases hx : fibAdj x z <;> by_cases hy : fibAdj y z <;> simp [indicator, hx, hy]
  have hmoment :
      ∑ z ∈ W, degree z ^ 2 =
        ∑ x ∈ W, ∑ y ∈ W, (W.filter fun z => fibAdj x z ∧ fibAdj y z).card := by
    simp only [degree, pow_two, sum_mul, mul_sum, ← hcodegree]
    calc
      ∑ z ∈ W, ∑ y ∈ W, ∑ x ∈ W, indicator z x * indicator z y =
          ∑ z ∈ W, ∑ x ∈ W, ∑ y ∈ W, indicator z x * indicator z y :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ x ∈ W, ∑ z ∈ W, ∑ y ∈ W, indicator z x * indicator z y := sum_comm
      _ = ∑ x ∈ W, ∑ y ∈ W, ∑ z ∈ W, indicator x z * indicator y z := by
        apply sum_congr rfl
        intro x _
        rw [sum_comm]
        refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
        rw [hsymm z x, hsymm z y]
  have hdegree : (W.offDiag.filter fun p => fibAdj p.1 p.2).card = ∑ z ∈ W, degree z := by
    have hfilter : (W.offDiag.filter fun p => fibAdj p.1 p.2) =
        (W ×ˢ W).filter fun p => fibAdj p.1 p.2 := by
      ext p
      simp only [mem_filter, mem_offDiag, mem_product]
      exact ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩,
        fun h => ⟨⟨h.1.1, h.1.2, fibAdj_ne h.2⟩, h.2⟩⟩
    rw [hfilter, card_eq_sum_ones, sum_filter, sum_product]
  have hmoment_le : ∑ z ∈ W, degree z ^ 2 ≤ 8 * W.card ^ 2 := by
    rw [hmoment]
    calc
      _ ≤ ∑ x ∈ W, ∑ y ∈ W, (7 + if x = y then W.card else 0) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        by_cases hxy : x = y
        · simp only [hxy, ite_true]
          exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
        · simpa only [hxy, ite_false, add_zero] using card_commonFibNeighbors_le W hxy
      _ = 8 * W.card ^ 2 := by
        have hrow (x : ℤ) (hx : x ∈ W) :
            (∑ y ∈ W, (7 + if x = y then W.card else 0)) = W.card * 7 + W.card := by
          simp [sum_add_distrib, hx]
        rw [sum_congr rfl hrow]
        simp only [sum_const, smul_eq_mul]
        ring
  rw [hdegree]
  calc
    _ ≤ W.card * ∑ z ∈ W, degree z ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq W (fun _ => (1 : ℕ)) degree
    _ ≤ W.card * (8 * W.card ^ 2) := Nat.mul_le_mul_left _ hmoment_le
    _ = _ := by ring

/-- Uniform ordered off-diagonal overlap estimate, with a sharper error term than
the audited constant. The right-hand side depends only on the size of W. -/
private theorem offDiag_overlap_le (B W : Finset ℤ) (hB : ∀ b ∈ B, PositiveFib b) :
    (∑ p ∈ W.offDiag, ((freshDiff B p.1 ∩ freshDiff B p.2).card : ℝ)) ≤
      (W.card : ℝ) * ((W.card : ℝ) - 1) + Real.sqrt (8 * (W.card : ℝ) ^ 3) := by
  classical
  have hpairs :
      ((W.offDiag.filter fun p => fibAdj p.1 p.2).card : ℝ) ≤
        Real.sqrt (8 * (W.card : ℝ) ^ 3) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast card_exceptionalPairs_sq_le W
  have hbase : (W.offDiag.card : ℝ) = (W.card : ℝ) * ((W.card : ℝ) - 1) := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self W.card), Nat.cast_mul]
    ring
  calc
    _ ≤ ∑ p ∈ W.offDiag, (1 + if fibAdj p.1 p.2 then (1 : ℝ) else 0) := by
      refine sum_le_sum fun p hp => ?_
      have h := card_freshDiff_inter_le B hB (mem_offDiag.1 hp).2.2
      by_cases hAdj : fibAdj p.1 p.2
      · simp only [fibAdj] at hAdj
        simp [fibAdj, hAdj] at h ⊢
        exact_mod_cast h
      · simp only [fibAdj] at hAdj
        simp [fibAdj, hAdj] at h ⊢
        exact_mod_cast h
    _ = (W.offDiag.card : ℝ) + ((W.offDiag.filter fun p => fibAdj p.1 p.2).card : ℝ) := by
      rw [sum_add_distrib]
      congr 1
      · simp
      · rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
        simp
    _ ≤ _ := by rw [hbase]; exact add_le_add (le_refl _) hpairs

/-- Pair reversal converts the ordered overlap sum into twice the sum over increasing pairs. -/
private theorem offDiag_overlap_eq_twice_increasing (B W : Finset ℤ) :
    (∑ p ∈ W.offDiag, ((freshDiff B p.1 ∩ freshDiff B p.2).card : ℝ)) =
      2 * ∑ p ∈ W.offDiag.filter (fun p => p.1 < p.2),
        ((freshDiff B p.1 ∩ freshDiff B p.2).card : ℝ) := by
  classical
  let S := W.offDiag
  let L := S.filter fun p => p.1 < p.2
  let R := S.filter fun p => p.2 < p.1
  let weight (p : ℤ × ℤ) : ℝ := (freshDiff B p.1 ∩ freshDiff B p.2).card
  change ∑ p ∈ S, weight p = 2 * ∑ p ∈ L, weight p
  have hdisj : Disjoint L R := by
    rw [disjoint_left]
    intro p hL hR
    exact (not_lt_of_gt (mem_filter.1 hL).2) (mem_filter.1 hR).2
  have hunion : L ∪ R = S := by
    ext p
    simp only [mem_union, L, R, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h =>
      (lt_or_gt_of_ne (mem_offDiag.1 h).2.2).imp (And.intro h) (And.intro h)⟩
  have hswap : ∑ p ∈ L, weight p = ∑ p ∈ R, weight p := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro p hp
      obtain ⟨hpS, hlt⟩ := mem_filter.1 hp
      obtain ⟨h₁, h₂, hne⟩ := mem_offDiag.1 hpS
      exact mem_filter.2 ⟨mem_offDiag.2 ⟨h₂, h₁, hne.symm⟩, hlt⟩
    · intro p hp
      obtain ⟨hpS, hlt⟩ := mem_filter.1 hp
      obtain ⟨h₁, h₂, hne⟩ := mem_offDiag.1 hpS
      exact mem_filter.2 ⟨mem_offDiag.2 ⟨h₂, h₁, hne.symm⟩, hlt⟩
    · intro p _
      simp only [weight, Prod.fst_swap, Prod.snd_swap, inter_comm]
  rw [← hunion, sum_union hdisj, ← hswap, two_mul]

/-- The overlap term for second-order inclusion–exclusion over increasing pairs. -/
theorem increasing_overlap_le (B W : Finset ℤ) (hB : ∀ b ∈ B, PositiveFib b) :
    (∑ p ∈ W.offDiag.filter (fun p => p.1 < p.2),
      ((freshDiff B p.1 ∩ freshDiff B p.2).card : ℝ)) ≤
      (W.card : ℝ) * ((W.card : ℝ) - 1) / 2 + Real.sqrt (8 * (W.card : ℝ) ^ 3) / 2 := by
  have h := offDiag_overlap_le B W hB
  rw [offDiag_overlap_eq_twice_increasing] at h
  linarith only [h]

end

section

open Finset
open scoped BigOperators Classical

private theorem fib_growth (n : ℕ) (hn : 2 ≤ n) :
    3 * (Nat.fib n : ℤ) ≤ 2 * (Nat.fib (n + 1) : ℤ) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
  have hmono := Nat.fib_le_fib_succ (n := i)
  have h₁ := Nat.fib_add_two (n := i)
  have h₂ := Nat.fib_add_two (n := i + 1)
  rw [show i + 1 + 2 = i + 2 + 1 by omega] at h₂
  rw [show i + 1 + 1 = i + 2 by omega] at h₂
  omega

private theorem fib_growth_iter (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    (3 : ℤ) ^ k * Nat.fib n ≤ 2 ^ k * Nat.fib (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := fib_growth (n + k) (by omega)
    rw [pow_succ, pow_succ, Nat.add_succ]
    calc
      _ = 3 * (3 ^ k * (Nat.fib n : ℤ)) := by ring
      _ ≤ 3 * (2 ^ k * (Nat.fib (n + k) : ℤ)) := by gcongr
      _ = 2 ^ k * (3 * (Nat.fib (n + k) : ℤ)) := by ring
      _ ≤ 2 ^ k * (2 * (Nat.fib (n + k + 1) : ℤ)) := by gcongr
      _ = _ := by ring

private theorem card_fib_band_le (S : Finset ℤ) (L U : ℤ) (k : ℕ)
    (hwidth : 2 ^ k * U < 3 ^ k * L)
    (hS : ∀ z ∈ S, PositiveFib z ∧ L ≤ z ∧ z ≤ U) : S.card ≤ k := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨n, hn, hmin⟩ := (hS _ (min'_mem S hne)).1
    let index (z : ℤ) := Nat.greatestFib z.toNat
    refine (card_le_card_of_injOn (t := Ico n (n + k)) index ?_ ?_).trans ?_
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := (hS z hz).1
      have hidx : index (Nat.fib j : ℤ) = j := by
        simp [index, Nat.greatestFib_fib (by omega : j ≠ 1)]
      change index (Nat.fib j : ℤ) ∈ Ico n (n + k)
      rw [hidx, mem_Ico]
      have hle := min'_le S _ hz
      rw [hmin] at hle
      have hnj : n ≤ j := by
        by_contra! hc
        have := Nat.fib_strictMonoOn hj hn hc
        omega
      refine ⟨hnj, ?_⟩
      by_contra! hlarge
      have hstep := fib_growth_iter n hn k
      have h₁ : L ≤ (Nat.fib n : ℤ) := hmin ▸ (hS _ (min'_mem S hne)).2.1
      have h₂ : (Nat.fib (n + k) : ℤ) ≤ U := by
        have hf := Nat.fib_mono hlarge
        have hu := (hS _ hz).2.2
        omega
      exact (not_lt_of_ge (calc
        3 ^ k * L ≤ 3 ^ k * (Nat.fib n : ℤ) := by gcongr
        _ ≤ 2 ^ k * Nat.fib (n + k) := hstep
        _ ≤ 2 ^ k * U := by gcongr)) hwidth
    · intro z hz w hw he
      obtain ⟨i, hi, rfl⟩ := (hS z hz).1
      obtain ⟨j, hj, rfl⟩ := (hS w hw).1
      simpa [index, Nat.greatestFib_fib (by omega : i ≠ 1),
        Nat.greatestFib_fib (by omega : j ≠ 1)] using congrArg Nat.fib he
    · simp
  · simp [not_nonempty_iff_eq_empty.mp hne]

private theorem fib_gap {a c : ℤ} (ha : PositiveFib a) (hc : PositiveFib c) (h : a < c) :
    c ≤ 3 * (c - a) := by
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, _, rfl⟩ := hc
  have hij : i + 1 ≤ j := by
    by_contra! hn
    have := Nat.fib_mono (show j ≤ i by omega)
    omega
  have := Nat.fib_mono hij
  have := fib_growth i hi
  omega

private theorem card_le_mul_of_fibers {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (C : ℕ) (hmaps : ∀ a ∈ S, f a ∈ T)
    (hfiber : ∀ b ∈ T, (S.filter fun a => f a = b).card ≤ C) :
    S.card ≤ T.card * C := by
  classical
  rw [card_eq_sum_card_fiberwise hmaps]
  simpa using sum_le_sum hfiber

private abbrev Triple := ℤ × ℤ × ℤ

private def value (p : Triple) : ℤ := p.1 + p.2.1 - p.2.2
private def largest (p : Triple) : ℤ := max (max p.1 p.2.1) p.2.2

private theorem largest_spec (p : Triple) :
    p.1 ≤ largest p ∧ p.2.1 ≤ largest p ∧ p.2.2 ≤ largest p ∧
      (largest p = p.1 ∨ largest p = p.2.1 ∨ largest p = p.2.2) := by
  unfold largest
  constructor
  · exact le_max_left _ _ |>.trans (le_max_left _ _)
  constructor
  · exact le_max_right _ _ |>.trans (le_max_left _ _)
  constructor
  · exact le_max_right _ _
  rcases max_choice (max p.1 p.2.1) p.2.2 with h | h
  · rw [h]
    exact (max_choice p.1 p.2.1).imp_right Or.inl
  · exact Or.inr (Or.inr h)

private theorem card_near_le (S : Finset Triple) (B W : Finset ℤ)
    (hB : ∀ b ∈ B, PositiveFib b) (hW : ∀ x ∈ W, ¬ PositiveFib x)
    (hS : ∀ p ∈ S, p.1 ∈ B ∧ p.2.1 ∈ B ∧ p.2.2 ∈ B ∧
      value p ∈ W ∧ largest p ≤ 6 * |value p|) :
    S.card ≤ W.card * 56 := by
  classical
  refine card_le_mul_of_fibers S W value 56 (fun p hp => (hS p hp).2.2.2.1) ?_
  intro x hx
  let X := S.filter fun p => value p = x
  let M := X.image largest
  have hM (m : ℤ) (hm : m ∈ M) : PositiveFib m ∧ |x| ≤ 3 * m ∧ m ≤ 6 * |x| := by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hm
    obtain ⟨hpS, hpx⟩ := mem_filter.1 hp
    obtain ⟨ha, hb, hc, _, hbig⟩ := hS p hpS
    obtain ⟨h₁, h₂, h₃, hslot⟩ := largest_spec p
    have hf : PositiveFib (largest p) := by
      rcases hslot with h | h | h
      · exact h ▸ hB _ ha
      · exact h ▸ hB _ hb
      · exact h ▸ hB _ hc
    have ha' := (hB _ ha).pos
    have hb' := (hB _ hb).pos
    have hc' := (hB _ hc).pos
    have habs := abs_le.2 (show -(3 * largest p) ≤ x ∧ x ≤ 3 * largest p by
      unfold value at hpx
      omega)
    exact ⟨hf, habs, hpx ▸ hbig⟩
  have hMcard : M.card ≤ 8 := by
    by_cases hx0 : x = 0
    · have he : M = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro m hm
        obtain ⟨hf, _, hu⟩ := hM m hm
        have := hf.pos
        simp [hx0] at hu
        omega
      simp [he]
    · have hne : 0 < |x| := abs_pos.2 hx0
      by_cases hMne : M.Nonempty
      · let lo := M.min' hMne
        obtain ⟨hpos, hlo, _⟩ := hM lo (min'_mem M hMne)
        refine card_fib_band_le M lo (6 * |x|) 8 ?_ (fun z hz =>
          ⟨(hM z hz).1, min'_le M z hz, (hM z hz).2.2⟩)
        norm_num
        omega
      · simp [not_nonempty_iff_eq_empty.mp hMne]
  have hX : X.card ≤ M.card * 7 := by
    refine card_le_mul_of_fibers X M largest 7 (fun p hp => mem_image_of_mem _ hp) ?_
    intro m hm
    let F := X.filter fun p => largest p = m
    let L := F.filter fun p => p.1 = m
    let C := F.filter fun p => p.2.1 = m
    let R := F.filter fun p => p.2.2 = m
    have hinfo (p : Triple) (hp : p ∈ F) :
        PositiveFib p.1 ∧ PositiveFib p.2.1 ∧ PositiveFib p.2.2 ∧ value p = x := by
      obtain ⟨hpX, _⟩ := mem_filter.1 hp
      obtain ⟨hpS, he⟩ := mem_filter.1 hpX
      obtain ⟨ha, hb, hc, _, _⟩ := hS p hpS
      exact ⟨hB _ ha, hB _ hb, hB _ hc, he⟩
    have hne : x - m ≠ 0 := sub_ne_zero.2 fun he => hW x hx (he.symm ▸ (hM m hm).1)
    have hL : L.card ≤ 2 := by
      refine (card_signedDiff_le L (fun p => p.2.1) (fun p => p.2.2) hne
        (fun p hp => (hinfo p (mem_filter.1 hp).1).2.1)
        (fun p hp => (hinfo p (mem_filter.1 hp).1).2.2.1) ?_ ?_).trans (by split <;> omega)
      · intro p hp
        obtain ⟨hpF, he⟩ := mem_filter.1 hp
        have hv := (hinfo p hpF).2.2.2
        unfold value at hv
        omega
      · intro p hp q hq he
        exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) he
    have hC : C.card ≤ 2 := by
      refine (card_signedDiff_le C (fun p => p.1) (fun p => p.2.2) hne
        (fun p hp => (hinfo p (mem_filter.1 hp).1).1)
        (fun p hp => (hinfo p (mem_filter.1 hp).1).2.2.1) ?_ ?_).trans (by split <;> omega)
      · intro p hp
        obtain ⟨hpF, he⟩ := mem_filter.1 hp
        have hv := (hinfo p hpF).2.2.2
        unfold value at hv
        omega
      · intro p hp q hq he
        exact Prod.ext (congrArg (Prod.fst : ℤ × ℤ → ℤ) he) (Prod.ext
          ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) (by
            have h := congrArg (Prod.snd : ℤ × ℤ → ℤ) he
            exact h))
    have hR : R.card ≤ 3 := by
      refine card_sum_le R (fun p => p.1) (fun p => p.2.1) (x + m)
        (fun p hp => (hinfo p (mem_filter.1 hp).1).1)
        (fun p hp => (hinfo p (mem_filter.1 hp).1).2.1) ?_ ?_
      · intro p hp
        obtain ⟨hpF, he⟩ := mem_filter.1 hp
        have hv := (hinfo p hpF).2.2.2
        unfold value at hv
        omega
      · intro p hp q hq he
        exact Prod.ext (congrArg (Prod.fst : ℤ × ℤ → ℤ) he) (Prod.ext (congrArg (Prod.snd : ℤ × ℤ → ℤ) he)
          ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm))
    have hcover : F ⊆ (L ∪ C) ∪ R := by
      intro p hp
      have hs := (largest_spec p).2.2.2
      rw [(mem_filter.1 hp).2] at hs
      simp only [L, C, R, mem_union, mem_filter, hp, true_and]
      rcases hs with h | h | h
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inl (Or.inr h.symm)
      · exact Or.inr h.symm
    have := card_le_card hcover
    have := card_union_le (L ∪ C) R
    have := card_union_le L C
    change F.card ≤ 7
    omega
  change X.card ≤ 56
  omega

private theorem far_coordinates {a b c : ℤ} (ha : PositiveFib a) (hb : PositiveFib b)
    (hc : PositiveFib c) (hx : ¬ PositiveFib (a + b - c))
    (hfar : 6 * |a + b - c| < max (max a b) c) :
    a ≤ c ∧ b ≤ c ∧ c ≤ 6 * a ∧ c ≤ 6 * b := by
  have ha' := ha.pos
  have hb' := hb.pos
  have habs₁ := le_abs_self (a + b - c)
  have habs₂ := neg_le_abs (a + b - c)
  have ordered (u v : ℤ) (hu : PositiveFib u) (hv : PositiveFib v) (hvu : v ≤ u)
      (hn : ¬ PositiveFib (u + v - c))
      (hf : 6 * |u + v - c| < max (max u v) c) :
      u ≤ c ∧ c ≤ 6 * v := by
    rw [max_eq_left hvu] at hf
    have hv' := hv.pos
    have habs₁ := le_abs_self (u + v - c)
    have habs₂ := neg_le_abs (u + v - c)
    have hne : u ≠ c := by
      intro he
      apply hn
      convert hv using 1
      omega
    have huc : u < c := by
      by_contra! hcu
      have hlt : c < u := by omega
      rw [max_eq_left hcu] at hf
      have := fib_gap hc hu hlt
      omega
    rw [max_eq_right huc.le] at hf
    have := fib_gap hu hc huc
    omega
  rcases le_total b a with h | h
  · obtain ⟨h₁, h₂⟩ := ordered a b ha hb h hx hfar
    omega
  · rw [add_comm a b, max_comm a b] at hfar
    rw [add_comm a b] at hx
    obtain ⟨h₁, h₂⟩ := ordered b a hb ha h hx hfar
    omega

private theorem card_far_le (S : Finset Triple) (B W : Finset ℤ)
    (hB : ∀ b ∈ B, PositiveFib b) (hW : ∀ x ∈ W, ¬ PositiveFib x)
    (hS : ∀ p ∈ S, p.1 ∈ B ∧ p.2.1 ∈ B ∧ p.2.2 ∈ B ∧
      value p ∈ W ∧ 6 * |value p| < largest p) :
    S.card ≤ B.card * 25 := by
  classical
  refine card_le_mul_of_fibers S B (fun p : Triple => p.2.2) 25
    (fun p hp => (hS p hp).2.2.1) ?_
  intro c hc
  let F := S.filter fun p => p.2.2 = c
  let I := B.filter fun a => c ≤ 6 * a ∧ a ≤ c
  have hI : I.card ≤ 5 := by
    by_cases hne : I.Nonempty
    · let lo := I.min' hne
      have hlo := (mem_filter.1 (min'_mem I hne)).2.1
      have hp := (hB _ hc).pos
      refine card_fib_band_le I lo c 5 ?_ ?_
      · norm_num
        omega
      · intro a ha
        exact ⟨hB _ (mem_filter.1 ha).1, min'_le I a ha, (mem_filter.1 ha).2.2⟩
    · simp [not_nonempty_iff_eq_empty.mp hne]
  have hcard : F.card ≤ (I ×ˢ I).card := by
    refine card_le_card_of_injOn (fun p : Triple => (p.1, p.2.1)) ?_ ?_
    · intro p hp
      obtain ⟨hpS, he⟩ := mem_filter.1 hp
      obtain ⟨ha, hb, hc', hw, hf⟩ := hS p hpS
      have hn := hW _ hw
      obtain ⟨h₁, h₂, h₃, h₄⟩ := far_coordinates (hB _ ha) (hB _ hb) (hB _ hc') hn hf
      rw [he] at h₁ h₂ h₃ h₄
      exact mem_product.2 ⟨mem_filter.2 ⟨ha, h₃, h₁⟩, mem_filter.2 ⟨hb, h₄, h₂⟩⟩
    · intro p hp q hq he
      exact Prod.ext (congrArg (Prod.fst : ℤ × ℤ → ℤ) he) (Prod.ext (congrArg (Prod.snd : ℤ × ℤ → ℤ) he)
        ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm))
  rw [card_product] at hcard
  exact hcard.trans (by simpa using Nat.mul_le_mul hI hI)

/-- Appendix B.1's ordered witness-triple bound, including wildcard zero. -/
private theorem triple_loss_le (B W : Finset ℤ) (hB : ∀ b ∈ B, PositiveFib b)
    (hW : ∀ x ∈ W, ¬ PositiveFib x) :
    (((B ×ˢ (B ×ˢ B)).filter fun p => p.1 + p.2.1 - p.2.2 ∈ W).card) ≤
      56 * W.card + 25 * B.card := by
  classical
  let S := (B ×ˢ (B ×ˢ B)).filter fun p => value p ∈ W
  have hs (p : Triple) (hp : p ∈ S) :
      p.1 ∈ B ∧ p.2.1 ∈ B ∧ p.2.2 ∈ B ∧ value p ∈ W := by
    simpa only [S, mem_filter, mem_product, and_assoc] using hp
  have hn := card_near_le (S.filter fun p => largest p ≤ 6 * |value p|) B W hB hW
    (fun p hp => by
      obtain ⟨ha, hb, hc, hw⟩ := hs p (mem_filter.1 hp).1
      exact ⟨ha, hb, hc, hw, (mem_filter.1 hp).2⟩)
  have hf := card_far_le (S.filter fun p => ¬ largest p ≤ 6 * |value p|) B W hB hW
    (fun p hp => by
      obtain ⟨ha, hb, hc, hw⟩ := hs p (mem_filter.1 hp).1
      exact ⟨ha, hb, hc, hw, lt_of_not_ge (mem_filter.1 hp).2⟩)
  have hsplit := card_filter_add_card_filter_not (s := S)
    (p := fun p => largest p ≤ 6 * |value p|)
  change S.card ≤ _
  omega

/-- The total loss from the translated differences before taking their union. -/
theorem first_moment (B W : Finset ℤ) (hB : ∀ b ∈ B, PositiveFib b)
    (hW : ∀ x ∈ W, ¬ PositiveFib x) :
    (W.card : ℝ) * B.card - 56 * W.card - 25 * B.card ≤
      ∑ x ∈ W, ((freshDiff B x).card : ℝ) := by
  classical
  let D := (B ×ˢ B).image fun p => p.1 - p.2
  let S := (B ×ˢ (B ×ˢ B)).filter fun p => value p ∈ W
  let L := (W ×ˢ B).filter fun p => p.1 - p.2 ∈ D
  have hL : L.card ≤ S.card := by
    refine card_le_card_of_surjOn (fun p : Triple => (value p, p.1)) ?_
    intro p hp
    obtain ⟨hpWB, hpD⟩ := mem_filter.1 hp
    obtain ⟨hx, ha⟩ := mem_product.1 hpWB
    obtain ⟨q, hq, he⟩ := mem_image.1 hpD
    have hv : value (p.2, q) = p.1 := by
      change q.1 - q.2 = p.1 - p.2 at he
      change p.2 + q.1 - q.2 = p.1
      omega
    exact ⟨(p.2, q), mem_filter.2 ⟨mem_product.2 ⟨ha, hq⟩, hv.symm ▸ hx⟩,
      Prod.ext hv rfl⟩
  have hsplit (x : ℤ) :
      (freshDiff B x).card + (B.filter fun a => x - a ∈ D).card = B.card := by
    have he : freshDiff B x = (B.filter fun a => x - a ∉ D).image (x - ·) := by
      ext d
      simp only [freshDiff, mem_sdiff, mem_image, mem_filter, D]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hn⟩
        exact ⟨a, ⟨ha, hn⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hn⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, hn⟩
    rw [he, card_image_of_injective _ (fun a b h => by omega), add_comm]
    exact card_filter_add_card_filter_not ..
  have hsum : (∑ x ∈ W, (freshDiff B x).card) + L.card = W.card * B.card := by
    have hLc : L.card = ∑ x ∈ W, (B.filter fun a => x - a ∈ D).card := by
      dsimp only [L]
      rw [card_eq_sum_ones, sum_filter, sum_product]
      apply sum_congr rfl
      intro x _
      rw [card_eq_sum_ones, sum_filter]
    rw [hLc, ← sum_add_distrib, sum_congr rfl (fun x _ => hsplit x)]
    simp
  have h := triple_loss_le B W hB hW
  change S.card ≤ _ at h
  have hn : W.card * B.card ≤ (∑ x ∈ W, (freshDiff B x).card) + (56 * W.card + 25 * B.card) := by
    omega
  have hr : (W.card : ℝ) * B.card ≤
      (∑ x ∈ W, ((freshDiff B x).card : ℝ)) + (56 * W.card + 25 * B.card) := by
    exact_mod_cast hn
  linarith only [hr]

/-- The signed differences from pairs separated by at least two Fibonacci indices
are all distinct. Discarding the consecutive pairs costs at most twice the size of B. -/
theorem pure_difference_lower (B : Finset ℤ) (hB : ∀ b ∈ B, PositiveFib b) :
    (B.card : ℝ) ^ 2 - 3 * B.card ≤ (((B ×ˢ B).image fun p => p.1 - p.2).card : ℝ) := by
  classical
  let idx (z : ℤ) := Nat.greatestFib z.toNat
  have hidx (z : ℤ) (hz : z ∈ B) : 2 ≤ idx z ∧ z = (Nat.fib (idx z) : ℤ) := by
    obtain ⟨n, hn, rfl⟩ := hB z hz
    simp [idx, Nat.greatestFib_fib (by omega : n ≠ 1), hn]
  let C := B.offDiag.filter fun p => idx p.1 + 1 = idx p.2
  let E := B.offDiag.filter fun p => idx p.2 + 1 = idx p.1
  let G := B.offDiag \ (C ∪ E)
  have hC : C.card ≤ B.card := by
    refine card_le_card_of_injOn Prod.fst (fun p hp => (mem_offDiag.1 (mem_filter.1 hp).1).1) ?_
    intro p hp q hq he
    obtain ⟨hp', hpidx⟩ := mem_filter.1 hp
    obtain ⟨hq', hqidx⟩ := mem_filter.1 hq
    have hi : idx p.2 = idx q.2 := by rw [← hpidx, ← hqidx, he]
    exact Prod.ext he ((hidx _ (mem_offDiag.1 hp').2.1).2.trans
      (hi ▸ (hidx _ (mem_offDiag.1 hq').2.1).2.symm))
  have hE : E.card ≤ B.card := by
    refine card_le_card_of_injOn Prod.snd (fun p hp => (mem_offDiag.1 (mem_filter.1 hp).1).2.1) ?_
    intro p hp q hq he
    obtain ⟨hp', hpidx⟩ := mem_filter.1 hp
    obtain ⟨hq', hqidx⟩ := mem_filter.1 hq
    have hi : idx p.1 = idx q.1 := by rw [← hpidx, ← hqidx, he]
    exact Prod.ext ((hidx _ (mem_offDiag.1 hp').1).2.trans
      (hi ▸ (hidx _ (mem_offDiag.1 hq').1).2.symm)) he
  have hunion : C ∪ E ⊆ B.offDiag := union_subset (filter_subset _ _) (filter_subset _ _)
  have hsplit := card_sdiff_add_card_eq_card hunion
  have hinj : Set.InjOn (fun p : ℤ × ℤ => p.1 - p.2) G := by
    have hgap (p : ℤ × ℤ) (hp : p ∈ G) :
        2 ≤ idx p.1 ∧ 2 ≤ idx p.2 ∧ p.1 = (Nat.fib (idx p.1) : ℤ) ∧
        p.2 = (Nat.fib (idx p.2) : ℤ) ∧
        (idx p.1 + 2 ≤ idx p.2 ∨ idx p.2 + 2 ≤ idx p.1) := by
      obtain ⟨hp', hn⟩ := mem_sdiff.1 hp
      obtain ⟨ha, hb, hne⟩ := mem_offDiag.1 hp'
      obtain ⟨hi, hfi⟩ := hidx _ ha
      obtain ⟨hj, hfj⟩ := hidx _ hb
      have hij : idx p.1 ≠ idx p.2 := fun he => hne (hfi.trans (he ▸ hfj.symm))
      have hC : idx p.1 + 1 ≠ idx p.2 := fun he => hn (mem_union_left _ (mem_filter.2 ⟨hp', he⟩))
      have hE : idx p.2 + 1 ≠ idx p.1 := fun he => hn (mem_union_right _ (mem_filter.2 ⟨hp', he⟩))
      exact ⟨hi, hj, hfi, hfj, by omega⟩
    intro p hp q hq he
    obtain ⟨hi, hj, hfi, hfj, hpGap⟩ := hgap p hp
    obtain ⟨hk, hl, hfk, hfl, hqGap⟩ := hgap q hq
    change p.1 - p.2 = q.1 - q.2 at he
    have hd : (Nat.fib (idx p.1) : ℤ) - Nat.fib (idx p.2) =
        (Nat.fib (idx q.1) : ℤ) - Nat.fib (idx q.2) := by
      calc
        _ = p.1 - p.2 := congrArg₂ (· - ·) hfi.symm hfj.symm
        _ = q.1 - q.2 := he
        _ = _ := congrArg₂ (· - ·) hfk hfl
    rw [Prod.ext_iff]
    rcases hpGap with hpGap | hpGap <;> rcases hqGap with hqGap | hqGap
    · have hpLe := Nat.fib_mono (show idx p.1 ≤ idx p.2 by omega)
      have hqLe := Nat.fib_mono (show idx q.1 ≤ idx q.2 by omega)
      have h := indices_eq_of_gap_sub_eq hi hk hpGap hqGap (by omega)
      exact ⟨hfi.trans (h.1 ▸ hfk.symm), hfj.trans (h.2 ▸ hfl.symm)⟩
    · have := Nat.fib_strictMonoOn hi hj (by omega : idx p.1 < idx p.2)
      have := Nat.fib_strictMonoOn hl hk (by omega : idx q.2 < idx q.1)
      omega
    · have := Nat.fib_strictMonoOn hj hi (by omega : idx p.2 < idx p.1)
      have := Nat.fib_strictMonoOn hk hl (by omega : idx q.1 < idx q.2)
      omega
    · have hpLe := Nat.fib_mono (show idx p.2 ≤ idx p.1 by omega)
      have hqLe := Nat.fib_mono (show idx q.2 ≤ idx q.1 by omega)
      have h := indices_eq_of_gap_sub_eq hj hl hpGap hqGap (by omega)
      exact ⟨hfi.trans (h.2 ▸ hfk.symm), hfj.trans (h.1 ▸ hfl.symm)⟩
  have hcard : G.card ≤ ((B ×ˢ B).image fun p => p.1 - p.2).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card (image_subset_image fun p hp => by
      obtain ⟨ha, hb, _⟩ := mem_offDiag.1 (mem_sdiff.1 hp).1
      exact mem_product.2 ⟨ha, hb⟩)
  have hbad := card_union_le C E
  rw [offDiag_card] at hsplit
  have h : B.card * B.card ≤ ((B ×ˢ B).image fun p => p.1 - p.2).card + 3 * B.card := by
    change G.card + (C ∪ E).card = _ at hsplit
    omega
  have hr : (B.card : ℝ) * B.card ≤
      (((B ×ˢ B).image fun p => p.1 - p.2).card : ℝ) + 3 * B.card := by exact_mod_cast h
  linarith only [hr]

end

end D5.S3.Combinatorics.ExtremalDensity.ChuFibonacciMoments
