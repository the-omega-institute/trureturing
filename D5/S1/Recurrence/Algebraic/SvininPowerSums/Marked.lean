/- GID: D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked
   generality: G
   mirror-B: D5/B/S1/Recurrence/Algebraic/SvininPowerSums/Marked
   mirror-E: none(waiver:symbolic-marked-subset-identity)
   anchors: []
   utility: none
   digest: A rank-preserving shift counts marked weak tuples and expands the ordered tuple generator. -/

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Marked weak tuples in Svinin's Conjecture 3.1

The shift uses zero-based positions in Lean. The power-sum argument is an integer
because entries near the end of a tuple can contribute negative exponents.
-/

open Finset
set_option autoImplicit false

open scoped BigOperators

namespace D5.S1.Recurrence.Algebraic.SvininPowerSums

/-- Weakly increasing, length-`j` tuples with entries in `[1,m]`. -/
def WeakTuples (m j : ℕ) := {f : Fin j → ↥(Icc 1 m) // Monotone f}

noncomputable instance (m j : ℕ) : Fintype (WeakTuples m j) := by
  unfold WeakTuples
  exact Fintype.ofFinite _

/-- The increasing shift at a zero-based position. -/
private def shifted {m j : ℕ} (tuple : WeakTuples m j) (i : Fin j) : ℕ :=
  (tuple.1 i).1 + i.val

private theorem shifted_strict {m j : ℕ} (tuple : WeakTuples m j) :
    StrictMono (shifted tuple) := by
  intro i t hit
  have hentry : (tuple.1 i).1 ≤ (tuple.1 t).1 := tuple.2 hit.le
  change i.val < t.val at hit
  unfold shifted
  omega

private theorem shifted_mem {m j : ℕ} (tuple : WeakTuples m j) (i : Fin j) :
    shifted tuple i ∈ Icc 1 (m + (j - 1)) := by
  have hentry := mem_Icc.mp (tuple.1 i).2
  have hi := i.isLt
  simp only [mem_Icc, shifted]
  omega

private theorem strict_gap {j : ℕ} {f : Fin j → ℕ} (hf : StrictMono f)
    (i : Fin j) (d : ℕ) (h : i.val + d < j) :
    f i + d ≤ f ⟨i.val + d, h⟩ := by
  induction d with
  | zero => exact Nat.le_of_eq (by simp)
  | succ d ih =>
    have hprev : i.val + d < j := by omega
    have hstep : f ⟨i.val + d, hprev⟩ < f ⟨i.val + (d + 1), h⟩ :=
      hf (show i.val + d < i.val + (d + 1) by omega)
    have := ih hprev
    omega

private theorem strict_sub_mono {j : ℕ} {f : Fin j → ℕ} (hf : StrictMono f) :
    Monotone (fun i => f i - i.val) := by
  intro i t hit
  change i.val ≤ t.val at hit
  obtain ⟨d, hd⟩ : ∃ d, i.val + d = t.val := ⟨t.val - i.val, by omega⟩
  have hgap := strict_gap hf i d (hd ▸ t.isLt)
  have heq : (⟨i.val + d, hd ▸ t.isLt⟩ : Fin j) = t := Fin.ext hd
  rw [heq] at hgap
  change f i - i.val ≤ f t - t.val
  omega

private theorem unshift_bounds {m j : ℕ} {f : Fin j → ℕ} (hf : StrictMono f)
    (hmem : ∀ i, f i ∈ Icc 1 (m + (j - 1))) (i : Fin j) :
    1 ≤ f i - i.val ∧ f i - i.val ≤ m := by
  have hj := i.isLt
  have hmono := strict_sub_mono hf
  have hlo := hmono (show (⟨0, by omega⟩ : Fin j) ≤ i from Nat.zero_le _)
  have hhi := hmono (show i ≤ (⟨j - 1, by omega⟩ : Fin j) from by
    change i.val ≤ j - 1
    omega)
  have hfirst := (mem_Icc.mp (hmem ⟨0, by omega⟩)).1
  have hlast := (mem_Icc.mp (hmem ⟨j - 1, by omega⟩)).2
  dsimp at hlo hhi
  omega

/-- The increasing shift and rank-wise subtraction are inverse bijections. -/
private noncomputable def weakTuplesEquivSubsets (m j : ℕ) :
    WeakTuples m j ≃ ↥((Icc 1 (m + (j - 1))).powersetCard j) where
  toFun tuple := ⟨univ.image (shifted tuple), mem_powersetCard.mpr
    ⟨by
      intro b hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact shifted_mem tuple i,
    by rw [card_image_of_injective _ (shifted_strict tuple).injective, card_univ, Fintype.card_fin]⟩⟩
  invFun s := by
    let f := s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2
    have hf : ∀ i, f i ∈ Icc 1 (m + (j - 1)) :=
      fun i => (mem_powersetCard.mp s.property).1 (orderEmbOfFin_mem _ _ i)
    exact ⟨fun i => ⟨f i - i.val, mem_Icc.mpr (unshift_bounds f.strictMono hf i)⟩,
      strict_sub_mono f.strictMono⟩
  left_inv tuple := by
    have horder : shifted tuple = (univ.image (shifted tuple)).orderEmbOfFin
        (by rw [card_image_of_injective _ (shifted_strict tuple).injective,
          card_univ, Fintype.card_fin]) :=
      orderEmbOfFin_unique _ (fun i => mem_image_of_mem _ (mem_univ i)) (shifted_strict tuple)
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change (univ.image (shifted tuple)).orderEmbOfFin _ i - i.val = (tuple.1 i).1
    rw [← congrFun horder i]
    simp [shifted]
  right_inv s := by
    apply Subtype.ext
    let f := s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2
    have hf : ∀ i, f i ∈ Icc 1 (m + (j - 1)) :=
      fun i => (mem_powersetCard.mp s.property).1 (orderEmbOfFin_mem _ _ i)
    have heq : (fun i => f i - i.val + i.val) = (f : Fin j → ℕ) := by
      funext i
      have := (unshift_bounds f.strictMono hf i).1
      omega
    change univ.image (fun i => f i - i.val + i.val) = s.val
    rw [heq, image_orderEmbOfFin_univ]

/-- The upper endpoint of the subset interval in Svinin's parameters. -/
def lastPoint (n j : ℕ) : ℕ := j * (n + 1) - 1

private theorem lastPoint_eq (n j : ℕ) : lastPoint n j = j * n + (j - 1) := by
  cases j with
  | zero => simp [lastPoint]
  | succ j => simp [lastPoint, Nat.mul_add, Nat.add_sub_assoc]

/-- The original weak carrier is equivalent to the `j`-subsets of `[1,j(n+1)-1]`. -/
private noncomputable def svininSubsetsEquiv (n j : ℕ) :
    WeakTuples (j * n) j ≃ ↥((Icc 1 (lastPoint n j)).powersetCard j) :=
  (weakTuplesEquivSubsets (j * n) j).trans
    {
      toFun := fun s => ⟨s.val, by simpa only [lastPoint_eq] using s.property⟩
      invFun := fun s => ⟨s.val, by simpa only [lastPoint_eq] using s.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The image subset consists of precisely the shifted tuple coordinates. -/
private theorem svininSubsetsEquiv_val {n j : ℕ} (tuple : WeakTuples (j * n) j) :
    (svininSubsetsEquiv n j tuple).val = univ.image (shifted tuple) := rfl

/-- The argument of the odd power on the original carrier. -/
def markedExponent {n j : ℕ} (p : WeakTuples (j * n) j × Fin j) : ℤ :=
  ((p.1.1 p.2).1 : ℤ) - (p.2.val : ℤ) * n

private theorem markedExponent_eq_shifted {n j : ℕ} (p : WeakTuples (j * n) j × Fin j) :
    markedExponent p = (shifted p.1 p.2 : ℤ) - (n + 1 : ℤ) * (p.2.val : ℤ) := by
  push_cast [markedExponent, shifted]
  ring

/-- The marked element and its zero-based rank in the shifted subset. -/
private def markedPosition {n j : ℕ} (p : WeakTuples (j * n) j × Fin j) :
    ↥(Icc 1 (lastPoint n j)) × Fin j :=
  (⟨shifted p.1 p.2, by simpa only [lastPoint_eq] using shifted_mem p.1 p.2⟩, p.2)

private theorem card_below_mark {n j : ℕ} (p : WeakTuples (j * n) j × Fin j) :
    ((svininSubsetsEquiv n j p.1).val.filter (· < shifted p.1 p.2)).card = p.2.val := by
  rw [svininSubsetsEquiv_val]
  have heq : (univ.image (shifted p.1)).filter (· < shifted p.1 p.2) =
      (Iio p.2).image (shifted p.1) := by
    ext x
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_Iio]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, (shifted_strict p.1).lt_iff_lt.mp hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, shifted_strict p.1 hi⟩
  rw [heq, card_image_of_injective _ (shifted_strict p.1).injective, Fin.card_Iio]

/-- Original marked tuples whose shifted mark has the given location and rank. -/
private abbrev MarkFiber (n j : ℕ) (b : ↥(Icc 1 (lastPoint n j))) (a : Fin j) :=
  {p : WeakTuples (j * n) j × Fin j // markedPosition p = (b, a)}

private def SubsetFiber (L j b a : ℕ) :=
  {s : ↥((Icc 1 L).powersetCard j) // b ∈ s.val ∧ (s.val.filter (· < b)).card = a}

private noncomputable def markFiberEquivSubsetFiber (n j : ℕ)
    (b : ↥(Icc 1 (lastPoint n j))) (a : Fin j) :
    MarkFiber n j b a ≃ SubsetFiber (lastPoint n j) j b.val a.val := by
  let e := svininSubsetsEquiv n j
  let f (p : MarkFiber n j b a) : SubsetFiber (lastPoint n j) j b.val a.val := by
    have hb : shifted p.val.1 p.val.2 = b.val := congrArg (fun t => t.1.val) p.property
    have ha : p.val.2 = a := congrArg Prod.snd p.property
    refine ⟨e p.val.1, ?_, ?_⟩
    · rw [svininSubsetsEquiv_val, ← hb]
      exact mem_image_of_mem _ (mem_univ _)
    · rw [← hb, card_below_mark, ha]
  apply Equiv.ofBijective f
  constructor
  · intro p q hpq
    apply Subtype.ext
    exact Prod.ext (e.injective (congrArg Subtype.val hpq))
      ((congrArg Prod.snd p.property).trans (congrArg Prod.snd q.property).symm)
  · intro s
    let tuple := e.symm s.val
    have hset : (e tuple).val = s.val.val := congrArg Subtype.val (e.apply_symm_apply s.val)
    have hmem : b.val ∈ univ.image (shifted tuple) := by
      rw [← svininSubsetsEquiv_val, hset]
      exact s.property.1
    obtain ⟨i, _, hi⟩ := mem_image.mp hmem
    have hrank := card_below_mark (tuple, i)
    change ((e tuple).val.filter (· < shifted tuple i)).card = i.val at hrank
    rw [hset, hi, s.property.2] at hrank
    have ha : i = a := Fin.ext hrank.symm
    refine ⟨⟨(tuple, i), Prod.ext (Subtype.ext hi) ha⟩, ?_⟩
    exact Subtype.ext (e.apply_symm_apply s.val)

private theorem split_subset {s : Finset ℕ} {b : ℕ} (hb : b ∈ s) :
    insert b (s.filter (· < b) ∪ s.filter (b < ·)) = s := by
  ext x
  simp only [mem_insert, mem_union, mem_filter]
  constructor
  · rintro (rfl | h | h)
    · exact hb
    · exact h.1
    · exact h.1
  · intro hx
    rcases lt_trichotomy x b with h | rfl | h
    · exact Or.inr (Or.inl ⟨hx, h⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hx, h⟩)

private theorem card_insert_split {lower upper : Finset ℕ} {b : ℕ}
    (hl : ∀ x ∈ lower, x < b) (hu : ∀ x ∈ upper, b < x) :
    (insert b (lower ∪ upper)).card = lower.card + upper.card + 1 := by
  have hd : Disjoint lower upper := disjoint_left.mpr fun x hx hy =>
    (not_lt_of_ge (hl x hx).le) (hu x hy)
  have hb : b ∉ lower ∪ upper := by
    simp only [mem_union, not_or]
    exact ⟨fun h => (lt_irrefl _) (hl b h), fun h => (lt_irrefl _) (hu b h)⟩
  rw [card_insert_of_notMem hb, card_union_of_disjoint hd]

private noncomputable def subsetFiberEquiv (L j : ℕ) (b : ↥(Icc 1 L)) (a : Fin j) :
    SubsetFiber L j b.val a.val ≃
      ↥((Ico 1 b.val).powersetCard a.val) ×
      ↥((Ioc b.val L).powersetCard (j - 1 - a.val)) := by
  classical
  let f (s : SubsetFiber L j b.val a.val) :
      ↥((Ico 1 b.val).powersetCard a.val) ×
      ↥((Ioc b.val L).powersetCard (j - 1 - a.val)) := by
    let lower := s.val.val.filter (· < b.val)
    let upper := s.val.val.filter (b.val < ·)
    have hl : lower ⊆ Ico 1 b.val := by
      intro x hx
      obtain ⟨hs, hlt⟩ := mem_filter.mp hx
      exact mem_Ico.mpr ⟨(mem_Icc.mp ((mem_powersetCard.mp s.val.property).1 hs)).1, hlt⟩
    have hu : upper ⊆ Ioc b.val L := by
      intro x hx
      obtain ⟨hs, hlt⟩ := mem_filter.mp hx
      exact mem_Ioc.mpr ⟨hlt, (mem_Icc.mp ((mem_powersetCard.mp s.val.property).1 hs)).2⟩
    have hc := card_insert_split (lower := lower) (upper := upper) (b := b.val)
      (fun x hx => (mem_filter.mp hx).2) (fun x hx => (mem_filter.mp hx).2)
    dsimp [lower, upper] at hc
    rw [split_subset s.property.1, (mem_powersetCard.mp s.val.property).2, s.property.2] at hc
    exact (⟨lower, mem_powersetCard.mpr ⟨hl, s.property.2⟩⟩,
      ⟨upper, mem_powersetCard.mpr ⟨hu, by dsimp [upper]; omega⟩⟩)
  apply Equiv.ofBijective f
  constructor
  · intro s t h
    have hl := congrArg (fun p => p.1.val) h
    have hu := congrArg (fun p => p.2.val) h
    change s.val.val.filter (· < b.val) = t.val.val.filter (· < b.val) at hl
    change s.val.val.filter (b.val < ·) = t.val.val.filter (b.val < ·) at hu
    apply Subtype.ext
    apply Subtype.ext
    rw [← split_subset s.property.1, ← split_subset t.property.1, hl, hu]
  · rintro ⟨lower, upper⟩
    let s := insert b.val (lower.val ∪ upper.val)
    have hl := (mem_powersetCard.mp lower.property).1
    have hu := (mem_powersetCard.mp upper.property).1
    have hlt (x) (hx : x ∈ lower.val) := (mem_Ico.mp (hl hx)).2
    have hgt (x) (hx : x ∈ upper.val) := (mem_Ioc.mp (hu hx)).1
    have hbounds := mem_Icc.mp b.property
    have hs : s ⊆ Icc 1 L := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact b.property
      · rcases mem_union.mp hx with hx | hx
        · exact mem_Icc.mpr ⟨(mem_Ico.mp (hl hx)).1, (hlt x hx).le.trans hbounds.2⟩
        · exact mem_Icc.mpr ⟨hbounds.1.trans (hgt x hx).le, (mem_Ioc.mp (hu hx)).2⟩
    have ha := a.isLt
    have hc : s.card = j := by
      rw [card_insert_split hlt hgt, (mem_powersetCard.mp lower.property).2,
        (mem_powersetCard.mp upper.property).2]
      omega
    have heql : s.filter (· < b.val) = lower.val := by
      ext x
      simp only [s, mem_filter, mem_insert, mem_union]
      constructor
      · rintro ⟨rfl | hx | hx, h⟩
        · exact ((lt_irrefl _) h).elim
        · exact hx
        · exact ((not_lt_of_ge (hgt x hx).le) h).elim
      · exact fun hx => ⟨Or.inr (Or.inl hx), hlt x hx⟩
    have hequ : s.filter (b.val < ·) = upper.val := by
      ext x
      simp only [s, mem_filter, mem_insert, mem_union]
      constructor
      · rintro ⟨rfl | hx | hx, h⟩
        · exact ((lt_irrefl _) h).elim
        · exact ((not_lt_of_ge (hlt x hx).le) h).elim
        · exact hx
      · exact fun hx => ⟨Or.inr (Or.inr hx), hgt x hx⟩
    have hb : b.val ∈ s := mem_insert_self _ _
    refine ⟨⟨⟨s, mem_powersetCard.mpr ⟨hs, hc⟩⟩, hb, ?_⟩, ?_⟩
    · rw [heql, (mem_powersetCard.mp lower.property).2]
    · exact Prod.ext (Subtype.ext heql) (Subtype.ext hequ)

/-- Choose the points on each side independently, with the marked point forced. -/
private noncomputable def markFiberEquiv (n j : ℕ) (b : ↥(Icc 1 (lastPoint n j))) (a : Fin j) :
    MarkFiber n j b a ≃ ↥((Ico 1 b.val).powersetCard a.val) ×
      ↥((Ioc b.val (lastPoint n j)).powersetCard (j - 1 - a.val)) :=
  (markFiberEquivSubsetFiber n j b a).trans (subsetFiberEquiv (lastPoint n j) j b a)

/-- Exact multiplicity of a mark at `b` with `a` selected points strictly below it. -/
private theorem card_markFiber (n j : ℕ) (b : ↥(Icc 1 (lastPoint n j))) (a : Fin j) :
    Fintype.card (MarkFiber n j b a) =
      (b.val - 1).choose a.val * (lastPoint n j - b.val).choose (j - 1 - a.val) := by
  rw [Fintype.card_congr (markFiberEquiv n j b a), Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe, card_powersetCard, card_powersetCard,
    Nat.card_Ico, Nat.card_Ioc]

section Generators

open Polynomial
open LaurentPolynomial (T)

/-- The Laurent polynomial of the original marked weak tuples. -/
noncomputable def markedLaurent (n j : ℕ) : LaurentPolynomial ℤ :=
  ∑ p : WeakTuples (j * n) j × Fin j, T (markedExponent p)

/-- Multiplicity expansion, with the signed exponent kept in the Laurent ring. -/
theorem markedLaurent_eq_sum (n j : ℕ) :
    markedLaurent n j =
      ∑ b : ↥(Icc 1 (lastPoint n j)), ∑ a : Fin j,
        (((b.val - 1).choose a.val * (lastPoint n j - b.val).choose (j - 1 - a.val) : ℕ) :
          LaurentPolynomial ℤ) *
        T ((b.val : ℤ) - (n + 1 : ℤ) * (a.val : ℤ)) := by
  classical
  rw [markedLaurent, ← Fintype.sum_fiberwise (@markedPosition n j)
    (fun p => (T (markedExponent p) : LaurentPolynomial ℤ)), Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  change (∑ p : MarkFiber n j b a, (T (markedExponent p.val) : LaurentPolynomial ℤ)) = _
  calc
    _ = ∑ _p : MarkFiber n j b a, (T ((b.val : ℤ) - (n + 1 : ℤ) * a.val) :
        LaurentPolynomial ℤ) := by
      refine sum_congr rfl fun p _ => ?_
      have hb : shifted p.val.1 p.val.2 = b.val := congrArg (fun t => t.1.val) p.property
      have ha : p.val.2 = a := congrArg Prod.snd p.property
      rw [markedExponent_eq_shifted, hb, ha]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, card_markFiber]

end Generators

section OrderedTuples

open Polynomial

/-- An ordered `r`-tuple of entries in `[1,n]`, encoded by zero-based digits. -/
private abbrev OrderedTuples (n r : ℕ) := Fin r → Fin n

/-- Translation between zero-based digits and the literal interval of original entries. -/
def orderedEntryEquiv (n : ℕ) : Fin n ≃ ↥(Icc 1 n) where
  toFun d := ⟨d.val + 1, mem_Icc.mpr ⟨by omega, d.isLt⟩⟩
  invFun d := ⟨d.val - 1, by have := mem_Icc.mp d.property; omega⟩
  left_inv d := Fin.ext (by simp)
  right_inv d := Subtype.ext (by
    have := (mem_Icc.mp d.property).1
    change d.val - 1 + 1 = d.val
    omega)

/-- Offset of the sum of entries from the smallest sum `r`. -/
private def orderedOffset {n r : ℕ} (tuple : OrderedTuples n r) : ℕ :=
  ∑ i, (tuple i).val

/-- Sum of the actual entries, with each digit translated up by one. -/
private def orderedTotal {n r : ℕ} (tuple : OrderedTuples n r) : ℕ :=
  ∑ i, ((tuple i).val + 1)

private theorem orderedTotal_eq {n r : ℕ} (tuple : OrderedTuples n r) :
    orderedTotal tuple = r + orderedOffset tuple := by
  rw [orderedTotal, orderedOffset, sum_add_distrib]
  simp [Nat.add_comm]

private theorem orderedOffset_le {n r : ℕ} (tuple : OrderedTuples n r) :
    orderedOffset tuple ≤ r * (n - 1) := calc
  _ ≤ ∑ _i : Fin r, (n - 1) := sum_le_sum fun i _ => by have := (tuple i).isLt; omega
  _ = _ := by simp

/-- The single-entry polynomial from Svinin's (2.1). -/
noncomputable def orderedGenerator (n : ℕ) : Polynomial ℕ :=
  ∑ d : Fin n, X ^ (d.val + 1)

/-- The natural count of ordered tuples with total `r + q`. -/
def orderedCoefficient (n r q : ℕ) : ℕ :=
  (univ.filter (fun tuple : OrderedTuples n r => orderedOffset tuple = q)).card

/-- Ordered tuples give the full monomial expansion of the polynomial power. -/
private theorem orderedGenerator_pow (n r : ℕ) :
    orderedGenerator n ^ r = ∑ tuple : OrderedTuples n r, X ^ orderedTotal tuple := by
  change (∑ d : Fin n, (X : Polynomial ℕ) ^ (d.val + 1)) ^ r = _
  rw [← show (∏ _i : Fin r, ∑ d : Fin n, (X : Polynomial ℕ) ^ (d.val + 1)) =
    (∑ d : Fin n, (X : Polynomial ℕ) ^ (d.val + 1)) ^ r by simp,
    Fintype.prod_sum]
  exact sum_congr rfl fun tuple _ => prod_pow_eq_pow_sum _ _ _

/-- The coefficient `C_{r,q}(n)` of (2.1) is the ordered tuple count. -/
theorem coeff_orderedGenerator_pow (n r q : ℕ) :
    (orderedGenerator n ^ r).coeff (r + q) = orderedCoefficient n r q := by
  rw [orderedGenerator_pow, Polynomial.finsetSum_coeff, orderedCoefficient, card_filter]
  refine sum_congr rfl fun tuple _ => ?_
  rw [coeff_X_pow, orderedTotal_eq]
  simp only [Nat.add_left_cancel_iff, eq_comm]

/-- Equation (2.1) with the full finite range and the original degree shift. -/
theorem orderedGenerator_pow_eq_sum_coefficients (n r : ℕ) :
    orderedGenerator n ^ r =
      ∑ q ∈ range (r * (n - 1) + 1), (orderedCoefficient n r q : Polynomial ℕ) * X ^ (r + q) := by
  classical
  rw [orderedGenerator_pow, ← sum_fiberwise_of_maps_to
    (g := @orderedOffset n r) (t := range (r * (n - 1) + 1))
    (fun tuple _ => mem_range.mpr (Nat.lt_succ_of_le (orderedOffset_le tuple)))]
  refine sum_congr rfl fun q _ => ?_
  rw [orderedCoefficient, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun tuple ht => ?_
  rw [orderedTotal_eq, (mem_filter.mp ht).2]

end OrderedTuples

end D5.S1.Recurrence.Algebraic.SvininPowerSums
