/- GID: D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciSharpness
   generality: I
   mirror-B: D5/B/S3/Combinatorics/ExtremalDensity/ChuFibonacciSharpness
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Analysis.SpecificLimits.Basic, mathlib/module/Mathlib.Tactic.FieldSimp, mathlib/module/Mathlib.Tactic.LinearCombination, mathlib/module/Mathlib.Topology.Order.IntermediateValue, mathlib/module/Mathlib.Topology.Order.LiminfLimsup]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciSharpness.claim; result=D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciSharpness.result; claim=D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciSharpness.claim
   digest: A uniform Fibonacci difference bound refutes the proposed sharpness equality. -/

import D5.S3.Combinatorics.ExtremalDensity.ChuFibonacciMoments
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup

namespace D5.S3.Combinatorics.ExtremalDensity.ChuFibonacciSharpness

open D5.S3.Combinatorics.ExtremalDensity.ChuFibonacciMoments

section

open Finset
open scoped BigOperators Classical

/-- Integer difference set, with distinct differences counted once. -/
private def diffSet (A : Finset ℤ) : Finset ℤ :=
  (A ×ˢ A).image fun p => p.1 - p.2

/-- Integer sumset, with distinct sums counted once. -/
private def sumSet (A : Finset ℤ) : Finset ℤ :=
  (A ×ˢ A).image fun p => p.1 + p.2

/-- More sums than differences. -/
private def MSTD (A : Finset ℤ) : Prop := (diffSet A).card < (sumSet A).card

/-- The positive Fibonacci part and its complement in A. -/
private noncomputable def fibPart (A : Finset ℤ) : Finset ℤ := A.filter PositiveFib

private theorem fibPart_subset (A : Finset ℤ) : fibPart A ⊆ A := filter_subset _ _

private def increasingPairs (W : Finset ℤ) : Finset (ℤ × ℤ) :=
  W.offDiag.filter fun p => p.1 < p.2

private theorem second_order_union (W : Finset ℤ) (T : ℤ → Finset ℤ) :
    (∑ x ∈ W, ((T x).card : ℝ)) -
      (∑ p ∈ increasingPairs W, ((T p.1 ∩ T p.2).card : ℝ)) ≤
        ((W.biUnion T).card : ℝ) := by
  classical
  induction W using Finset.induction_on_max with
  | empty => simp [increasingPairs]
  | insert a W hmax ih =>
    have ha : a ∉ W := fun h => (lt_irrefl a) (hmax a h)
    let row : Finset (ℤ × ℤ) := W.image (fun x => (x, a))
    have hRow : increasingPairs (insert a W) = increasingPairs W ∪ row := by
      ext p
      simp only [increasingPairs, mem_union, mem_filter, mem_offDiag, mem_insert, row,
        mem_image]
      constructor
      · rintro ⟨⟨h₁, h₂, hne⟩, hlt⟩
        rcases h₁ with h₁ | h₁
        · rcases h₂ with h₂ | h₂
          · exact (hne (h₁.trans h₂.symm)).elim
          · exact ((not_lt_of_ge (le_of_lt (hmax _ h₂))) (h₁ ▸ hlt)).elim
        · rcases h₂ with h₂ | h₂
          · exact Or.inr ⟨p.1, h₁, Prod.ext rfl h₂.symm⟩
          · exact Or.inl ⟨⟨h₁, h₂, hne⟩, hlt⟩
      · rintro (⟨⟨h₁, h₂, hne⟩, hlt⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨⟨Or.inr h₁, Or.inr h₂, hne⟩, hlt⟩
        · exact ⟨⟨Or.inr hx, Or.inl rfl, (hmax x hx).ne⟩, hmax x hx⟩
    have hdisj : Disjoint (increasingPairs W) row := by
      rw [disjoint_left]
      intro p hp hrow
      obtain ⟨x, _, hxp⟩ := mem_image.1 hrow
      have h₂ := (mem_offDiag.1 (mem_filter.1 hp).1).2.1
      have he : a = p.2 := congrArg Prod.snd hxp
      rw [← he] at h₂
      exact ha h₂
    have hsum : (∑ p ∈ row, ((T p.1 ∩ T p.2).card : ℝ)) =
        ∑ x ∈ W, ((T x ∩ T a).card : ℝ) := by
      exact sum_image (fun x _ y _ h => congrArg Prod.fst h)
    have hinter : (W.biUnion T ∩ T a).card ≤ ∑ x ∈ W, (T x ∩ T a).card := by
      have he : W.biUnion T ∩ T a = W.biUnion (fun x => T x ∩ T a) := by
        ext z
        simp only [mem_inter, mem_biUnion]
        constructor
        · rintro ⟨⟨x, hx, hz⟩, ha⟩
          exact ⟨x, hx, hz, ha⟩
        · rintro ⟨x, hx, hz, ha⟩
          exact ⟨⟨x, hx, hz⟩, ha⟩
      rw [he]
      exact card_biUnion_le
    have hinterR : ((W.biUnion T ∩ T a).card : ℝ) ≤
        ∑ x ∈ W, ((T x ∩ T a).card : ℝ) := by exact_mod_cast hinter
    have hunion : ((T a ∪ W.biUnion T).card : ℝ) +
        ((W.biUnion T ∩ T a).card : ℝ) =
          (T a).card + (W.biUnion T).card := by
      rw [inter_comm]
      exact_mod_cast card_union_add_card_inter (T a) (W.biUnion T)
    rw [sum_insert ha, hRow, sum_union hdisj, hsum, biUnion_insert]
    linarith only [ih, hinterR, hunion]

private theorem sumSet_upper (A : Finset ℤ) :
    ((sumSet A).card : ℝ) ≤ (A.card : ℝ) * ((A.card : ℝ) + 1) / 2 := by
  classical
  let P := (A ×ˢ A).filter fun p => p.1 < p.2
  have hP : P.card = A.card.choose 2 := card_product_filter_lt
  have hsurj : Set.SurjOn (fun p : ℤ × ℤ => p.1 + p.2) (↑(P ∪ A.diag : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) (sumSet A) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    obtain ⟨h₁, h₂⟩ := mem_product.1 hp
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact ⟨p, mem_union_left _ (mem_filter.2 ⟨hp, h⟩), rfl⟩
    · exact ⟨p, mem_union_right _ (mem_diag.2 ⟨h₁, h⟩), rfl⟩
    · exact ⟨p.swap, mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨h₂, h₁⟩, h⟩),
        add_comm _ _⟩
  have hb := (card_le_card_of_surjOn _ hsurj).trans (card_union_le P A.diag)
  rw [hP, diag_card] at hb
  have hChoose : A.card.choose 2 * 2 ≤ A.card * (A.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_le_self _ _
  have hNat : 2 * (sumSet A).card ≤ A.card * A.card + A.card := by
    have hmul : A.card * (A.card - 1) = A.card * A.card - A.card := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    calc
      _ ≤ 2 * (A.card.choose 2 + A.card) := Nat.mul_le_mul_left 2 hb
      _ = A.card.choose 2 * 2 + 2 * A.card := by ring
      _ ≤ A.card * (A.card - 1) + 2 * A.card := Nat.add_le_add_right hChoose _
      _ = A.card * A.card + A.card := by
        rw [hmul, two_mul, ← add_assoc, Nat.sub_add_cancel (Nat.le_mul_self _)]
  have hReal : (2 : ℝ) * (sumSet A).card ≤ (A.card : ℝ) * A.card + A.card := by
    exact_mod_cast hNat
  nlinarith only [hReal]

/-- The finite Appendix B estimate after combining pure and mixed differences. -/
private theorem difference_lower (A : Finset ℤ) :
    let m : ℝ := (fibPart A).card
    let r : ℝ := (A \ fibPart A).card
    m ^ 2 + r * m - r * (r - 1) / 2 - 28 * m - 56 * r - Real.sqrt (8 * r ^ 3) / 2
      ≤ (diffSet A).card := by
  classical
  let B := fibPart A
  let W := A \ B
  have hB (b : ℤ) (hb : b ∈ B) : PositiveFib b := (mem_filter.1 hb).2
  have hW (w : ℤ) (hw : w ∈ W) : ¬PositiveFib w := by
    intro h
    exact (mem_sdiff.1 hw).2 (mem_filter.2 ⟨(mem_sdiff.1 hw).1, h⟩)
  let U := W.biUnion (freshDiff B)
  have hdisj : Disjoint U (diffSet B) := by
    rw [disjoint_left]
    intro d hd hD
    obtain ⟨x, _, hT⟩ := mem_biUnion.1 hd
    exact (mem_sdiff.1 hT).2 hD
  have hsub : U ∪ diffSet B ⊆ diffSet A := by
    intro d hd
    rcases mem_union.1 hd with hd | hd
    · obtain ⟨x, hx, hT⟩ := mem_biUnion.1 hd
      obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_sdiff.1 hT).1
      exact mem_image.2 ⟨(x, b), mem_product.2 ⟨(mem_sdiff.1 hx).1, fibPart_subset A hb⟩, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
      obtain ⟨h₁, h₂⟩ := mem_product.1 hp
      exact mem_image.2 ⟨p, mem_product.2 ⟨fibPart_subset A h₁, fibPart_subset A h₂⟩, rfl⟩
  have hcard : ((U.card : ℝ) + (diffSet B).card) ≤ (diffSet A).card := by
    exact_mod_cast (show U.card + (diffSet B).card ≤ (diffSet A).card by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_card hsub)
  have h₁ := first_moment B W hB hW
  have h₂ := increasing_overlap_le B W hB
  have h₃ := second_order_union W (freshDiff B)
  have h₄ := pure_difference_lower B hB
  change _ ≤ ((diffSet B).card : ℝ) at h₄
  change (∑ x ∈ W, ((freshDiff B x).card : ℝ)) -
    (∑ p ∈ W.offDiag.filter (fun p => p.1 < p.2),
      ((freshDiff B p.1 ∩ freshDiff B p.2).card : ℝ)) ≤ (U.card : ℝ) at h₃
  change (B.card : ℝ) ^ 2 + (W.card : ℝ) * B.card -
    (W.card : ℝ) * ((W.card : ℝ) - 1) / 2 - 28 * B.card - 56 * W.card -
    Real.sqrt (8 * (W.card : ℝ) ^ 3) / 2 ≤ (diffSet A).card
  linarith only [h₁, h₂, h₃, h₄, hcard]

/-- The normalized finite MSTD estimate in terms of the wildcard fraction r/k.
The error has order k⁻¹/² and includes the contribution of the linear counting terms. -/
private theorem finite_mstd (A : Finset ℤ) (hA : A.Nonempty) (hM : MSTD A) :
    let k : ℝ := A.card
    let r : ℝ := (A \ fibPart A).card
    2 < (1 + r / k) ^ 2 + 113 / k + 4 / Real.sqrt k := by
  classical
  let k : ℝ := A.card
  let m : ℝ := (fibPart A).card
  let r : ℝ := (A \ fibPart A).card
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast hA.card_pos
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hpart : r + m = k := by
    dsimp [r, m, k]
    exact_mod_cast card_sdiff_add_card_eq_card (fibPart_subset A)
  have hrk : r ≤ k := by linarith only [hm, hpart]
  have hSqrt : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have hsquare := Real.sq_sqrt hk.le
  have hsqrt_le : Real.sqrt (8 * r ^ 3) ≤ 4 * k * Real.sqrt k := by
    have hR : 0 ≤ 4 * k * Real.sqrt k := by positivity
    apply (Real.sqrt_le_iff).2
    refine ⟨hR, ?_⟩
    calc
      8 * r ^ 3 ≤ 8 * k ^ 3 := by gcongr
      _ ≤ 16 * k ^ 3 := by
        gcongr
        norm_num
      _ = (4 * k * Real.sqrt k) ^ 2 := by
        linear_combination -16 * k ^ 2 * hsquare
  have hD := difference_lower A
  change m ^ 2 + r * m - r * (r - 1) / 2 - 28 * m - 56 * r -
    Real.sqrt (8 * r ^ 3) / 2 ≤ ((diffSet A).card : ℝ) at hD
  have hsum := sumSet_upper A
  change ((sumSet A).card : ℝ) ≤ k * (k + 1) / 2 at hsum
  have hdiff : ((diffSet A).card : ℝ) < (sumSet A).card := by
    unfold MSTD at hM
    exact_mod_cast hM
  have hkey : 2 * k ^ 2 < (k + r) ^ 2 + 113 * k + 4 * k * Real.sqrt k := by
    have hprod : k * m = m ^ 2 + r * m := by rw [← hpart]; ring
    have hlinear : 28 * m + 56 * r ≤ 56 * k := by linarith only [hm, hpart]
    nlinarith only [hD, hsum, hdiff, hsqrt_le, hprod, hlinear, hr, hpart,
      congrArg (k * ·) hpart]
  change 2 < (1 + r / k) ^ 2 + 113 / k + 4 / Real.sqrt k
  have he : ((1 + r / k) ^ 2 + 113 / k + 4 / Real.sqrt k) * k ^ 2 =
      (k + r) ^ 2 + 113 * k + 4 * k * Real.sqrt k := by
    have he₁ : (1 + r / k) ^ 2 * k ^ 2 = (k + r) ^ 2 := by
      field_simp [hk.ne']
    have he₂ : 113 / k * k ^ 2 = 113 * k := by
      field_simp [hk.ne']
    have he₃ : 4 / Real.sqrt k * k ^ 2 = 4 * k * Real.sqrt k := by
      rw [div_mul_eq_mul_div, div_eq_iff hSqrt.ne']
      linear_combination -4 * k * hsquare
    rw [add_mul, add_mul, he₁, he₂, he₃]
  exact lt_of_mul_lt_mul_right (by rw [he]; exact hkey) (by positivity : 0 ≤ k ^ 2)

end

section

open Finset Filter
open scoped Classical Topology

/-- Chu's Fibonacci set includes zero and counts each value once. -/
private def Fibonacci (z : ℤ) : Prop := z = 0 ∨ PositiveFib z

private noncomputable def outsideFib (A : Finset ℤ) : Finset ℤ :=
  A.filter fun z => ¬Fibonacci z

private noncomputable def outsideFraction (A : Finset ℤ) : ℝ :=
  (outsideFib A).card / (A.card : ℝ)

/-- The exact sequence domain in Question 3.3. -/
private def Admissible (A : ℕ → Finset ℤ) : Prop :=
  (∀ n, (A n).Nonempty ∧ MSTD (A n)) ∧ Tendsto (fun n => (A n).card) atTop atTop

private noncomputable def beta : ℝ :=
  ⨅ A : {A : ℕ → Finset ℤ // Admissible A}, liminf (fun n => outsideFraction (A.val n)) atTop

private theorem outsideFraction_bounds (A : Finset ℤ) : outsideFraction A ∈ Set.Icc (0 : ℝ) 1 := by
  unfold outsideFraction
  have hsub : (outsideFib A).card ≤ A.card := card_filter_le _ _
  constructor
  · positivity
  · by_cases hA : A.card = 0
    · simp [hA]
    · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hA)).2
      simpa using (show ((outsideFib A).card : ℝ) ≤ A.card by exact_mod_cast hsub)

/-- Zero is the only positive-Fibonacci wildcard that can still belong to the full Fibonacci set. -/
private theorem zero_correction (A : Finset ℤ) :
    (A \ fibPart A).card = (outsideFib A).card + if 0 ∈ A then 1 else 0 := by
  classical
  have hzero : ¬ PositiveFib 0 := by
    rintro ⟨n, hn, hnzero⟩
    have hpos : (0 : ℤ) < (Nat.fib n : ℤ) := by
      exact_mod_cast Nat.fib_pos.2 (by omega : 0 < n)
    rw [← hnzero] at hpos
    exact (lt_irrefl 0) hpos
  have he : A \ fibPart A =
      outsideFib A ∪ (A ∩ ({0} : Finset ℤ)) := by
    ext z
    simp only [fibPart, outsideFib, mem_filter, mem_union, mem_inter,
      mem_singleton, Fibonacci, not_or]
    by_cases hz : z = 0
    · subst z
      simp [hzero]
    · simp [hz]
      tauto
  rw [he, card_union_of_disjoint]
  · by_cases h : (0 : ℤ) ∈ A <;> simp [h]
  · rw [disjoint_left]
    intro z hz hi
    exact (mem_filter.1 hz).2 (Or.inl (mem_singleton.1 (mem_inter.1 hi).2))

private def seed : Finset ℤ := {0, 2, 3, 4, 7, 11, 12, 14}

private def digitStep (D S : Finset ℤ) : Finset ℤ :=
  (D ×ˢ S).image fun p => p.1 + 29 * p.2

private def digitProduct (D : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | n + 1 => digitStep D (digitProduct D n)

private theorem card_digitStep (D S : Finset ℤ)
    (hD : ∀ a ∈ D, ∀ b ∈ D, a - b ≤ 28) :
    (digitStep D S).card = D.card * S.card := by
  unfold digitStep
  rw [card_image_of_injOn, card_product]
  intro a ha b hb he
  obtain ⟨haD, _⟩ := mem_product.1 ha
  obtain ⟨hbD, _⟩ := mem_product.1 hb
  have h₁ := hD _ haD _ hbD
  have h₂ := hD _ hbD _ haD
  change a.1 + 29 * a.2 = b.1 + 29 * b.2 at he
  exact Prod.ext (by omega) (by omega)

private theorem card_digitProduct (D : Finset ℤ)
    (hD : ∀ a ∈ D, ∀ b ∈ D, a - b ≤ 28) (n : ℕ) :
    (digitProduct D n).card = D.card ^ n := by
  induction n with
  | zero => simp [digitProduct]
  | succ n ih => rw [digitProduct, card_digitStep D _ hD, ih, pow_succ, Nat.mul_comm]

private theorem sumSet_digitStep (D S : Finset ℤ) :
    sumSet (digitStep D S) = digitStep (sumSet D) (sumSet S) := by
  ext z
  constructor
  · intro hz
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    obtain ⟨ha, hb⟩ := mem_product.1 hp
    obtain ⟨a, ha, hea⟩ := mem_image.1 ha
    obtain ⟨b, hb, heb⟩ := mem_image.1 hb
    obtain ⟨haD, haS⟩ := mem_product.1 ha
    obtain ⟨hbD, hbS⟩ := mem_product.1 hb
    refine mem_image.2 ⟨(a.1 + b.1, a.2 + b.2), mem_product.2
      ⟨mem_image.2 ⟨(a.1, b.1), mem_product.2 ⟨haD, hbD⟩, rfl⟩,
        mem_image.2 ⟨(a.2, b.2), mem_product.2 ⟨haS, hbS⟩, rfl⟩⟩, ?_⟩
    change a.1 + b.1 + 29 * (a.2 + b.2) = p.1 + p.2
    omega
  · intro hz
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    obtain ⟨ha, hb⟩ := mem_product.1 hp
    obtain ⟨a, ha, hea⟩ := mem_image.1 ha
    obtain ⟨b, hb, heb⟩ := mem_image.1 hb
    obtain ⟨ha₁, ha₂⟩ := mem_product.1 ha
    obtain ⟨hb₁, hb₂⟩ := mem_product.1 hb
    refine mem_image.2 ⟨(a.1 + 29 * b.1, a.2 + 29 * b.2), mem_product.2
      ⟨mem_image.2 ⟨(a.1, b.1), mem_product.2 ⟨ha₁, hb₁⟩, rfl⟩,
        mem_image.2 ⟨(a.2, b.2), mem_product.2 ⟨ha₂, hb₂⟩, rfl⟩⟩, ?_⟩
    change a.1 + 29 * b.1 + (a.2 + 29 * b.2) = p.1 + 29 * p.2
    omega

private theorem diffSet_digitStep (D S : Finset ℤ) :
    diffSet (digitStep D S) = digitStep (diffSet D) (diffSet S) := by
  ext z
  constructor
  · intro hz
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    obtain ⟨ha, hb⟩ := mem_product.1 hp
    obtain ⟨a, ha, hea⟩ := mem_image.1 ha
    obtain ⟨b, hb, heb⟩ := mem_image.1 hb
    obtain ⟨haD, haS⟩ := mem_product.1 ha
    obtain ⟨hbD, hbS⟩ := mem_product.1 hb
    refine mem_image.2 ⟨(a.1 - b.1, a.2 - b.2), mem_product.2
      ⟨mem_image.2 ⟨(a.1, b.1), mem_product.2 ⟨haD, hbD⟩, rfl⟩,
        mem_image.2 ⟨(a.2, b.2), mem_product.2 ⟨haS, hbS⟩, rfl⟩⟩, ?_⟩
    change a.1 - b.1 + 29 * (a.2 - b.2) = p.1 - p.2
    omega
  · intro hz
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    obtain ⟨ha, hb⟩ := mem_product.1 hp
    obtain ⟨a, ha, hea⟩ := mem_image.1 ha
    obtain ⟨b, hb, heb⟩ := mem_image.1 hb
    obtain ⟨ha₁, ha₂⟩ := mem_product.1 ha
    obtain ⟨hb₁, hb₂⟩ := mem_product.1 hb
    refine mem_image.2 ⟨(a.1 + 29 * b.1, a.2 + 29 * b.2), mem_product.2
      ⟨mem_image.2 ⟨(a.1, b.1), mem_product.2 ⟨ha₁, hb₁⟩, rfl⟩,
        mem_image.2 ⟨(a.2, b.2), mem_product.2 ⟨ha₂, hb₂⟩, rfl⟩⟩, ?_⟩
    change a.1 + 29 * b.1 - (a.2 + 29 * b.2) = p.1 + 29 * p.2
    omega

private theorem digitProduct_sum (D : Finset ℤ) (n : ℕ) :
    sumSet (digitProduct D n) = digitProduct (sumSet D) n := by
  induction n with
  | zero => simp [digitProduct, sumSet]
  | succ n ih => rw [digitProduct, digitProduct, sumSet_digitStep, ih]

private theorem digitProduct_diff (D : Finset ℤ) (n : ℕ) :
    diffSet (digitProduct D n) = digitProduct (diffSet D) n := by
  induction n with
  | zero => simp [digitProduct, diffSet]
  | succ n ih => rw [digitProduct, digitProduct, diffSet_digitStep, ih]

private theorem seed_range (a : ℤ) (ha : a ∈ seed) : 0 ≤ a ∧ a ≤ 14 := by
  simp only [seed, mem_insert, mem_singleton] at ha
  rcases ha with h | h | h | h | h | h | h | h <;> omega

private theorem card_seed_digits (n : ℕ) : (digitProduct seed n).card = 8 ^ n := by
  have h : seed.card = 8 := by decide
  rw [card_digitProduct, h]
  intro a ha b hb
  have := seed_range a ha
  have := seed_range b hb
  omega

set_option maxRecDepth 4096 in
private theorem card_seed_sums (n : ℕ) : (sumSet (digitProduct seed n)).card = 26 ^ n := by
  have h : (sumSet seed).card = 26 := by decide
  rw [digitProduct_sum, card_digitProduct, h]
  intro a ha b hb
  obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
  obtain ⟨hp₁, hp₂⟩ := mem_product.1 hp
  obtain ⟨hq₁, hq₂⟩ := mem_product.1 hq
  have := seed_range _ hp₁
  have := seed_range _ hp₂
  have := seed_range _ hq₁
  have := seed_range _ hq₂
  change p.1 + p.2 - (q.1 + q.2) ≤ 28
  omega

set_option maxRecDepth 4096 in
private theorem card_seed_diffs (n : ℕ) : (diffSet (digitProduct seed n)).card = 25 ^ n := by
  have h : (diffSet seed).card = 25 := by decide
  rw [digitProduct_diff, card_digitProduct, h]
  intro a ha b hb
  obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
  obtain ⟨hp₁, hp₂⟩ := mem_product.1 hp
  obtain ⟨hq₁, hq₂⟩ := mem_product.1 hq
  have := seed_range _ hp₁
  have := seed_range _ hp₂
  have := seed_range _ hq₁
  have := seed_range _ hq₂
  change p.1 - p.2 - (q.1 - q.2) ≤ 28
  omega

/-- Base-29 digit products of Example 1.1 inhabit the full sequence domain. -/
private theorem admissible_nonempty : Nonempty {A : ℕ → Finset ℤ // Admissible A} := by
  refine ⟨⟨fun n => digitProduct seed (n + 1), ?_⟩⟩
  constructor
  · intro n
    constructor
    · rw [← card_pos, card_seed_digits]
      positivity
    · unfold MSTD
      rw [card_seed_diffs, card_seed_sums]
      exact pow_lt_pow_left₀ (by decide) (by decide) (by omega)
  · simpa only [card_seed_digits, Function.comp_def] using
      (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (8 : ℕ) by decide)).comp
        (tendsto_add_atTop_nat 1)

end

section

open Finset Filter
open scoped Classical Topology

private theorem wildcard_fraction_le (A : Finset ℤ) (hA : A.Nonempty) :
    ((A \ fibPart A).card : ℝ) / A.card ≤ outsideFraction A + 1 / (A.card : ℝ) := by
  have hk : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  unfold outsideFraction
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hk.le
  have h := zero_correction A
  have hNat : (A \ fibPart A).card ≤ (outsideFib A).card + 1 := by
    by_cases hz : (0 : ℤ) ∈ A <;> simp [hz] at h <;> omega
  exact_mod_cast hNat

set_option maxHeartbeats 60000 in
/-- The uniform finite estimate bounds the liminf for every admissible sequence. -/
private theorem liminf_outside_lower (A : ℕ → Finset ℤ) (hA : Admissible A) :
    Real.sqrt 2 - 1 ≤ liminf (fun n => outsideFraction (A n)) atTop := by
  let k (n : ℕ) : ℝ := (A n).card
  let d (n : ℕ) : ℝ := outsideFraction (A n)
  let error (n : ℕ) : ℝ := 113 / k n + 4 / Real.sqrt (k n)
  have hk : Tendsto k atTop atTop := tendsto_natCast_atTop_atTop.comp hA.2
  have hsmall : Tendsto (fun n => 1 / k n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hk
  have herror : Tendsto error atTop (𝓝 0) := by
    have h₁ := (tendsto_inv_atTop_zero.comp hk).const_mul (113 : ℝ)
    have h₂ := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hk)).const_mul (4 : ℝ)
    simpa [error, div_eq_mul_inv] using h₁.add h₂
  have hd₀ (n : ℕ) : 0 ≤ d n := (outsideFraction_bounds (A n)).1
  have hd₁ (n : ℕ) : d n ≤ 1 := (outsideFraction_bounds (A n)).2
  have hcob : IsCoboundedUnder (· ≥ ·) atTop d :=
    IsCoboundedUnder.of_frequently_le (Eventually.of_forall hd₁).frequently
  change Real.sqrt 2 - 1 ≤ liminf d atTop
  by_contra h
  obtain ⟨t, htL, ht⟩ := exists_between (lt_of_not_ge h)
  apply (not_le_of_gt htL)
  apply le_liminf_of_le hcob
  by_cases ht₀ : t ≤ 0
  · exact Eventually.of_forall fun n => ht₀.trans (hd₀ n)
  let ε := (Real.sqrt 2 - 1 - t) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [ht]
  have hs : 0 < 1 + t + ε := by linarith only [lt_of_not_ge ht₀, hε]
  have hs' : 1 + t + ε < Real.sqrt 2 := by dsimp [ε]; linarith only [ht]
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  let δ := 2 - (1 + t + ε) ^ 2
  have hδ : 0 < δ := by
    have hlt := pow_lt_pow_left₀ hs' hs.le (by decide : (2 : ℕ) ≠ 0)
    dsimp [δ]
    linarith only [hlt, hsq]
  filter_upwards [hsmall.eventually_lt_const hε, herror.eventually_lt_const hδ] with n hn he
  by_contra hd
  have hdlt : d n < t := lt_of_not_ge hd
  let r : ℝ := (A n \ fibPart (A n)).card
  have hAₙ := hA.1 n
  have hfrac := wildcard_fraction_le (A n) hAₙ.1
  change r / k n ≤ d n + 1 / k n at hfrac
  have hfinite : 2 < (1 + r / k n) ^ 2 + error n := by
    simpa only [error, ← add_assoc] using finite_mstd (A n) hAₙ.1 hAₙ.2
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hkn : 0 ≤ k n := Nat.cast_nonneg _
  have hleft : 0 ≤ 1 + r / k n := add_nonneg zero_le_one (div_nonneg hr hkn)
  have hright : 1 + r / k n ≤ 1 + t + ε := by linarith only [hfrac, hdlt, hn]
  have hpow := pow_le_pow_left₀ hleft hright 2
  dsimp [δ] at he
  linarith only [hfinite, he, hpow]

/-- Infimum over all diverging sequences of nonempty finite integer MSTD sets. -/
private theorem beta_lower : Real.sqrt 2 - 1 ≤ beta := by
  let _ : Nonempty {A : ℕ → Finset ℤ // Admissible A} := admissible_nonempty
  unfold beta
  exact le_ciInf fun A => liminf_outside_lower A.val A.property

private def threshold (t : ℝ) : ℝ := t ^ 2 * (2 - t)

private theorem threshold_strictMono : StrictMonoOn threshold (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hx₀ := hx.1
  have hx₁ := hx.2
  have hy₁ := hy.2
  have hy₀ : 0 < y := hx₀.trans_lt hxy
  have hA : 0 < y * (2 - y) := mul_pos hy₀ (by linarith only [hy₁])
  have hB : 0 ≤ x * (2 - x - y) := mul_nonneg hx₀ (by linarith only [hx₁, hy₁])
  have hF : 0 < (y - x) * (y * (2 - y) + x * (2 - x - y)) :=
    mul_pos (sub_pos.2 hxy) (add_pos_of_pos_of_nonneg hA hB)
  unfold threshold
  nlinarith only [hF]

/-- Existence and uniqueness of the paper's root in the open unit interval. -/
private theorem alpha_root_exists_unique :
    ∃! t : ℝ, t ∈ Set.Ioo 0 1 ∧ t ^ 2 * (2 - t) = 1 / 2 := by
  have hcont : Continuous threshold :=
    (continuous_id.pow 2).mul (continuous_const.sub continuous_id)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (threshold 0) (threshold 1) := by
    norm_num [threshold]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) hcont.continuousOn hhalf
  have htIoo : t ∈ Set.Ioo 0 1 := by
    constructor
    · refine lt_of_le_of_ne ht.1 ?_
      intro h
      subst t
      norm_num [threshold] at he
    · refine lt_of_le_of_ne ht.2 ?_
      intro h
      subst t
      norm_num [threshold] at he
  refine ⟨t, ⟨htIoo, he⟩, ?_⟩
  intro u hu
  exact threshold_strictMono.injOn (Set.Ioo_subset_Icc_self hu.1) ht (hu.2.trans he.symm)

/-- The unique root named alpha zero in Question 3.3. -/
private noncomputable def alpha0 : ℝ := alpha_root_exists_unique.exists.choose

private theorem alpha0_spec : alpha0 ∈ Set.Ioo 0 1 ∧ alpha0 ^ 2 * (2 - alpha0) = 1 / 2 :=
  alpha_root_exists_unique.exists.choose_spec

/-- The bound from retaining the full first moment is strictly stronger than Chu's threshold. -/
private theorem beta_strict : 1 - alpha0 < beta := by
  let s := Real.sqrt 2
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₁ : 1 < s := by nlinarith only [hs, hs₀]
  have hs₂ : s < 2 := by nlinarith only [hs, hs₀]
  have h17 : 12 * s < 17 := by nlinarith only [hs, hs₀]
  have hthreshold : threshold (2 - s) = 6 * s - 8 := by
    unfold threshold
    linear_combination (s - 4) * hs
  have hval : threshold (2 - s) < threshold alpha0 := by
    rw [hthreshold]
    change 6 * s - 8 < alpha0 ^ 2 * (2 - alpha0)
    rw [alpha0_spec.2]
    linarith only [h17]
  have hmem : 2 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hs₂], by linarith only [hs₁]⟩
  have hroot : 2 - s < alpha0 := by
    by_contra! h
    exact (not_lt_of_ge (threshold_strictMono.monotoneOn
      (Set.Ioo_subset_Icc_self alpha0_spec.1) hmem h)) hval
  have hlt : 1 - alpha0 < s - 1 := by linarith only [hroot]
  exact hlt.trans_le beta_lower

end

/-- The equality posed in Chu's Question 3.3 for the Fibonacci numbers. -/
def claim : Prop := beta = 1 - alpha0

/-- The wildcard discrepancy is strictly above the proposed threshold. -/
theorem result : ¬ claim := ne_of_gt beta_strict

end D5.S3.Combinatorics.ExtremalDensity.ChuFibonacciSharpness
