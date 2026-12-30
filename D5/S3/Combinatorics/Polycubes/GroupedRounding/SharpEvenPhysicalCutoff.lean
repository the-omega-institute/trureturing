/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SharpEvenPhysicalCutoff
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SharpEvenPhysicalCutoff
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For even axis counts at least six, the least physical cutoff is twice the count minus six. -/

import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOneExceptionPriceEnvelope
import D5.S3.Combinatorics.Polycubes.GroupedRounding.PhysicalCutoffByAxisParity
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisOddOptima
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisRegularPrices
import D5.S3.Combinatorics.Polycubes.GroupedRounding.MinimalCoverCutoff
import D5.S3.Combinatorics.Polycubes.GroupedRounding.EvenAxisCutoffLowerBound

/-! The physical cutoff reduces to an antichain of eligible rows. Their ordinary supports
fix a common least slope for the real and the two grid envelopes, so a shift of four
changes both optima by the same amount after rounding. -/

open Finset

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpEvenPhysicalCutoff

namespace OrdinaryPairRows

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill

set_option autoImplicit false

private theorem ordinary_eq_complement {k : ℕ} (M : Finset (Finset (Fin k))) (g : ↥(groups M)) :
    SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M g = (axesAt M g.val)ᶜ := by
  ext i
  simp [SevenAxisCutoffDetails.SevenRegularPrice.mem_regularAxes, axesAt]

private theorem part_sizes {k : ℕ} (M : Finset (Finset (Fin k))) (g : ↥(groups M)) :
    (SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M g).card + (axesAt M g.val).card = k := by
  rw [ordinary_eq_complement, card_compl, Fintype.card_fin, Nat.sub_add_cancel]
  simpa only [Fintype.card_fin] using card_le_univ (axesAt M g.val)

private theorem exceptional_positive {k : ℕ} (M : Finset (Finset (Fin k))) (g : ↥(groups M)) :
    0 < (axesAt M g.val).card := by
  obtain ⟨i, hi, hm⟩ := mem_image.mp g.property
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hm⟩⟩

private theorem row_exception_card {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (g : ↥(groups M)) (i : Fin (m + 1)) :
    ((rows i).val ∩ axesAt M g.val).card =
      if groupMember rows i g then (axesAt M g.val).card else 0 := by
  have membership (axis : Fin k) (hit : axis ∈ axesAt M g.val) :
      axis ∈ (rows i).val ↔ groupMember rows i g = true := by
    have maskEq : mask M axis = g.val := (mem_filter.mp hit).2
    unfold groupMember
    rw [← maskEq]
    simp [mask, (rows i).property]
  cases h : groupMember rows i g
  · have empty : (rows i).val ∩ axesAt M g.val = ∅ := by
      ext axis
      simp only [mem_inter, notMem_empty, iff_false]
      exact fun H => by simpa [h] using (membership axis H.2).mp H.1
    simp [empty]
  · have full : (rows i).val ∩ axesAt M g.val = axesAt M g.val := by
      ext axis
      constructor
      · exact fun H => (mem_inter.mp H).2
      · exact fun H => mem_inter.mpr ⟨(membership axis H).mpr h, H⟩
    simp [full]

private theorem row_parts {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (g : ↥(groups M)) (i : Fin (m + 1)) :
    (rows i).val.card = ((rows i).val ∩ SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M g).card +
      (if groupMember rows i g then (axesAt M g.val).card else 0) := by
  rw [← row_exception_card, ordinary_eq_complement]
  rw [show (rows i).val ∩ (axesAt M g.val)ᶜ = (rows i).val \ axesAt M g.val by
    ext a; simp]
  exact (card_sdiff_add_card_inter (s := (rows i).val) (t := axesAt M g.val)).symm

private def commonBoth {k : ℕ} (ordinary a b : Finset (Fin k)) : ℕ :=
  ((ordinary ∩ a) ∩ b).card

private def commonNeither {k : ℕ} (ordinary a b : Finset (Fin k)) : ℕ :=
  (ordinary \ (a ∪ b)).card


open Finset D5.S3.Combinatorics.Polycubes
open IntervalRowFiber MembershipParityFill
open GroupedRounding.OneExceptionOptima
open private ordinaryAxes value regular_groups_as_axis_sum from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffSix

private theorem regularPrice_eq_count {k m : ℕ} (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (g : ↥(groups M)) (i j : Fin (m + 1)) (r : ℕ) :
    GroupedRounding.SixAxisAbsolutePairOptima.regularPrice M rows r g i j =
      (commonBoth (SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M g) (rows i).val (rows j).val : ℤ) * r -
        commonNeither (SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M g) (rows i).val (rows j).val := by
  rw [show GroupedRounding.SixAxisAbsolutePairOptima.regularPrice M rows r g i j =
      ∑ h : {h : ↥(groups M) // h ≠ g},
        ((axesAt M h.val.val).card : ℤ) * value r (groupMember rows i h.val)
          (groupMember rows j h.val) by rfl, regular_groups_as_axis_sum]
  let regular := SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M g
  let a := (rows i).val
  let b := (rows j).val
  change (∑ axis ∈ regular, value r (decide (axis ∈ a)) (decide (axis ∈ b))) =
    (commonBoth regular a b : ℤ) * r - (commonNeither regular a b : ℤ)
  have both : (regular ∩ a) ∩ b =
      regular.filter (fun axis => axis ∈ a ∧ axis ∈ b) := by
    ext axis
    simp
  have neither : regular \ (a ∪ b) =
      regular.filter (fun axis => axis ∉ a ∧ axis ∉ b) := by
    ext axis
    simp
  unfold commonBoth commonNeither
  rw [both, neither]
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro axis _
  by_cases ai : axis ∈ a <;> by_cases bj : axis ∈ b <;> simp [value, ai, bj]

end OrdinaryPairRows

open SharpOneExceptionPriceEnvelope

open D5.S3.Combinatorics.Polycubes
open IntervalRowFiber MembershipParityFill
open GroupedRounding.OneExceptionOptima
open OrdinaryPairRows (row_parts part_sizes exceptional_positive regularPrice_eq_count)

variable {k m : ℕ}

private def ordinaryRow (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (ex : ↥(groups M)) (i : Fin (m + 1)) : Finset (Fin k) :=
  (rows i).val ∩ SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex

private def rowClass (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (ex : ↥(groups M)) (b : Bool) : Finset (Finset (Fin k)) :=
  (univ.filter (fun i => groupMember rows i ex = b)).image (ordinaryRow M rows ex)

private theorem mem_rowClass {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} {b : Bool} {a : Finset (Fin k)} :
    a ∈ rowClass M rows ex b ↔
      ∃ i, groupMember rows i ex = b ∧ ordinaryRow M rows ex i = a := by
  simp [rowClass]

private theorem class_inside {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} {b : Bool} {a : Finset (Fin k)} (ha : a ∈ rowClass M rows ex b) :
    a ⊆ SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex := by
  obtain ⟨i, _, rfl⟩ := mem_rowClass.mp ha
  exact inter_subset_right

private theorem full_subset {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} {i j : Fin (m + 1)}
    (bits : groupMember rows i ex = true → groupMember rows j ex = true)
    (sub : ordinaryRow M rows ex i ⊆ ordinaryRow M rows ex j) :
    (rows i).val ⊆ (rows j).val := by
  intro axis hi
  by_cases same : mask M axis = ex.val
  · have membership (t : Fin (m + 1)) :
        axis ∈ (rows t).val ↔ groupMember rows t ex = true := by
      unfold groupMember
      rw [← same]
      simp [mask, (rows t).property]
    exact (membership j).mpr (bits ((membership i).mp hi))
  · have hax := (SevenAxisCutoffDetails.SevenRegularPrice.mem_regularAxes M ex axis).mpr same
    exact (mem_inter.mp (sub (mem_inter.mpr ⟨hi, hax⟩))).1

private theorem class_antichain {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} (anti : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin k)))) (b : Bool) :
    IsAntichain (· ⊆ ·) (rowClass M rows ex b : Set (Finset (Fin k))) := by
  intro a ha c hc ne sub
  obtain ⟨i, hi, rfl⟩ := mem_rowClass.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_rowClass.mp hc
  have orig : (rows i).val ≠ (rows j).val := by
    intro eq
    exact ne (congrArg (fun A => A ∩ SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex) eq)
  exact anti (rows i).property (rows j).property orig (full_subset (by rw [hi, hj]; exact id) sub)

private theorem cross_not_subset {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} (anti : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin k))))
    (a : Finset (Fin k)) (ha : a ∈ rowClass M rows ex false)
    (b : Finset (Fin k)) (hb : b ∈ rowClass M rows ex true) : ¬ a ⊆ b := by
  obtain ⟨i, hi, rfl⟩ := mem_rowClass.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_rowClass.mp hb
  have orig : (rows i).val ≠ (rows j).val := by
    intro eq
    unfold groupMember at hi hj
    rw [← Subtype.ext eq] at hj
    rw [hi] at hj
    contradiction
  exact fun sub => anti (rows i).property (rows j).property orig
    (full_subset (by rw [hj]; simp) sub)

private theorem classes_nonempty {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex)
    (b : Bool) : (rowClass M rows ex b).Nonempty := by
  obtain ⟨i, hi⟩ := varies
  by_cases eq : groupMember rows 0 ex = b
  · exact ⟨_, mem_rowClass.mpr ⟨0, eq, rfl⟩⟩
  · have : groupMember rows i ex = b := by
      cases hb : b <;> cases h₀ : groupMember rows 0 ex <;>
        cases hᵢ : groupMember rows i ex <;> simp_all
    exact ⟨_, mem_rowClass.mpr ⟨i, this, rfl⟩⟩

private def rowLoss (size : ℕ) (layer : Option ℤ) (b : Bool) (a : Finset (Fin k)) : ℕ :=
  match layer with
  | none => 0
  | some e => ((a.card : ℤ) + (if b then (size : ℤ) else 0) - e) % 2 |>.toNat

private theorem rowLoss_le (size : ℕ) (layer : Option ℤ) (b : Bool) (a : Finset (Fin k)) :
    rowLoss size layer b a ≤ 1 := by
  cases layer <;> simp only [rowLoss] <;> omega

private theorem price_for_rows (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (ex : ↥(groups M)) (i j : Fin (m + 1)) (r : ℕ) (layer : Option ℤ)
    (a b : Bool) (hi : groupMember rows i ex = a) (hj : groupMember rows j ex = b) :
    let old := GroupedRounding.SixAxisAbsolutePairOptima.regularPrice M rows r ex i j
    let size := (axesAt M ex.val).card
    pairPrice (SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex) (rowLoss size layer a) (rowLoss size layer b)
      r (ordinaryRow M rows ex i) (ordinaryRow M rows ex j) =
      old - (match layer with
        | none => 0
        | some e => (((rows i).val.card : ℤ) - e) % 2 + (((rows j).val.card : ℤ) - e) % 2) := by
  intro old size
  have both :
      ((SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex ∩ (rows i).val) ∩ (rows j).val) =
      ordinaryRow M rows ex i ∩ ordinaryRow M rows ex j := by
    ext axis
    simp only [ordinaryRow, mem_inter]
    tauto
  have neither :
      SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex \ ((rows i).val ∪ (rows j).val) =
      SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex \ (ordinaryRow M rows ex i ∪ ordinaryRow M rows ex j) := by
    ext axis
    simp only [ordinaryRow, mem_inter, mem_sdiff, mem_union]
    tauto
  have oldPrice := regularPrice_eq_count M rows ex i j r
  unfold OrdinaryPairRows.commonBoth OrdinaryPairRows.commonNeither at oldPrice
  rw [both, neither] at oldPrice
  have iCard := row_parts M rows ex i
  have jCard := row_parts M rows ex j
  rw [hi] at iCard
  rw [hj] at jCard
  dsimp only [old, size, pairPrice, deficit, overlap]
  rw [oldPrice]
  cases layer with
  | none => simp [rowLoss]
  | some e =>
    push_cast
    have aEq : (rowLoss (axesAt M ex.val).card (.some e) a (ordinaryRow M rows ex i) : ℤ) =
        (((rows i).val.card : ℤ) - e) % 2 := by
      rw [iCard]
      simp [rowLoss, ordinaryRow, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (2:ℤ) ≠ 0))]
    have bEq : (rowLoss (axesAt M ex.val).card (.some e) b (ordinaryRow M rows ex j) : ℤ) =
        (((rows j).val.card : ℤ) - e) % 2 := by
      rw [jCard]
      simp [rowLoss, ordinaryRow, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (2:ℤ) ≠ 0))]
    rw [aEq, bEq]
    ring




variable {k m : ℕ}

private def residueDebit (layer : Option ℤ) (a b : ℕ) : ℤ :=
  match layer with
  | none => 0
  | some e => ((a : ℤ) - e) % 2 + ((b : ℤ) - e) % 2

private theorem picked_pair_cost {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} {a b : Bool} (layer : Option ℤ) (n d : ℕ)
    (minimum : PairMinimum (SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex) (rowClass M rows ex a) (rowClass M rows ex b)
      (rowLoss (axesAt M ex.val).card layer a) (rowLoss (axesAt M ex.val).card layer b) n d)
    (r : ℕ) (large : k ≤ r) :
    IsLeast (pairCostsWithBits (fun i j =>
      ((GroupedRounding.SixAxisAbsolutePairOptima.regularPrice M rows r ex i j - residueDebit layer (rows i).val.card (rows j).val.card : ℤ) : ℝ))
      (fun i => groupMember rows i ex) a b) (((n : ℤ) * r - d : ℤ) : ℝ) := by
  have total := part_sizes M ex
  have positive := exceptional_positive M ex
  have best := price_attained minimum (fun _ h => class_inside h) (fun _ h => class_inside h)
    (fun x _ => rowLoss_le _ _ _ x) (fun x _ => rowLoss_le _ _ _ x) r (by omega)
  constructor
  · obtain ⟨x, hx, y, hy, found⟩ := best.1
    obtain ⟨i, hi, rfl⟩ := mem_rowClass.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_rowClass.mp hy
    exact ⟨i, j, hi, hj, congrArg Int.cast (by rw [found]; simpa only [pairPrice, residueDebit] using price_for_rows M rows ex i j r layer a b hi hj)⟩
  · rintro _ ⟨i, j, hi, hj, rfl⟩
    apply Int.cast_le.mpr
    exact best.2 ⟨_, mem_rowClass.mpr ⟨i, hi, rfl⟩, _, mem_rowClass.mpr ⟨j, hj, rfl⟩,
      (by simpa only [pairPrice, residueDebit] using (price_for_rows M rows ex i j r layer a b hi hj).symm)⟩

private theorem pair_parity {ι : Type*} [DecidableEq ι] (whole : Finset ι)
    (a b : Finset ι) (ha : a ⊆ whole) (hb : b ⊆ whole)
    (sideA sideB e r : ℤ) (odd : r % 2 = 1) :
    ((overlap a b : ℤ) * r - (whole \ (a ∪ b)).card -
      (((a.card : ℤ) + sideA - e) % 2 + ((b.card : ℤ) + sideB - e) % 2)) % 2 =
      (whole.card + sideA + sideB : ℤ) % 2 := by
  have total := pair_sum whole a b ha hb
  have left := card_sdiff_add_card_inter (s := a) (t := b)
  have right := card_sdiff_add_card_inter (s := b) (t := a)
  rw [inter_comm b a] at right
  have product : ((overlap a b : ℤ) * r) % 2 = overlap a b % (2 : ℤ) := by
    rw [Int.mul_emod, odd, mul_one, Int.emod_emod]
  unfold overlap at *
  omega

private theorem layer_parity {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} {a b : Bool} (e : ℤ) (n d : ℕ)
    (minimum : PairMinimum (SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex) (rowClass M rows ex a) (rowClass M rows ex b)
      (rowLoss (axesAt M ex.val).card (some e) a) (rowLoss (axesAt M ex.val).card (some e) b) n d)
    (r : ℤ) (odd : r % 2 = 1) :
    let size := ((axesAt M ex.val).card : ℤ)
    ((n : ℤ) * r - d) % 2 =
      ((SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex).card + (if a then size else 0) + (if b then size else 0) : ℤ) % 2 := by
  intro size
  obtain ⟨x, hx, y, hy, hn, hd⟩ := minimum.witness
  subst n d
  have parity := pair_parity (SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex) x y (class_inside hx) (class_inside hy)
    (if a then size else 0) (if b then size else 0) e r odd
  dsimp only [deficit, rowLoss, size] at parity ⊢
  push_cast
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (2:ℤ) ≠ 0))]
  omega





variable {k m : ℕ}

private structure NatPrices where
  a : ℕ
  b : ℕ
  c : ℕ
  da : ℕ
  db : ℕ
  dc : ℕ

private def NatPrices.toInt (p : NatPrices) : ClassPrices :=
  ⟨p.a, p.b, p.c, p.da, p.db, p.dc⟩

private def NatPrices.lines (p : NatPrices) : Fin 3 → ℤ × ℤ :=
  ![((p.a : ℤ), -(p.da : ℤ)), ((p.b : ℤ), -(p.db : ℤ)), ((p.c : ℤ), -(p.dc : ℤ))]

private structure ProfileFit (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (ex : ↥(groups M)) (layer : Option ℤ) (p : NatPrices) : Prop where
  low : PairMinimum (SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex) (rowClass M rows ex false) (rowClass M rows ex false)
    (rowLoss (axesAt M ex.val).card layer false) (rowLoss (axesAt M ex.val).card layer false) p.a p.da
  mid : PairMinimum (SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex) (rowClass M rows ex false) (rowClass M rows ex true)
    (rowLoss (axesAt M ex.val).card layer false) (rowLoss (axesAt M ex.val).card layer true) p.b p.db
  high : PairMinimum (SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex) (rowClass M rows ex true) (rowClass M rows ex true)
    (rowLoss (axesAt M ex.val).card layer true) (rowLoss (axesAt M ex.val).card layer true) p.c p.dc

private theorem profile_exists {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex)
    (layer : Option ℤ) : ∃ p, ProfileFit M rows ex layer p := by
  let lo := rowClass M rows ex false
  let hi := rowClass M rows ex true
  let s := (axesAt M ex.val).card
  let L : Finset (Fin k) → ℕ := rowLoss s layer false
  let H : Finset (Fin k) → ℕ := rowLoss s layer true
  have h₁ := classes_nonempty varies false
  have h₂ := classes_nonempty varies true
  obtain ⟨a, da, l⟩ := pairMinimum_exists (SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex) lo lo L L h₁ h₁
  obtain ⟨b, db, n⟩ := pairMinimum_exists (SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex) lo hi L H h₁ h₂
  obtain ⟨c, dc, h⟩ := pairMinimum_exists (SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex) hi hi H H h₂ h₂
  exact ⟨⟨a,b,c,da,db,dc⟩, ⟨l,n,h⟩⟩

private theorem same_overlap {ι : Type*} [DecidableEq ι]
    {whole : Finset ι} {left right : Finset (Finset ι)}
    {l₁ r₁ l₂ r₂ : Finset ι → ℕ} {n₁ d₁ n₂ d₂ : ℕ}
    (p : PairMinimum whole left right l₁ r₁ n₁ d₁)
    (q : PairMinimum whole left right l₂ r₂ n₂ d₂) : n₁ = n₂ := by
  obtain ⟨a, ha, b, hb, hab, _⟩ := p.witness
  obtain ⟨c, hc, d, hd, hcd, _⟩ := q.witness
  exact le_antisymm (hcd ▸ p.least_overlap c hc d hd) (hab ▸ q.least_overlap a ha b hb)

private theorem common_slopes {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} {p q : NatPrices} {x y : Option ℤ}
    (hp : ProfileFit M rows ex x p) (hq : ProfileFit M rows ex y q) (s : ℤ) :
    slopes p.toInt s = slopes q.toInt s := by
  simp only [slopes, NatPrices.toInt, same_overlap hp.low hq.low, same_overlap hp.mid hq.mid,
    same_overlap hp.high hq.high]

private theorem profile_grid_parity {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} {e : ℤ} {p : NatPrices}
    (fit : ProfileFit M rows ex (some e) p) (dim : k % 2 = 0)
    (r : ℤ) (odd : r % 2 = 1) :
    let s := ((axesAt M ex.val).card : ℤ)
    ((p.a : ℤ) * r - p.da - s) % 2 = 0 ∧
    ((p.b : ℤ) * r - p.db) % 2 = 0 ∧
    ((p.c : ℤ) * r - p.dc + s) % 2 = 0 := by
  intro s
  have total := part_sizes M ex
  have lo := layer_parity e p.a p.da fit.low r odd
  have hi := layer_parity e p.c p.dc fit.high r odd
  have mix := layer_parity e p.b p.db fit.mid r odd
  simp only [Bool.false_eq_true, ite_true, ite_false, add_zero] at lo hi mix
  dsimp only [s]
  omega

private theorem profile_tail {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} {layer : Option ℤ} {p : NatPrices}
    (fit : ProfileFit M rows ex layer p) (dim : k % 2 = 0) (big : 5 ≤ k)
    (anti : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin k))))
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex) :
    let s : ℤ := (axesAt M ex.val).card
    let keep := active (rowClass M rows ex false) (rowClass M rows ex true)
    ∃ i : Fin 4, keep i ∧ (∀ j, keep j → slopes p.toInt s i ≤ slopes p.toInt s j) ∧
      ∀ r, 2 * (k : ℤ) - 5 ≤ r → r % 2 = 1 →
        affineMin p.toInt s r = slopes p.toInt s i * r - deficits p.toInt s i := by
  intro s keep
  have total := part_sizes M ex
  have pos := exceptional_positive M ex
  refine active_affine_minimum p.toInt s _ keep trivial ?_ ?_
  · intro r large odd i j h₁ h₂ slope
    apply order_active (fun _ h => class_inside h) (fun _ h => class_inside h)
      (class_antichain anti false) (class_antichain anti true) (cross_not_subset anti)
      _ _ (fun a _ => rowLoss_le _ _ _ a) (fun a _ => rowLoss_le _ _ _ a)
      p.a p.b p.c p.da p.db p.dc _ k total pos big fit.low fit.mid fit.high
      r large ?_ i j h₁ h₂ slope
    cases layer with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some e =>
      have parity := profile_grid_parity fit dim r odd
      right
      intro j
      fin_cases j <;> dsimp [value, slopes, deficits]
      · rw [mul_assoc, ← mul_sub]; omega
      · rw [mul_assoc, ← mul_sub]; omega
      · rw [mul_assoc, ← mul_sub]; omega
      · obtain ⟨lo, _, hi⟩ := parity
        have summed : ((p.a : ℤ) + p.c) * r - ((p.da : ℤ) + p.dc) =
            ((p.a : ℤ) * r - p.da - s) + ((p.c : ℤ) * r - p.dc + s) := by ring
        change (((p.a : ℤ) + p.c) * r - ((p.da : ℤ) + p.dc)) % 2 = 0
        rw [summed, Int.add_emod, lo, hi]
        decide
  · intro r large _ i unused
    exact inactive_dominated (classes_nonempty varies false) (classes_nonempty varies true)
      (fun _ h => class_inside h) (fun _ h => class_inside h) (cross_not_subset anti)
      _ _ (fun a _ => rowLoss_le _ _ _ a) (fun a _ => rowLoss_le _ _ _ a)
      p.a p.b p.c p.da p.db p.dc _ pos fit.low fit.mid fit.high r (by omega) i unused



open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open GroupedRounding.OneExceptionOptima GroupedRounding.FiniteOddRadiusOnset
open GroupedRounding.SevenAxisCutoffDetails.SevenCatalog
open GroupedRounding.SevenAxisCutoffDetails.SevenExactGap
open GroupedRounding.SixAxisEndpointArithmetic.Certificate
open GroupedRounding.PhysicalCutoffByAxisParity.EvenAxisAbsolutePrice.AbsoluteOptima

private def evenProfileGap (size : ℤ) (real : Fin 3 → ℤ × ℤ)
    (grid : Fin 2 → Fin 3 → ℤ × ℤ) (r : ℕ) : ℤ :=
  (leastBound (profileReal size real r) - 4 * gridMaximum (profileGrid size grid r)) / 4

private theorem even_gap_from_prices {k m : ℕ} (dimension : k % 2 = 0)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (r : ℕ) (odd : r % 2 = 1) (complete : Function.Surjective rows) (ex : ↥(groups M))
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex)
    (size : ℤ) (sizeEq : size = (axesAt M ex.val).card)
    (real : Fin 3 → ℤ × ℤ) (grid : Fin 2 → Fin 3 → ℤ × ℤ)
    (realFits : ∀ side : Fin 3,
      IsLeast (pairCostsWithBits (fun i j => (SixAxisAbsolutePairOptima.regularPrice M rows r ex i j : ℝ))
        (fun i => groupMember rows i ex) (sides side).1 (sides side).2) (priceAt r (real side) : ℝ))
    (gridFits : ∀ (layer : Fin 2) (side : Fin 3),
      IsLeast (pairCostsWithBits (fun i j => (gridPrice M rows r ex (layer.val : ℤ) i j : ℝ))
        (fun i => groupMember rows i ex) (sides side).1 (sides side).2) (priceAt r (grid layer side) : ℝ)) :
    floorGap M rows r = evenProfileGap size real grid r := by
  let re (i : Fin 3) := priceAt r (real i)
  let gr (e : Fin 2) (i : Fin 3) := priceAt r (grid e i)
  let least := leastBound (profileReal size real r)
  let best := gridMaximum (profileGrid size grid r)
  have capEq : groupCapacity r ex = size * ((r / 2 : ℕ) : ℤ) := by
    simp [groupCapacity, sizeEq]
  obtain ⟨l, n, h, hl, hn, hh, realMax⟩ := root_free_real_optimum dimension M rows r odd ex regular varies
  have lr : l = (re 0 : ℝ) := hl.unique (realFits 0)
  have nr : n = (re 1 : ℝ) := hn.unique (realFits 1)
  have hr : h = (re 2 : ℝ) := hh.unique (realFits 2)
  have realOpt : sSup (realScores M r rows) = (least : ℝ) / 2 := by
    rw [realMax.csSup_eq, lr, nr, hr]
    have solution := real_score size r (re 0) (re 1) (re 2) least (leastBound_spec _)
    simpa only [SixAxisAbsolutePairOptima.absoluteClip, sizeEq, Int.cast_natCast] using solution
  obtain ⟨lg, ng, hg, gprices, gridOpt⟩ :=
    root_free_integer_optimum dimension M rows r odd complete ex regular varies
  have lg' (e : Fin 2) : lg e = gr e 0 := by exact_mod_cast (gprices e).1.unique (gridFits e 0)
  have ng' (e : Fin 2) : ng e = gr e 1 := by exact_mod_cast (gprices e).2.1.unique (gridFits e 1)
  have hg' (e : Fin 2) : hg e = gr e 2 := by exact_mod_cast (gprices e).2.2.unique (gridFits e 2)
  have eq := grid_score size (size * (r / 2 : ℕ))
    (fun e => gr e 0) (fun e => gr e 1) (fun e => gr e 2) best (gridMaximum_spec _)
  rw [floorGap, realOpt, gridOpt]
  dsimp only [Option.getD]
  simp only [lg', ng', hg', ← sizeEq, capEq]
  change ⌊((least : ℝ) / 2 - ((2 * max
    (GroupedRounding.SixAxisAbsolutePairOptima.intAbsolute (gr 0 0) (gr 0 1) (gr 0 2) size (size * (r / 2 : ℕ)))
    (GroupedRounding.SixAxisAbsolutePairOptima.intAbsolute (gr 1 0) (gr 1 1) (gr 1 2) size (size * (r / 2 : ℕ))) : ℤ) : ℝ)) / 2⌋ = _
  rw [eq, gap_of_scores]
  rfl

variable {k m : ℕ}

private theorem real_affine_readout (p : NatPrices) (s : ℤ) (r : ℕ) :
    leastBound (profileReal s p.lines r) = affineMin p.toInt s r := by
  have h : profileReal s p.lines r = value p.toInt s r := by
    ext i
    fin_cases i <;> simp [profileReal, realBounds, NatPrices.lines, NatPrices.toInt, value,
      slopes, deficits, priceAt] <;> ring
  rw [h]
  apply (leastBound_spec _).unique
  obtain ⟨i, _, best⟩ := Finset.exists_min_image Finset.univ (value p.toInt s r)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
  have leAll (j : Fin 4) := best j (Finset.mem_univ j)
  rw [affineMin, minimum_is_value _ i leAll]
  exact ⟨⟨i, rfl⟩, by rintro _ ⟨j, rfl⟩; exact leAll j⟩

private theorem grid_affine_readout {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} {ps : Fin 2 → NatPrices}
    (fits : ∀ e : Fin 2, ProfileFit M rows ex (some (e.val : ℤ)) (ps e))
    (dim : k % 2 = 0) (r : ℕ) (odd : r % 2 = 1)
    (e : Fin 2) :
    let s := ((axesAt M ex.val).card : ℤ)
    leastBound (profileGrid s (fun i => (ps i).lines) r e) / 2 =
      affineMin (ps e).toInt s r / 4 := by
  intro s
  let p := ps e
  have divEq : (r : ℤ) = 2 * ((r / 2 : ℕ) : ℤ) + 1 := by omega
  have parity := profile_grid_parity (fits e) dim r (by omega)
  let B := value p.toInt s r
  have h (i : Fin 4) : 2 * profileGrid s (fun j => (ps j).lines) r e i = B i := by
    fin_cases i <;> dsimp [profileGrid, gridBounds, priceAt, NatPrices.lines, B, value, slopes, deficits, NatPrices.toInt, p]
    · ring_nf at parity ⊢
      omega
    · ring_nf at parity ⊢
      omega
    · have cap : (s * (r : ℤ)) = 2 * (s * ((r / 2 : ℕ) : ℤ)) + s := by
        calc
          _ = s * (2 * ((r / 2 : ℕ) : ℤ) + 1) := congrArg (s * ·) divEq
          _ = _ := by ring
      push_cast at cap
      ring_nf at cap parity ⊢
      omega
    · ring_nf at parity ⊢
      omega
  obtain ⟨i, _, best⟩ := Finset.exists_min_image Finset.univ B
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
  have leAll (j : Fin 4) : B i ≤ B j := best j (Finset.mem_univ j)
  have gridMin : IsLeast (Set.range (profileGrid s (fun j => (ps j).lines) r e))
      (profileGrid s (fun j => (ps j).lines) r e i) := by
    refine ⟨⟨i, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    have le := leAll j
    rw [← h i, ← h j] at le
    omega
  rw [(leastBound_spec _).unique gridMin, affineMin, minimum_is_value _ i leAll, ← h i]
  omega

private theorem sharp_profile_step {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} (p : NatPrices) (ps : Fin 2 → NatPrices)
    (real : ProfileFit M rows ex none p)
    (grid : ∀ e : Fin 2, ProfileFit M rows ex (some (e.val : ℤ)) (ps e))
    (dim : k % 2 = 0) (big : 5 ≤ k)
    (anti : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin k))))
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex)
    (r : ℕ) (large : 2 * (k : ℤ) - 5 ≤ r) (odd : r % 2 = 1) :
    let s := ((axesAt M ex.val).card : ℤ)
    evenProfileGap s p.lines (fun e => (ps e).lines) (r + 4) =
      evenProfileGap s p.lines (fun e => (ps e).lines) r := by
  intro s
  obtain ⟨i, keep, minimum, first⟩ := profile_tail real dim big anti varies
  choose j kept minima rest using fun e => profile_tail (grid e) dim big anti varies
  have eqs (e : Fin 2) : slopes (ps e).toInt s (j e) = slopes p.toInt s i := by
    apply le_antisymm
    · have left := minima e i keep
      change slopes (ps e).toInt s (j e) ≤ slopes (ps e).toInt s i at left
      simpa only [common_slopes (grid e) real s] using left
    · have right := minimum (j e) (kept e)
      change slopes p.toInt s i ≤ slopes p.toInt s (j e) at right
      simpa only [common_slopes (grid e) real s] using right
  have pattern (t : ℕ) (ht : 2 * (k : ℤ) - 5 ≤ t) (ot : t % 2 = 1) :
      evenProfileGap s p.lines (fun e => (ps e).lines) t =
      (slopes p.toInt s i * t - deficits p.toInt s i - 4 *
        max ((slopes p.toInt s i * t - deficits (ps 0).toInt s (j 0)) / 4)
            ((slopes p.toInt s i * t - deficits (ps 1).toInt s (j 1)) / 4)) / 4 := by
    unfold evenProfileGap gridMaximum
    rw [real_affine_readout, grid_affine_readout grid dim t ot, grid_affine_readout grid dim t ot,
      first _ ht (by omega), rest 0 _ ht (by omega), rest 1 _ ht (by omega), eqs 0, eqs 1]
  rw [pattern _ (by omega) (by omega), pattern _ large odd, Nat.cast_add, Nat.cast_ofNat]
  let a := slopes p.toInt s i
  have divStep (b : ℤ) : (a * ((r : ℤ) + 4) - b) / 4 = (a * r - b) / 4 + a := by
    rw [mul_add]; omega
  change (a * ((r : ℤ) + 4) - _ - 4 * max ((a*(r+4)-_)/4) ((a*(r+4)-_)/4))/4 = _
  rw [divStep, divStep, max_add_add_right]
  congr 1
  ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem sharp_even_physical_cutoff (k : ℕ) (dimension : k % 2 = 0) (big : 6 ≤ k) :
    PhysicalCutoff k (2 * k - 6) := by
  apply (GroupedRounding.MinimalCoverCutoff.cutoff_window_minimal_rows k _).2
  intro M m rows ex anti _ _ _ bij regular varies r lower _ odd
  obtain ⟨p, real⟩ := profile_exists varies none
  choose ps grid using fun e : Fin 2 => profile_exists varies (some (e.val : ℤ))
  have exactGap (t : ℕ) (large : k ≤ t) (ot : t % 2 = 1) :
      floorGap M rows t =
        evenProfileGap (axesAt M ex.val).card p.lines (fun e => (ps e).lines) t := by
    apply even_gap_from_prices dimension M rows t ot bij.surjective ex regular varies _ rfl
    · intro i
      fin_cases i
      · simpa [NatPrices.lines, sides, priceAt, residueDebit, sub_eq_add_neg] using
          picked_pair_cost none _ _ real.low t large
      · simpa [NatPrices.lines, sides, priceAt, residueDebit, sub_eq_add_neg] using
          picked_pair_cost none _ _ real.mid t large
      · simpa [NatPrices.lines, sides, priceAt, residueDebit, sub_eq_add_neg] using
          picked_pair_cost none _ _ real.high t large
    · intro e i
      fin_cases i
      · simpa [NatPrices.lines, sides, priceAt, residueDebit, gridPrice, sub_sub, sub_eq_add_neg, neg_add_rev, add_assoc, add_left_comm, add_comm] using
          picked_pair_cost (some (e.val : ℤ)) _ _ (grid e).low t large
      · simpa [NatPrices.lines, sides, priceAt, residueDebit, gridPrice, sub_sub, sub_eq_add_neg, neg_add_rev, add_assoc, add_left_comm, add_comm] using
          picked_pair_cost (some (e.val : ℤ)) _ _ (grid e).mid t large
      · simpa [NatPrices.lines, sides, priceAt, residueDebit, gridPrice, sub_sub, sub_eq_add_neg, neg_add_rev, add_assoc, add_left_comm, add_comm] using
          picked_pair_cost (some (e.val : ℤ)) _ _ (grid e).high t large
  rw [exactGap (r + 4) (by omega) (by omega), exactGap r (by omega) odd]
  exact sharp_profile_step p ps real grid dimension (by omega) anti varies r (by omega) odd


open GroupedRounding.EvenAxisCutoffLowerBound

/-- On every even axis count of at least six, twice the axis count minus six is
the least cutoff for the physical four-radius comparison. -/
theorem sharp_even_least_cutoff (k : ℕ) (even : k % 2 = 0) (large : 6 ≤ k) :
    IsLeast {c : ℕ | PhysicalCutoff k c} (2 * k - 6) := by
  refine ⟨sharp_even_physical_cutoff k even large, ?_⟩
  intro c hc
  have axes : k - 4 + 4 = k := by omega
  have applies : PhysicalCutoff (k - 4 + 4) c := axes.symm ▸ hc
  have best := physical_cutoff_lower_bound (k - 4) (by omega) (by omega) c applies
  change 2 * k - 6 ≤ c
  omega

/-! The row classes, price profiles and readouts shared by the two axis parities. -/
namespace PriceProfiles

export OrdinaryPairRows (part_sizes exceptional_positive)
export SharpEvenPhysicalCutoff
  (rowClass class_inside class_antichain cross_not_subset classes_nonempty
    rowLoss rowLoss_le residueDebit picked_pair_cost layer_parity
    NatPrices NatPrices.toInt NatPrices.lines NatPrices.a NatPrices.b NatPrices.c
    NatPrices.da NatPrices.db NatPrices.dc ProfileFit ProfileFit.low ProfileFit.mid ProfileFit.high
    profile_exists common_slopes real_affine_readout)

end PriceProfiles

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpEvenPhysicalCutoff
