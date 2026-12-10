/- GID: D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/WrightCorrespondence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/ChernEichhornFuSellers/WrightCorrespondence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Charged Young diagrams and the four-block charge transform. -/

import D5.S3.Combinatorics.Partitions.DesignatedSummandRotation.FiniteBetaSets
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int

/-! Wright's finite particle and hole coordinates via padded beta sets, and the charge transform of section 5. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Wright

open Finset
open D5.S3.Combinatorics.Partitions.DesignatedSummandRotation.MarkedTupleBetaSet

/-- A finite modification of the occupied negative integers. -/
@[ext] structure Configuration where
  particles : Finset ℕ
  holes : Finset ℕ
  zero_notMem_holes : 0 ∉ holes

def Configuration.charge (C : Configuration) : ℤ :=
  (C.particles.card : ℤ) - C.holes.card

private def Configuration.Occupied (C : Configuration) (x : ℤ) : Prop :=
  if 0 ≤ x then x.toNat ∈ C.particles else (-x).toNat ∉ C.holes

private theorem Configuration.ext_occupied {C D : Configuration}
    (h : ∀ x, C.Occupied x ↔ D.Occupied x) : C = D := by
  apply Configuration.ext
  · ext r
    simpa [Configuration.Occupied] using h (r : ℤ)
  · ext s
    by_cases hs : s = 0
    · subst s
      simp [C.zero_notMem_holes, D.zero_notMem_holes]
    · have hneg : -(s : ℤ) < 0 := by omega
      have hx := h (-(s : ℤ))
      simp only [Configuration.Occupied, ite_eq_right hneg.not_ge, neg_neg,
        Int.toNat_natCast, not_iff_not] at hx
      exact hx

private def Configuration.Supports (C : Configuration) (K : ℕ) : Prop :=
  ∀ s ∈ C.holes, s ≤ K

private def Configuration.cutoff (C : Configuration) : ℕ :=
  C.holes.sup id

private theorem Configuration.supports_cutoff (C : Configuration) : C.Supports C.cutoff := by
  intro s hs
  exact Finset.le_sup (f := id) hs

private def shifted (K : ℕ) : ℕ ↪ ℕ :=
  ⟨fun r => r + K, fun _ _ h => Nat.add_right_cancel h⟩

private def holeSlots (C : Configuration) (K : ℕ) : Finset ℕ :=
  C.holes.image (fun s => K - s)

/-- Below the shift, take the negative positions except for the holes.
Above it, take the shifted nonnegative particles. -/
private def snapshot (C : Configuration) (K : ℕ) : Finset ℕ :=
  C.particles.map (shifted K) ∪ (range K \ holeSlots C K)

private theorem holeSlots_subset {C : Configuration} {K : ℕ} (hK : C.Supports K) :
    holeSlots C K ⊆ range K := by
  intro b hb
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hb
  have hs0 : s ≠ 0 := fun he => C.zero_notMem_holes (he ▸ hs)
  have hle := hK s hs
  exact mem_range.mpr (by omega)

private theorem card_holeSlots {C : Configuration} {K : ℕ} (hK : C.Supports K) :
    (holeSlots C K).card = C.holes.card :=
  card_image_of_injOn (by
    intro s hs u hu he
    have h₁ := hK s hs
    have h₂ := hK u hu
    change K - s = K - u at he
    omega)

private theorem snapshot_disjoint (C : Configuration) (K : ℕ) :
    Disjoint (C.particles.map (shifted K)) (range K \ holeSlots C K) := by
  apply Finset.disjoint_left.mpr
  intro b hb hneg
  obtain ⟨r, _, rfl⟩ := mem_map.mp hb
  have hlt := mem_range.mp (mem_sdiff.mp hneg).1
  change r + K < K at hlt
  omega

private theorem card_snapshot {C : Configuration} {K : ℕ} (hK : C.Supports K) :
    ((snapshot C K).card : ℤ) = K + C.charge := by
  have hle := card_le_card (holeSlots_subset hK)
  simp only [card_holeSlots hK, card_range] at hle
  rw [snapshot, card_union_of_disjoint (snapshot_disjoint C K), card_map,
    card_sdiff_of_subset (holeSlots_subset hK), card_holeSlots hK, card_range,
    Nat.cast_add, Int.ofNat_sub hle]
  unfold Configuration.charge
  omega

private theorem mem_snapshot {C : Configuration} {K : ℕ} (hK : C.Supports K) (b : ℕ) :
    b ∈ snapshot C K ↔ C.Occupied ((b : ℤ) - K) := by
  by_cases h : K ≤ b
  · have hx : 0 ≤ (b : ℤ) - K := by omega
    have hnat : ((b : ℤ) - K).toNat = b - K := by omega
    simp only [snapshot, Configuration.Occupied, ite_eq_left hx, hnat, mem_union,
      mem_sdiff, mem_range, Nat.not_lt.mpr h, false_and, or_false, mem_map]
    constructor
    · rintro ⟨r, hr, he⟩
      change r + K = b at he
      rwa [show b - K = r by omega]
    · intro hb
      exact ⟨b - K, hb, by change b - K + K = b; omega⟩
  · have hb : b < K := by omega
    have hx : ¬ 0 ≤ (b : ℤ) - K := by omega
    have hnat : (-((b : ℤ) - K)).toNat = K - b := by omega
    have hmap : b ∉ C.particles.map (shifted K) := by
      intro hm
      obtain ⟨r, _, he⟩ := mem_map.mp hm
      change r + K = b at he
      omega
    simp only [snapshot, Configuration.Occupied, ite_eq_right hx, hnat, mem_union, hmap,
      false_or, mem_sdiff, mem_range, hb, true_and, holeSlots, mem_image]
    apply not_congr
    constructor
    · rintro ⟨s, hs, he⟩
      have hle := hK s hs
      rwa [show K - b = s by omega]
    · intro hs
      exact ⟨K - b, hs, by omega⟩

private theorem occupied_below {C : Configuration} {K : ℕ} (hK : C.Supports K)
    {x : ℤ} (hx : x < -(K : ℤ)) : C.Occupied x := by
  have hn : ¬ 0 ≤ x := by omega
  simp only [Configuration.Occupied, ite_eq_right hn]
  intro hs
  have hle := hK _ hs
  omega

private theorem rowLen_eq_zero {μ : YoungDiagram} {i : ℕ} (hi : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  exact (Nat.not_lt.mpr hi) (YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr hp))

/-- The finite beta set records row lengths plus their reversed ranks. -/
private theorem mem_beta {t : ℕ} (μ : RowsAtMost t) (b : ℕ) :
    b ∈ (betaEquiv t μ).val ↔ ∃ i : Fin t, μ.val.rowLen i.val + i.rev.val = b := by
  change b ∈ (univ : Finset (Fin t)).map _ ↔ _
  rw [Finset.mem_map]
  change (∃ i : Fin t, i ∈ (univ : Finset (Fin t)) ∧
    μ.val.rowLen i.rev.val + i.val = b) ↔ _
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i.rev, by simpa only [Fin.rev_rev] using hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.rev, mem_univ _, by simpa only [Fin.rev_rev] using hi⟩

/-- The occupied position of row `i`, with zero-based indexing and zero padding. -/
private def level (μ : YoungDiagram) (charge : ℤ) (i : ℕ) : ℤ :=
  (μ.rowLen i : ℤ) + charge - 1 - i

private theorem mem_beta_iff_level {t K : ℕ} (μ : RowsAtMost t) {c : ℤ}
    (ht : (t : ℤ) = K + c) (b : ℕ) :
    b ∈ (betaEquiv t μ).val ↔ ∃ i : ℕ, level μ.val c i = (b : ℤ) - K := by
  rw [mem_beta]
  constructor
  · rintro ⟨i, hi⟩
    have hr : i.rev.val = t - (i.val + 1) := rfl
    exact ⟨i.val, by unfold level; have := i.isLt; omega⟩
  · rintro ⟨i, hi⟩
    have hit : i < t := by
      by_contra! h
      rw [level, rowLen_eq_zero (μ.2.trans h)] at hi
      omega
    refine ⟨⟨i, hit⟩, ?_⟩
    have hr : (Fin.rev ⟨i, hit⟩ : Fin t).val = t - (i + 1) := rfl
    rw [hr]
    change μ.val.rowLen i + (t - (i + 1)) = b
    unfold level at hi
    omega

private theorem occupied_iff_of_beta {C : Configuration} {K t : ℕ} (hK : C.Supports K)
    (μ : RowsAtMost t) {c : ℤ} (ht : (t : ℤ) = K + c)
    (hβ : (betaEquiv t μ).val = snapshot C K) (x : ℤ) :
    C.Occupied x ↔ ∃ i : ℕ, level μ.val c i = x := by
  by_cases hx : -(K : ℤ) ≤ x
  · let b := (x + K).toNat
    have hb : (b : ℤ) - K = x := by dsimp [b]; omega
    rw [← hb, ← mem_snapshot hK, ← hβ, mem_beta_iff_level μ ht]
  · have hx' : x < -(K : ℤ) := by omega
    refine iff_of_true (occupied_below hK hx') ?_
    let i := (c - 1 - x).toNat
    have hi : t ≤ i := by dsimp [i]; omega
    refine ⟨i, ?_⟩
    rw [level, rowLen_eq_zero (μ.2.trans hi)]
    dsimp [i]
    omega

private def decodeAt (C : Configuration) (K : ℕ) : RowsAtMost (snapshot C K).card :=
  (betaEquiv _).symm ⟨snapshot C K, rfl⟩

/-- Decode using the greatest hole index as the cutoff, for the forward correspondence. -/
private def toChargedPartition (C : Configuration) : YoungDiagram × ℤ :=
  ((decodeAt C C.cutoff).val, C.charge)

private theorem occupied_iff_level (C : Configuration) (x : ℤ) :
    C.Occupied x ↔ ∃ i : ℕ, level (toChargedPartition C).1 (toChargedPartition C).2 i = x :=
  occupied_iff_of_beta C.supports_cutoff (decodeAt C C.cutoff)
    (card_snapshot C.supports_cutoff)
    (congrArg Subtype.val ((betaEquiv _).apply_symm_apply ⟨snapshot C C.cutoff, rfl⟩)) x

private def fromSnapshot (K : ℕ) (B : Finset ℕ) : Configuration where
  particles := (B.filter (K ≤ ·)).image (· - K)
  holes := (range K \ B).image (K - ·)
  zero_notMem_holes := by
    simp only [mem_image, mem_sdiff, mem_range, not_exists, not_and]
    intro b hb _
    omega

private theorem fromSnapshot_supports (K : ℕ) (B : Finset ℕ) :
    (fromSnapshot K B).Supports K := by
  intro s hs
  obtain ⟨b, _, rfl⟩ := mem_image.mp hs
  exact Nat.sub_le _ _

private theorem snapshot_fromSnapshot (K : ℕ) (B : Finset ℕ) :
    snapshot (fromSnapshot K B) K = B := by
  ext b
  rw [mem_snapshot (fromSnapshot_supports K B)]
  by_cases hb : K ≤ b
  · have hn : 0 ≤ (b : ℤ) - K := by omega
    have hnat : ((b : ℤ) - K).toNat = b - K := by omega
    simp only [Configuration.Occupied, ite_eq_left hn, hnat, fromSnapshot, mem_image, mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, hKa⟩, he⟩
      rwa [show b = a by omega]
    · intro h
      exact ⟨b, ⟨h, hb⟩, rfl⟩
  · have hn : ¬ 0 ≤ (b : ℤ) - K := by omega
    have hnat : (-((b : ℤ) - K)).toNat = K - b := by omega
    simp only [Configuration.Occupied, ite_eq_right hn, hnat, fromSnapshot, mem_image,
      mem_sdiff, mem_range]
    have h : (∃ a, (a < K ∧ a ∉ B) ∧ K - a = K - b) ↔ b ∉ B := by
      constructor
      · rintro ⟨a, ⟨ha, hnot⟩, he⟩
        rwa [show b = a by omega]
      · intro hnot
        exact ⟨b, ⟨by omega, hnot⟩, rfl⟩
    simp [h]

private def inverseCutoff (μ : YoungDiagram) (c : ℤ) : ℕ :=
  ((μ.colLen 0 : ℤ) - c).toNat

private def paddedLength (μ : YoungDiagram) (c : ℤ) : ℕ :=
  ((inverseCutoff μ c : ℤ) + c).toNat

private theorem paddedLength_spec (μ : YoungDiagram) (c : ℤ) :
    (paddedLength μ c : ℤ) = inverseCutoff μ c + c ∧ μ.colLen 0 ≤ paddedLength μ c := by
  unfold paddedLength inverseCutoff
  omega

/-- Rebuild the finite beta set at the smallest nonnegative cutoff that fits all rows.
Split its positions at zero and recover the missing negative positions, for the inverse correspondence. -/
def fromChargedPartition (data : YoungDiagram × ℤ) : Configuration :=
  let (μ, c) := data
  let B := betaEquiv (paddedLength μ c) ⟨μ, (paddedLength_spec μ c).2⟩
  fromSnapshot (inverseCutoff μ c) B.val

@[simp] theorem charge_fromChargedPartition (μ : YoungDiagram) (c : ℤ) :
    (fromChargedPartition (μ, c)).charge = c := by
  let B := betaEquiv (paddedLength μ c) ⟨μ, (paddedLength_spec μ c).2⟩
  have h := card_snapshot (fromSnapshot_supports (inverseCutoff μ c) B.val)
  rw [snapshot_fromSnapshot, B.property, (paddedLength_spec μ c).1] at h
  change (fromSnapshot (inverseCutoff μ c) B.val).charge = c
  omega

private theorem occupied_fromChargedPartition (μ : YoungDiagram) (c x : ℤ) :
    (fromChargedPartition (μ, c)).Occupied x ↔ ∃ i : ℕ, level μ c i = x :=
  occupied_iff_of_beta (fromSnapshot_supports _ _) ⟨μ, (paddedLength_spec μ c).2⟩
    (paddedLength_spec μ c).1 (snapshot_fromSnapshot _ _).symm x

private theorem diagram_eq_of_occupied_range {μ ν : YoungDiagram} {c : ℤ}
    (h : ∀ x : ℤ, (∃ i : ℕ, level μ c i = x) ↔ ∃ i : ℕ, level ν c i = x) : μ = ν := by
  let t := max (μ.colLen 0) (ν.colLen 0) + c.natAbs
  let K := ((t : ℤ) - c).toNat
  have hμ : μ.colLen 0 ≤ t := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hν : ν.colLen 0 ≤ t := (le_max_right _ _).trans (Nat.le_add_right _ _)
  have ht : (t : ℤ) = K + c := by dsimp [K, t]; omega
  have eq : (betaEquiv t ⟨μ, hμ⟩).val = (betaEquiv t ⟨ν, hν⟩).val := by
    ext b
    rw [mem_beta_iff_level _ ht, mem_beta_iff_level _ ht]
    exact h _
  exact congrArg Subtype.val ((betaEquiv t).injective (Subtype.ext eq))

/-- Wright's correspondence, with the Young diagram representing the ordinary partition. -/
def wrightEquiv : Configuration ≃ YoungDiagram × ℤ where
  toFun := toChargedPartition
  invFun := fromChargedPartition
  left_inv C := by
    apply Configuration.ext_occupied
    intro x
    rw [occupied_fromChargedPartition, occupied_iff_level C]
  right_inv := by
    rintro ⟨μ, c⟩
    apply Prod.ext
    · apply diagram_eq_of_occupied_range (c := c)
      intro x
      have h := occupied_iff_level (fromChargedPartition (μ, c)) x
      change _ ↔ ∃ i : ℕ,
        level (toChargedPartition (fromChargedPartition (μ, c))).1
          (fromChargedPartition (μ, c)).charge i = x at h
      rw [charge_fromChargedPartition, occupied_fromChargedPartition] at h
      exact h.symm
    · exact charge_fromChargedPartition μ c

/-- The sum of the nonnegative particle positions and the positive hole indices. -/
def Configuration.positionWeight (C : Configuration) : ℤ :=
  (∑ r ∈ C.particles, (r : ℤ)) + ∑ s ∈ C.holes, (s : ℤ)

private theorem sum_holeSlots {C : Configuration} {K : ℕ} (hK : C.Supports K) :
    (∑ b ∈ holeSlots C K, (b : ℤ)) = (C.holes.card : ℤ) * K -
      ∑ s ∈ C.holes, (s : ℤ) := by
  unfold holeSlots
  rw [sum_image (fun s hs u hu he => by
    have h₁ := hK s hs
    have h₂ := hK u hu
    change K - s = K - u at he
    omega)]
  calc
    _ = ∑ s ∈ C.holes, ((K : ℤ) - s) :=
      sum_congr rfl (fun s hs => Int.ofNat_sub (hK s hs))
    _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]

private theorem sum_snapshot {C : Configuration} {K : ℕ} (hK : C.Supports K) :
    (∑ b ∈ snapshot C K, (b : ℤ)) =
      C.positionWeight + C.charge * K + ∑ b ∈ range K, (b : ℤ) := by
  have h := sum_sdiff (f := fun b : ℕ => (b : ℤ)) (holeSlots_subset hK)
  rw [sum_holeSlots hK] at h
  rw [snapshot, sum_union (snapshot_disjoint C K), sum_map]
  change (∑ r ∈ C.particles, ((r + K : ℕ) : ℤ)) +
    (∑ b ∈ range K \ holeSlots C K, (b : ℤ)) = _
  simp only [Nat.cast_add, sum_add_distrib, sum_const, nsmul_eq_mul,
    Configuration.positionWeight, Configuration.charge]
  linear_combination h

private theorem two_sum_range (n : ℕ) :
    (2 : ℤ) * (∑ b ∈ range n, (b : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

/-- Wright's finite sum identity, doubled to express the triangular term over integers. -/
theorem positionWeight_eq (C : Configuration) :
    2 * (C.positionWeight - ((toChargedPartition C).1.card : ℤ)) =
      C.charge * (C.charge - 1) := by
  let K := C.cutoff
  let t := (snapshot C K).card
  let μ := decodeAt C K
  have hb : (betaEquiv t μ).val = snapshot C K :=
    congrArg Subtype.val ((betaEquiv t).apply_symm_apply ⟨snapshot C K, rfl⟩)
  have hc := (beta_sum t μ)
  rw [hb] at hc
  have hcast := congrArg (fun a : ℕ => (a : ℤ)) hc
  push_cast at hcast
  rw [sum_snapshot C.supports_cutoff] at hcast
  have ht : (t : ℤ) = K + C.charge := card_snapshot C.supports_cutoff
  have htSum := two_sum_range t
  rw [ht] at htSum
  have hKSum := two_sum_range K
  change 2 * (C.positionWeight - (μ.val.card : ℤ)) = _
  linear_combination 2 * hcast + htSum - hKSum

end D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Wright

namespace D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim

open scoped BigOperators

structure Charges where
  first : ℤ
  second : ℤ
  third : ℤ
  fourth : ℤ

def Charges.total (t : Charges) : ℤ :=
  t.first + t.second + t.third + t.fourth

def Charges.squares (t : Charges) : ℤ :=
  t.first ^ 2 + t.second ^ 2 + t.third ^ 2 + t.fourth ^ 2

/-- The transform sends the ith charge to half the total minus the reflected charge. -/
def transform (t : Charges) : Charges :=
  let half := t.total / 2
  ⟨half - t.fourth, half - t.third, half - t.second, half - t.first⟩

theorem transform_total (t : Charges) (even : t.total % 2 = 0) :
    (transform t).total = t.total := by
  simp only [Charges.total, transform] at even ⊢
  omega

theorem transform_twice (t : Charges) (even : t.total % 2 = 0) :
    transform (transform t) = t := by
  change Charges.mk
      ((transform t).total / 2 - (t.total / 2 - t.first))
      ((transform t).total / 2 - (t.total / 2 - t.second))
      ((transform t).total / 2 - (t.total / 2 - t.third))
      ((transform t).total / 2 - (t.total / 2 - t.fourth)) = t
  rw [transform_total t even]
  simp only [sub_sub_cancel]

/-- The integer parametrization in step (3) of §5.1. -/
def paperCharges (i j k l : ℤ) : Charges :=
  ⟨-2 * i - j + k + l, k - j, l - j, j⟩

theorem transform_paperCharges (i j k l : ℤ) :
    transform (paperCharges i j k l) = paperCharges j i k l := by
  have half : (paperCharges i j k l).total / 2 = -i - j + k + l := by
    simp only [paperCharges, Charges.total]
    omega
  unfold transform
  dsimp only
  rw [half]
  simp only [paperCharges, Charges.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem transform_squares (t : Charges) (even : t.total % 2 = 0) :
    (transform t).squares = t.squares := by
  have half : 2 * (t.total / 2) = t.total := by omega
  apply sub_eq_zero.mp
  calc
    (transform t).squares - t.squares =
        2 * (t.total / 2) * (2 * (t.total / 2) - t.total) := by
      simp only [transform, Charges.squares]
      generalize t.total / 2 = h
      simp only [Charges.total]
      ring
    _ = 0 := by rw [half, sub_self, mul_zero]

theorem transform_charge (t : Charges) (even : t.total % 2 = 0) :
    (transform t).third + (transform t).fourth = t.third + t.fourth ∧
    (transform t).second + (transform t).fourth = t.second + t.fourth := by
  simp only [transform, Charges.total] at even ⊢
  constructor <;> omega

/-- From particle positions and positive hole indices to the block's original weight. -/
def signedBlockWeight (offset : ℤ) (particles holes : Finset ℕ) : ℤ :=
  (∑ r ∈ particles, (4 * (r : ℤ) + offset)) +
    ∑ s ∈ holes, (4 * (s : ℤ) - offset)

/-- The Wright block weight given the finite particle/hole sum identity. -/
private theorem signedBlockWeight_eq (offset : ℤ) (particles holes : Finset ℕ) (weight : ℕ)
    (h : let charge : ℤ := (particles.card : ℤ) - holes.card
         2 * ((∑ r ∈ particles, (r : ℤ)) + (∑ s ∈ holes, (s : ℤ)) - weight) =
           charge * (charge - 1)) :
    let charge : ℤ := (particles.card : ℤ) - holes.card
    signedBlockWeight offset particles holes =
      4 * (weight : ℤ) + 2 * charge ^ 2 + (offset - 2) * charge := by
  dsimp at h ⊢
  simp only [signedBlockWeight, sub_eq_add_neg, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  linear_combination 2 * h

def coreWeight (partitionWeight : ℕ) (t : Charges) : ℤ :=
  4 * (partitionWeight : ℤ) + 2 * t.squares

def inputWeight (partitionWeight : ℕ) (t : Charges) : ℤ :=
  coreWeight partitionWeight t - t.first - t.second - t.third + t.fourth

def outputWeight (partitionWeight : ℕ) (t : Charges) : ℤ :=
  coreWeight partitionWeight t - 2 * t.first

/-- The block offsets are (1,1,1,3) on input and (0,2,2,2) on output. -/
theorem transform_weight (partitionWeight : ℕ) (t : Charges) (even : t.total % 2 = 0) :
    outputWeight partitionWeight (transform t) = inputWeight partitionWeight t := by
  simp only [outputWeight, inputWeight, coreWeight, transform_squares t even]
  simp only [transform, Charges.total] at even ⊢
  omega

theorem inputWeight_parity (partitionWeight : ℕ) (t : Charges) :
    inputWeight partitionWeight t % 2 = t.total % 2 := by
  unfold inputWeight coreWeight Charges.total
  omega

end D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim

namespace D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Wright

theorem signedBlockWeight_eq (offset : ℤ) (C : Configuration) :
    D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.signedBlockWeight offset C.particles C.holes =
      4 * ((toChargedPartition C).1.card : ℤ) + 2 * C.charge ^ 2
        + (offset - 2) * C.charge :=
  D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Kim.signedBlockWeight_eq offset C.particles C.holes
    (toChargedPartition C).1.card (positionWeight_eq C)

end D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.Wright
