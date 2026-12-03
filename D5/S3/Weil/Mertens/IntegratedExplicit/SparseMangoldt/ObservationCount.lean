/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/ObservationCount
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/ObservationCount
   mirror-E: none(waiver:universal-count-and-support)
   anchors: []
   utility: none
   digest: Exact dyadic counts and locally finite logarithmic support for the Mangoldt samples. -/

import D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Log
import Mathlib.Topology.LocallyFinite

/-!
# Counts and logarithmic support of the sparse Mangoldt observations

The dyadic count uses sample slots starting at block one. Strict interiority of
the cosine nodes determines the cutoff at a power of two and the support in a
closed logarithmic box of width `log 2`.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.ObservationCount

open D5.S3.Analytic.FejerFirstQuadrature (node)
open D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples (label)
open Finset
open scoped Topology

/-- The slot `⟨k, i⟩` uses block `j = k + 1` and its original node index. -/
abbrev Slot := Σ k : ℕ, Fin (k + 1 + 1)

private theorem label_bounds (j : ℕ) (i : Fin (j + 1)) :
    (2 : ℝ) ^ j < label j i ∧ label j i < (2 : ℝ) ^ (j + 1) := by
  let angle := Real.pi * ((i : ℝ) + 1 / 2) / ((j + 1 : ℕ) : ℝ)
  have hindex : (i : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hangle : 0 < angle ∧ angle < Real.pi := by
    refine ⟨by dsimp [angle]; positivity, ?_⟩
    exact (div_lt_iff₀ (by positivity)).2 (mul_lt_mul_of_pos_left (by push_cast; linarith)
      Real.pi_pos)
  have hmem : angle ∈ Set.Icc 0 Real.pi := ⟨hangle.1.le, hangle.2.le⟩
  have hcosUpper : Real.cos angle < 1 := by
    simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hmem hangle.1
  have hcosLower : -1 < Real.cos angle := by
    simpa only [Real.cos_pi] using
      Real.strictAntiOn_cos hmem ⟨Real.pi_pos.le, le_rfl⟩ hangle.2
  have hnode : 1 < node i ∧ node i < 2 := by
    change 1 < 3 / 2 + Real.cos angle / 2 ∧ 3 / 2 + Real.cos angle / 2 < 2
    constructor <;> linarith
  have hpow : 0 < (2 : ℝ) ^ j := by positivity
  simp only [label, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  exact ⟨by simpa only [mul_one] using mul_lt_mul_of_pos_left hnode.1 hpow,
    mul_lt_mul_of_pos_left hnode.2 hpow⟩

private def firstBlocks (J : ℕ) : Finset Slot :=
  (range J).sigma (fun _ => univ)

private theorem firstBlocks_card (J : ℕ) :
    2 * (firstBlocks J).card = J * (J + 3) := by
  simp only [firstBlocks, card_sigma, card_univ, Fintype.card_fin]
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    ring

/-- The slots with unrounded label at most `X`. -/
noncomputable def slotsThrough (X : ℝ) : Finset Slot := by
  classical
  exact (firstBlocks (Nat.log 2 ⌊X⌋₊)).filter (fun p => label (p.1 + 1) p.2 ≤ X)

private theorem mem_slotsThrough (X : ℝ) (p : Slot) :
    p ∈ slotsThrough X ↔ label (p.1 + 1) p.2 ≤ X := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  have hpow : 2 ^ (p.1 + 1) ≤ ⌊X⌋₊ :=
    Nat.le_floor (by exact_mod_cast ((label_bounds _ p.2).1.le.trans h))
  exact mem_sigma.mpr ⟨mem_range.mpr (Nat.le_log_of_pow_le (by decide) hpow), mem_univ _⟩

/-- At the inclusive cutoff `2^(J+1)`, exactly the first `J` blocks contribute. -/
theorem slotsThrough_dyadic_count (J : ℕ) :
    2 * (slotsThrough ((2 : ℝ) ^ (J + 1))).card = J * (J + 3) := by
  have heq : slotsThrough ((2 : ℝ) ^ (J + 1)) = firstBlocks J := by
    ext p
    rw [mem_slotsThrough]
    simp only [firstBlocks, mem_sigma, mem_range, mem_univ, and_true]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra! hJ
      have hpow : (2 : ℝ) ^ (J + 1) ≤ (2 : ℝ) ^ (p.1 + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact (label_bounds _ p.2).1.not_ge (h.trans hpow)
    · exact (label_bounds _ p.2).2.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [heq, firstBlocks_card]

/-- All slots through an arbitrary real cutoff are enumerated exactly. For `X ≥ 2`
their number is bounded by twice the square of the logarithm to base two. -/
theorem slotsThrough_spec (X : ℝ) :
    (∀ p : Slot, p ∈ slotsThrough X ↔ label (p.1 + 1) p.2 ≤ X) ∧
      (2 ≤ X → ((slotsThrough X).card : ℝ) ≤ 2 * (Real.log X / Real.log 2) ^ 2) := by
  classical
  refine ⟨mem_slotsThrough X, fun hX => ?_⟩
  let J := Nat.log 2 ⌊X⌋₊
  have hfloor : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using (show 1 ≤ X by linarith))
  have hpow : (2 : ℝ) ^ J ≤ X :=
    (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊X⌋₊ ≠ 0)
      : (2 : ℝ) ^ J ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ : (J : ℝ) ≤ Real.log X / Real.log 2 := (le_div_iff₀ hlog2).2 hlog
  have hone : 1 ≤ Real.log X / Real.log 2 := by
    exact (le_div_iff₀ hlog2).2 (by simpa using Real.log_le_log (by norm_num) hX)
  have hcard : (slotsThrough X).card ≤ (firstBlocks J).card := card_filter_le _ _
  have hsum := firstBlocks_card J
  have hcast : (2 : ℝ) * (firstBlocks J).card = J * ((J : ℝ) + 3) := by
    exact_mod_cast hsum
  have hproduct : (J : ℝ) * ((J : ℝ) + 3) ≤
      (Real.log X / Real.log 2) * (Real.log X / Real.log 2 + 3) :=
    mul_le_mul hJ (by linarith) (by positivity) (by positivity)
  have hcard' : ((slotsThrough X).card : ℝ) ≤ (firstBlocks J).card := by exact_mod_cast hcard
  have hlast := mul_nonneg (show 0 ≤ Real.log X / Real.log 2 by linarith)
    (show 0 ≤ Real.log X / Real.log 2 - 1 by linarith)
  nlinarith only [hcast, hproduct, hcard', hlast]

/-- The closed support of a slot's logarithmic box. -/
def logBox (p : Slot) : Set ℝ :=
  Set.Icc (Real.log (label (p.1 + 1) p.2)) (Real.log (label (p.1 + 1) p.2) + Real.log 2)

/-- The sample slots active at the logarithmic coordinate `u`. -/
noncomputable def boxSlots (u : ℝ) : Finset Slot := by
  classical
  exact (slotsThrough (Real.exp u)).filter (fun p => u ∈ logBox p)

private theorem log_label_bounds (p : Slot) :
    ((p.1 : ℝ) + 1) * Real.log 2 < Real.log (label (p.1 + 1) p.2) ∧
      Real.log (label (p.1 + 1) p.2) < ((p.1 : ℝ) + 1 + 1) * Real.log 2 := by
  obtain ⟨hl, hu⟩ := label_bounds _ p.2
  have hlo := Real.log_lt_log (by positivity) hl
  have hhi := Real.log_lt_log (lt_trans (by positivity) hl) hu
  rw [Real.log_pow] at hlo hhi
  exact ⟨by simpa using hlo, by simpa using hhi⟩

private theorem mem_boxSlots (u : ℝ) (p : Slot) :
    p ∈ boxSlots u ↔ u ∈ logBox p := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  apply (mem_slotsThrough _ _).2
  exact (Real.log_le_iff_le_exp (lt_trans (by positivity) (label_bounds _ p.2).1)).1 h.1

private theorem block_gap {u : ℝ} {p q : Slot} (hp : u ∈ logBox p) (hq : u ∈ logBox q) :
    q.1 ≤ p.1 + 1 := by
  by_contra! h
  have hgap : (p.1 : ℝ) + 1 + 1 + 1 ≤ (q.1 : ℝ) + 1 := by
    exact_mod_cast (show p.1 + 1 + 1 + 1 ≤ q.1 + 1 by omega)
  have hmul := mul_le_mul_of_nonneg_right hgap (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  linarith [hp.2, hq.1, (log_label_bounds p).2, (log_label_bounds q).1]

/-- The logarithmic boxes are locally finite. A closed window of width `log 2`
selects exactly its active slots, and those slots belong to at most two blocks. -/
theorem box_support :
    LocallyFinite logBox ∧
      ∀ u : ℝ,
        (∀ p : Slot, p ∈ boxSlots u ↔
          Real.log (label (p.1 + 1) p.2) ∈ Set.Icc (u - Real.log 2) u) ∧
        ((boxSlots u).image Sigma.fst).card ≤ 2 := by
  classical
  constructor
  · intro u
    refine ⟨Set.Iio (u + 1), Iio_mem_nhds (by linarith), ?_⟩
    refine (slotsThrough (Real.exp (u + 1))).finite_toSet.subset ?_
    rintro p ⟨v, hv, hnear⟩
    apply (mem_slotsThrough _ _).2
    exact (Real.log_le_iff_le_exp (lt_trans (by positivity) (label_bounds _ p.2).1)).1
      (hv.1.trans hnear.le)
  · intro u
    refine ⟨fun p => (mem_boxSlots u p).trans ?_, ?_⟩
    · change u ∈ Set.Icc _ _ ↔ _ ∈ Set.Icc _ _
      simp only [Set.mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
    · let blocks := (boxSlots u).image Sigma.fst
      change blocks.card ≤ 2
      by_cases h : blocks.Nonempty
      · obtain ⟨p, hp, hmin⟩ := mem_image.mp (min'_mem blocks h)
        calc
          blocks.card ≤ (Icc (blocks.min' h) (blocks.min' h + 1)).card := by
            apply card_le_card
            intro k hk
            obtain ⟨q, hq, hblock⟩ := mem_image.mp hk
            exact mem_Icc.mpr ⟨min'_le blocks k hk, by
              rw [← hblock, ← hmin]
              exact block_gap ((mem_boxSlots u p).1 hp) ((mem_boxSlots u q).1 hq)⟩
          _ = 2 := by rw [Nat.card_Icc]; omega
      · simp [not_nonempty_iff_eq_empty.mp h]

end D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.ObservationCount
