/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionResidueLoss
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionResidueLoss
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One exceptional pattern loses at most three score points, or at most one when offsets agree modulo four. -/

import D5.S3.Combinatorics.Polycubes.GroupedEvenExceptionalColumn

set_option autoImplicit false

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open GroupedEvenExceptionalColumn.Slice

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionResidueLoss

/-- A complete row order with one exceptional occupied pattern loses at most three
score points under rounding. If the row offsets agree modulo four, the loss is at most one. -/
theorem single_exception_residue_loss {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (exception : ↥(groups M))
    (regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2)
    (s : ℝ) (hs : s ∈ realScores M r rows) :
    let off := rowOffset M r (fun i => (rows i).val)
    ∃ p : ℤ, achieves (groupedBest M r rows) p ∧
      let readout := (p : ℝ)
      s - 3 ≤ readout ∧ ((∀ i, (off i - off 0) % 4 = 0) → s - 1 ≤ readout) := by
  classical
  let member := groupMember rows
  let cap : ↥(groups M) → ℤ := groupCapacity r
  let off := rowOffset M r (fun i => (rows i).val)
  let offset := orientedOffset member off cap
  let B := opposedCol member
  let shift (i : Fin (m + 1)) := offset i - offset 0
  let d (i : Fin (m + 1)) := shift i / 4
  let rem (i : Fin (m + 1)) := shift i % 4
  let uniform := ∀ i, (off i - off 0) % 4 = 0
  let loss : ℤ := if uniform then 0 else 2
  have residue (i : Fin (m + 1)) : rem i = (off i - off 0) % 4 :=
    oriented_residue member off cap i
  have rem_bounds (i : Fin (m + 1)) : 0 ≤ rem i ∧ rem i ≤ loss := by
    have parity := offsets_same_parity M r rows i
    change off i % 2 = off 0 % 2 at parity
    by_cases h : uniform
    · simp [loss, h, residue i, h i]
    · rw [residue i]
      simp only [loss, ite_eq_right h]
      omega
  have score_eq (x : ↥(groups M) → ℝ) (i : Fin (m + 1)) :
      orientedRow member off cap x i =
        (offset 0 : ℝ) + (rem i : ℝ) + orientedScore B d x i := by
    have decomp : offset i = offset 0 + 4 * d i + rem i := by
      dsimp [d, rem, shift]
      omega
    unfold orientedRow orientedScore
    have bit_cast (g : ↥(groups M)) :
        (B i g : ℝ) = if member i g ≠ member 0 g then 1 else 0 := by
      by_cases h : member i g ≠ member 0 g <;> simp [B, opposedCol, h]
    simp_rw [bit_cast]
    change (offset i : ℝ) + 2 * (∑ g, x g) -
      4 * (∑ g, (if member i g ≠ member 0 g then (1 : ℝ) else 0) * x g) = _
    rw [decomp]
    push_cast
    ring
  obtain ⟨x, xbox, hrow⟩ := hs
  let y := reflect member (fun g => (cap g : ℝ)) x
  have ybox := reflect_bounds member (fun g => (cap g : ℝ)) x xbox
  have score (i : Fin (m + 1)) :
      s - (offset 0 : ℝ) - (loss : ℝ) ≤ orientedScore B d y i := by
    have row := hrow i
    change s ≤ originalRows member off x i at row
    have same := orient_exact (R := ℝ) member off cap y i
    change originalRows member off
      (reflect member (fun g => (cap g : ℝ)) (reflect member (fun g => (cap g : ℝ)) x)) i = _ at same
    rw [reflect_involutive, score_eq] at same
    have hrem : (rem i : ℝ) ≤ (loss : ℝ) := by exact_mod_cast (rem_bounds i).2
    linarith
  have bit (i : Fin (m + 1)) (g : ↥(groups M)) : B i g = 0 ∨ B i g = 1 := by
    by_cases h : member i g ≠ member 0 g <;> simp [B, opposedCol, h]
  have interval (i j l : Fin (m + 1)) (g : ↥(groups M)) (hg : g ≠ exception) :
      i ≤ j → j ≤ l → B i g = 1 → B l g = 1 → B j g = 1 := by
    let column := fun a (_ : Unit) => member a g
    exact opposedCol_interval column (fun ⟨⟩ => regular g hg) i j l ()
  obtain ⟨z, box, attained⟩ := one_column_slice_rounding B cap d exception bit interval y ybox
    (s - (offset 0 : ℝ) - (loss : ℝ)) score
  let values (i : Fin (m + 1)) : ℤ := orientedRow member off cap z i
  let p := rowMinimum values
  have p_le := (le_rowMinimum values p).mp le_rfl
  have grid : achieves (groupedBest M r rows) p :=
    (cover_oriented_threshold M r rows complete p).mpr ⟨z, box, p_le⟩
  obtain ⟨i, hp⟩ := row_minimum_attained values
  change p = values i at hp
  have cast : (values i : ℝ) = orientedRow member off cap (fun g => (z g : ℝ)) i := by
    simp only [values, orientedRow, Int.cast_id, Int.cast_sub, Int.cast_add,
      Int.cast_mul, Int.cast_sum, Int.cast_ofNat, apply_ite, Int.cast_one, Int.cast_zero]
  have score_ge : s - (loss : ℝ) - 1 ≤ (p : ℝ) := by
    rw [hp, cast, score_eq]
    have hrem : (0 : ℝ) ≤ rem i := by exact_mod_cast (rem_bounds i).1
    linarith [attained i]
  have hloss : (loss : ℝ) ≤ 2 := by
    by_cases h : uniform <;> simp [loss, h]
  refine ⟨p, grid, by linarith, fun h => ?_⟩
  have hu : uniform := h
  have hzero : (loss : ℝ) = 0 := by simp [loss, hu]
  linarith

end D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionResidueLoss
