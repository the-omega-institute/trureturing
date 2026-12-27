/- GID: D5/S3/Combinatorics/Polycubes/GroupedEvenExceptionalColumn
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedEvenExceptionalColumn
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Round]
   utility: none
   digest: At even radius one exceptional group can be rounded before integral interval optimization. -/

import D5.S3.Combinatorics.Polycubes.IntervalGroupedScore
import Mathlib.Algebra.Order.Round

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedEvenExceptionalColumn

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill ParityScoreRounding

private def orientedScore {G : Type*} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ) (d : Fin (m + 1) → ℤ) (y : G → ℝ)
    (i : Fin (m + 1)) : ℝ :=
  4 * (d i : ℝ) + 2 * (∑ g, y g) - 4 * ∑ g, (B i g : ℝ) * y g

private theorem one_column_slice_rounding {G : Type*} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ) (cap : G → ℤ) (d : Fin (m + 1) → ℤ)
    (exception : G)
    (bit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (interval : ∀ i j k g, g ≠ exception →
      i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (y : G → ℝ) (box : ∀ g, 0 ≤ y g ∧ y g ≤ (cap g : ℝ))
    (s : ℝ) (hscore : ∀ i, s ≤ orientedScore B d y i) :
    ∃ z : G → ℤ, (∀ g, 0 ≤ z g ∧ z g ≤ cap g) ∧
      ∀ i, s - 1 ≤ orientedScore B d (fun g => (z g : ℝ)) i := by
  classical
  let G' := {g : G // g ≠ exception}
  let C : Matrix (Fin (m + 1)) G' ℤ := fun i g => B i g.val
  let t : ℤ := round (y exception)
  let off (i : Fin (m + 1)) := d i - B i exception * t
  let y' (g : G') := y g.val
  have lo : 0 ≤ t := by
    dsimp only [t]
    rw [round_eq]
    exact Int.floor_nonneg.mpr (by linarith [(box exception).1])
  have hi : t ≤ cap exception := by
    dsimp only [t]
    rw [round_eq]
    exact Int.floor_le_iff.mpr (by linarith [(box exception).2])
  have rounderr := abs_le.mp (abs_sub_round (y exception))
  have splitSum (f : G → ℝ) : (∑ g, f g) = f exception + ∑ g : G', f g.val := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ exception), add_comm]
    congr 1
    exact (Finset.sum_subtype (univ.erase exception)
      (p := fun g => g ≠ exception) (fun g => by simp) f)
  let height := (s - 1 - 2 * (t : ℝ) - 2 * ∑ g, y' g) / 4
  have rows (i : Fin (m + 1)) :
      height + ∑ g, (C i g : ℝ) * y' g ≤ (off i : ℝ) := by
    have hs := hscore i
    rw [orientedScore, splitSum y, splitSum (fun g => (B i g : ℝ) * y g)] at hs
    dsimp [height, C, y', off]
    push_cast
    rcases bit i exception with h | h <;> rw [h] at hs ⊢ <;> push_cast at hs ⊢ <;>
      linarith [rounderr.1, rounderr.2]
  obtain ⟨a, b, bbox, brows, optimal⟩ :=
    interval_height_optimization C (fun g => cap g.val) off
      (fun i g => bit i g.val)
      (fun i j k g => interval i j k g.val g.property)
      (fun g => by exact_mod_cast (box g.val).1.trans (box g.val).2)
  let z (g : G) : ℤ := if h : g = exception then t else b ⟨g, h⟩
  refine ⟨z, ?_, ?_⟩
  · intro g
    by_cases h : g = exception
    · subst g
      simpa [z] using And.intro lo hi
    · simpa [z, h] using bbox ⟨g, h⟩
  · intro i
    have opt := optimal height y' (fun g => box g.val) rows
    have row : (a : ℝ) + ∑ g : G', (C i g : ℝ) * (b g : ℝ) ≤ (off i : ℝ) := by
      exact_mod_cast brows i
    have zval (g : G') : z g.val = b g := dite_eq_right g.property
    have zt : z exception = t := dite_eq_left rfl
    rw [orientedScore, splitSum (fun g => (z g : ℝ)),
      splitSum (fun g => (B i g : ℝ) * (z g : ℝ)), zt]
    simp only [zval]
    dsimp [height, C, off] at opt row
    push_cast at row
    linarith

private theorem grouped_real_threshold_with_one_exception {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (onto : Function.Surjective rows)
    (exception : ↥(groups M))
    (bound : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2)
    (even : r % 2 = 0) (s : ℝ) (hs : s ∈ realScores M r rows) :
    ∃ p : ℤ, p % 2 = 0 ∧ achieves (groupedBest M r rows) p ∧ s - 1 ≤ (p : ℝ) := by
  classical
  let member := groupMember rows
  let cap : ↥(groups M) → ℤ := groupCapacity r
  let off := rowOffset M r (fun j => (rows j).val)
  let o := orientedOffset member off cap
  let B := opposedCol member
  let d := fun i => (o i - o 0) / 4
  have off_eq (i : Fin (m + 1)) : off i = 0 := by
    simp [off, rowOffset, low, even]
  have o_eq (i : Fin (m + 1)) : o i = 4 * d i + o 0 := by
    have h := oriented_residue member off cap i
    change (o i - o 0) % 4 = (off i - off 0) % 4 at h
    rw [off_eq, off_eq, sub_self] at h
    dsimp [d]
    omega
  have o_even : o 0 % 2 = 0 := by
    dsimp only [o, orientedOffset]
    rw [off_eq]
    omega
  have hbit (i : Fin (m + 1)) (g : ↥(groups M)) : B i g = 0 ∨ B i g = 1 := by
    by_cases h : member i g ≠ member 0 g <;> simp [B, opposedCol, h]
  have intervals : ∀ i j k g, g ≠ exception →
      i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1 := by
    intro i j k g ne
    let col := fun a (_ : Unit) => member a g
    have bnd : ∀ u : Unit, (changes col u).card ≤ 2 := by
      rintro ⟨⟩
      exact bound g ne
    exact opposedCol_interval col bnd i j k ()
  have score_eq (y : ↥(groups M) → ℝ) (i : Fin (m + 1)) :
      orientedRow member off cap y i = (o 0 : ℝ) + orientedScore B d y i := by
    unfold orientedRow orientedScore
    have bit_cast (g : ↥(groups M)) : (B i g : ℝ) =
        if member i g ≠ member 0 g then 1 else 0 := by
      by_cases h : member i g ≠ member 0 g <;> simp [B, opposedCol, h]
    simp_rw [bit_cast]
    change (o i : ℝ) + 2 * (∑ g, y g) -
      4 * (∑ g, (if member i g ≠ member 0 g then (1 : ℝ) else 0) * y g) = _
    rw [o_eq]
    push_cast
    ring
  obtain ⟨x, hx, hxrows⟩ := hs
  let y := reflect member (fun g => (cap g : ℝ)) x
  have ybox := reflect_bounds member (fun g => (cap g : ℝ)) x hx
  have sy (i : Fin (m + 1)) : s - (o 0 : ℝ) ≤ orientedScore B d y i := by
    have eqn := orient_exact (R := ℝ) member off cap y i
    change originalRows member off (reflect member (fun g => (cap g : ℝ))
      (reflect member (fun g => (cap g : ℝ)) x)) i = _ at eqn
    rw [reflect_involutive, score_eq] at eqn
    have h : s ≤ originalRows member off x i := hxrows i
    linarith
  obtain ⟨z, zbox, zrows⟩ := one_column_slice_rounding B cap d exception hbit intervals
    y ybox (s - (o 0 : ℝ)) sy
  let values (i : Fin (m + 1)) := orientedRow member off cap z i
  let p := rowMinimum values
  have p_le := (le_rowMinimum values p).mp le_rfl
  have roundedBest : achieves (groupedBest M r rows) p :=
    (cover_oriented_threshold M r rows onto p).mpr ⟨z, zbox, p_le⟩
  have row_even (i : Fin (m + 1)) : values i % 2 = 0 := by
    change orientedRow member off cap z i % 2 = 0
    simp only [orientedRow, Int.cast_id]
    change (o i + 2 * (∑ g, z g) -
      4 * ∑ g, (if member i g ≠ member 0 g then 1 else 0) * z g) % 2 = 0
    rw [o_eq]
    omega
  have pmem : p ∈ univ.image values := min'_mem _ _
  obtain ⟨i, _, heq⟩ := mem_image.mp pmem
  change values i = p at heq
  refine ⟨p, heq ▸ row_even i, roundedBest, ?_⟩
  rw [← heq]
  have row_cast : (values i : ℝ) =
      orientedRow member off cap (fun g => (z g : ℝ)) i := by
    simp only [values, orientedRow, Int.cast_id, Int.cast_sub, Int.cast_add,
      Int.cast_mul, Int.cast_sum, Int.cast_ofNat, apply_ite, Int.cast_one, Int.cast_zero]
  rw [row_cast, score_eq]
  linarith [zrows i]

private theorem floor_of_even_grid_with_one_unit_loss (b p : ℤ) (s : ℝ)
    (bEven : b % 2 = 0) (pEven : p % 2 = 0)
    (upper : (p : ℝ) ≤ s) (lower : s - 1 ≤ (p : ℝ)) :
    ⌊((b : ℝ) + s) / 2⌋ = (b + p) / 2 := by
  let q := (b + p) / 2
  have sum_eq : b + p = 2 * q := by
    dsimp [q]
    omega
  have e : (b : ℝ) + (p : ℝ) = 2 * (q : ℝ) := by
    exact_mod_cast sum_eq
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩


private theorem grouped_even_tick_with_one_exception {k m r : ℕ} (D : ℕ)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (onto : Function.Surjective rows)
    (exception : ↥(groups M))
    (bound : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2)
    (even : r % 2 = 0) :
    ∃ s : ℝ, IsGreatest (realScores M r rows) s ∧
      rectangleTick D r M rows = some (⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + s) / 2⌋.toNat) := by
  classical
  let member := groupMember rows
  let cap : ↥(groups M) → ℤ := groupCapacity r
  let off := rowOffset M r (fun j => (rows j).val)
  let A (i : Fin (m + 1)) (g : ↥(groups M)) : ℝ := 2 * (coeff (member i g) : ℝ)
  let C := boundedScore (fun _ : ↥(groups M) => 0) (fun g => (cap g : ℝ)) A (fun i => (off i : ℝ))
  have cap_nonneg (g : ↥(groups M)) : 0 ≤ cap g := Int.natCast_nonneg _
  have zeroOff (i : Fin (m + 1)) : off i = 0 := by simp [off, rowOffset, low, even]
  have isScore (s : ℝ) (x : ↥(groups M) → ℝ) :
      (fun h : Option ↥(groups M) => h.elim s x) ∈ C ↔
        (∀ g, 0 ≤ x g ∧ x g ≤ (cap g : ℝ)) ∧
        ∀ i, s ≤ originalRows member off x i := by
    unfold C boundedScore originalRows A
    simp_rw [Set.mem_ofPred_eq, Set.mem_Icc, Option.elim_some, Option.elim_none, mul_assoc, ← mul_sum]
  have hne : C.Nonempty := by
    refine ⟨_, (isScore 0 (fun _ => 0)).2 ⟨fun g => ⟨le_rfl, ?_⟩, fun i => ?_⟩⟩
    · exact_mod_cast cap_nonneg g
    · simp [originalRows, zeroOff]
  obtain ⟨pt, hm, hmax⟩ := best_score_vertex _ _ _ _ hne
  have rebuild : (fun h : Option ↥(groups M) => h.elim (pt none) (fun g => pt (some g))) = pt := by
    funext i
    cases i <;> rfl
  have smax : IsGreatest (realScores M r rows) (pt none) := by
    refine ⟨⟨_, (isScore _ _).1 (rebuild ▸ hm.1)⟩, ?_⟩
    rintro u ⟨x, hx⟩
    exact hmax _ ((isScore u x).2 hx)
  obtain ⟨p, _, ⟨grid, hGrid, leGrid⟩, lowGrid⟩ :=
    grouped_real_threshold_with_one_exception M rows onto exception bound even (pt none) smax.1
  obtain ⟨z, zbox, zrows⟩ :=
    (cover_oriented_threshold M r rows onto grid).mp ⟨grid, hGrid, le_rfl⟩
  let vals (i : Fin (m + 1)) := orientedRow member off cap z i
  let v := rowMinimum vals
  have hv (i : Fin (m + 1)) : v ≤ vals i := (le_rowMinimum vals v).1 le_rfl i
  have grid_eq : grid = v := by
    apply le_antisymm
    · exact (le_rowMinimum vals grid).2 zrows
    · obtain ⟨a, ha, hb⟩ := (cover_oriented_threshold M r rows onto v).mpr ⟨z, zbox, hv⟩
      rw [hGrid] at ha
      exact (Option.some.inj ha).symm ▸ hb
  have grid_even : grid % 2 = 0 := by
    obtain ⟨i, hi⟩ := row_minimum_attained vals
    rw [grid_eq, show v = vals i from hi]
    simp only [vals, orientedRow, Int.cast_id, orientedOffset, zeroOff, zero_add]
    omega
  let x := reflect member (fun g => (cap g : ℝ)) (fun g => (z g : ℝ))
  have zx (g : ↥(groups M)) : 0 ≤ (z g : ℝ) ∧ (z g : ℝ) ≤ (cap g : ℝ) := by
    exact_mod_cast zbox g
  have upper : (grid : ℝ) ≤ pt none := by
    refine smax.2 ⟨x, reflect_bounds member _ _ zx, ?_⟩
    intro i
    rw [orient_exact (R := ℝ) member off cap]
    have ge := zrows i
    change grid ≤ orientedRow member off cap z i at ge
    have castRow : ((orientedRow (R := ℤ) member off cap z i : ℤ) : ℝ) =
        orientedRow member off cap (fun g => (z g : ℝ)) i := by
      simp only [orientedRow, Int.cast_id, Int.cast_sub, Int.cast_add,
        Int.cast_mul, Int.cast_sum, Int.cast_ofNat, apply_ite, Int.cast_one, Int.cast_zero]
    rw [← castRow]
    exact_mod_cast ge
  let base : ℤ := 2 * (r + 1) * D - (k : ℤ) * r
  have rEven : (r : ℤ) % 2 = 0 := by exact_mod_cast even
  have baseEven : base % 2 = 0 := by
    dsimp [base]
    simp [Int.sub_emod, Int.mul_emod, rEven]
  have baseCast : (base : ℝ) = 2 * ((r : ℝ) + 1) * D - (k : ℝ) * r := by
    dsimp [base]
    push_cast
    ring
  have low' : pt none - 1 ≤ (grid : ℝ) := lowGrid.trans (by exact_mod_cast leGrid)
  have floor := floor_of_even_grid_with_one_unit_loss base grid (pt none) baseEven grid_even upper low'
  refine ⟨pt none, smax, ?_⟩
  rw [rectangleTick, hGrid, ← baseCast, floor]
  rfl

/-- At even radius a single occupied group may violate the two-change bound without changing the floored tick. -/
theorem grouped_even_tick_with_at_most_one_exception {k m r : ℕ} (D : ℕ)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (onto : Function.Surjective rows)
    (bound : ∀ g h, 2 < (changes (groupMember rows) g).card →
      2 < (changes (groupMember rows) h).card → g = h)
    (even : r % 2 = 0) :
    ∃ s : ℝ, IsGreatest (realScores M r rows) s ∧
      rectangleTick D r M rows = some (⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + s) / 2⌋.toNat) := by
  classical
  by_cases h : ∃ g, 2 < (changes (groupMember rows) g).card
  · obtain ⟨g, hg⟩ := h
    refine grouped_even_tick_with_one_exception D M rows onto g (fun j ne => ?_) even
    exact le_of_not_gt (fun hj => ne (bound j g hj hg))
  · have hAll (g : ↥(groups M)) : (changes (groupMember rows) g).card ≤ 2 :=
      le_of_not_gt (fun hg => h ⟨g, hg⟩)
    have offsets (i : Fin (m + 1)) : rowOffset M r (fun j => (rows j).val) i = 0 := by
      simp [rowOffset, low, even]
    have aligned (i : Fin (m + 1)) :
        (rowOffset M r (fun j => (rows j).val) i -
          rowOffset M r (fun j => (rows j).val) 0) % 4 = 0 := by
      simp [offsets]
    obtain ⟨a, b, _, _, grid, real⟩ := grouped_best_eq_residue_max M r rows onto hAll
    let s := max a b
    let base : ℤ := 2 * (r + 1) * D - (k : ℤ) * r + s
    have baseCast : (base : ℝ) = 2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + (s : ℝ) := by
      dsimp [base]
      push_cast
      ring
    refine ⟨(s : ℝ), (real aligned).2, ?_⟩
    rw [rectangleTick, grid, ← baseCast, show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num,
      Int.floor_div_cast_of_nonneg (by decide : (0 : ℤ) ≤ 2), Int.floor_intCast]
    rfl

namespace Slice
export D5.S3.Combinatorics.Polycubes.GroupedEvenExceptionalColumn (orientedScore one_column_slice_rounding)
end Slice

end D5.S3.Combinatorics.Polycubes.GroupedEvenExceptionalColumn
