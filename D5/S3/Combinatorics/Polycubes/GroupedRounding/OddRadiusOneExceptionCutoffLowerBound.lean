/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionCutoffLowerBound
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionCutoffLowerBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted rectangles force a linear lower bound on the uniform odd-radius period onset. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddBlockThresholdModel
import D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction
import D5.S3.Combinatorics.Polycubes.OrderedFillProbe
import D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch
import Mathlib.Data.Fin.Embedding

set_option autoImplicit false

open D5.S3.Combinatorics.Polycubes.GroupedRounding

namespace WeightedRectangle

open Finset D5.S3.Combinatorics.Polycubes
open CooperativeFillTime ConvexFillRate OrderedFillProbe FillTimePeriodicity OddBoundaryCapacity
open GroupedFillTick IntervalGroupedScore MembershipParityFill

variable {k : ℕ} (weights : Fin k → ℕ) (quota : ℕ)

private def left (k : ℕ) : Fin k → ℕ := fun _ => 1

private def right : Fin k → ℕ := fun i => 1 + weights i

private theorem all_axes : bilateralAxes (left k) (right weights) = univ := by
  ext i
  simp [bilateralAxes, left, right]

private def axis : Fin k ≃ Axis (left k) (right weights) where
  toFun i := ⟨i, by rw [all_axes]; exact mem_univ i⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private theorem margin_eq (i : Fin k) :
    marginGap (left k) (right weights) (axis weights i) = (weights i : ℤ) := by
  unfold marginGap
  change |(1 : ℤ) - ((1 + weights i : ℕ) : ℤ)| = _
  push_cast
  rw [show 1 - (1 + (weights i : ℤ)) = -(weights i : ℤ) by ring, abs_neg,
    abs_of_nonneg (by positivity)]

private theorem base_eq : baseCapacity (left k) (right weights) = 2*(k : ℤ) + ∑ i, (weights i : ℤ) := by
  unfold baseCapacity
  simp only [all_axes, mem_univ, ↓reduceIte, left, right, Nat.cast_add, Nat.cast_one]
  simp_rw [← add_assoc, show (1 : ℤ) + 1 = 2 by decide]
  rw [sum_add_distrib]
  simp [Fintype.card_fin, mul_comm]

private theorem reachable (enough : quota ≤ ∑ i, weights i) :
    (feasibleVectors (left k) (right weights) (k+quota)).Nonempty := by
  let signs : Fin k → Bool := fun _ => true
  refine ⟨_, signs, ?_, rfl⟩
  unfold feasible orientedCapacity
  simp only [all_axes, mem_univ, ↓reduceIte, signs, right]
  rw [sum_add_distrib]
  simpa [Fintype.card_fin] using enough

private theorem weight_sign (b : Fin k → Bool) :
    2*(quota : ℤ) - (∑ i, (weights i : ℤ)) ≤ weighted (fun i => (weights i : ℤ))
        (fun i => if b i then 1 else -1) ↔
      quota ≤ ∑ i ∈ posSet (fun i => if b i then 1 else -1), weights i := by
  have signed (i : Fin k) :
      (weights i : ℤ) * (if b i then 1 else -1) =
        2 * (if b i then (weights i : ℤ) else 0) - weights i := by
    cases b i <;> simp [sub_eq_add_neg, two_mul]
  have filter_eq : (univ.filter fun i : Fin k => b i = true) =
      posSet (fun i => if b i then (1 : ℤ) else -1) := by
    ext i
    cases b i <;> simp [posSet, *]
  unfold weighted
  simp_rw [signed]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, filter_eq]
  have cast_pos : (∑ i ∈ posSet (fun i => if b i then (1 : ℤ) else -1), (weights i : ℤ)) =
      ((∑ i ∈ posSet (fun i => if b i then (1 : ℤ) else -1), weights i : ℕ) : ℤ) := by
    norm_cast
  rw [cast_pos]
  omega

private theorem winning_pos {S : Finset (Fin k)} :
    S ∈ (thresholdSigns (marginGap (left k) (right weights) ∘ axis weights)
      (2 * ((k+quota : ℕ) : ℤ) - baseCapacity (left k) (right weights))).image posSet ↔
      quota ≤ ∑ i ∈ S, weights i := by
  have eq : marginGap (left k) (right weights) ∘ axis weights = fun i => (weights i : ℤ) :=
    funext (margin_eq weights)
  have quotaEq : 2 * ((k+quota : ℕ) : ℤ) - baseCapacity (left k) (right weights) =
      2*(quota : ℤ) - ∑ i, (weights i : ℤ) := by rw [base_eq]; push_cast; ring
  rw [eq, quotaEq]
  constructor
  · rintro membership
    obtain ⟨_, hf, rfl⟩ := mem_image.mp membership
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hf
    exact (weight_sign weights quota b).mp (mem_filter.mp hb).2
  · intro win
    let b : Fin k → Bool := fun i => decide (i ∈ S)
    have same : posSet (fun i => if b i then (1 : ℤ) else -1) = S := by
      ext i
      by_cases hi : i ∈ S <;> simp [posSet, b, hi]
    refine mem_image.mpr ⟨_, mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩, same⟩
    exact (weight_sign weights quota b).mpr (same.symm ▸ win)

/-- Exact physical timing for a weighted feasible cover of a reachable rectangle. -/
private theorem least_tick {m : ℕ} (M : Finset (Finset (Fin k))) (rows : Fin (m+1) → ↥M)
    (complete : Function.Surjective rows) (covers : ∀ S,
      (∃ j, (rows j).val ⊆ S) ↔ quota ≤ ∑ i ∈ S, weights i)
    (r : ℕ) (p : ℤ) (optimum : groupedBest M r rows = some p) :
    IsLeast {n | AttainableBy (left k) (right weights) (r+1) (k+quota) n}
      (((2 * ((r : ℤ)+1) * ((k+quota : ℕ) : ℤ) - (k : ℤ) * (r : ℤ) + p) / 2).toNat) := by
  have enough : quota ≤ ∑ i, weights i := (covers univ).mp ⟨0, subset_univ _⟩
  have reach := reachable weights quota enough
  have axes : (bilateralAxes (left k) (right weights)).card ≤ k+quota := by simp [all_axes]
  let family := (thresholdSigns (marginGap (left k) (right weights) ∘ axis weights)
    (2 * ((k+quota : ℕ) : ℤ) - baseCapacity (left k) (right weights))).image posSet
  have subset : M ⊆ family := by
    intro S hs
    obtain ⟨j, eq⟩ := complete ⟨S, hs⟩
    have same : (rows j).val = S := congrArg Subtype.val eq
    exact (winning_pos weights quota).mpr ((covers S).mp ⟨j, same ▸ Subset.rfl⟩)
  have covered : ∀ S ∈ family, ∃ U ∈ M, U ⊆ S := by
    intro S hs
    obtain ⟨j, sub⟩ := (covers S).mpr ((winning_pos weights quota).mp hs)
    exact ⟨(rows j).val, (rows j).property, sub⟩
  obtain ⟨_, _, _, _, N, hN, _⟩ := optimal_fill_rate (left k) (right weights) (k+quota) axes reach
  have optimal := hN (r+1) (by omega)
  have least : IsLeast {n | AttainableBy (left k) (right weights) (r+1) (k+quota) n} (N (r+1)) :=
    ⟨optimal.1, optimal.2.1⟩
  have tick := rectangle_tick_eq (left k) (right weights) (k+quota) r (N (r+1)) (axis weights)
    (signFamily_nonempty (left k) (right weights) (k+quota) reach) axes M rows complete
    subset covered optimal.1 optimal.2.1
  unfold rectangleTick at tick
  rw [optimum, Option.map_some, Option.some.injEq] at tick
  exact tick ▸ least

end WeightedRectangle

namespace OddBlockCutoff

open D5.S3.Combinatorics.Polycubes
open ConvexFillRate IntervalGroupedScore GroupedFillTick
open OddBlockThresholdModel

private def distance (a : ℕ) : ℕ := 2*a+6 + 29*(2*a+1)

private abbrev left (a : ℕ) := WeightedRectangle.left (2*a+6)
private abbrev right {a : ℕ} (base : WeightedCover a) := WeightedRectangle.right base.weights

private def discrepancy (a h : ℕ) : ℤ := if a < h ∧ ((h : ℤ) - a) % 2 = 1 then 1 else 0

private noncomputable def relaxed (a h : ℕ) (base : WeightedCover a) : ℤ :=
  ⌊(2 * (((2*h+1 : ℕ) : ℝ) + 1) * (distance a : ℝ) - ((2*a+6 : ℕ) : ℝ) * ((2*h+1 : ℕ) : ℝ) +
    sSup (realScores base.cover (2*h+1) base.rows)) / 2⌋

private def offset (a h : ℕ) : ℤ :=
  (2*(h : ℤ)+2) * (distance a : ℤ) - ((a : ℤ)+3) * (2*(h : ℤ)+1)

private theorem offset_large (a h : ℕ) : 2*(a : ℤ) ≤ offset a h := by
  unfold offset distance
  push_cast
  have nonnegA : (0 : ℤ) ≤ a := by omega
  have nonnegH : (0 : ℤ) ≤ h := by omega
  nlinarith [mul_nonneg nonnegA nonnegH]

private theorem tick_of_score (a h : ℕ) (s : ℤ) :
    (2 * (((2*h+1 : ℕ) : ℤ) + 1) * (distance a : ℤ) - ((2*a+6 : ℕ) : ℤ) * ((2*h+1 : ℕ) : ℤ) +
      s) / 2 = offset a h + s / 2 := by
  have eq : (2 * (((2*h+1 : ℕ) : ℤ) + 1) * (distance a : ℤ) - ((2*a+6 : ℕ) : ℤ) * ((2*h+1 : ℕ) : ℤ) +
      s) = 2 * offset a h + s := by unfold offset; push_cast; ring
  rw [eq]
  omega

/-- The gap between the floored relaxation and the earliest physical tick at every odd radius. -/
private theorem physical_gap (a h : ℕ) (base : WeightedCover a) : ∃ n, IsLeast {u | AttainableBy (left a) (right base) (2*h+2) (distance a) u} n ∧
    relaxed a h base = n + discrepancy a h := by
  have least := WeightedRectangle.least_tick base.weights (29*(2*a+1)) base.cover base.rows
    base.complete base.wins (2*h+1) _ (base.gridOptimum h)
  change IsLeast {u | AttainableBy (left a) (right base) (2*h+2) (distance a) u} _ at least
  refine ⟨_, least, ?_⟩
  unfold relaxed
  rw [(base.realOptimum h).csSup_eq]
  have eq : (2 * (((2*h+1 : ℕ) : ℝ) + 1) * (distance a : ℝ) - ((2*a+6 : ℕ) : ℝ) * ((2*h+1 : ℕ) : ℝ) +
      (OddBlockThresholdModel.realBest a h : ℝ)) / 2 =
    ((2 * (((2*h+1 : ℕ) : ℤ) + 1) * (distance a : ℤ) - ((2*a+6 : ℕ) : ℤ) * ((2*h+1 : ℕ) : ℤ) +
      OddBlockThresholdModel.realBest a h : ℤ) : ℝ) / (2 : ℕ) := by push_cast; ring
  rw [eq, Int.floor_div_natCast, Int.floor_intCast]
  change (2 * (((2*h+1 : ℕ) : ℤ) + 1) * (distance a : ℤ) - ((2*a+6 : ℕ) : ℤ) * ((2*h+1 : ℕ) : ℤ) +
      OddBlockThresholdModel.realBest a h) / 2 =
    (((2 * (((2*h+1 : ℕ) : ℤ) + 1) * (distance a : ℤ) - ((2*a+6 : ℕ) : ℤ) * ((2*h+1 : ℕ) : ℤ) +
      OddBlockThresholdModel.gridBest a h) / 2).toNat : ℤ) + discrepancy a h
  simp only [tick_of_score]
  have base := offset_large a h
  unfold OddBlockThresholdModel.gridBest OddBlockThresholdModel.realBest discrepancy
  split_ifs <;> omega

/-- The integer cutoff is `2*a`, with a failing step from radius `2*a-1`. -/
private theorem least_period_cutoff (a : ℕ) (positive : 1 ≤ a) :
    IsLeast {cut : ℕ | ∀ h : ℕ, cut ≤ 2*h+1 → discrepancy a (h+2) = discrepancy a h} (2*a) := by
  constructor
  · intro h radius
    have hLarge : a ≤ h := by omega
    have next : a < h+2 := by omega
    by_cases boundary : h = a
    · subst h
      simp [discrepancy]
    · have strict : a < h := by omega
      have parity : ((h : ℤ)+2-a)%2 = ((h : ℤ)-a)%2 := by omega
      simp [discrepancy, strict, next, parity]
  · intro cut period
    by_contra! early
    have step := period (a-1) (by omega)
    have hLeft : ¬a < a-1 := by omega
    have hRight : a < a-1+2 := by omega
    have odd : (((a-1 : ℕ) : ℤ)+2-a)%2 = 1 := by omega
    simp [discrepancy, hLeft, hRight, odd] at step


end OddBlockCutoff

namespace UnanimousAxisProbe

open Finset
open D5.S3.Combinatorics.Polycubes
open MembershipParityFill GroupedFillTick IntervalRowFiber IntervalGroupedScore

private def liftRow {k : ℕ} (S : Finset (Fin k)) : Finset (Fin (k+1)) :=
  insert 0 (S.map (Fin.succEmb k))

private theorem zero_mem {k : ℕ} (S : Finset (Fin k)) : 0 ∈ liftRow S := by
  simp [liftRow]

private theorem succ_mem {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    i.succ ∈ liftRow S ↔ i ∈ S := by
  simp [liftRow, Fin.succ_ne_zero, Fin.succEmb]

private def rowEmbedding (k : ℕ) : Finset (Fin k) ↪ Finset (Fin (k+1)) where
  toFun := liftRow
  inj' := by
    intro a b eq
    ext i
    rw [← succ_mem a i, ← succ_mem b i, eq]

private def liftPattern {k : ℕ} (W : Finset (Finset (Fin k))) :
    Finset (Finset (Fin (k+1))) := W.map (rowEmbedding k)

private theorem liftPattern_injective (k : ℕ) : Function.Injective (@liftPattern k) :=
  Finset.map_injective _

private theorem mem_pattern {k : ℕ} (W : Finset (Finset (Fin k))) (S : Finset (Fin k)) :
    liftRow S ∈ liftPattern W ↔ S ∈ W := by
  change rowEmbedding k S ∈ W.map (rowEmbedding k) ↔ S ∈ W
  exact Finset.mem_map' (rowEmbedding k)

private theorem mask_zero {k : ℕ} (M : Finset (Finset (Fin k))) :
    mask (liftPattern M) 0 = liftPattern M := by
  ext S
  constructor
  · exact fun h => (mem_filter.mp h).1
  · intro h
    obtain ⟨A, hA, rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨h, zero_mem A⟩

private theorem mask_succ {k : ℕ} (M : Finset (Finset (Fin k))) (i : Fin k) :
    mask (liftPattern M) i.succ = liftPattern (mask M i) := by
  ext S
  constructor
  · intro h
    obtain ⟨hS, hi⟩ := mem_filter.mp h
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hS
    exact mem_map.mpr ⟨A, mem_filter.mpr ⟨hA, (succ_mem A i).mp hi⟩, rfl⟩
  · intro h
    obtain ⟨A, hA, rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨mem_map.mpr ⟨A, (mem_filter.mp hA).1, rfl⟩,
      (succ_mem A i).mpr (mem_filter.mp hA).2⟩

private def patternEmbedding (k : ℕ) :
    Finset (Finset (Fin k)) ↪ Finset (Finset (Fin (k+1))) :=
  ⟨liftPattern, liftPattern_injective k⟩

private theorem lifted_groups {k : ℕ} (M : Finset (Finset (Fin k))) :
    groups (liftPattern M) = insert (liftPattern M) ((groups M).map (patternEmbedding k)) := by
  ext W
  simp only [groups, mem_image, mem_univ, true_and, mem_insert, mem_map]
  constructor
  · rintro ⟨a, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) a
    · exact Or.inl (mask_zero M)
    · exact Or.inr ⟨mask M i, ⟨i, rfl⟩, (mask_succ M i).symm⟩
  · rintro (rfl | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · exact ⟨0, mask_zero M⟩
    · exact ⟨i.succ, mask_succ M i⟩

private theorem lifted_fiber {k : ℕ} (M W : Finset (Finset (Fin k))) (ne : W ≠ M) :
    axesAt (liftPattern M) (liftPattern W) = (axesAt M W).map (Fin.succEmb k) := by
  ext a
  refine Fin.cases ?_ (fun i => ?_) a
  · simp [axesAt, mask_zero, ne.symm, (liftPattern_injective k).eq_iff, Fin.succEmb]
  · change i.succ ∈ _ ↔ Fin.succEmb k i ∈ _
    simp [axesAt, mask_succ, (liftPattern_injective k).eq_iff]

private theorem new_fiber {k : ℕ} (M : Finset (Finset (Fin k))) (absent : M ∉ groups M) :
    axesAt (liftPattern M) (liftPattern M) = {0} := by
  ext a
  refine Fin.cases ?_ (fun i => ?_) a
  · simp [axesAt, mask_zero]
  · have unequal : mask M i ≠ M := fun eq => absent (mem_image.mpr ⟨i, mem_univ i, eq⟩)
    simp [axesAt, mask_succ, unequal, Fin.succ_ne_zero, (liftPattern_injective k).eq_iff]


private theorem new_not_mapped {k : ℕ} (M : Finset (Finset (Fin k))) (absent : M ∉ groups M) :
    liftPattern M ∉ (groups M).map (patternEmbedding k) := by
  intro h
  obtain ⟨W, hW, eq⟩ := mem_map.mp h
  exact absent ((liftPattern_injective k eq) ▸ hW)

private theorem lifted_sum {k : ℕ} {R : Type*} [AddCommMonoid R]
    (M : Finset (Finset (Fin k))) (absent : M ∉ groups M)
    (f : Finset (Finset (Fin (k+1))) → R) :
    ∑ W ∈ groups (liftPattern M), f W = f (liftPattern M) + ∑ W ∈ groups M, f (liftPattern W) := by
  rw [lifted_groups, sum_insert (new_not_mapped M absent), sum_map]
  rfl

private def liftRows {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) : Fin (m+1) → ↥(liftPattern M) :=
  fun j => ⟨liftRow (rows j).val, mem_map.mpr ⟨(rows j).val, (rows j).property, rfl⟩⟩

private theorem liftRows_complete {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) (complete : Function.Surjective rows) :
    Function.Surjective (liftRows rows) := by
  intro S
  obtain ⟨A, hA, eq⟩ := mem_map.mp S.property
  obtain ⟨j, hj⟩ := complete ⟨A, hA⟩
  refine ⟨j, Subtype.ext ?_⟩
  change liftRow (rows j).val = S.val
  change liftRow A = S.val at eq
  simpa only [congrArg Subtype.val hj] using eq

private theorem low_lift {k : ℕ} (M W : Finset (Finset (Fin k))) (ne : W ≠ M) (r : ℕ) :
    low (liftPattern M) r (liftPattern W) = low M r W := by
  simp [low, lifted_fiber M W ne]

private theorem high_lift {k : ℕ} (M W : Finset (Finset (Fin k))) (ne : W ≠ M) (r : ℕ) :
    high (liftPattern M) r (liftPattern W) = high M r W := by
  simp [high, lifted_fiber M W ne]

private theorem integer_row {k : ℕ} (M : Finset (Finset (Fin k))) (absent : M ∉ groups M)
    (S : Finset (Fin k)) (hS : S ∈ M) (x : Finset (Finset (Fin (k+1))) → ℤ) :
    (∑ W ∈ groups (liftPattern M), (if liftRow S ∈ W then 1 else -1) * x W) =
      x (liftPattern M) + ∑ W ∈ groups M, (if S ∈ W then 1 else -1) * x (liftPattern W) := by
  rw [lifted_sum M absent]
  simp only [mem_pattern, hS, ite_true, one_mul]

private theorem grid_shift {k m : ℕ} (M : Finset (Finset (Fin k))) (absent : M ∉ groups M)
    (rows : Fin (m+1) → ↥M) (complete : Function.Surjective rows) (r : ℕ) (z : ℤ) :
    achieves (groupedBest (liftPattern M) r (liftRows rows)) z ↔
      achieves (groupedBest M r rows) (z - r) := by
  classical
  rw [groupedBest_correct _ _ _ (liftRows_complete rows complete),
    groupedBest_correct _ _ _ complete]
  constructor
  · rintro ⟨x, box, bounds⟩
    have hNew : liftPattern M ∈ groups (liftPattern M) := by simp [lifted_groups]
    have top := (box _ hNew).2.1
    rw [high, new_fiber M absent] at top
    simp only [card_singleton, Nat.cast_one, one_mul] at top
    refine ⟨fun W => x (liftPattern W), ?_, ?_⟩
    · intro W hW
      have hLift : liftPattern W ∈ groups (liftPattern M) := by
        rw [lifted_groups]
        exact mem_insert_of_mem (mem_map.mpr ⟨W, hW, rfl⟩)
      have h := box _ hLift
      rwa [low_lift M W (fun eq => absent (eq ▸ hW)), high_lift M W (fun eq => absent (eq ▸ hW))] at h
    · intro S hS
      have h := bounds (liftRow S) (mem_map.mpr ⟨S, hS, rfl⟩)
      rw [integer_row M absent S hS] at h
      dsimp only
      omega
  · rintro ⟨y, box, bounds⟩
    let x (W : Finset (Finset (Fin (k+1)))) : ℤ :=
      if W = liftPattern M then r else y (Function.invFun (@liftPattern k) W)
    have xOld (W : Finset (Finset (Fin k))) (hW : W ∈ groups M) :
        x (liftPattern W) = y W := by
      have hne : liftPattern W ≠ liftPattern M := fun eq => absent (liftPattern_injective k eq ▸ hW)
      simp [x, hne, Function.leftInverse_invFun (liftPattern_injective k) W]
    refine ⟨x, ?_, ?_⟩
    · intro W hW
      rw [lifted_groups] at hW
      rcases mem_insert.mp hW with rfl | hW
      · simp only [x, ite_true, low, high, new_fiber M absent, card_singleton, Nat.cast_one, one_mul]
        omega
      · obtain ⟨A, hA, rfl⟩ := mem_map.mp hW
        change low (liftPattern M) r (liftPattern A) ≤ x (liftPattern A) ∧
          x (liftPattern A) ≤ high (liftPattern M) r (liftPattern A) ∧
          (x (liftPattern A) - low (liftPattern M) r (liftPattern A)) % 2 = 0
        rw [xOld A hA, low_lift M A (fun eq => absent (eq ▸ hA)),
          high_lift M A (fun eq => absent (eq ▸ hA))]
        exact box A hA
    · intro S hS
      obtain ⟨A, hA, rfl⟩ := mem_map.mp hS
      change z ≤ ∑ W ∈ groups (liftPattern M), (if liftRow A ∈ W then 1 else -1) * x W
      rw [integer_row M absent A hA]
      have sum_eq : (∑ W ∈ groups M, (if A ∈ W then (1 : ℤ) else -1) * x (liftPattern W)) =
          ∑ W ∈ groups M, (if A ∈ W then (1 : ℤ) else -1) * y W := by
        apply sum_congr rfl
        intro W hW
        rw [xOld W hW]
      rw [show x (liftPattern M) = r by simp [x], sum_eq]
      have hOld := bounds A hA
      omega


private def oldGroup {k : ℕ} (M : Finset (Finset (Fin k))) (W : ↥(groups M)) :
    ↥(groups (liftPattern M)) :=
  ⟨liftPattern W.val, by
    rw [lifted_groups]
    exact mem_insert_of_mem (mem_map.mpr ⟨W.val, W.property, rfl⟩)⟩

private def newGroup {k : ℕ} (M : Finset (Finset (Fin k))) :
    ↥(groups (liftPattern M)) := ⟨liftPattern M, by simp [lifted_groups]⟩

private noncomputable def groupsEquiv {k : ℕ} (M : Finset (Finset (Fin k)))
    (absent : M ∉ groups M) : (↥(groups M) ⊕ Unit) ≃ ↥(groups (liftPattern M)) :=
  Equiv.ofBijective (Sum.elim (oldGroup M) (fun _ => newGroup M)) ⟨by
    rintro (a | a) (b | b) eq
    · exact congrArg Sum.inl (Subtype.ext (liftPattern_injective k (congrArg Subtype.val eq)))
    · have e : liftPattern a.val = liftPattern M := congrArg Subtype.val eq
      have old : a.val = M := liftPattern_injective k e
      have h := a.property
      rw [old] at h
      exact (absent h).elim
    · have e : liftPattern b.val = liftPattern M := congrArg Subtype.val eq.symm
      have old : b.val = M := liftPattern_injective k e
      have h := b.property
      rw [old] at h
      exact (absent h).elim
    · cases a
      cases b
      rfl
  , by
    intro g
    let W := g.val
    have h : W ∈ groups (liftPattern M) := g.property
    rw [lifted_groups] at h
    rcases mem_insert.mp h with atNew | atOld
    · exact ⟨Sum.inr (), Subtype.ext atNew.symm⟩
    · obtain ⟨A, hA, eq⟩ := mem_map.mp atOld
      exact ⟨Sum.inl ⟨A, hA⟩, Subtype.ext eq⟩⟩

private theorem oldCapacity {k : ℕ} (M : Finset (Finset (Fin k))) (absent : M ∉ groups M)
    (W : ↥(groups M)) (r : ℕ) : groupCapacity r (oldGroup M W) = groupCapacity r W := by
  have ne : W.val ≠ M := by
    intro eq
    have h := W.property
    rw [eq] at h
    exact absent h
  simp [groupCapacity, oldGroup, lifted_fiber M W.val ne]

private theorem newCapacity {k : ℕ} (M : Finset (Finset (Fin k))) (absent : M ∉ groups M)
    (r : ℕ) : groupCapacity r (newGroup M) = (r / 2 : ℕ) := by
  simp [groupCapacity, newGroup, new_fiber M absent]

private theorem oldMember {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m+1) → ↥M) (j : Fin (m+1)) (g : ↥(groups M)) :
    groupMember (liftRows rows) j (oldGroup M g) = groupMember rows j g := by
  simp [groupMember, liftRows, oldGroup, mem_pattern]

private theorem newMember {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m+1) → ↥M) (j : Fin (m+1)) :
    groupMember (liftRows rows) j (newGroup M) = true := by
  simp [groupMember, liftRows, newGroup, mem_pattern]

private theorem real_row {k m : ℕ} (M : Finset (Finset (Fin k))) (absent : M ∉ groups M)
    (rows : Fin (m+1) → ↥M) (r : ℕ) (x : ↥(groups (liftPattern M)) → ℝ) (j : Fin (m+1)) :
    originalRows (groupMember (liftRows rows))
      (rowOffset (liftPattern M) r (fun i => (liftRows rows i).val)) x j =
    originalRows (groupMember rows) (rowOffset M r (fun i => (rows i).val))
      (fun g => x (oldGroup M g)) j + ((r % 2 : ℕ) : ℝ) + 2 * x (newGroup M) := by
  have off : rowOffset (liftPattern M) r (fun i => (liftRows rows i).val) j =
      rowOffset M r (fun i => (rows i).val) j + (r % 2 : ℕ) := by
    unfold rowOffset rowSign
    change (∑ W ∈ groups (liftPattern M),
      (if liftRow (rows j).val ∈ W then 1 else -1) * low (liftPattern M) r W) = _
    rw [integer_row M absent _ (rows j).property]
    have eq : (∑ W ∈ groups M, (if (rows j).val ∈ W then (1 : ℤ) else -1) *
        low (liftPattern M) r (liftPattern W)) =
        ∑ W ∈ groups M, (if (rows j).val ∈ W then (1 : ℤ) else -1) * low M r W := by
      apply sum_congr rfl
      intro W hW
      rw [low_lift M W (fun heq => absent (heq ▸ hW))]
    rw [eq]
    simp only [low, new_fiber M absent, card_singleton, Nat.cast_one, one_mul]
    ring
  unfold originalRows
  rw [off, Int.cast_add, ← (groupsEquiv M absent).sum_comp, Fintype.sum_sum_type]
  change _ + 2 *
    ((∑ g : ↥(groups M), (coeff (groupMember (liftRows rows) j (oldGroup M g)) : ℝ) *
        x (oldGroup M g)) +
      ∑ u : Unit, (coeff (groupMember (liftRows rows) j (newGroup M)) : ℝ) * x (newGroup M)) = _
  simp only [oldMember, newMember, coeff, ite_true, Int.cast_one, one_mul, Finset.sum_const, card_univ,
    Fintype.card_unit, one_smul, Int.cast_natCast]
  ring

private theorem real_shift {k m : ℕ} (M : Finset (Finset (Fin k))) (absent : M ∉ groups M)
    (rows : Fin (m+1) → ↥M) (r : ℕ) (z : ℝ) :
    z ∈ realScores (liftPattern M) r (liftRows rows) ↔ z - r ∈ realScores M r rows := by
  have radius : (r : ℝ) = (r % 2 : ℕ) + 2 * (r / 2 : ℕ) := by
    have n : r = r % 2 + 2 * (r / 2) := by omega
    exact_mod_cast n
  constructor
  · rintro ⟨x, box, bounds⟩
    refine ⟨fun g => x (oldGroup M g), ?_, ?_⟩
    · intro g
      simpa only [oldCapacity M absent] using box (oldGroup M g)
    · intro j
      have b := bounds j
      rw [real_row M absent] at b
      have top := (box (newGroup M)).2
      rw [newCapacity M absent, Int.cast_natCast] at top
      linarith
  · rintro ⟨y, box, bounds⟩
    let x (g : ↥(groups (liftPattern M))) : ℝ :=
      ((groupsEquiv M absent).symm g).elim y (fun _ => (r / 2 : ℕ))
    have eqOld (g : ↥(groups M)) : x (oldGroup M g) = y g := by
      have h : (groupsEquiv M absent) (Sum.inl g) = oldGroup M g := rfl
      simp [x, ← h]
    have eqNew : x (newGroup M) = (r / 2 : ℕ) := by
      have h : (groupsEquiv M absent) (Sum.inr ()) = newGroup M := rfl
      simp [x, ← h]
    refine ⟨x, ?_, ?_⟩
    · intro g
      obtain ⟨g | g, rfl⟩ := (groupsEquiv M absent).surjective g
      · change 0 ≤ x (oldGroup M g) ∧ x (oldGroup M g) ≤ (groupCapacity r (oldGroup M g) : ℝ)
        simpa only [eqOld, oldCapacity M absent] using box g
      · change 0 ≤ x (newGroup M) ∧ x (newGroup M) ≤ (groupCapacity r (newGroup M) : ℝ)
        rw [eqNew, newCapacity M absent]
        rw [Int.cast_natCast]
        exact ⟨by positivity, le_rfl⟩
    · intro j
      change z ≤ originalRows (groupMember (liftRows rows))
        (rowOffset (liftPattern M) r (fun i => (liftRows rows i).val)) x j
      rw [real_row M absent, eqNew]
      simp_rw [eqOld]
      have b := bounds j
      linarith


private theorem grid_optimum_shift {k m : ℕ} (M : Finset (Finset (Fin k))) (absent : M ∉ groups M)
    (rows : Fin (m+1) → ↥M) (complete : Function.Surjective rows) (r : ℕ) (p : ℤ)
    (optimum : groupedBest M r rows = some p) :
    groupedBest (liftPattern M) r (liftRows rows) = some (p + r) := by
  have attainable : achieves (groupedBest (liftPattern M) r (liftRows rows)) (p + r) := by
    apply (grid_shift M absent rows complete r _).mpr
    exact ⟨p, optimum, by omega⟩
  obtain ⟨actual, actual_eq, lower⟩ := attainable
  have old := (grid_shift M absent rows complete r actual).mp ⟨actual, actual_eq, le_rfl⟩
  obtain ⟨q, hq, bound⟩ := old
  have eq : q = p := by simpa [optimum] using hq.symm
  have exact_value : actual = p + r := by omega
  rwa [exact_value] at actual_eq

private theorem real_optimum_shift {k m : ℕ} (M : Finset (Finset (Fin k))) (absent : M ∉ groups M)
    (rows : Fin (m+1) → ↥M) (r : ℕ) (s : ℝ)
    (optimum : IsGreatest (realScores M r rows) s) :
    IsGreatest (realScores (liftPattern M) r (liftRows rows)) (s + r) := by
  constructor
  · apply (real_shift M absent rows r _).mpr
    simpa using optimum.1
  · intro z hz
    have h := optimum.2 ((real_shift M absent rows r z).mp hz)
    linarith

private theorem row_subset {k : ℕ} (A S : Finset (Fin k)) :
    liftRow A ⊆ liftRow S ↔ A ⊆ S := by
  constructor
  · intro subset i hi
    exact (succ_mem S i).mp (subset ((succ_mem A i).mpr hi))
  · intro subset i
    refine Fin.cases ?_ (fun a => ?_) i
    · exact fun _ => zero_mem S
    · intro h
      exact (succ_mem S a).mpr (subset ((succ_mem A a).mp h))

private theorem oldChanges {k m : ℕ} (M : Finset (Finset (Fin k))) (rows : Fin (m+1) → ↥M)
    (g : ↥(groups M)) :
    changes (groupMember (liftRows rows)) (oldGroup M g) = changes (groupMember rows) g := by
  ext j
  simp only [changes, mem_filter, oldMember]

private theorem one_exception_preserved {k m : ℕ} (M : Finset (Finset (Fin k)))
    (absent : M ∉ groups M) (rows : Fin (m+1) → ↥M) (e : ↥(groups M))
    (h : ∀ g, g ≠ e → (changes (groupMember rows) g).card ≤ 2) :
    ∀ g, g ≠ oldGroup M e → (changes (groupMember (liftRows rows)) g).card ≤ 2 := by
  intro g distinct
  obtain ⟨p | p, rfl⟩ := (groupsEquiv M absent).surjective g
  · change (changes (groupMember (liftRows rows)) (oldGroup M p)).card ≤ 2
    rw [oldChanges]
    exact h p (fun eq => distinct (congrArg (oldGroup M) eq))
  · change (changes (groupMember (liftRows rows)) (newGroup M)).card ≤ 2
    simp [changes, newMember]

private theorem lifted_varies {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m+1) → ↥M) (e : ↥(groups M))
    (varies : ∃ i, groupMember rows i e ≠ groupMember rows 0 e) :
    ∃ i, groupMember (liftRows rows) i (oldGroup M e) ≠
      groupMember (liftRows rows) 0 (oldGroup M e) := by
  simpa only [oldMember] using varies


/-- Adding a required axis converts any old winning set to exactly its lift. -/
private theorem weighted_winners {k m : ℕ} (M : Finset (Finset (Fin k))) (rows : Fin (m+1) → ↥M)
    (w : Fin k → ℕ) (q A : ℕ) (enough : (∑ i, w i) < A+q)
    (old : ∀ S, (∃ j, (rows j).val ⊆ S) ↔ q ≤ ∑ a ∈ S, w a) :
    ∀ T, (∃ j, (liftRows rows j).val ⊆ T) ↔ A+q ≤ ∑ a ∈ T, Fin.cases A w a := by
  classical
  intro T
  let S := (univ : Finset (Fin k)).filter fun i => i.succ ∈ T
  have map_mem (i : Fin k) : i.succ ∈ S.map (Fin.succEmb k) ↔ i ∈ S := by
    exact (Finset.mem_map' (Fin.succEmb k) :
      (Fin.succEmb k) i ∈ S.map (Fin.succEmb k) ↔ i ∈ S)
  have zero_absent : (0 : Fin (k+1)) ∉ S.map (Fin.succEmb k) := by
    intro h
    obtain ⟨i, _, eq⟩ := mem_map.mp h
    exact Fin.succ_ne_zero i eq
  by_cases zero : 0 ∈ T
  · have same : T = liftRow S := by
      ext i
      refine Fin.cases (by simp [zero, zero_mem]) (fun j => ?_) i
      rw [succ_mem]
      simp [S]
    rw [same]
    change (∃ j, liftRow (rows j).val ⊆ liftRow S) ↔ A+q ≤ ∑ a ∈ liftRow S, Fin.cases A w a
    simp only [row_subset, old]
    rw [liftRow, sum_insert zero_absent, sum_map, Fin.cases_zero]
    change q ≤ (∑ i ∈ S, w i) ↔ A+q ≤ A + ∑ i ∈ S, w i
    omega
  · have same : T = S.map (Fin.succEmb k) := by
      ext i
      refine Fin.cases (by simp [zero, zero_absent]) (fun j => ?_) i
      rw [map_mem]
      simp [S]
    have bounds : (∑ i ∈ S, w i) ≤ ∑ i, w i :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)
    constructor
    · rintro ⟨j, subset⟩
      exact (zero (subset (zero_mem (rows j).val))).elim
    · intro win
      rw [same, sum_map] at win
      change A+q ≤ ∑ i ∈ S, w i at win
      omega

end UnanimousAxisProbe

namespace UnanimousAxisProbe.OddDimension

open Finset D5.S3.Combinatorics.Polycubes
open ConvexFillRate GroupedFillTick IntervalGroupedScore MembershipParityFill IntervalRowFiber

variable {a : ℕ} (base : OddBlockThresholdModel.WeightedCover a)

private def extra (a : ℕ) : ℕ := 43*(2*a+1)+1

private def quota (a : ℕ) : ℕ := extra a + 29*(2*a+1)

private def weights : Fin (2*a+7) → ℕ := Fin.cases (extra a) (base.weights)

private def cover : Finset (Finset (Fin (2*a+7))) := liftPattern (base.cover)

private def rows : Fin 5 → ↥(cover base) := liftRows (base.rows)

private noncomputable def exception : ↥(groups (cover base)) := oldGroup _ (base.exception)

private theorem complete : Function.Surjective (rows base) :=
  liftRows_complete _ (base.complete)

private theorem regular (g : ↥(groups (cover base))) (ne : g ≠ exception base) :
    (changes (groupMember (rows base)) g).card ≤ 2 :=
  one_exception_preserved _ (base.noUnanimousGroup) _ _ (base.regular) g ne

private theorem varies : ∃ j, groupMember (rows base) j (exception base) ≠
    groupMember (rows base) 0 (exception base) :=
  lifted_varies _ _ _ (base.varies)

private theorem exception_changes :
    (changes (groupMember (rows base)) (exception base)).card = 3 := by
  exact congrArg Finset.card (oldChanges _ _ _) |>.trans (base.exceptionChanges)

private theorem weighted_cover (totalWeight : (∑ i, base.weights i) = 43*(2*a+1))
    (S : Finset (Fin (2*a+7))) :
    (∃ j, (rows base j).val ⊆ S) ↔ quota a ≤ ∑ i ∈ S, weights base i := by
  apply weighted_winners (base.cover) (base.rows)
    (base.weights) (29*(2*a+1)) (extra a) _ (base.wins) S
  rw [totalWeight]
  unfold extra
  omega

private theorem grid_optimum (h : ℕ) :
    groupedBest (cover base) (2*h+1) (rows base) = some (OddBlockThresholdModel.gridBest a h + ((2*h+1 : ℕ) : ℤ)) :=
  grid_optimum_shift _ (base.noUnanimousGroup) _ (base.complete)
    _ _ ((base.gridOptimum h))

private theorem real_optimum (h : ℕ) :
    IsGreatest (realScores (cover base) (2*h+1) (rows base))
      ((OddBlockThresholdModel.realBest a h : ℝ) + ((2*h+1 : ℕ) : ℝ)) :=
  real_optimum_shift _ (base.noUnanimousGroup) _ _ _ ((base.realOptimum h))

private def distance (a : ℕ) : ℕ := 2*a+7+quota a

private noncomputable def relaxed (h : ℕ) : ℤ :=
  ⌊(2 * (((2*h+1 : ℕ) : ℝ) + 1) * (distance a : ℝ) - ((2*a+7 : ℕ) : ℝ) * ((2*h+1 : ℕ) : ℝ) +
    sSup (realScores (cover base) (2*h+1) (rows base))) / 2⌋

private def offset (a h : ℕ) : ℤ :=
  (2*(h : ℤ)+2) * (distance a : ℤ) - ((a : ℤ)+3) * (2*(h : ℤ)+1)

private theorem offset_large (a h : ℕ) : 2*(a : ℤ) ≤ offset a h := by
  unfold offset distance quota extra
  push_cast
  have nonnegA : (0 : ℤ) ≤ a := by omega
  have nonnegH : (0 : ℤ) ≤ h := by omega
  nlinarith [mul_nonneg nonnegA nonnegH]

private theorem tick_of_score (a h : ℕ) (s : ℤ) :
    (2 * (((2*h+1 : ℕ) : ℤ) + 1) * (distance a : ℤ) - ((2*a+7 : ℕ) : ℤ) * ((2*h+1 : ℕ) : ℤ) +
      (s + ((2*h+1 : ℕ) : ℤ))) / 2 = offset a h + s / 2 := by
  have eq : (2 * (((2*h+1 : ℕ) : ℤ) + 1) * (distance a : ℤ) - ((2*a+7 : ℕ) : ℤ) * ((2*h+1 : ℕ) : ℤ) +
      (s + ((2*h+1 : ℕ) : ℤ))) = 2 * offset a h + s := by unfold offset; push_cast; ring
  rw [eq]
  omega

private theorem physical_gap (totalWeight : (∑ i, base.weights i) = 43*(2*a+1)) (h : ℕ) : ∃ n,
    IsLeast {u | AttainableBy (WeightedRectangle.left (2*a+7)) (WeightedRectangle.right (weights base))
      (2*h+2) (distance a) u} n ∧ relaxed base h = n + OddBlockCutoff.discrepancy a h := by
  have least := WeightedRectangle.least_tick (weights base) (quota a) (cover base) (rows base) (complete base)
    (weighted_cover base totalWeight) (2*h+1) _ (grid_optimum base h)
  change IsLeast {u | AttainableBy (WeightedRectangle.left (2*a+7)) (WeightedRectangle.right (weights base))
      (2*h+2) (distance a) u} _ at least
  refine ⟨_, least, ?_⟩
  unfold relaxed
  rw [(real_optimum base h).csSup_eq]
  have eq : (2 * (((2*h+1 : ℕ) : ℝ) + 1) * (distance a : ℝ) - ((2*a+7 : ℕ) : ℝ) * ((2*h+1 : ℕ) : ℝ) +
      ((OddBlockThresholdModel.realBest a h : ℝ) + ((2*h+1 : ℕ) : ℝ))) / 2 =
    ((2 * (((2*h+1 : ℕ) : ℤ) + 1) * (distance a : ℤ) - ((2*a+7 : ℕ) : ℤ) * ((2*h+1 : ℕ) : ℤ) +
      (OddBlockThresholdModel.realBest a h + ((2*h+1 : ℕ) : ℤ)) : ℤ) : ℝ) / (2 : ℕ) := by push_cast; ring
  rw [eq, Int.floor_div_natCast, Int.floor_intCast]
  change (2 * (((2*h+1 : ℕ) : ℤ) + 1) * (distance a : ℤ) - ((2*a+7 : ℕ) : ℤ) * ((2*h+1 : ℕ) : ℤ) +
      (OddBlockThresholdModel.realBest a h + ((2*h+1 : ℕ) : ℤ))) / 2 =
    (((2 * (((2*h+1 : ℕ) : ℤ) + 1) * (distance a : ℤ) - ((2*a+7 : ℕ) : ℤ) * ((2*h+1 : ℕ) : ℤ) +
      (OddBlockThresholdModel.gridBest a h + ((2*h+1 : ℕ) : ℤ))) / 2).toNat : ℤ) + OddBlockCutoff.discrepancy a h
  simp only [tick_of_score]
  have base := offset_large a h
  unfold OddBlockThresholdModel.gridBest OddBlockThresholdModel.realBest OddBlockCutoff.discrepancy
  split_ifs <;> omega

/-- The least integer cutoff for the displayed physical gap is `k-7` when `k=2*a+7`. -/
private theorem physical_cutoff (totalWeight : (∑ i, base.weights i) = 43*(2*a+1)) (positive : 1 ≤ a) :
    ∃ ticks : ℕ → ℕ,
      (∀ h, IsLeast {u | AttainableBy (WeightedRectangle.left (2*a+7)) (WeightedRectangle.right (weights base))
        (2*h+2) (distance a) u} (ticks h)) ∧
      IsLeast {cut : ℕ | ∀ h : ℕ, cut ≤ 2*h+1 →
        relaxed base (h+2) - ticks (h+2) = relaxed base h - ticks h} (2*a+7-7) := by
  choose ticks ht hg using physical_gap base totalWeight
  refine ⟨ticks, ht, ?_⟩
  have readout (h : ℕ) : relaxed base h - ticks h = OddBlockCutoff.discrepancy a h := by rw [hg]; omega
  simp_rw [readout]
  simpa using OddBlockCutoff.least_period_cutoff a positive

end UnanimousAxisProbe.OddDimension

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
open Finset D5.S3.Combinatorics.Polycubes
open ConvexFillRate GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill

/-- A weighted reachable rectangle whose physical error has the specified least cutoff. -/
def Witness (k cutoff : ℕ) : Prop :=
  ∃ (w : Fin k → ℕ) (q : ℕ) (M : Finset (Finset (Fin k))) (rows : Fin 5 → ↥M)
    (exception : ↥(groups M)),
      Function.Surjective rows ∧
      (changes (groupMember rows) exception).card = 3 ∧
      (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) ∧
      (∃ j, groupMember rows j exception ≠ groupMember rows 0 exception) ∧
      (∀ S, (∃ j, (rows j).val ⊆ S) ↔ q ≤ ∑ i ∈ S, w i) ∧
      ∃ ticks : ℕ → ℕ,
        (∀ h, IsLeast {n | AttainableBy (WeightedRectangle.left k) (WeightedRectangle.right w)
          (2*h+2) (k+q) n} (ticks h)) ∧
        let gap (h : ℕ) : ℤ :=
          ⌊(2 * (((2*h+1 : ℕ) : ℝ) + 1) * ((k+q : ℕ) : ℝ) - (k : ℝ) * ((2*h+1 : ℕ) : ℝ) +
            sSup (realScores M (2*h+1) rows)) / 2⌋ - ticks h
        IsLeast {cut : ℕ | ∀ h : ℕ, cut ≤ 2*h+1 → gap (h+2) = gap h} cutoff

private theorem even_case (a : ℕ) (positive : 1 ≤ a) : Witness (2*a+6) (2*a) := by
  obtain ⟨base, _⟩ := OddBlockThresholdModel.weighted_cover_exists a
  choose ticks least exactGap using fun h => OddBlockCutoff.physical_gap a h base
  refine ⟨base.weights, 29*(2*a+1), base.cover, base.rows, base.exception, base.complete,
    base.exceptionChanges, base.regular, base.varies, base.wins, ticks, least, ?_⟩
  have gap (h : ℕ) : OddBlockCutoff.relaxed a h base - ticks h = OddBlockCutoff.discrepancy a h := by
    rw [exactGap h]
    omega
  change IsLeast {cut : ℕ | ∀ h : ℕ, cut ≤ 2*h+1 →
    OddBlockCutoff.relaxed a (h+2) base - ticks (h+2) = OddBlockCutoff.relaxed a h base - ticks h} (2*a)
  simpa only [gap] using OddBlockCutoff.least_period_cutoff a positive

private theorem odd_case (a : ℕ) (positive : 1 ≤ a) : Witness (2*a+7) (2*a) := by
  obtain ⟨base, totalWeight⟩ := OddBlockThresholdModel.weighted_cover_exists a
  open UnanimousAxisProbe.OddDimension in
  obtain ⟨ticks, least, period⟩ := physical_cutoff base totalWeight positive
  refine ⟨weights base, quota a, cover base, rows base, exception base, complete base, exception_changes base,
    regular base, varies base,
    weighted_cover base totalWeight, ticks, least, ?_⟩
  dsimp only
  change IsLeast {cut : ℕ | ∀ h : ℕ, cut ≤ 2*h+1 →
    UnanimousAxisProbe.OddDimension.relaxed base (h+2) - ticks (h+2) =
      UnanimousAxisProbe.OddDimension.relaxed base h - ticks h} (2*a)
  simpa only [Nat.add_sub_cancel] using period

/-- No dimension-uniform onset below `2*(k/2)-6` can hold for these rectangles. -/
theorem physical_lower_bound (k : ℕ) (hk : 8 ≤ k) : Witness k (2*(k/2)-6) := by
  let a := k/2-3
  have positive : 1 ≤ a := by dsimp [a]; omega
  have cut : 2*(k/2)-6 = 2*a := by dsimp [a]; omega
  by_cases parity : k % 2 = 0
  · have dim : k = 2*a+6 := by dsimp [a]; omega
    rw [cut, dim]
    exact even_case a positive
  · have dim : k = 2*a+7 := by dsimp [a]; omega
    rw [cut, dim]
    exact odd_case a positive

open CooperativeFillTime IntervalThresholdObstruction OddBoundaryCapacity OrderedFillProbe
open ThresholdCoverSearch

/-- The upward closure of a nonempty cover is realizable exactly when it has a natural threshold. -/
theorem natural_threshold_iff_reachable_cover {k : ℕ} (M : Finset (Finset (Fin k)))
    (nonempty : M.Nonempty) :
    (∃ (w : Fin k → ℕ) (q : ℕ), ∀ S, (∃ U ∈ M, U ⊆ S) ↔ winning w q S) ↔
    ∃ (d : ℕ) (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R),
      (feasibleVectors L R D).Nonempty ∧ k ≤ D ∧
      ∀ S, (∃ U ∈ M, U ⊆ S) ↔
        S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet := by
  classical
  constructor
  · rintro ⟨w, q, wins⟩
    obtain ⟨U, hU⟩ := nonempty
    have enough : q ≤ ∑ i, w i := (wins univ).mp ⟨U, hU, subset_univ _⟩
    refine ⟨k, WeightedRectangle.left k, WeightedRectangle.right w, k + q,
      WeightedRectangle.axis w, WeightedRectangle.reachable w q enough,
      Nat.le_add_right _ _, fun S => ?_⟩
    exact (wins S).trans (WeightedRectangle.winning_pos w q).symm
  · rintro ⟨d, L, R, D, e, _, _, cover⟩
    let H : ℤ := 2 * (D : ℤ) - baseCapacity L R
    let w (i : Fin k) := (marginGap L R (e i)).toNat
    let q := ((H + ∑ i, (w i : ℤ) + 1) / 2).toNat
    have gaps : marginGap L R ∘ e = fun i => (w i : ℤ) :=
      funext fun _ => (Int.toNat_of_nonneg (abs_nonneg _)).symm
    refine ⟨w, q, fun S => ?_⟩
    rw [cover, gaps, positive_set_quota]
    rfl

end D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
