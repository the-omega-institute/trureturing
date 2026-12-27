/- GID: D5/S3/Combinatorics/Polycubes/NaturalThresholdTwoExceptionRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/NaturalThresholdTwoExceptionRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Polycubes/NaturalThresholdTwoExceptionRefutation.claim; result=D5/S3/Combinatorics/Polycubes/NaturalThresholdTwoExceptionRefutation.refutes_natural_threshold_two_exception_floor; claim=D5/S3/Combinatorics/Polycubes/NaturalThresholdTwoExceptionRefutation.claim
   digest: A six-axis natural-threshold cover at radius two refutes the two-exception floor bound. -/

import D5.S3.Combinatorics.Polycubes.IntervalGroupedScore
import D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.NaturalThresholdTwoExceptionRefutation

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalRowFiber IntervalGroupedScore MembershipParityFill

private def rows : Fin 9 → Finset (Fin 6) :=
  ![{0,1,2,4}, {0,2,3,4}, {1,2,3,4}, {0,1,3,4}, {3,4,5},
    {0,4,5}, {1,4,5}, {0,1,2,5}, {2,4,5}]

private def weights : Fin 6 → ℕ := ![2,2,2,1,5,4]

open IntervalThresholdObstruction

private instance decideMinimal (S : Finset (Fin 6)) : Decidable (minimalWinner weights 10 S) := by
  unfold minimalWinner winning
  infer_instance

private def cover : Finset (Finset (Fin 6)) := univ.image rows

private def order (i : Fin 9) : ↥cover := ⟨rows i, mem_image_of_mem _ (mem_univ i)⟩

private theorem complete : Function.Surjective order := by
  intro a
  obtain ⟨i, _, eqn⟩ := mem_image.mp a.property
  exact ⟨i, Subtype.ext eqn⟩

private def axisBit (i : Fin 9) (a : Fin 6) : Bool := decide (a ∈ rows i)

private theorem threshold_complete :
    ∀ S : Finset (Fin 6), S ∈ cover ↔ minimalWinner weights 10 S := by
  decide +kernel

private theorem change_counts :
    ∀ i : Fin 6, (changes axisBit i).card = (![7, 5, 2, 2, 2, 1] : Fin 6 → ℕ) i := by
  decide +kernel

private theorem injective_mask : Function.Injective (mask cover) := by
  decide +kernel

private def score {R : Type*} [Ring R] (S : Finset (Fin 6)) (x : Fin 6 → R) : R :=
  ∑ i, (if i ∈ S then (1 : R) else -1) * x i

private theorem grid_upper :
    ∀ x : Fin 6 → Fin 2, ∃ j : Fin 9, score (rows j) (fun i => (x i : ℤ)) ≤ 0 := by
  decide +kernel

private def extremal : Fin 6 → ℤ := ![1,1,1,1,2,2]

private theorem extremal_score : ∀ j : Fin 9, score (rows j) extremal = 2 := by
  decide +kernel

private def asGroup (i : Fin 6) : ↥(groups cover) :=
  ⟨mask cover i, mem_image_of_mem _ (mem_univ i)⟩

private noncomputable def axisGroups : Fin 6 ≃ ↥(groups cover) :=
  Equiv.ofBijective asGroup
    ⟨fun _ _ h => injective_mask (congrArg Subtype.val h),
      fun g => by
        obtain ⟨i, _, hi⟩ := mem_image.mp g.property
        exact ⟨i, Subtype.ext hi⟩⟩

private theorem axesAt_eq (i : Fin 6) : axesAt cover (asGroup i).val = {i} := by
  ext a
  simp [axesAt, asGroup, injective_mask.eq_iff]

private theorem cap_eq (i : Fin 6) : groupCapacity 2 (asGroup i) = 1 := by
  simp [groupCapacity, axesAt_eq]

private theorem bit_eq (j : Fin 9) (i : Fin 6) :
    groupMember order j (asGroup i) = axisBit j i := by
  have mem : rows j ∈ cover := (order j).property
  simp [groupMember, axisBit, asGroup, mask, order, mem]

private theorem score_eq {R : Type*} [CommRing R] (x : ↥(groups cover) → R) (j : Fin 9) :
    originalRows (groupMember order) (fun _ => 0) x j =
      2 * score (rows j) (fun i => x (asGroup i)) := by
  unfold originalRows score
  rw [Int.cast_zero, zero_add, ← axisGroups.sum_comp]
  congr 1
  change (∑ i : Fin 6, (coeff (groupMember order j (asGroup i)) : R) * x (asGroup i)) = _
  apply sum_congr rfl
  intro i _
  rw [bit_eq]
  by_cases h : i ∈ rows j <;> simp [axisBit, coeff, h]

private theorem real_two : IsGreatest (realScores cover 2 order) (2 : ℝ) := by
  have zeroOff : rowOffset cover 2 (fun j => (order j).val) = fun _ => 0 := by
    funext j
    simp [rowOffset,low]
  constructor
  · let y (g : ↥(groups cover)) := (extremal (axisGroups.symm g) : ℝ) / 2
    refine ⟨y, ?_, fun j => ?_⟩
    · intro g
      obtain ⟨i, rfl⟩ := axisGroups.surjective g
      have cap : groupCapacity 2 (axisGroups i) = 1 := cap_eq i
      rw [cap, Int.cast_one]
      dsimp [y]
      rw [Equiv.symm_apply_apply]
      have bound : 0 ≤ extremal i ∧ extremal i ≤ 2 :=
        (by decide +kernel : ∀ i, 0 ≤ extremal i ∧ extremal i ≤ 2) i
      exact ⟨div_nonneg (by exact_mod_cast bound.1) (by norm_num),
        (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num; exact_mod_cast bound.2)⟩
    · rw [zeroOff, score_eq, score, mul_sum]
      have cast : ((score (rows j) extremal : ℤ) : ℝ) = 2 := by exact_mod_cast extremal_score j
      unfold score at cast
      push_cast at cast
      have term (i : Fin 6) :
          2 * ((if i ∈ rows j then (1 : ℝ) else -1) * y (asGroup i)) =
            (if i ∈ rows j then 1 else -1) * (extremal i : ℝ) := by
        have read : y (asGroup i) = (extremal i : ℝ) / 2 := by
          change (extremal (axisGroups.symm (axisGroups i)) : ℝ) / 2 = _
          rw [Equiv.symm_apply_apply]
        rw [read]
        ring
      simp_rw [term]
      exact cast.ge
  · rintro s ⟨y,hy,hs⟩
    let x (i : Fin 6) := y (asGroup i)
    have h₀ := hs 0
    have h₄ := hs 4
    rw [zeroOff, score_eq] at h₀ h₄
    change s ≤ 2 * score (rows 0) x at h₀
    change s ≤ 2 * score (rows 4) x at h₄
    have total : score (rows 0) x + score (rows 4) x = 2 * x 4 := by
      norm_num [score,rows,Fin.sum_univ_succ]
      ring
    have cap : x 4 ≤ 1 := by
      simpa [x,cap_eq] using (hy (asGroup 4)).2
    linarith


private theorem grid_zero : groupedBest cover 2 order = some 0 := by
  let members := groupMember order
  let cap : ↥(groups cover) → ℤ := groupCapacity 2
  let off := rowOffset cover 2 (fun j => (order j).val)
  have zeroOff : off = fun _ => 0 := by
    funext i
    simp [off,rowOffset,low]
  have zero_box (g : ↥(groups cover)) : (0 : ℤ) ≤ cap g := by unfold cap groupCapacity; positivity
  let root := reflect members cap (fun _ => 0)
  have hb := reflect_bounds members cap (fun _ => 0) (fun g => ⟨le_rfl,zero_box g⟩)
  have root_score (i : Fin 9) : orientedRow members off cap root i = (0 : ℤ) := by
    change orientedRow (R := ℤ) members off cap (reflect members cap (fun _ => 0)) i = 0
    rw [← orient_exact (R := ℤ)]
    simp only [Int.cast_id, reflect_involutive]
    rw [zeroOff]
    simp [originalRows]
  obtain ⟨p,pid,nonneg⟩ := (cover_oriented_threshold cover 2 order complete 0).mpr
    ⟨root,hb,fun i => (root_score i).symm.le⟩
  obtain ⟨z,bounds,hscore⟩ :=
    (cover_oriented_threshold cover 2 order complete p).mp ⟨p,pid,le_rfl⟩
  let x := reflect members cap z
  let count (i : Fin 6) : Fin 2 :=
    ⟨(x (asGroup i)).toNat, by
      have h := reflect_bounds members cap z bounds (asGroup i)
      change 0 ≤ x (asGroup i) ∧ x (asGroup i) ≤ groupCapacity 2 (asGroup i) at h
      rw [cap_eq] at h
      omega⟩
  have value (i : Fin 6) : ((count i).val : ℤ) = x (asGroup i) :=
    Int.toNat_of_nonneg (reflect_bounds members cap z bounds (asGroup i)).1
  obtain ⟨j,bound⟩ := grid_upper count
  have read := hscore j
  change p ≤ orientedRow (R := ℤ) members off cap z j at read
  rw [← orient_exact (R := ℤ)] at read
  simp only [Int.cast_id] at read
  rw [zeroOff, score_eq] at read
  change p ≤ 2 * score (rows j) (fun i => x (asGroup i)) at read
  have eq : (fun i => (count i : ℤ)) = fun i => x (asGroup i) := funext value
  rw [eq] at bound
  have le : p ≤ 0 := by linarith [read, bound]
  simpa [le_antisymm le nonneg] using pid

private theorem grouped_change_count (i : Fin 6) :
    (changes (groupMember order) (asGroup i)).card = (changes axisBit i).card := by
  have equal : changes (groupMember order) (asGroup i) = changes axisBit i := by
    unfold changes
    congr 1
    funext index
    simp only [bit_eq]
  rw [equal]

/-- With two exceptional columns, every feasible even-radius score is below the grid optimum plus two. -/
def claim : Prop :=
  ∀ {k m r : ℕ} (w : Fin k → ℕ) (q : ℕ)
    (M : Finset (Finset (Fin k))) (R : Fin (m + 1) → ↥M),
    (∀ S, S ∈ M ↔ minimalWinner w q S) → Function.Surjective R → r % 2 = 0 →
    ∀ (a b : ↥(groups M)), a ≠ b →
      (∀ g, g ≠ a → g ≠ b → (changes (groupMember R) g).card ≤ 2) →
      ∀ (p : ℤ), groupedBest M r R = some p →
        ∀ s ∈ realScores M r R, s < (p : ℝ) + 2

private theorem witness :
    ∃ (w : Fin 6 → ℕ) (q : ℕ) (M : Finset (Finset (Fin 6))) (R : Fin 9 → ↥M)
      (a b : ↥(groups M)), (∀ S, S ∈ M ↔ minimalWinner w q S) ∧
      Function.Surjective R ∧ a ≠ b ∧
      (∀ g, g ≠ a → g ≠ b → (changes (groupMember R) g).card ≤ 2) ∧
      groupedBest M 2 R = some 0 ∧ IsGreatest (realScores M 2 R) (2 : ℝ) := by
  refine ⟨weights,10,cover,order,asGroup 0,asGroup 1,threshold_complete,complete,?_,?_ ,
    grid_zero,real_two⟩
  · intro h
    have bad : (0 : Fin 6) = 1 := axisGroups.injective h
    exact (by decide : (0 : Fin 6) ≠ 1) bad
  · intro g h0 h1
    obtain ⟨i,rfl⟩ := axisGroups.surjective g
    change (changes (groupMember order) (asGroup i)).card ≤ 2
    rw [grouped_change_count, change_counts]
    have a : i ≠ 0 := fun eq => h0 (congrArg asGroup eq)
    have b : i ≠ 1 := fun eq => h1 (congrArg asGroup eq)
    fin_cases i <;> first | contradiction | decide

/-- A six-axis natural-threshold cover has a two-point gap at radius two. -/
theorem refutes_natural_threshold_two_exception_floor : ¬ claim := by
  intro bound
  obtain ⟨w,q,M,R,a,b,th,onto,distinct,regular,grid,real⟩ := witness
  have strict := bound w q M R th onto (by decide) a b distinct regular 0 grid 2 real.1
  norm_num at strict

end D5.S3.Combinatorics.Polycubes.NaturalThresholdTwoExceptionRefutation
