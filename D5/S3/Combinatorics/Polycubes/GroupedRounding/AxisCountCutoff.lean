/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/AxisCountCutoff
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/AxisCountCutoff
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A valid physical cutoff descends when a bilateral axis is dropped. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
import D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima
import D5.S3.Combinatorics.Polycubes.MembershipParityFill
import Batteries.Tactic.OpenPrivate

/-! A zero-weight axis that is absent from every cover row preserves the grouped floor gap. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisCountCutoff

set_option autoImplicit false

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber IntervalThresholdObstruction
open MembershipParityFill
open GroupedRounding.FiniteOddRadiusOnset GroupedRounding.RealAxisScores
open GroupedRounding.FourAxisOddRadiusOnset GroupedRounding.OneExceptionOptima

open private compressed_feasible_scores label from
  D5.S3.Combinatorics.Polycubes.MembershipParityFill

private def rowLift (k : ℕ) : Finset (Fin k) ↪ Finset (Fin (k+1)) :=
  ⟨Finset.map (Fin.succEmb k), Finset.map_injective _⟩

private def coverLift (k : ℕ) : Finset (Finset (Fin k)) ↪ Finset (Finset (Fin (k+1))) :=
  ⟨Finset.map (rowLift k), Finset.map_injective _⟩

private theorem lift_zero {k : ℕ} (S : Finset (Fin k)) : 0 ∉ rowLift k S := by
  change 0 ∉ S.map (Fin.succEmb k)
  simp [Fin.succEmb, Fin.succ_ne_zero]

private theorem lift_succ {k : ℕ} (S : Finset (Fin k)) (a : Fin k) :
    a.succ ∈ rowLift k S ↔ a ∈ S :=
  Finset.mem_map' (Fin.succEmb k)

private def liftedRows {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) : Fin (m+1) → ↥(coverLift k M) :=
  fun j => ⟨rowLift k (rows j).val, Finset.mem_map.mpr ⟨(rows j).val, (rows j).property, rfl⟩⟩

private theorem liftedRows_bij {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) (bij : Function.Bijective rows) :
    Function.Bijective (liftedRows rows) := by
  constructor
  · intro i j eq
    exact bij.injective (Subtype.ext ((rowLift k).injective (congrArg Subtype.val eq)))
  · intro S
    obtain ⟨A, hA, eq⟩ := Finset.mem_map.mp S.property
    obtain ⟨j, hj⟩ := bij.surjective ⟨A,hA⟩
    exact ⟨j, Subtype.ext ((congrArg (fun U : ↥M => rowLift k U.val) hj).trans eq)⟩

private theorem mask_zero {k : ℕ} (M : Finset (Finset (Fin k))) :
    mask (coverLift k M) 0 = ∅ := by
  ext S
  constructor
  · intro member
    obtain ⟨hS, h⟩ := mem_filter.mp member
    obtain ⟨A, _, rfl⟩ := Finset.mem_map.mp hS
    exact (lift_zero A h).elim
  · simp

private theorem mask_succ {k : ℕ} (M : Finset (Finset (Fin k))) (a : Fin k) :
    mask (coverLift k M) a.succ = coverLift k (mask M a) := by
  ext S
  simp only [mask, mem_filter]
  constructor
  · rintro ⟨hs,h⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hs
    exact Finset.mem_map.mpr ⟨A, mem_filter.mpr ⟨hA,(lift_succ A a).mp h⟩,rfl⟩
  · intro hs
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hs
    exact ⟨Finset.mem_map.mpr ⟨A,(mem_filter.mp hA).1,rfl⟩,
      (lift_succ A a).mpr (mem_filter.mp hA).2⟩

private theorem liftedGroups {k : ℕ} (M : Finset (Finset (Fin k))) :
    groups (coverLift k M) = insert ∅ ((groups M).map (coverLift k)) := by
  ext W
  simp only [groups, mem_image, mem_univ, true_and, mem_insert, mem_map]
  constructor
  · rintro ⟨a, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) a
    · exact Or.inl (mask_zero M)
    · exact Or.inr ⟨mask M i, ⟨i,rfl⟩, (mask_succ M i).symm⟩
  · rintro (rfl | ⟨_, ⟨i,rfl⟩, rfl⟩)
    · exact ⟨0,mask_zero M⟩
    · exact ⟨i.succ, mask_succ M i⟩

private def groupLift {k : ℕ} (M : Finset (Finset (Fin k))) (g : ↥(groups M)) :
    ↥(groups (coverLift k M)) :=
  ⟨coverLift k g.val, by
    rw [liftedGroups]
    exact mem_insert_of_mem (mem_map.mpr ⟨g.val,g.property,rfl⟩)⟩

private theorem member_lift {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) (g : ↥(groups M)) (i : Fin (m+1)) :
    groupMember (liftedRows rows) i (groupLift M g) = groupMember rows i g := by
  unfold groupMember
  exact Bool.decide_congr (Finset.mem_map' (rowLift k))

private theorem regular_lift {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) (ex : ↥(groups M))
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2) :
    ∀ g, g ≠ groupLift M ex → (changes (groupMember (liftedRows rows)) g).card ≤ 2 := by
  intro g different
  have member : g.val ∈ insert ∅ ((groups M).map (coverLift k)) :=
    Eq.mp (congrArg (fun collection => g.val ∈ collection) (liftedGroups M)) g.property
  rcases mem_insert.mp member with empty | mapped
  · have constant (i : Fin (m+1)) : groupMember (liftedRows rows) i g = false := by
      simp [groupMember, empty]
    simp [changes, constant]
  · obtain ⟨W,hW,eq⟩ := mem_map.mp mapped
    let old : ↥(groups M) := ⟨W,hW⟩
    have geq : groupLift M old = g := Subtype.ext eq
    have differentOld : old ≠ ex := fun h => different (geq.symm.trans (congrArg (groupLift M) h))
    rw [← geq]
    simpa only [changes, member_lift] using regular old differentOld

private theorem threshold_lift {k : ℕ} {M : Finset (Finset (Fin k))}
    (threshold : NaturalThreshold M) : NaturalThreshold (coverLift k M) := by
  classical
  obtain ⟨weights,quota,represents⟩ := threshold
  let lifted : Fin (k+1) → ℕ := Fin.cases 0 weights
  refine ⟨lifted,quota, ?_⟩
  intro T
  let S : Finset (Fin k) := univ.filter fun a => a.succ ∈ T
  have row_sub (U : Finset (Fin k)) : rowLift k U ⊆ T ↔ U ⊆ S := by
    constructor
    · intro incl a ha
      exact mem_filter.mpr ⟨mem_univ a, incl ((lift_succ U a).mpr ha)⟩
    · intro incl a
      refine Fin.cases (fun h => (lift_zero U h).elim) (fun i hi => ?_) a
      exact (mem_filter.mp (incl ((lift_succ U i).mp hi))).2
  have subsetT : rowLift k S ⊆ T := (row_sub S).mpr Subset.rfl
  have extra (a : Fin (k+1)) (ha : a ∈ T) (missing : a ∉ rowLift k S) : lifted a = 0 := by
    revert ha missing
    refine Fin.cases (by simp [lifted]) (fun i hi miss => ?_) a
    exact (miss ((lift_succ S i).mpr (mem_filter.mpr ⟨mem_univ i,hi⟩))).elim
  have weightsEq : (∑ a ∈ T, lifted a) = ∑ a ∈ S, weights a := by
    rw [← sum_subset subsetT (fun a ha missing => extra a ha missing)]
    simp [rowLift, sum_map, lifted, Fin.succEmb]
  unfold winning
  rw [weightsEq]
  change (∃ U ∈ coverLift k M, U ⊆ T) ↔ winning weights quota S
  rw [← represents S]
  constructor
  · rintro ⟨U, inLift, incl⟩
    obtain ⟨A, hA, rfl⟩ := mem_map.mp inLift
    exact ⟨A, hA, (row_sub A).mp incl⟩
  · rintro ⟨A, hA, incl⟩
    exact ⟨rowLift k A, mem_map.mpr ⟨A, hA, rfl⟩, (row_sub A).mpr incl⟩

private theorem row_score {k : ℕ} {R : Type*} [Ring R] (S : Finset (Fin k))
    (x : Fin (k+1) → R) :
    signedAxisScore (rowLift k S) x = signedAxisScore S (fun a => x a.succ) - x 0 := by
  unfold signedAxisScore
  rw [Fin.sum_univ_succ]
  simp [lift_zero, lift_succ]
  abel

private theorem grid_axes {k m : ℕ} (M : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m+1) → ↥M) (complete : Function.Surjective rows) (z : ℤ) :
    achieves (groupedBest M r rows) z ↔
      ∃ t : Fin k → Fin (r/2+1), ∀ S ∈ M, z ≤ signedAxisScore S (fun a => label (t a)) := by
  rw [groupedBest_correct M r rows complete z]
  exact (compressed_feasible_scores M M Subset.rfl (fun S hS => ⟨S,hS,Subset.rfl⟩) r z).symm

private theorem real_translation {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) (bij : Function.Bijective rows) (r : ℕ) (z : ℝ) :
    z ∈ realScores (coverLift k M) r (liftedRows rows) ↔
      z + (r % 2 : ℕ) ∈ realScores M r rows := by
  rw [real_score_iff_axis_labels _ _ _ (liftedRows_bij rows bij).surjective,
    real_score_iff_axis_labels _ _ _ bij.surjective]
  constructor
  · rintro ⟨x,box,score⟩
    refine ⟨fun a => x a.succ, fun a => box a.succ, fun S hS => ?_⟩
    have h := score (rowLift k S) (mem_map.mpr ⟨S,hS,rfl⟩)
    rw [row_score] at h
    linarith [(box 0).1]
  · rintro ⟨x,box,score⟩
    let lifted : Fin (k+1) → ℝ := Fin.cases (r % 2 : ℕ) x
    refine ⟨lifted, ?_, ?_⟩
    · have h : r % 2 ≤ r := by omega
      exact fun a => Fin.cases ⟨le_rfl, Nat.cast_le.mpr h⟩ box a
    · intro S hS
      obtain ⟨A, hA, rfl⟩ := mem_map.mp hS
      rw [row_score]
      change z ≤ signedAxisScore A x - (r % 2 : ℕ)
      linarith [score A hA]

private theorem grid_translation {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) (bij : Function.Bijective rows) (r : ℕ) (z : ℤ) :
    achieves (groupedBest (coverLift k M) r (liftedRows rows)) z ↔
      achieves (groupedBest M r rows) (z + (r % 2 : ℕ)) := by
  rw [grid_axes _ _ _ (liftedRows_bij rows bij).surjective, grid_axes _ _ _ bij.surjective]
  constructor
  · rintro ⟨x,score⟩
    refine ⟨fun a => x a.succ, fun S hS => ?_⟩
    have h := score (rowLift k S) (mem_map.mpr ⟨S,hS,rfl⟩)
    rw [row_score] at h
    have bound : ((r % 2 : ℕ) : ℤ) ≤ label (x 0) := by unfold label; omega
    change z + (r % 2 : ℕ) ≤ signedAxisScore S (fun a => label (x a.succ))
    omega
  · rintro ⟨x,score⟩
    let lifted : Fin (k+1) → Fin (r/2+1) := Fin.cases 0 x
    refine ⟨lifted, fun S hS => ?_⟩
    obtain ⟨A,hA,rfl⟩ := mem_map.mp hS
    rw [row_score]
    change z ≤ signedAxisScore A (fun a => label (x a)) - label 0
    have h := score A hA
    unfold label at h ⊢
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
    omega

private theorem floor_gap_lift {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) (bij : Function.Bijective rows) (r : ℕ)
    (ex : ↥(groups M)) (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (vary : ∃ j, groupMember rows j ex ≠ groupMember rows 0 ex) :
    floorGap (coverLift k M) (liftedRows rows) r = floorGap M rows r := by
  have real_attained : ∃ R, IsGreatest (realScores M r rows) R := by
    obtain ⟨_,_,_,_,_,_,h⟩ := grouped_real_optimum_one_exception (r := r) M rows ex regular vary
    exact ⟨_, h⟩
  have grid_attained : ∃ G, groupedBest M r rows = some G := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ :=
      grouped_integer_optimum_one_exception (r := r) M rows bij.surjective ex regular vary
    exact ⟨_, h⟩
  obtain ⟨R, hr⟩ := real_attained
  obtain ⟨G, hg⟩ := grid_attained
  have hr' : IsGreatest (realScores (coverLift k M) r (liftedRows rows)) (R - (r % 2 : ℕ)) := by
    constructor
    · apply (real_translation rows bij r _).mpr
      simpa using hr.1
    · intro z hz
      have h := hr.2 ((real_translation rows bij r z).mp hz)
      linarith
  have hg' : groupedBest (coverLift k M) r (liftedRows rows) = some (G - (r % 2 : ℕ)) := by
    have atShift : achieves (groupedBest (coverLift k M) r (liftedRows rows)) (G - (r % 2 : ℕ)) := by
      apply (grid_translation rows bij r _).mpr
      exact ⟨G,hg,by omega⟩
    obtain ⟨value, read, lower⟩ := atShift
    obtain ⟨other, other_read, upper⟩ :=
      (grid_translation rows bij r value).mp ⟨value,read,le_rfl⟩
    have other_eq : G = other := Option.some.inj (hg.symm.trans other_read)
    have eq : value = G - (r % 2 : ℕ) := by omega
    rwa [eq] at read
  simp only [floorGap, hr.csSup_eq, hr'.csSup_eq, hg, hg', Option.getD_some]
  rw [Int.cast_sub, Int.cast_natCast]
  ring_nf

/-- Any uniform odd-radius cutoff for one more bilateral axis is valid for the original axis count. -/
theorem physical_cutoff_of_succ (k cut : ℕ) :
    PhysicalCutoff (k+1) cut → PhysicalCutoff k cut := by
  intro cutoff
  apply (uniform_physical_cutoff_iff_finite_window k cut).mpr
  intro M m rows ex threshold length room bij regular vary r low high odd
  have sizeEq : (coverLift k M).card = M.card := card_map _
  have liftedVary : ∃ j, groupMember (liftedRows rows) j (groupLift M ex) ≠
      groupMember (liftedRows rows) 0 (groupLift M ex) := by
    simpa only [member_lift] using vary
  have comparison := (uniform_physical_cutoff_iff_finite_window (k+1) cut).mp cutoff
    (coverLift k M) m (liftedRows rows) (groupLift M ex) (threshold_lift threshold)
    (length.trans sizeEq.symm) (by rw [sizeEq]; omega) (liftedRows_bij rows bij)
    (regular_lift rows ex regular) liftedVary r low (by omega) odd
  rw [floor_gap_lift rows bij _ ex regular vary, floor_gap_lift rows bij _ ex regular vary] at comparison
  exact comparison

end D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisCountCutoff
