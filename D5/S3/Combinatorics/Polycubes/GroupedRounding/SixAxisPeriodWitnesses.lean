/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisPeriodWitnesses
   generality: I
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three threshold covers force a factor of 120 in every common odd-radius step. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionPeriod
import D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisScoreBounds

/-! Divisibility of common periods from attainable score comparisons. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisPeriodWitnesses

namespace OnsetTransfer

open D5.S3.Combinatorics.Polycubes
open GroupedRounding
open GroupedRounding.FiniteOddRadiusOnset
open GroupedRounding.UniformOddRadiusPeriod
open GroupedRounding.OddPeriodVertexBound
open GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
open ConvexFillRate CooperativeFillTime

private theorem grouped_period_of_physical_common {k m p : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (threshold : NaturalThreshold M)
    (common : PhysicalCommonPeriod k p) :
    ∃ K : ℕ, ∀ n ≥ K,
      floorGap M rows (2 * (n + p) + 1) = floorGap M rows (2 * n + 1) := by
  obtain ⟨K, law⟩ := common
  obtain ⟨d, L, R, D, e, reachable, enough, cover⟩ :=
    (natural_threshold_iff_reachable_cover M ⟨_, (rows 0).property⟩).mp threshold
  have axes : (bilateralAxes L R).card = k := by
    simpa [Axis] using (Fintype.card_congr e).symm
  obtain ⟨_, _, _, _, ticks, least, _⟩ := optimal_fill_rate L R D (axes ▸ enough) reachable
  refine ⟨K, fun n hn => ?_⟩
  have first := least (2 * n + 1 + 1) (by omega)
  have next := least (2 * (n + p) + 1 + 1) (by omega)
  have firstLeast : IsLeast {t | AttainableBy L R (2 * n + 1 + 1) D t} _ :=
    ⟨first.1, first.2.1⟩
  have nextLeast : IsLeast {t | AttainableBy L R (2 * (n + p) + 1 + 1) D t} _ :=
    ⟨next.1, next.2.1⟩
  have equal := law d L R D e M m rows reachable enough cover complete n hn _ _
    firstLeast nextLeast
  simpa only [Gap.physicalGap_eq_floorGap L R D e reachable enough M rows complete cover
    _ _ firstLeast, Gap.physicalGap_eq_floorGap L R D e reachable enough M rows complete cover
    _ _ nextLeast] using equal

end OnsetTransfer
namespace PeriodEight

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open ParityScoreRounding IntervalThresholdObstruction
open GroupedRounding.FourAxisOddRadiusOnset GroupedRounding.FiniteOddRadiusOnset

private def row (j : Fin 6) : Finset (Fin 6) :=
  if j = 0 then {0}ᶜ else {0, j}

private def cover : Finset (Finset (Fin 6)) := univ.image row

private def listing (j : Fin 6) : ↥cover := ⟨row j, mem_image_of_mem _ (mem_univ _)⟩

private theorem complete : Function.Surjective listing := by
  rintro ⟨S, hS⟩
  obtain ⟨j, _, rfl⟩ := mem_image.mp hS
  exact ⟨j, rfl⟩

private theorem threshold : NaturalThreshold cover := by
  refine ⟨![4, 1, 1, 1, 1, 1], 5, ?_⟩
  change ∀ S : Finset (Fin 6), (∃ U ∈ cover, U ⊆ S) ↔
    5 ≤ ∑ i ∈ S, (![4, 1, 1, 1, 1, 1] : Fin 6 → ℕ) i
  decide +kernel

private theorem grid_labels (r : ℕ) (odd : r % 2 = 1) (s : ℤ) :
    achieves (groupedBest cover r listing) s ↔
    ∃ x : Fin 6 → ℤ, (∀ i, 1 ≤ x i ∧ x i ≤ (r : ℤ) ∧ x i % 2 = 1) ∧
      ∀ j, s ≤ signedAxisScore (row j) x := by
  have distinct : Function.Injective (mask cover) := by decide +kernel
  rw [GroupedRounding.AxisScoreBounds.grid_score_iff_axis_labels_of_distinct_masks
    cover listing complete distinct]
  refine exists_congr (fun x => and_congr ?_ ?_)
  · simp only [parityOK, odd]
    exact forall_congr' (fun i => by omega)
  · constructor
    · exact fun score j => score (row j) (listing j).property
    · intro score S hS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      exact score j

private theorem score_zero {R : Type*} [Ring R] (x : Fin 6 → R) :
    signedAxisScore (row 0) x = (∑ j : Fin 5, x j.succ) - x 0 := by
  simp [signedAxisScore, row, Fin.sum_univ_succ, Fin.succ_ne_zero, sub_eq_add_neg, add_comm]

private theorem score_pair {R : Type*} [Ring R] (x : Fin 6 → R) (j : Fin 5) :
    signedAxisScore (row j.succ) x = 2 * x j.succ - ((∑ i : Fin 5, x i.succ) - x 0) := by
  have eq (i : Fin 5) :
      (if i.succ ∈ row j.succ then (1 : R) else -1) * x i.succ =
        (if i = j then 2 * x j.succ else 0) - x i.succ := by
    by_cases hi : i = j
    · subst i
      simp [row, Fin.succ_ne_zero, two_mul]
    · have miss : i.succ ∉ row j.succ := by
        simp [row, Fin.succ_ne_zero, hi]
      simp [miss, hi]
  rw [signedAxisScore, Fin.sum_univ_succ]
  have heavy : (0 : Fin 6) ∈ row j.succ := by simp [row, Fin.succ_ne_zero]
  rw [ite_eq_left heavy, one_mul]
  simp_rw [eq]
  have sum_eq :
      (∑ i : Fin 5, ((if i = j then 2 * x j.succ else 0) - x i.succ)) =
        2 * x j.succ - ∑ i : Fin 5, x i.succ := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  rw [sum_eq]
  abel

private theorem total_light_le {R : Type*} [AddCommMonoid R]
    [PartialOrder R] [IsOrderedAddMonoid R] (x : Fin 5 → R) (t : R)
    (light : ∀ i, t ≤ x i) : 5 • t ≤ ∑ i, x i := by
  simpa using sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 5))) => light i)

private theorem real_optimum (r : ℕ) (large : 9 ≤ r) (odd : r % 2 = 1) :
    IsGreatest (realScores cover r listing) ((r : ℝ) / 4) := by
  let t : ℝ := (r : ℝ) / 4
  have hr : (9 : ℝ) ≤ r := by exact_mod_cast large
  constructor
  · apply (GroupedRounding.RealAxisScores.real_score_iff_axis_labels cover r listing complete _).mpr
    let x : Fin 6 → ℝ := Fin.cases (r : ℝ) (fun _ => t)
    refine ⟨x, ?_, ?_⟩
    · intro i
      rw [odd, Nat.cast_one]
      refine Fin.cases ?_ (fun _ => ?_) i
      · change 1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ r
        constructor <;> linarith
      · change 1 ≤ t ∧ t ≤ r
        dsimp [t]
        constructor <;> linarith
    · intro S hS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [score_zero]
        simp [x, t]
        linarith
      · rw [score_pair]
        simp [x, t]
        linarith
  · intro z hz
    obtain ⟨x, box, score⟩ :=
      (GroupedRounding.RealAxisScores.real_score_iff_axis_labels cover r listing complete _).mp hz
    have zer := score (row 0) (listing 0).property
    rw [score_zero] at zer
    have light (i : Fin 5) : z ≤ x i.succ := by
      have pair := score (row i.succ) (listing i.succ).property
      rw [score_pair] at pair
      linarith
    have total : 5 * z ≤ ∑ i : Fin 5, x i.succ := by
      simpa [nsmul_eq_mul] using total_light_le (fun i => x i.succ) z light
    have sumScore : 5 * z ≤ ∑ i : Fin 5, signedAxisScore (row i.succ) x := by
      simpa using sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 5))) =>
        score (row i.succ) (listing i.succ).property)
    simp_rw [score_pair, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at sumScore
    linarith [(box 0).2]

private theorem grid_optimum (h : ℕ) (a : ℕ) (ah : a < 4) (positive : 1 ≤ h) :
    groupedBest cover (8 * h + 1 + 2 * a) listing =
      some (2 * (h : ℤ) - if a = 0 then 2 else 0) := by
  let r := 8 * h + 1 + 2 * a
  let target : ℤ := 2 * (h : ℤ) - if a = 0 then 2 else 0
  have odd : r % 2 = 1 := by dsimp [r]; omega
  have feasible : achieves (groupedBest cover r listing) target := by
    apply (grid_labels r odd _).mpr
    let x : Fin 6 → ℤ := Fin.cases (8 * (h : ℤ) + 3) (fun _ => 2 * (h : ℤ) + 1)
    by_cases small : a = 0
    · let y : Fin 6 → ℤ := Fin.cases (8 * (h : ℤ) + 1) (fun _ => 2 * (h : ℤ) + 1)
      refine ⟨y, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun _ => ?_) i <;> dsimp [y, r] <;> omega
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · rw [score_zero]
          simp [y, target, small]
          omega
        · rw [score_pair]
          simp [y, target, small]
          omega
    · refine ⟨x, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun _ => ?_) i <;> dsimp [x, r] <;> omega
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · rw [score_zero]
          simp [x, target, small]
          omega
        · rw [score_pair]
          simp [x, target, small]
          omega
  obtain ⟨score, eq, lower⟩ := feasible
  obtain ⟨x, box, scores⟩ := (grid_labels r odd score).mp ⟨score, eq, le_rfl⟩
  let S : ℤ := ∑ i : Fin 5, x i.succ
  let z := S - x 0
  have hz : score ≤ z := by simpa [z, S, score_zero] using scores 0
  have z_even : z % 2 = 0 := by
    simp only [z, S, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (x 1 + (x 2 + (x 3 + (x 4 + x 5))) - x 0) % 2 = 0
    have d0 := (box 0).2.2
    have d1 := (box (1 : Fin 6)).2.2
    have d2 := (box (2 : Fin 6)).2.2
    have d3 := (box (3 : Fin 6)).2.2
    have d4 := (box (4 : Fin 6)).2.2
    have d5 := (box (5 : Fin 6)).2.2
    omega
  have each (i : Fin 5) : score ≤ 2 * x i.succ - z := by
    simpa [z, S, score_pair] using scores i.succ
  have upper : score ≤ target := by
    by_contra! bad
    have sumScore : 5 * score ≤ ∑ i : Fin 5, (2 * x i.succ - z) := by
      simpa using sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 5))) => each i)
    rw [sum_sub_distrib, ← mul_sum] at sumScore
    have totalZ : (∑ _ : Fin 5, z) = 5 * z := by simp
    rw [totalZ] at sumScore
    change 5 * score ≤ 2 * S - 5 * z at sumScore
    have heavy := (box 0).2.1
    dsimp [z] at sumScore
    by_cases small : a = 0
    · have lights (i : Fin 5) : 2 * (h : ℤ) + 1 ≤ x i.succ := by
        have e := each i
        have p := (box i.succ).2.2
        simp [target, small] at bad
        omega
      have total : 5 * (2 * (h : ℤ) + 1) ≤ S := by
        simpa [S, nsmul_eq_mul] using
          total_light_le (fun i => x i.succ) (2 * (h : ℤ) + 1) lights
      simp [target, small] at bad
      simp [r, small] at heavy
      omega
    · have lights (i : Fin 5) : 2 * (h : ℤ) + 3 ≤ x i.succ := by
        have e := each i
        have p := (box i.succ).2.2
        simp [target, small] at bad
        omega
      have total : 5 * (2 * (h : ℤ) + 3) ≤ S := by
        simpa [S, nsmul_eq_mul] using
          total_light_le (fun i => x i.succ) (2 * (h : ℤ) + 3) lights
      have radius : (r : ℤ) ≤ 8 * (h : ℤ) + 7 := by dsimp [r]; omega
      simp [target, small] at bad
      omega
  exact eq.trans (congrArg some (le_antisymm upper lower))

private theorem exact_residues (h a : ℕ) (ah : a < 4) (positive : 1 ≤ h) :
    floorGap cover listing (8 * h + 1 + 2 * a) = if a = 0 then 1 else 0 := by
  let r := 8 * h + 1 + 2 * a
  have large : 9 ≤ r := by dsimp [r]; omega
  have odd : r % 2 = 1 := by dsimp [r]; omega
  rw [floorGap, (real_optimum r large odd).csSup_eq, grid_optimum h a ah positive, Option.getD_some]
  by_cases small : a = 0
  · subst a
    simp only [ite_true]
    apply Int.floor_eq_iff.mpr
    push_cast [r]
    norm_num
    constructor <;> linarith
  simp only [small, ite_false, sub_zero]
  apply Int.floor_eq_iff.mpr
  push_cast [r]
  have a0 : (0 : ℝ) ≤ a := by positivity
  have a3 : (a : ℝ) ≤ 3 := by exact_mod_cast (show a ≤ 3 by omega)
  norm_num
  constructor <;> linarith

open GroupedRounding.UniformOddRadiusPeriod
open GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
open D5.S3.Combinatorics.Polycubes.GroupedRounding
open ConvexFillRate CooperativeFillTime

private theorem eight_dvd_every_common_period (p : ℕ) (common : PhysicalCommonPeriod 6 p) :
    8 ∣ 2 * p := by
  obtain ⟨K, period⟩ := OnsetTransfer.grouped_period_of_physical_common
    cover listing complete threshold common
  let h := K + 1
  let n := 4 * h
  have nK : K ≤ n := by dsimp [n, h]; omega
  have equal := period n nK
  have base : 2 * n + 1 = 8 * h + 1 + 2 * 0 := by dsimp [n]; omega
  have shifted : 2 * (n + p) + 1 = 8 * (h + p / 4) + 1 + 2 * (p % 4) := by
    dsimp [n]
    omega
  rw [base, shifted, exact_residues h 0 (by decide) (by dsimp [h]; omega),
    exact_residues (h + p / 4) (p % 4) (Nat.mod_lt _ (by decide))
      (by dsimp [h]; omega)] at equal
  simp only [ite_true] at equal
  by_cases residue : p % 4 = 0
  · omega
  · simp [residue] at equal

end PeriodEight

namespace PeriodTen
open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open ParityScoreRounding IntervalThresholdObstruction
open GroupedRounding.FourAxisOddRadiusOnset GroupedRounding.FiniteOddRadiusOnset
open GroupedRounding.RealAxisScores

private def row (j : Fin 7) : Finset (Fin 6) :=
  ![{0, 1}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4, 5}, {1, 2, 4, 5}, {1, 2, 3}, {0, 2, 3}] j

private def cover : Finset (Finset (Fin 6)) := univ.image row
private def listing (i : Fin 7) : ↥cover := ⟨row i, mem_image_of_mem _ (mem_univ _)⟩

private theorem complete : Function.Surjective listing := by
  rintro ⟨S, hS⟩
  obtain ⟨j, _, rfl⟩ := mem_image.mp hS
  exact ⟨j, rfl⟩

private theorem threshold : NaturalThreshold cover := by
  refine ⟨![5, 4, 3, 2, 1, 1], 9, ?_⟩
  change ∀ S : Finset (Fin 6), (∃ U ∈ cover, U ⊆ S) ↔
    9 ≤ ∑ i ∈ S, (![5, 4, 3, 2, 1, 1] : Fin 6 → ℕ) i
  decide +kernel

private theorem grid_labels (r : ℕ) (odd : r % 2 = 1) (s : ℤ) :
    achieves (groupedBest cover r listing) s ↔
    ∃ x : Fin 6 → ℤ, (∀ i, 1 ≤ x i ∧ x i ≤ (r : ℤ) ∧ x i % 2 = 1) ∧
      ∀ j, s ≤ signedAxisScore (row j) x := by
  have distinct : Function.Injective (mask cover) := by decide +kernel
  rw [GroupedRounding.AxisScoreBounds.grid_score_iff_axis_labels_of_distinct_masks
    cover listing complete distinct]
  refine exists_congr (fun x => and_congr ?_ ?_)
  · simp only [parityOK, odd]
    exact forall_congr' (fun i => by omega)
  · constructor
    · exact fun score j => score (row j) (listing j).property
    · intro score S hS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      exact score j

private def scores {R : Type*} [Ring R] (x : Fin 6 → R) : Fin 7 → R :=
  ![x 0 + x 1 - x 2 - x 3 - x 4 - x 5,
    x 0 - x 1 + x 2 - x 3 + x 4 - x 5,
    x 0 - x 1 + x 2 - x 3 - x 4 + x 5,
    x 0 - x 1 - x 2 + x 3 + x 4 + x 5,
    -x 0 + x 1 + x 2 - x 3 + x 4 + x 5,
    -x 0 + x 1 + x 2 + x 3 - x 4 - x 5,
    x 0 - x 1 + x 2 + x 3 - x 4 - x 5]

private theorem readout {R : Type*} [Ring R] (x : Fin 6 → R) (j : Fin 7) :
    signedAxisScore (row j) x = scores x j := by
  fin_cases j <;> norm_num [row, scores, signedAxisScore, Fin.sum_univ_succ] <;> abel

private theorem real_upper (x : Fin 6 → ℝ) (r z : ℝ)
    (box : x 0 ≤ r) (score : ∀ j, z ≤ scores x j) : z ≤ 2 * r / 5 := by
  have a := score 0
  have b := score 1
  have c := score 2
  have d := score 3
  have e := score 4
  have f := score 5
  norm_num [scores] at a b c d e f
  linarith

private theorem real_optimum (r : ℕ) (large : 5 ≤ r) (odd : r % 2 = 1) :
    IsGreatest (realScores cover r listing) (2 * (r : ℝ) / 5) := by
  constructor
  · apply (real_score_iff_axis_labels cover r listing complete _).mpr
    let x : Fin 6 → ℝ := ![(r : ℝ), 4 * r / 5, 3 * r / 5, 2 * r / 5, r / 5, r / 5]
    refine ⟨x, ?_, ?_⟩
    · intro i
      have hr : (5 : ℝ) ≤ r := by exact_mod_cast large
      fin_cases i <;> simp [x, odd] <;> first | (constructor <;> linarith) | omega
    · intro S hS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      rw [readout]
      fin_cases j <;> norm_num [x, scores] <;> linarith
  · intro z feasible
    obtain ⟨x, box, score⟩ := (real_score_iff_axis_labels cover r listing complete _).mp feasible
    apply real_upper x r z (box 0).2
    intro j
    rw [← readout]
    exact score (row j) (listing j).property

private theorem even_scores (x : Fin 6 → ℤ) (odd : ∀ i, x i % 2 = 1) (j : Fin 7) :
    scores x j % 2 = 0 := by
  have h0 := odd 0
  have h1 := odd 1
  have h2 := odd 2
  have h3 := odd 3
  have h4 := odd 4
  have h5 := odd 5
  fin_cases j <;> norm_num [scores] <;> omega

private theorem grid_cap (r : ℕ) (z : ℤ) (x : Fin 6 → ℤ)
    (cap : x 0 ≤ (r : ℤ)) (score : ∀ j, z ≤ scores x j) : 5 * z ≤ 2 * (r : ℤ) := by
  have a := score 0
  have b := score 1
  have c := score 2
  have d := score 3
  have e := score 4
  have f := score 5
  norm_num [scores] at a b c d e f
  omega

private theorem grid_forced_at_five (h : ℕ) (x : Fin 6 → ℤ)
    (cap : x 0 ≤ 10 * (h : ℤ) + 5)
    (score : ∀ j, 4 * (h : ℤ) + 2 ≤ scores x j) :
    x 1 = 8 * (h : ℤ) + 4 := by
  have a := score 0
  have b := score 1
  have c := score 2
  have d := score 3
  have e := score 4
  have f := score 5
  norm_num [scores] at a b c d e f
  omega

private theorem gap_at_five (h : ℕ) : 1 ≤ floorGap cover listing (10 * h + 5) := by
  let r := 10 * h + 5
  have odd : r % 2 = 1 := by dsimp [r]; omega
  have impossible : ¬ achieves (groupedBest cover r listing) (4 * (h : ℤ) + 2) := by
    intro feasible
    obtain ⟨x, box, score⟩ := (grid_labels r odd _).mp feasible
    have eq := grid_forced_at_five h x (by have b := (box 0).2.1; dsimp [r] at b; omega)
      (fun j => by rw [← readout]; exact score j)
    have bad := (box 1).2.2
    omega
  have upper : (groupedBest cover r listing).getD 0 ≤ 4 * (h : ℤ) := by
    cases result : groupedBest cover r listing with
    | none => simp [Option.getD]
    | some value =>
      refine le_of_not_gt ?_
      intro large
      obtain ⟨x, box, score⟩ := (grid_labels r odd _).mp ⟨value, result, le_rfl⟩
      apply impossible
      apply (grid_labels r odd _).mpr
      refine ⟨x, box, fun j => ?_⟩
      have score_j := score j
      have even := even_scores x (fun i => (box i).2.2) j
      rw [readout] at score_j ⊢
      change 4 * (h : ℤ) < value at large
      omega
  have real := (real_optimum r (by dsimp [r]; omega) odd).csSup_eq
  rw [floorGap, real]
  apply Int.le_floor.mpr
  push_cast [r]
  have upperR : ((groupedBest cover r listing).getD 0 : ℝ) ≤ 4 * (h : ℝ) := by
    exact_mod_cast upper
  linarith

private theorem gap_at_three (h : ℕ) (positive : 1 ≤ h) :
    floorGap cover listing (10 * h + 3) = 0 := by
  let r := 10 * h + 3
  have odd : r % 2 = 1 := by dsimp [r]; omega
  have lower : achieves (groupedBest cover r listing) (4 * (h : ℤ)) := by
    apply (grid_labels r odd _).mpr
    let z : ℤ := h
    let x : Fin 6 → ℤ := ![10*z+3, 8*z+3, 6*z+3, 4*z+1, 2*z+1, 2*z+1]
    refine ⟨x, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [x, z, r] <;> omega
    · intro j
      rw [readout]
      fin_cases j <;> simp [x, scores, z] <;> omega
  obtain ⟨value, result, lower_bound⟩ := lower
  obtain ⟨x, box, score⟩ := (grid_labels r odd _).mp ⟨value, result, le_rfl⟩
  have upper := grid_cap r value x (box 0).2.1 (fun j => by rw [← readout]; exact score j)
  have eq : value = 4 * (h : ℤ) := by
    dsimp [r] at upper
    have cap : value ≤ 4 * (h : ℤ) + 1 := by omega
    by_contra unequal
    have exactValue : value = 4 * (h : ℤ) + 1 := by omega
    have raise (j : Fin 7) : 4 * (h : ℤ) + 2 ≤ scores x j := by
      have bound := score j
      rw [readout, exactValue] at bound
      have even := even_scores x (fun i => (box i).2.2) j
      omega
    have stronger := grid_cap r _ x (box 0).2.1 raise
    dsimp [r] at stronger
    omega
  rw [floorGap, (real_optimum r (by dsimp [r]; omega) odd).csSup_eq, result, eq, Option.getD_some]
  apply Int.floor_eq_iff.mpr
  push_cast [r]
  norm_num
  constructor <;> linarith


open GroupedRounding.UniformOddRadiusPeriod
open GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
open D5.S3.Combinatorics.Polycubes.GroupedRounding
open ConvexFillRate CooperativeFillTime

private theorem ten_dvd_every_common_period (p : ℕ) (common : PhysicalCommonPeriod 6 p) :
    10 ∣ 2 * p := by
  obtain ⟨K, period⟩ := OnsetTransfer.grouped_period_of_physical_common
    cover listing complete threshold common
  have multiple (n : ℕ) (hn : K ≤ n) (j : ℕ) :
      floorGap cover listing (2 * (n + j * p) + 1) = floorGap cover listing (2 * n + 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show n + (j + 1) * p = (n + j * p) + p by ring]
      exact (period (n + j * p) (by omega)).trans ih
  have rem : p % 5 = 0 := by
    by_contra different
    let j := p % 5
    have j_lt : j < 5 := Nat.mod_lt _ (by decide)
    have j_pos : 0 < j := by dsimp [j]; omega
    let m := if j = 2 then 3 else if j = 3 then 2 else j
    have modp : (m * p) % 5 = 1 := by
      rw [Nat.mul_mod]
      change (m % 5 * j) % 5 = 1
      dsimp [m]
      interval_cases j <;> decide
    let h := K + 1
    let n := 5 * h + 1
    have hK : K ≤ n := by dsimp [n, h]; omega
    have eq := multiple n hK m
    have left : 2 * (n + m * p) + 1 = 10 * (h + (m * p) / 5) + 5 := by
      dsimp [n]
      omega
    have right : 2 * n + 1 = 10 * h + 3 := by dsimp [n]; omega
    rw [left, right, gap_at_three h (by dsimp [h]; omega)] at eq
    have positive := gap_at_five (h + (m * p) / 5)
    omega
  omega


end PeriodTen


namespace ThreeWitnesses

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore
open GroupedRounding.UniformOddRadiusPeriod GroupedRounding.FiniteOddRadiusOnset
open GroupedRounding.OddRadiusTwoExceptionPeriod
open GroupedRounding.OddRadiusTwoExceptionRefutation.RectangleData

private theorem threshold : NaturalThreshold cover := by
  refine ⟨![1, 1, 2, 2, 3, 3], 8, ?_⟩
  change ∀ S : Finset (Fin 6), (∃ U ∈ cover, U ⊆ S) ↔
    8 ≤ ∑ i ∈ S, (![1, 1, 2, 2, 3, 3] : Fin 6 → ℕ) i
  decide +kernel

private theorem six_formula (n : ℕ) (hn : 1 ≤ n) :
    floorGap cover order (2*n+1) =
      (if n % 3 = 1 then 1 else 0) := by
  let r := 2*n+1
  obtain ⟨grid, _, _, real, _⟩ :=
    actual_and_real_floor_at_odd_radius r (by dsimp [r]; omega)
      (by dsimp [r]; omega)
  change floorGap _ _ r = _
  rw [floorGap, real.csSup_eq, grid, Option.getD_some]
  have divisibility : r % 3 = 0 ↔ n % 3 = 1 := by dsimp [r]; omega
  let base : ℤ := 2 * (r : ℤ) / 3
  have hlo : 3 * base ≤ 2 * (r : ℤ) := by dsimp [base]; omega
  have hhi : 2 * (r : ℤ) < 3 * (base + 1) := by dsimp [base]; omega
  have lo : 3 * (base : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hlo
  have hi : 2 * (r : ℝ) < 3 * ((base : ℝ) + 1) := by exact_mod_cast hhi
  by_cases h : r % 3 = 0
  · simp only [h, divisibility.mp h, ite_true]
    apply Int.floor_eq_iff.mpr
    push_cast
    change 1 ≤ (4 * (r : ℝ) / 3 - 2 * ((base : ℝ) - 1)) / 2 ∧
      (4 * (r : ℝ) / 3 - 2 * ((base : ℝ) - 1)) / 2 < 1 + 1
    constructor <;> linarith
  · simp only [h, mt divisibility.mpr h, ite_false]
    apply Int.floor_eq_iff.mpr
    push_cast
    change 0 ≤ (4 * (r : ℝ) / 3 - 2 * ((base : ℝ) - 0)) / 2 ∧
      (4 * (r : ℝ) / 3 - 2 * ((base : ℝ) - 0)) / 2 < 0 + 1
    constructor <;> linarith


private theorem six_dvd_every_common_period (p : ℕ) (common : PhysicalCommonPeriod 6 p) :
    6 ∣ 2 * p := by
  obtain ⟨K, period⟩ := OnsetTransfer.grouped_period_of_physical_common
    cover order complete threshold common
  have compare := period (3 * K + 1) (by omega)
  rw [six_formula _ (by omega), six_formula _ (by omega)] at compare
  have residue : (3 * K + 1) % 3 = 1 := by omega
  simp only [residue, ite_true] at compare
  split_ifs at compare <;> omega

theorem every_common_period_multiple_of_120 (p : ℕ) (common : PhysicalCommonPeriod 6 p) :
    120 ∣ 2 * p := by
  have six := six_dvd_every_common_period p common
  have eight := PeriodEight.eight_dvd_every_common_period p common
  have ten := PeriodTen.ten_dvd_every_common_period p common
  omega


end ThreeWitnesses

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisPeriodWitnesses
