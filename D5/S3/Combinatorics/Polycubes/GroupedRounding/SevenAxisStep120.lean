/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisStep120
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisStep120
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisStep120.claim; result=D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisStep120.refutes_step120; claim=D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisStep120.claim
   digest: A seven-axis threshold cover refutes 120 as a common eventual radius step. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
import D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisScoreBounds

/-! A seven-axis threshold cover with two different eventual residue values. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisStep120

open Finset CooperativeFillTime ConvexFillRate
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open ParityScoreRounding FiniteOddRadiusOnset UniformOddRadiusPeriod
open RealAxisScores AxisScoreBounds OddPeriodVertexBound
open FourAxisOddRadiusOnset (signedAxisScore)

private def row : Fin 7 → Finset (Fin 7) :=
  ![{1, 2, 3, 4, 5}, {1, 2, 3, 4, 6}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5, 6}]

private def cover : Finset (Finset (Fin 7)) := univ.image row

private def weight : Fin 7 → ℕ := ![7, 2, 2, 2, 2, 1, 1]

private theorem represented (S : Finset (Fin 7)) :
    (∃ U ∈ cover, U ⊆ S) ↔ IntervalThresholdObstruction.winning weight 9 S := by
  have exact : ∀ S : Finset (Fin 7), (∃ U ∈ cover, U ⊆ S) ↔ 9 ≤ ∑ i ∈ S, weight i := by
    decide +kernel
  exact exact S

private theorem distinct : Function.Injective (mask cover) := by decide +kernel

private def scores {R : Type*} [Ring R] (x : Fin 7 → R) : Fin 7 → R :=
  let medium := x 1 + x 2 + x 3 + x 4
  let light := x 5 + x 6
  ![medium - x 0 + x 5 - x 6, medium - x 0 + x 6 - x 5,
    x 0 - light - medium + 2 * x 1, x 0 - light - medium + 2 * x 2,
    x 0 - light - medium + 2 * x 3, x 0 - light - medium + 2 * x 4,
    x 0 + light - medium]

private theorem readout {R : Type*} [Ring R] (x : Fin 7 → R) (j : Fin 7) :
    signedAxisScore (row j) x = scores x j := by
  fin_cases j <;> norm_num [row, scores, signedAxisScore, Fin.sum_univ_succ, two_mul] <;> abel

private theorem row_in_cover (j : Fin 7) : row j ∈ cover := mem_image_of_mem _ (mem_univ _)

private theorem real_optimum {m : ℕ} (rows : Fin (m + 1) → ↥cover)
    (complete : Function.Surjective rows) (r : ℕ) (large : 7 ≤ r) (odd : r % 2 = 1) :
    IsGreatest (realScores cover r rows) ((r : ℝ) / 7) := by
  let t : ℝ := (r : ℝ) / 7
  have rge : (7 : ℝ) ≤ r := by exact_mod_cast large
  constructor
  · apply (real_score_iff_axis_labels cover r rows complete t).mpr
    let x : Fin 7 → ℝ := ![(r : ℝ), 2*t, 2*t, 2*t, 2*t, t, t]
    refine ⟨x, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [x, odd, t] <;> first | omega | (constructor <;> linarith)
    · intro S hS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      rw [readout]
      fin_cases j <;> norm_num [scores, x] <;> dsimp [t] <;> linarith
  · intro z feasible
    obtain ⟨x, box, score⟩ := (real_score_iff_axis_labels cover r rows complete z).mp feasible
    have bound (j : Fin 7) : z ≤ scores x j := by rw [← readout]; exact score _ (row_in_cover j)
    have a := bound 0
    have b := bound 1
    have c := bound 2
    have d := bound 3
    have e := bound 4
    have f := bound 5
    have g := bound 6
    norm_num [scores] at a b c d e f g
    linarith [(box 0).2]

private theorem grid_labels {m : ℕ} (rows : Fin (m+1) → ↥cover)
    (complete : Function.Surjective rows) (r : ℕ) (odd : r % 2 = 1) (z : ℤ) :
    achieves (groupedBest cover r rows) z ↔
    ∃ x : Fin 7 → ℤ, (∀ i, 1 ≤ x i ∧ x i ≤ (r : ℤ) ∧ x i % 2 = 1) ∧
      ∀ j, z ≤ scores x j := by
  rw [grid_score_iff_axis_labels_of_distinct_masks cover rows complete distinct]
  refine exists_congr (fun x => and_congr ?_ ?_)
  · simp only [parityOK, odd]
    exact forall_congr' (fun i => by omega)
  · constructor
    · intro score j
      rw [← readout]
      exact score _ (row_in_cover j)
    · intro score S hS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      rw [readout]
      exact score j

private theorem score_odd (x : Fin 7 → ℤ) (parity : ∀ i, x i % 2 = 1)
    (j : Fin 7) : scores x j % 2 = 1 := by
  have p0 := parity 0
  have p1 := parity 1
  have p2 := parity 2
  have p3 := parity 3
  have p4 := parity 4
  have p5 := parity 5
  have p6 := parity 6
  fin_cases j <;> norm_num [scores] <;> omega

private theorem grid_cap (x : Fin 7 → ℤ) (z radius : ℤ) (cap : x 0 ≤ radius)
    (bound : ∀ j, z ≤ scores x j) : 7 * z ≤ radius := by
  have a := bound 0
  have b := bound 1
  have c := bound 2
  have d := bound 3
  have e := bound 4
  have f := bound 5
  have g := bound 6
  norm_num [scores] at a b c d e f g
  omega

private theorem even_medium_at_tight_bound (x : Fin 7 → ℤ) (z : ℤ) (cap : x 0 ≤ 7 * z)
    (bound : ∀ j, z ≤ scores x j) : x 1 = 2 * z := by
  have a := bound 0
  have b := bound 1
  have c := bound 2
  have d := bound 3
  have e := bound 4
  have f := bound 5
  have g := bound 6
  norm_num [scores] at a b c d e f g
  omega

private theorem gap_at_seven {m : ℕ} (rows : Fin (m+1) → ↥cover)
    (complete : Function.Surjective rows) (h : ℕ) (positive : 1 ≤ h) :
    1 ≤ floorGap cover rows (14 * h + 7) := by
  let r := 14 * h + 7
  have odd : r % 2 = 1 := by dsimp [r]; omega
  have no : ¬ achieves (groupedBest cover r rows) (2 * (h : ℤ) + 1) := by
    intro feasible
    obtain ⟨x, box, score⟩ := (grid_labels rows complete r odd _).mp feasible
    have cap : x 0 ≤ 7 * (2 * (h : ℤ) + 1) := by
      have bound := (box 0).2.1
      push_cast [r] at bound
      omega
    have forced := even_medium_at_tight_bound x _ cap score
    have oddMedium := (box 1).2.2
    omega
  have upper : (groupedBest cover r rows).getD 0 ≤ 2 * (h : ℤ) - 1 := by
    cases eq : groupedBest cover r rows with
    | none => simp [Option.getD]; omega
    | some score =>
      change score ≤ 2 * (h : ℤ) - 1
      by_contra! bigger
      obtain ⟨x, box, bound⟩ := (grid_labels rows complete r odd _).mp ⟨score, eq, le_rfl⟩
      apply no
      apply (grid_labels rows complete r odd _).mpr
      refine ⟨x, box, fun j => ?_⟩
      have actual := bound j
      have par := score_odd x (fun i => (box i).2.2) j
      omega
  change 1 ≤ floorGap cover rows r
  rw [floorGap, (real_optimum rows complete r (by dsimp [r]; omega) odd).csSup_eq]
  apply Int.le_floor.mpr
  have upperR : ((groupedBest cover r rows).getD 0 : ℝ) ≤ 2 * (h : ℝ) - 1 := by
    exact_mod_cast upper
  push_cast [r]
  linarith

private theorem gap_at_one {m : ℕ} (rows : Fin (m+1) → ↥cover)
    (complete : Function.Surjective rows) (h : ℕ) (positive : 1 ≤ h) :
    floorGap cover rows (14 * h + 1) = 0 := by
  let r := 14 * h + 1
  have odd : r % 2 = 1 := by dsimp [r]; omega
  have low : achieves (groupedBest cover r rows) (2 * (h : ℤ) - 1) := by
    apply (grid_labels rows complete r odd _).mpr
    let t : ℤ := h
    let x : Fin 7 → ℤ := ![14*t+1, 4*t+1, 4*t+1, 4*t-1, 4*t-1, 2*t-1, 2*t-1]
    refine ⟨x, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [x, t, r] <;> omega
    · intro j
      fin_cases j <;> norm_num [scores, x, t] <;> omega
  obtain ⟨value, result, lower⟩ := low
  have exactGrid : value = 2 * (h : ℤ) - 1 := by
    by_contra unequal
    obtain ⟨x, box, score⟩ := (grid_labels rows complete r odd _).mp ⟨value, result, le_rfl⟩
    have raise (j : Fin 7) : 2 * (h : ℤ) + 1 ≤ scores x j := by
      have inside := score j
      have par := score_odd x (fun i => (box i).2.2) j
      omega
    have exceeds := grid_cap x _ _ (box 0).2.1 raise
    push_cast [r] at exceeds
    omega
  change floorGap cover rows r = 0
  rw [floorGap, (real_optimum rows complete r (by dsimp [r]; omega) odd).csSup_eq,
    result, Option.getD_some, exactGrid]
  apply Int.floor_eq_iff.mpr
  push_cast [r]
  norm_num
  constructor <;> linarith

def claim : Prop := PhysicalCommonPeriod 7 60

theorem refutes_step120 : ¬ claim := by
  intro common
  have test := (physical_common_period_iff_sorted_threshold_window 7 60).mp common
  have nonempty : cover.Nonempty := ⟨row 0, row_in_cover 0⟩
  have anti : IsAntichain (· ⊆ ·) (↑cover : Set (Finset (Fin 7))) := by
    have checked : ∀ S T : Finset (Fin 7), S ∈ cover → T ∈ cover → S ≠ T → ¬ S ⊆ T := by
      decide +kernel
    intro S hS T hT neq
    exact checked S T hS hT neq
  have ordered : Antitone weight := by
    change ∀ i j : Fin 7, i ≤ j → weight j ≤ weight i
    decide +kernel
  obtain ⟨m, rows, complete, law⟩ := test cover nonempty anti weight 9 ordered represented
  let K := halfPeriod 7 * smallBound 7
  let h := (K + 6) / 7 + 1
  let n := 7 * h + 3
  have qbig : 18 ≤ halfPeriod 7 := by decide +kernel
  have lo : K ≤ n := by dsimp [n, h]; omega
  have hi : n < K + halfPeriod 7 := by dsimp [n, h]; omega
  have old : 2 * n + 1 = 14 * h + 7 := by dsimp [n]; omega
  have new : 2 * (n + 60) + 1 = 14 * (h + 9) + 1 := by dsimp [n]; omega
  have eq := law n lo hi
  rw [old, new, gap_at_one rows complete.surjective (h + 9) (by omega)] at eq
  have bad := gap_at_seven rows complete.surjective h (by dsimp [h]; omega)
  omega


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisStep120
