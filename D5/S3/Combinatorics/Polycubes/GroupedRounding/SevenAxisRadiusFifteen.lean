/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisRadiusFifteen
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisRadiusFifteen
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisRadiusFifteen.claim; result=D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisRadiusFifteen.refutes_radius_fifteen; claim=D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisRadiusFifteen.claim
   digest: Seven-axis radius step 5040 can change the physical error at radius 15. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
import D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisScoreBounds

/-! A threshold cover that obstructs every uniform odd-radius cutoff at or below 15. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisRadiusFifteen

open Finset FiniteOddRadiusOnset UniformOddRadiusPeriod
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open ParityScoreRounding RealAxisScores AxisScoreBounds
open FourAxisOddRadiusOnset (signedAxisScore)

private def row : Fin 15 → Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 4}, {1, 2, 3, 4},
    {1, 2, 3, 5}, {0, 2, 4, 5}, {0, 3, 4, 5}, {1, 2, 3, 6}, {0, 2, 4, 6},
    {0, 3, 4, 6}, {0, 1, 5, 6}, {1, 2, 4, 5, 6}, {1, 3, 4, 5, 6}, {2, 3, 4, 5, 6}]

private def cover : Finset (Finset (Fin 7)) := univ.image row

private def weight : Fin 7 → ℕ := ![8, 6, 5, 5, 4, 2, 2]

private theorem represented (S : Finset (Fin 7)) :
    (∃ U ∈ cover, U ⊆ S) ↔ IntervalThresholdObstruction.winning weight 18 S := by
  have verified : ∀ S : Finset (Fin 7), (∃ U ∈ cover, U ⊆ S) ↔ 18 ≤ ∑ i ∈ S, weight i := by
    decide +kernel
  exact verified S

private theorem row_mem (i : Fin 15) : row i ∈ cover := mem_image_of_mem _ (mem_univ _)

private theorem distinct : Function.Injective (mask cover) := by decide +kernel

private def score {A : Type*} [Ring A] (x : Fin 7 → A) (j : Fin 15) : A :=
  signedAxisScore (row j) x

private theorem grid_labels {m : ℕ} (rows : Fin (m + 1) → ↥cover)
    (complete : Function.Surjective rows) (r : ℕ) (odd : r % 2 = 1) (z : ℤ) :
    achieves (groupedBest cover r rows) z ↔
    ∃ x : Fin 7 → ℤ, (∀ i, 1 ≤ x i ∧ x i ≤ (r : ℤ) ∧ x i % 2 = 1) ∧
      ∀ j, z ≤ score x j := by
  rw [grid_score_iff_axis_labels_of_distinct_masks cover rows complete distinct]
  refine exists_congr (fun x => and_congr ?_ ?_)
  · simp only [parityOK, odd]
    exact forall_congr' (fun i => by omega)
  · constructor
    · exact fun lower j => lower _ (row_mem j)
    · intro lower S hS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      exact lower j

private theorem score_odd (x : Fin 7 → ℤ) (parity : ∀ i, x i % 2 = 1)
    (j : Fin 15) : score x j % 2 = 1 := by
  have p0 := parity 0
  have p1 := parity 1
  have p2 := parity 2
  have p3 := parity 3
  have p4 := parity 4
  have p5 := parity 5
  have p6 := parity 6
  fin_cases j <;> norm_num [score, row, signedAxisScore, Fin.sum_univ_succ] <;> omega

open CooperativeFillTime ConvexFillRate OddRadiusOneExceptionCutoffLowerBound
open OddRadiusOneExceptionEventual

private def order (j : Fin 15) : ↥cover := ⟨row j, row_mem j⟩

private theorem complete : Function.Surjective order := by
  rintro ⟨S, member⟩
  obtain ⟨j, _, rfl⟩ := mem_image.mp member
  exact ⟨j, rfl⟩

private theorem dual {A : Type*} [CommRing A] (x : Fin 7 → A) :
    score x 2 + score x 3 + score x 11 + score x 14 = 2 * x 0 := by
  norm_num [score, row, signedAxisScore, Fin.sum_univ_succ]
  ring

private theorem no_grid_seven_at_fifteen : ¬ achieves (groupedBest cover 15 order) 7 := by
  intro feasible
  obtain ⟨x, box, lower⟩ := (grid_labels order complete 15 (by decide) 7).mp feasible
  have b0 := box 0
  have b1 := box 1
  have b2 := box 2
  have b3 := box 3
  have b4 := box 4
  have b5 := box 5
  have b6 := box 6
  have s0 := lower 0
  have s1 := lower 1
  have s2 := lower 2
  have s3 := lower 3
  have s4 := lower 4
  have s5 := lower 5
  have s6 := lower 6
  have s7 := lower 7
  have s8 := lower 8
  have s9 := lower 9
  have s10 := lower 10
  have s11 := lower 11
  have s12 := lower 12
  have s13 := lower 13
  have s14 := lower 14
  have balance := dual x
  have heavy : x 0 = 15 := by omega
  norm_num [score, row, signedAxisScore, Fin.sum_univ_succ] at s0 s1 s2 s3 s4 s5 s6 s7
  norm_num [score, row, signedAxisScore, Fin.sum_univ_succ] at s8 s9 s10 s11 s12 s13 s14
  have low : 1 ≤ x 1 := b1.1
  have high : x 1 ≤ 15 := b1.2.1
  interval_cases h : x 1 <;> omega

private theorem real_small : IsGreatest (realScores cover 15 order) (15 / 2 : ℝ) := by
  constructor
  · apply (real_score_iff_axis_labels cover 15 order complete _).mpr
    let x : Fin 7 → ℝ := ![15, 45/4, 45/4, 15/2, 15/2, 15/4, 15/4]
    refine ⟨x, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [x]
    · intro S hS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      change 15 / 2 ≤ score x j
      fin_cases j <;> norm_num [score, row, x, signedAxisScore, Fin.sum_univ_succ]
  · intro z feasible
    obtain ⟨x, box, lower⟩ := (real_score_iff_axis_labels cover 15 order complete z).mp feasible
    have bound (j : Fin 15) : z ≤ score x j := lower _ (row_mem j)
    have cap := (box 0).2
    have last := (box 6).1
    norm_num [parityOK] at cap last
    linarith [dual x, bound 2, bound 3, bound 11, bound 14]

private theorem gap_small : floorGap cover order 15 = 1 := by
  have lower : achieves (groupedBest cover 15 order) 5 := by
    apply (grid_labels order complete 15 (by decide) 5).mpr
    let x : Fin 7 → ℤ := ![15, 15, 13, 11, 9, 5, 5]
    refine ⟨x, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [x]
    · intro j
      fin_cases j <;> norm_num [score, row, x, signedAxisScore, Fin.sum_univ_succ]
  obtain ⟨g, read, ge⟩ := lower
  obtain ⟨x, box, scores⟩ := (grid_labels order complete 15 (by decide) g).mp ⟨g, read, le_rfl⟩
  have cap : g ≤ 5 := by
    by_contra! gt
    apply no_grid_seven_at_fifteen
    apply (grid_labels order complete 15 (by decide) 7).mpr
    refine ⟨x, box, fun j => ?_⟩
    have scoreBound := scores j
    have odd := score_odd x (fun i => (box i).2.2) j
    omega
  have exact : g = 5 := by omega
  rw [floorGap, real_small.csSup_eq, read, Option.getD_some, exact]
  exact Int.floor_eq_iff.mpr (by norm_num)

private theorem gap_large : floorGap cover order 5055 = 0 := by
  have low : achieves (groupedBest cover 5055 order) 2527 := by
    apply (grid_labels order complete 5055 (by decide) 2527).mpr
    let x : Fin 7 → ℤ := ![5055, 3795, 3163, 3159, 2527, 1267, 1261]
    refine ⟨x, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [x]
    · intro j
      fin_cases j <;> norm_num [score, row, x, signedAxisScore, Fin.sum_univ_succ]
  obtain ⟨g, read, gridLower⟩ := low
  have real (z : ℝ) (feasible : z ∈ realScores cover 5055 order) : z ≤ 5055 / 2 := by
    obtain ⟨x, box, lower⟩ := (real_score_iff_axis_labels cover 5055 order complete z).mp feasible
    have bound (j : Fin 15) : z ≤ score x j := lower _ (row_mem j)
    have cap := (box 0).2
    norm_num at cap
    linarith [dual x, bound 2, bound 3, bound 11, bound 14]
  have gridReal := grid_threshold_real cover order 5055 complete g ⟨g, read, le_rfl⟩
  have csSupUpper := csSup_le ⟨(g : ℝ), gridReal⟩ real
  have csSupLower : (g : ℝ) ≤ sSup (realScores cover 5055 order) :=
    le_csSup ⟨_, real⟩ gridReal
  have castLower : (2527 : ℝ) ≤ (g : ℝ) := by exact_mod_cast gridLower
  rw [floorGap, read, Option.getD_some]
  exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

private theorem quota_eighteen_failure_at_fifteen :
    ∃ (d : ℕ) (L R : Fin d → ℕ) (D : ℕ) (e : Fin 7 ≃ Axis L R) (first next : ℕ),
      (feasibleVectors L R D).Nonempty ∧ 7 ≤ D ∧ ExactCover L R D e cover ∧
      Function.Surjective order ∧
      IsLeast {t | AttainableBy L R 16 D t} first ∧
      IsLeast {t | AttainableBy L R 5056 D t} next ∧
      physicalGap D cover order 15 first = 1 ∧
      physicalGap D cover order 5055 next = 0 := by
  obtain ⟨d, L, R, D, e, reach, enough, exact⟩ :=
    (natural_threshold_iff_reachable_cover cover ⟨_, (order 0).property⟩).mp
      ⟨weight, 18, represented⟩
  have axes : (bilateralAxes L R).card = 7 := by
    simpa [Axis] using (Fintype.card_congr e).symm
  obtain ⟨_, _, _, _, _, least, _⟩ := optimal_fill_rate L R D (axes ▸ enough) reach
  have first := least 16 (by decide)
  have next := least 5056 (by decide)
  have firstLeast : IsLeast {t | AttainableBy L R 16 D t} _ :=
    ⟨first.1, first.2.1⟩
  have nextLeast : IsLeast {t | AttainableBy L R 5056 D t} _ :=
    ⟨next.1, next.2.1⟩
  refine ⟨d, L, R, D, e, _, _, reach, enough, exact, complete, firstLeast, nextLeast, ?_, ?_⟩
  · rw [Gap.physicalGap_eq_floorGap L R D e reach enough cover order complete exact
      15 _ firstLeast]
    exact gap_small
  · rw [Gap.physicalGap_eq_floorGap L R D e reach enough cover order complete exact
      5055 _ nextLeast]
    exact gap_large

/-- Uniform equality at radius 15 for the shift 5040, at the least attainable ticks. -/
def claim : Prop :=
  ∀ (d : ℕ) (L R : Fin d → ℕ) (D : ℕ) (e : Fin 7 ≃ Axis L R)
      (M : Finset (Finset (Fin 7))) (m : ℕ) (rows : Fin (m + 1) → ↥M),
    (feasibleVectors L R D).Nonempty → 7 ≤ D → ExactCover L R D e M →
    Function.Surjective rows → ∀ first next,
    IsLeast {t | AttainableBy L R 16 D t} first →
    IsLeast {t | AttainableBy L R 5056 D t} next →
    physicalGap D M rows 5055 next = physicalGap D M rows 15 first

/-- The quota-18 cover has floor gaps 1 and 0 at the two radii. -/
theorem refutes_radius_fifteen : ¬ claim := by
  intro uniform
  obtain ⟨d, L, R, D, e, first, next, reachable, enough, exactCover, listed,
    firstLeast, nextLeast, firstGap, nextGap⟩ := quota_eighteen_failure_at_fifteen
  have equal := uniform d L R D e cover 14 order reachable enough exactCover
    listed first next firstLeast nextLeast
  rw [firstGap, nextGap] at equal
  omega

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisRadiusFifteen
