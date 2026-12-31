/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisExactPeriod
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisExactPeriod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Common eventual seven-axis odd-radius shifts are exactly the multiples of 5040. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisStep120
import D5.S3.Combinatorics.Polycubes.GroupedRounding.CommonPeriodAxisLift
import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisBinaryMinorPeriod

/-! Three threshold covers give the exact seven-axis eventual period. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisExactPeriod

open Finset FiniteOddRadiusOnset UniformOddRadiusPeriod

open private grouped_period_of_physical_common from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisPeriodWitnesses

private theorem period_iterate {A : Type*} {f : ℕ → A} {K p n : ℕ}
    (period : ∀ i ≥ K, f (i + p) = f i) (late : K ≤ n) (j : ℕ) :
    f (n + j * p) = f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (period _ (late.trans (Nat.le_add_right _ _))).trans ih

private theorem period_divisor_from_residues {m p d a b : ℕ} (positive : 0 < d)
    (M : Finset (Finset (Fin 7))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (threshold : NaturalThreshold M)
    (reach : ∀ c : Fin d, c.val ≠ 0 → ∃ j : Fin d, (a + j.val * c.val) % d = b)
    (bad : ∀ h ≥ 1, 1 ≤ floorGap M rows (2 * (d * h + a) + 1))
    (good : ∀ h ≥ 1, floorGap M rows (2 * (d * h + b) + 1) = 0)
    (common : PhysicalCommonPeriod 7 p) : d ∣ p := by
  by_contra missing
  let c : Fin d := ⟨p % d, Nat.mod_lt _ positive⟩
  have nonzero : c.val ≠ 0 := fun zero => missing (Nat.dvd_of_mod_eq_zero zero)
  obtain ⟨j, residue⟩ := reach c nonzero
  have step : (a + j.val * p) % d = b := by
    have replace : (a + j.val * (p % d)) % d = (a + j.val * p) % d :=
      (Nat.ModEq.refl a).add ((Nat.mod_modEq p d).mul_left j.val)
    exact replace.symm.trans residue
  obtain ⟨K, period⟩ := grouped_period_of_physical_common M rows complete threshold common
  let n := d * (K + 1) + a
  have times : K + 1 ≤ d * (K + 1) := by
    simpa using Nat.mul_le_mul_right (K + 1) positive
  have late : K ≤ n := by dsimp [n]; omega
  let h := (n + j.val * p) / d
  have hpos : 1 ≤ h := by
    apply (Nat.le_div_iff_mul_le positive).mpr
    simp only [Nat.one_mul]
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < K + 1)).trans (by dsimp [n]; omega)
  have rem : (n + j.val * p) % d = b := by
    rw [show n + j.val * p = (a + j.val * p) + (K + 1) * d from by
      dsimp [n]; rw [Nat.mul_comm d]; ac_rfl]
    simpa using step
  have same : n + j.val * p = d * h + b := by
    have recover := Nat.mod_add_div (n + j.val * p) d
    rw [rem] at recover
    dsimp only [h]
    omega
  have eq := period_iterate (f := fun i => floorGap M rows (2 * i + 1)) period late j.val
  change floorGap M rows (2 * (n + j.val * p) + 1) = floorGap M rows (2 * n + 1) at eq
  rw [same, good h hpos] at eq
  have contrad := bad (K + 1) (by omega)
  change 1 ≤ floorGap M rows (2 * n + 1) at contrad
  omega

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisExactPeriod

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisExactPeriod.QuotaNine

open Finset FiniteOddRadiusOnset UniformOddRadiusPeriod
open private row cover weight represented row_in_cover gap_at_seven gap_at_one from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisStep120

open private grouped_period_of_physical_common from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisPeriodWitnesses

private theorem seven_dvd (p : ℕ) (common : PhysicalCommonPeriod 7 p) : 7 ∣ p := by
  let rows : Fin 7 → ↥cover := fun i => ⟨row i, row_in_cover i⟩
  have complete : Function.Surjective rows := by
    rintro ⟨S, member⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp member
    exact ⟨i, rfl⟩
  refine period_divisor_from_residues (a := 3) (b := 0) (by decide)
    cover rows complete ⟨weight, 9, represented⟩ ?_ ?_ ?_ common
  · decide +kernel
  · intro h large
    convert gap_at_seven rows complete h large using 2
    omega
  · intro h large
    convert gap_at_one rows complete h large using 2
    omega
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisExactPeriod.QuotaNine

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisExactPeriod.QuotaEighteen

open Finset FiniteOddRadiusOnset UniformOddRadiusPeriod
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open ParityScoreRounding RealAxisScores AxisScoreBounds
open FourAxisOddRadiusOnset (signedAxisScore)

open private grouped_period_of_physical_common from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisPeriodWitnesses

private def row : Fin 17 → Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 4}, {0, 2, 4}, {0, 1, 5}, {1, 2, 4, 5}, {0, 3, 4, 5},
    {1, 3, 4, 5}, {2, 3, 4, 5}, {1, 2, 4, 6}, {0, 3, 4, 6}, {1, 3, 4, 6}, {0, 2, 5, 6}, {1, 2, 5, 6}, {0, 3, 5, 6}]

private def cover : Finset (Finset (Fin 7)) := univ.image row

private def weight : Fin 7 → ℕ := ![8, 7, 6, 5, 4, 3, 2]

private theorem represented (S : Finset (Fin 7)) :
    (∃ U ∈ cover, U ⊆ S) ↔ IntervalThresholdObstruction.winning weight 18 S := by
  have verified : ∀ S : Finset (Fin 7), (∃ U ∈ cover, U ⊆ S) ↔ 18 ≤ ∑ i ∈ S, weight i := by
    decide +kernel
  exact verified S

private theorem row_mem (i : Fin 17) : row i ∈ cover := mem_image_of_mem _ (mem_univ _)

private theorem distinct : Function.Injective (mask cover) := by decide +kernel

private def score {A : Type*} [Ring A] (x : Fin 7 → A) (j : Fin 17) : A :=
  signedAxisScore (row j) x

private theorem dual {A : Type*} [CommRing A] (x : Fin 7 → A) :
    score x 3 + 4 * score x 5 + 2 * score x 6 + score x 10 + 3 * score x 13 +
      2 * score x 15 + 3 * score x 16 = 2 * x 0 := by
  norm_num [score, row, signedAxisScore, Fin.sum_univ_succ]
  ring

private theorem last_label {A : Type*} [CommRing A] (x : Fin 7 → A) :
    score x 5 + score x 13 + score x 15 + score x 16 = 2 * x 6 := by
  norm_num [score, row, signedAxisScore, Fin.sum_univ_succ]
  ring

private theorem real_optimum {m : ℕ} (rows : Fin (m + 1) → ↥cover)
    (complete : Function.Surjective rows) (r : ℕ) (large : 4 ≤ r) (odd : r % 2 = 1) :
    IsGreatest (realScores cover r rows) ((r : ℝ) / 8) := by
  let t : ℝ := (r : ℝ) / 8
  have rge : (4 : ℝ) ≤ r := by exact_mod_cast large
  constructor
  · apply (real_score_iff_axis_labels cover r rows complete t).mpr
    let x : Fin 7 → ℝ := ![(r : ℝ), 7*t, 6*t, 5*t, 4*t, 3*t, 2*t]
    refine ⟨x, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [x, odd, t] <;> first | omega | (constructor <;> linarith)
    · intro S hS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      change t ≤ score x j
      fin_cases j <;> norm_num [score, row, x, t, signedAxisScore, Fin.sum_univ_succ] <;> linarith
  · intro z hz
    obtain ⟨x, box, lower⟩ := (real_score_iff_axis_labels cover r rows complete z).mp hz
    have bound (i : Fin 17) : z ≤ score x i := lower _ (row_mem i)
    linarith [dual x, (box 0).2, bound 3, bound 5, bound 6, bound 10, bound 13, bound 15, bound 16]

private theorem grid_labels {m : ℕ} (rows : Fin (m+1) → ↥cover)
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
    (j : Fin 17) : score x j % 2 = 1 := by
  have p0 := parity 0
  have p1 := parity 1
  have p2 := parity 2
  have p3 := parity 3
  have p4 := parity 4
  have p5 := parity 5
  have p6 := parity 6
  fin_cases j <;> norm_num [score, row, signedAxisScore, Fin.sum_univ_succ] <;> omega

private theorem forbidden_score (x : Fin 7 → ℤ) (bound : ∀ j, z ≤ score x j)
    (cap : x 0 ≤ 8*z+1) (parity : ∀ i, x i % 2 = 1) : False := by
  have p0 := bound 3
  have p1 := bound 5
  have p2 := bound 6
  have p3 := bound 10
  have p4 := bound 13
  have p5 := bound 15
  have p6 := bound 16
  have total := dual x
  have odd0 := score_odd x parity 3
  have odd1 := score_odd x parity 5
  have odd4 := score_odd x parity 13
  have odd5 := score_odd x parity 15
  have odd6 := score_odd x parity 16
  have eq1 : score x 5 = z := by omega
  have eq4 : score x 13 = z := by omega
  have eq5 : score x 15 = z := by omega
  have eq6 : score x 16 = z := by omega
  have last := parity 6
  have lastSum := last_label x
  omega

private theorem witness_low (h : ℕ) (r : ℕ) (large : 16*h+1 ≤ r) :
    ∃ x : Fin 7 → ℤ, (∀ i, 1 ≤ x i ∧ x i ≤ (r : ℤ) ∧ x i % 2 = 1) ∧
      ∀ j, 2 * (h : ℤ) - 1 ≤ score x j := by
  let t : ℤ := h
  let x : Fin 7 → ℤ := ![16*t+1, 14*t+1, 12*t+1, 10*t+1, 8*t+1, 6*t+1, 4*t+1]
  have rge : (16 : ℤ) * h + 1 ≤ r := by exact_mod_cast large
  refine ⟨x, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [x, t] <;> omega
  · intro j
    fin_cases j <;> norm_num [score, row, x, t, signedAxisScore, Fin.sum_univ_succ] <;> omega

private theorem gap_at_nine {m : ℕ} (rows : Fin (m+1) → ↥cover)
    (complete : Function.Surjective rows) (h : ℕ) (positive : 1 ≤ h) :
    1 ≤ floorGap cover rows (16 * h + 9) := by
  let r := 16 * h + 9
  have odd : r % 2 = 1 := by dsimp [r]; omega
  have no : ¬ achieves (groupedBest cover r rows) (2 * (h : ℤ) + 1) := by
    intro feasible
    obtain ⟨x, box, lower⟩ := (grid_labels rows complete r odd _).mp feasible
    have cap := (box 0).2.1
    push_cast [r] at cap
    exact forbidden_score x lower (by omega) (fun i => (box i).2.2)
  have upper : (groupedBest cover r rows).getD 0 ≤ 2 * (h : ℤ) - 1 := by
    cases eq : groupedBest cover r rows with
    | none => simp [Option.getD]; omega
    | some z =>
      change z ≤ 2 * (h : ℤ) - 1
      by_contra! bigger
      obtain ⟨x, box, lower⟩ := (grid_labels rows complete r odd _).mp ⟨z, eq, le_rfl⟩
      apply no
      apply (grid_labels rows complete r odd _).mpr
      refine ⟨x, box, fun j => ?_⟩
      have read := lower j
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
    floorGap cover rows (16 * h + 1) = 0 := by
  let r := 16 * h + 1
  have odd : r % 2 = 1 := by dsimp [r]; omega
  obtain ⟨grid, read, lower⟩ := (grid_labels rows complete r odd _).mpr (witness_low h r le_rfl)
  obtain ⟨x, box, scores⟩ := (grid_labels rows complete r odd _).mp ⟨grid, read, le_rfl⟩
  have cap := (box 0).2.1
  push_cast [r] at cap
  have total := dual x
  have a := scores 3
  have b := scores 5
  have c := scores 6
  have d := scores 10
  have e := scores 13
  have f := scores 15
  have g := scores 16
  have upper : grid ≤ 2 * (h : ℤ) := by omega
  have upperR : (grid : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast upper
  have lowerR : 2 * (h : ℝ) - 1 ≤ (grid : ℝ) := by exact_mod_cast lower
  change floorGap cover rows r = 0
  rw [floorGap, (real_optimum rows complete r (by dsimp [r]; omega) odd).csSup_eq,
    read, Option.getD_some]
  apply Int.floor_eq_iff.mpr
  push_cast [r]
  constructor <;> linarith

private theorem eight_dvd (p : ℕ) (common : PhysicalCommonPeriod 7 p) : 8 ∣ p := by
  let rows : Fin 17 → ↥cover := fun i => ⟨row i, row_mem i⟩
  have complete : Function.Surjective rows := by
    rintro ⟨S, member⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp member
    exact ⟨i, rfl⟩
  refine period_divisor_from_residues (a := 4) (b := 0) (by decide)
    cover rows complete ⟨weight, 18, represented⟩ ?_ ?_ ?_ common
  · decide +kernel
  · intro h large
    convert gap_at_nine rows complete h large using 2
    omega
  · intro h large
    convert gap_at_one rows complete h large using 2
    omega
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisExactPeriod.QuotaEighteen

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisExactPeriod.QuotaSeventeen

open Finset FiniteOddRadiusOnset UniformOddRadiusPeriod
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open ParityScoreRounding RealAxisScores AxisScoreBounds
open FourAxisOddRadiusOnset (signedAxisScore)

open private grouped_period_of_physical_common from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisPeriodWitnesses

private def row : Fin 13 → Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 4}, {0, 2, 4},
    {1, 2, 4}, {0, 3, 4}, {0, 1, 5}, {0, 2, 5}, {1, 3, 4, 5},
    {0, 1, 6}, {2, 3, 4, 5, 6}]

private def cover : Finset (Finset (Fin 7)) := univ.image row

private def weight : Fin 7 → ℕ := ![9, 7, 6, 4, 4, 2, 1]

private theorem represented (S : Finset (Fin 7)) :
    (∃ U ∈ cover, U ⊆ S) ↔ IntervalThresholdObstruction.winning weight 17 S := by
  have verified : ∀ S : Finset (Fin 7), (∃ U ∈ cover, U ⊆ S) ↔ 17 ≤ ∑ i ∈ S, weight i := by
    decide +kernel
  exact verified S

private theorem row_mem (i : Fin 13) : row i ∈ cover := mem_image_of_mem _ (mem_univ _)

private theorem distinct : Function.Injective (mask cover) := by decide +kernel

private def score {A : Type*} [Ring A] (x : Fin 7 → A) (j : Fin 13) : A :=
  signedAxisScore (row j) x

private theorem dual {A : Type*} [CommRing A] (x : Fin 7 → A) :
    score x 3 + score x 6 + 2 * score x 7 + 3 * score x 9 + 2 * score x 10 +
      5 * score x 11 + 4 * score x 12 = 2 * x 0 := by
  norm_num [score, row, signedAxisScore, Fin.sum_univ_succ]
  ring

private theorem real_optimum {m : ℕ} (rows : Fin (m + 1) → ↥cover)
    (complete : Function.Surjective rows) (r : ℕ) (large : 9 ≤ r) (odd : r % 2 = 1) :
    IsGreatest (realScores cover r rows) ((r : ℝ) / 9) := by
  let t : ℝ := (r : ℝ) / 9
  have rge : (9 : ℝ) ≤ r := by exact_mod_cast large
  constructor
  · apply (real_score_iff_axis_labels cover r rows complete t).mpr
    let x : Fin 7 → ℝ := ![(r : ℝ), 7*t, 6*t, 4*t, 4*t, 2*t, t]
    refine ⟨x, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [x, odd, t] <;> first | omega | (constructor <;> linarith)
    · intro S hS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      change t ≤ score x j
      fin_cases j <;> norm_num [score, row, x, t, signedAxisScore, Fin.sum_univ_succ] <;> linarith
  · intro z hz
    obtain ⟨x, box, lower⟩ := (real_score_iff_axis_labels cover r rows complete z).mp hz
    have bound (i : Fin 13) : z ≤ score x i := lower _ (row_mem i)
    linarith [dual x, (box 0).2, bound 3, bound 6, bound 7, bound 9, bound 10, bound 11, bound 12]

private theorem grid_labels {m : ℕ} (rows : Fin (m+1) → ↥cover)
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
    (j : Fin 13) : score x j % 2 = 1 := by
  have p0 := parity 0
  have p1 := parity 1
  have p2 := parity 2
  have p3 := parity 3
  have p4 := parity 4
  have p5 := parity 5
  have p6 := parity 6
  fin_cases j <;> norm_num [score, row, signedAxisScore, Fin.sum_univ_succ] <;> omega

private theorem forbidden_score (x : Fin 7 → ℤ) (bound : ∀ j, z ≤ score x j)
    (cap : x 0 ≤ 9 * z) (parity : ∀ i, x i % 2 = 1) : False := by
  have a := bound 3
  have b := bound 6
  have c := bound 7
  have d := bound 9
  have e := bound 10
  have f := bound 11
  have g := bound 12
  have total := dual x
  have aEq : score x 3 = z := by omega
  have bEq : score x 6 = z := by omega
  have cEq : score x 7 = z := by omega
  have dEq : score x 9 = z := by omega
  have eEq : score x 10 = z := by omega
  have fEq : score x 11 = z := by omega
  have gEq : score x 12 = z := by omega
  have last := parity 2
  norm_num [score, row, signedAxisScore, Fin.sum_univ_succ] at aEq bEq cEq dEq eEq fEq gEq
  have forced : x 2 = 6 * z := by omega
  omega

private theorem witness_low (h : ℕ) (r : ℕ) (large : 18*h+1 ≤ r) :
    ∃ x : Fin 7 → ℤ, (∀ i, 1 ≤ x i ∧ x i ≤ (r : ℤ) ∧ x i % 2 = 1) ∧
      ∀ j, 2 * (h : ℤ) - 1 ≤ score x j := by
  let t : ℤ := h
  let x : Fin 7 → ℤ := ![18*t+1, 14*t+1, 12*t+1, 8*t+1, 8*t+1, 4*t+1, 2*t+1]
  have rge : (18 : ℤ) * h + 1 ≤ r := by exact_mod_cast large
  refine ⟨x, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [x, t] <;> omega
  · intro j
    fin_cases j <;> norm_num [score, row, x, t, signedAxisScore, Fin.sum_univ_succ] <;> omega

private theorem gap_at_nine {m : ℕ} (rows : Fin (m+1) → ↥cover)
    (complete : Function.Surjective rows) (h : ℕ) (positive : 1 ≤ h) :
    1 ≤ floorGap cover rows (18 * h + 9) := by
  let r := 18 * h + 9
  have odd : r % 2 = 1 := by dsimp [r]; omega
  have no : ¬ achieves (groupedBest cover r rows) (2 * (h : ℤ) + 1) := by
    intro feasible
    obtain ⟨x, box, lower⟩ := (grid_labels rows complete r odd _).mp feasible
    have cap := (box 0).2.1
    push_cast [r] at cap
    exact forbidden_score x lower (by omega) (fun i => (box i).2.2)
  have upper : (groupedBest cover r rows).getD 0 ≤ 2 * (h : ℤ) - 1 := by
    cases eq : groupedBest cover r rows with
    | none => simp [Option.getD]; omega
    | some z =>
      change z ≤ 2 * (h : ℤ) - 1
      by_contra! bigger
      obtain ⟨x, box, lower⟩ := (grid_labels rows complete r odd _).mp ⟨z, eq, le_rfl⟩
      apply no
      apply (grid_labels rows complete r odd _).mpr
      refine ⟨x, box, fun j => ?_⟩
      have read := lower j
      have par := score_odd x (fun i => (box i).2.2) j
      omega
  change 1 ≤ floorGap cover rows r
  rw [floorGap, (real_optimum rows complete r (by dsimp [r]; omega) odd).csSup_eq]
  apply Int.le_floor.mpr
  have upperR : ((groupedBest cover r rows).getD 0 : ℝ) ≤ 2 * (h : ℝ) - 1 := by
    exact_mod_cast upper
  push_cast [r]
  linarith

private theorem gap_at_three {m : ℕ} (rows : Fin (m+1) → ↥cover)
    (complete : Function.Surjective rows) (h : ℕ) (positive : 1 ≤ h) :
    floorGap cover rows (18 * h + 3) = 0 := by
  let r := 18 * h + 3
  have odd : r % 2 = 1 := by dsimp [r]; omega
  obtain ⟨grid, read, lower⟩ := (grid_labels rows complete r odd _).mpr (witness_low h r (by dsimp [r]; omega))
  obtain ⟨x, box, scores⟩ := (grid_labels rows complete r odd _).mp ⟨grid, read, le_rfl⟩
  have cap := (box 0).2.1
  push_cast [r] at cap
  have total := dual x
  have a := scores 3
  have b := scores 6
  have c := scores 7
  have d := scores 9
  have e := scores 10
  have f := scores 11
  have g := scores 12
  have upper : grid ≤ 2 * (h : ℤ) := by omega
  have upperR : (grid : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast upper
  have lowerR : 2 * (h : ℝ) - 1 ≤ (grid : ℝ) := by exact_mod_cast lower
  change floorGap cover rows r = 0
  rw [floorGap, (real_optimum rows complete r (by dsimp [r]; omega) odd).csSup_eq,
    read, Option.getD_some]
  apply Int.floor_eq_iff.mpr
  push_cast [r]
  constructor <;> linarith

private theorem nine_dvd (p : ℕ) (common : PhysicalCommonPeriod 7 p) : 9 ∣ p := by
  let rows : Fin 13 → ↥cover := fun i => ⟨row i, row_mem i⟩
  have complete : Function.Surjective rows := by
    rintro ⟨S, member⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp member
    exact ⟨i, rfl⟩
  refine period_divisor_from_residues (a := 4) (b := 1) (by decide)
    cover rows complete ⟨weight, 17, represented⟩ ?_ ?_ ?_ common
  · decide +kernel
  · intro h large
    convert gap_at_nine rows complete h large using 2
    omega
  · intro h large
    convert gap_at_three rows complete h large using 2
    omega
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisExactPeriod.QuotaSeventeen

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisExactPeriod

open UniformOddRadiusPeriod FiniteOddRadiusOnset
open CooperativeFillTime ConvexFillRate
open OddPeriodVertexBound

private theorem half_step_lower_bound (p : ℕ) (common : PhysicalCommonPeriod 7 p) :
    2520 ∣ p := by
  have h60 := CommonPeriodAxisLift.every_common_period_above_six_dvd 7 p (by decide) common
  have h420 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 60 7) h60 (QuotaNine.seven_dvd p common)
  have h8 := QuotaEighteen.eight_dvd p common
  have h9 := QuotaSeventeen.nine_dvd p common
  have both := Nat.lcm_dvd (Nat.lcm_dvd h420 h8) h9
  simpa only [show Nat.lcm (Nat.lcm 420 8) 9 = 2520 by decide] using both

private theorem half_step_2520 : PhysicalCommonPeriod 7 2520 := by
  refine ⟨halfPeriod 7 * smallBound 7, ?_⟩
  intro d L R D e M m rows reachable enough cover complete n large first next hfirst hnext
  exact SevenAxisBinaryMinorPeriod.physical_step5040_at_explicit_onset
    L R D e M rows reachable enough cover complete n large first next hfirst hnext

private theorem physical_common_period_mul (k p : ℕ) (common : PhysicalCommonPeriod k p)
    (j : ℕ) : PhysicalCommonPeriod k (j * p) := by
  obtain ⟨K, period⟩ := common
  refine ⟨K, ?_⟩
  intro d L R D e M m rows reachable enough cover complete n large first next hfirst hnext
  let f (a : ℕ) := floorGap M rows (2 * a + 1)
  have axes : (bilateralAxes L R).card = k := by
    simpa [Axis] using (Fintype.card_congr e).symm
  obtain ⟨_, _, _, _, ticks, least, _⟩ := optimal_fill_rate L R D (axes ▸ enough) reachable
  have at_tick (a : ℕ) : IsLeast {t | AttainableBy L R (2 * a + 1 + 1) D t}
      (ticks (2 * a + 1 + 1)) := by
    have result := least (2 * a + 1 + 1) (by omega)
    exact ⟨result.1, result.2.1⟩
  have advance_one (a : ℕ) (ha : K ≤ a) : f (a + p) = f a := by
    have result := period d L R D e M m rows reachable enough cover complete a ha
      _ _ (at_tick a) (at_tick (a + p))
    simpa only [f, Gap.physicalGap_eq_floorGap L R D e reachable enough M rows complete cover
      _ _ (at_tick a), Gap.physicalGap_eq_floorGap L R D e reachable enough M rows complete cover
      _ _ (at_tick (a + p))] using result
  rw [Gap.physicalGap_eq_floorGap L R D e reachable enough M rows complete cover _ _ hnext,
    Gap.physicalGap_eq_floorGap L R D e reachable enough M rows complete cover _ _ hfirst]
  exact period_iterate advance_one large j

theorem physical_common_period_seven_iff (p : ℕ) :
    PhysicalCommonPeriod 7 p ↔ 2520 ∣ p := by
  refine ⟨half_step_lower_bound p, ?_⟩
  rintro ⟨j, rfl⟩
  simpa only [Nat.mul_comm 2520 j] using physical_common_period_mul 7 2520 half_step_2520 j

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisExactPeriod
