/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/ArbitraryCoverOddPeriod
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/ArbitraryCoverOddPeriod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The odd-radius physical floor gap eventually repeats for each fixed exact cover. -/
import D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
import D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
import D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisScoreBounds
import D5.S3.Combinatorics.Polycubes.GroupedRounding.UnitScoreOptimization

/-! Eventual odd-radius periods obtained from a rational optimal direction. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod

open Finset Matrix
open scoped Matrix
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.RationalShift

private def unitRhs {I : Type*} (A : Finset (I → ℤ)) (B : ℕ) : ScoreConstraint A → ℤ
  | .inl (false, some _) => 0
  | j => scoreRhs A B j

private theorem unit_constraints {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (I → ℤ)) (B : ℕ) (x : Option I → ℝ) :
    x ∈ halfspaces (scoreMatrix A) (unitRhs A B) ↔
      |x none| ≤ B ∧ (∀ i, 0 ≤ x (some i) ∧ x (some i) ≤ 1) ∧
      ∀ σ ∈ A, x none ≤ ∑ i, (σ i : ℝ) * x (some i) := by
  have rhs : unitRhs A B =
      UnitScoreOptimization.integerBoxScoreRhs A (fun _ => 0) (fun _ => 1) B := by
    funext row
    unfold unitRhs
    split
    · rfl
    · rename_i neq
      rcases row with ⟨s, i⟩ | row
      · cases s <;> cases i <;> first | rfl | exact (neq _ rfl).elim
      · rfl
  rw [rhs]
  simpa using UnitScoreOptimization.boxed_score_constraints A (fun _ => 0) (fun _ => 1) B x

private theorem rational_box_witness {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (I → ℤ)) :
    ∃ q : ℕ, 0 < q ∧ ∃ s : ℤ, 0 ≤ s ∧ ∃ u : I → ℤ,
      (∀ i, 0 ≤ u i ∧ u i ≤ (q : ℤ)) ∧
      (∀ σ ∈ A, s ≤ ∑ i, σ i * u i) ∧
      (∀ (n : ℕ) (y : I → ℝ) (z : ℝ),
        (∀ i, 0 ≤ y i ∧ y i ≤ (n : ℝ)) →
        (∀ σ ∈ A, z ≤ ∑ i, (σ i : ℝ) * y i) →
        z ≤ n * Fintype.card I →
        (q : ℝ) * z ≤ n * (s : ℝ)) := by
  classical
  let B := Fintype.card I
  let C := halfspaces (scoreMatrix A) (unitRhs A B)
  have compact : IsCompact C := UnitScoreOptimization.halfspaces_compact_of_box _ _
    (fun i => i.elim (-(B : ℝ)) fun _ => 0) (fun i => i.elim (B : ℝ) fun _ => 1) (by
      intro x hx
      obtain ⟨hobj, hbox, _⟩ := (unit_constraints A B x).mp hx
      exact ⟨fun i => i.casesOn (abs_le.mp hobj).1 fun a => (hbox a).1,
        fun i => i.casesOn (abs_le.mp hobj).2 fun a => (hbox a).2⟩)
  have nonempty : C.Nonempty := by
    refine ⟨0, (unit_constraints A B 0).mpr ?_⟩
    simp
  obtain ⟨x, hx, optimum, d, hd, v, integer⟩ :=
    rational_max_coordinate _ _ none compact nonempty
  have qpos : 0 < d.toNat := by omega
  have hreal : (d.toNat : ℝ) = (d : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hd.le
  obtain ⟨nonnegative, box, scores, upper⟩ :=
    UnitScoreOptimization.scaled_unit_box_witness A B d.toNat C (by rfl) qpos
      (unit_constraints A B) x hx optimum v (fun i => by rw [hreal, integer])
  exact ⟨d.toNat, qpos, v none, nonnegative, fun i => v (some i), box, scores, upper⟩


open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill ParityScoreRounding
open GroupedRounding.FourAxisOddRadiusOnset GroupedRounding.RealAxisScores
open GroupedRounding.FiniteOddRadiusOnset GroupedRounding.OddRadiusOneExceptionEventual

private def rowCoefficients {k : ℕ} (S : Finset (Fin k)) (i : Fin k) : ℤ :=
  if i ∈ S then 1 else -1

private theorem row_cone_witness {k : ℕ} (M : Finset (Finset (Fin k))) (inhabited : M.Nonempty) :
    ∃ q : ℕ, 0 < q ∧ ∃ s : ℤ, ∃ u : Fin k → ℤ,
      0 ≤ s ∧ (∀ i, 0 ≤ u i ∧ u i ≤ (q : ℤ)) ∧
      (∀ σ ∈ M, s ≤ signedAxisScore σ u) ∧
      (∀ (n : ℕ) (y : Fin k → ℝ) (z : ℝ),
        (∀ i, 0 ≤ y i ∧ y i ≤ (n : ℝ)) →
        (∀ σ ∈ M, z ≤ signedAxisScore σ y) →
        (q : ℝ) * z ≤ n * (s : ℝ)) := by
  let A := M.image rowCoefficients
  obtain ⟨q, positive, s, sPos, u, box, lower, upper⟩ := rational_box_witness A
  refine ⟨q, positive, s, u, sPos, box,
    (AxisScoreBounds.signed_row_image_iff M u s).mp lower, ?_⟩
  intro n y z allowed bound
  refine upper n y z allowed ((AxisScoreBounds.signed_row_image_iff M y z).mpr bound) ?_
  obtain ⟨S, hS⟩ := inhabited
  refine (bound S hS).trans ((le_abs_self _).trans ?_)
  simpa [mul_comm] using AxisScoreBounds.abs_signed_axis_score_le y n allowed S

private theorem signed_add {k : ℕ} {R : Type*} [Ring R] (S : Finset (Fin k)) (x y : Fin k → R) :
    signedAxisScore S (x + y) = signedAxisScore S x + signedAxisScore S y := by
  simp only [signedAxisScore, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem signed_sub {k : ℕ} {R : Type*} [Ring R] (S : Finset (Fin k)) (x y : Fin k → R) :
    signedAxisScore S (x - y) = signedAxisScore S x - signedAxisScore S y := by
  simp only [signedAxisScore, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem signed_smul {k : ℕ} {R : Type*} [CommRing R]
    (S : Finset (Fin k)) (a : R) (x : Fin k → R) :
    signedAxisScore S (fun i => a * x i) = a * signedAxisScore S x := by
  simp only [signedAxisScore, Finset.mul_sum, mul_left_comm]

private theorem signed_cast {k : ℕ} (S : Finset (Fin k)) (x : Fin k → ℤ) :
    ((signedAxisScore S x : ℤ) : ℝ) = signedAxisScore S (fun i => (x i : ℝ)) := by
  simp [signedAxisScore, Int.cast_sum, apply_ite]

private theorem real_interval_scores {k m : ℕ} (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (r : ℕ) :
    (realScores M r rows).Nonempty ∧ BddAbove (realScores M r rows) := by
  constructor
  · refine ⟨-(k : ℝ), (real_score_iff_axis_labels M r rows complete _).mpr ?_⟩
    refine ⟨fun _ => (r % 2 : ℕ), fun _ => ⟨le_rfl, by change ((r % 2 : ℕ) : ℝ) ≤ (r : ℝ); exact_mod_cast Nat.mod_le r 2⟩, ?_⟩
    intro S _
    unfold signedAxisScore
    calc
      -(k : ℝ) = ∑ _ : Fin k, (-1 : ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        have hr : (r % 2 : ℕ) ≤ 1 := by omega
        have hrR : ((r % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hr
        by_cases h : i ∈ S <;> simp [h] <;> linarith
  · refine ⟨(k : ℝ) * r, fun z hz => ?_⟩
    obtain ⟨x, box, scores⟩ := (real_score_iff_axis_labels M r rows complete _).mp hz
    refine (scores _ (rows 0).property).trans ?_
    unfold signedAxisScore
    calc
      _ ≤ ∑ _ : Fin k, (r : ℝ) := by
        apply sum_le_sum
        intro i _
        have lower : 0 ≤ x i := (by positivity : (0 : ℝ) ≤ ((r % 2 : ℕ) : ℝ)).trans (box i).1
        by_cases h : i ∈ (rows 0).val
        · simpa [h] using (box i).2
        · simp [h]
          linarith
      _ = _ := by simp

private theorem real_score_shift {k m : ℕ} (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (n q : ℕ) (u : Fin k → ℤ) (s : ℤ)
    (box : ∀ i, 0 ≤ u i ∧ u i ≤ q) (score : ∀ S ∈ M, s ≤ signedAxisScore S u) :
    sSup (realScores M (2*n+1) rows) + 2*(s : ℝ) ≤ sSup (realScores M (2*(n+q)+1) rows) := by
  have left := real_interval_scores M rows complete (2*n+1)
  have right := real_interval_scores M rows complete (2*(n+q)+1)
  rw [← le_sub_iff_add_le]
  apply csSup_le left.1
  intro z hz
  rw [le_sub_iff_add_le]
  apply le_csSup right.2
  obtain ⟨x, fit, proves⟩ := (real_score_iff_axis_labels M (2*n+1) rows complete _).mp hz
  refine (real_score_iff_axis_labels M (2*(n+q)+1) rows complete _).mpr
    ⟨x + (fun i => 2*(u i : ℝ)), fun i => ?_, fun S hS => ?_⟩
  · have lo := (fit i).1
    have hi := (fit i).2
    have low : 0 ≤ (u i : ℝ) := by exact_mod_cast (box i).1
    have high : (u i : ℝ) ≤ (q : ℝ) := by exact_mod_cast (box i).2
    have p (a : ℕ) : (2*a+1)%2=1 := by omega
    simp only [Pi.add_apply, p, Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at lo hi ⊢
    constructor <;> linarith
  · rw [signed_add, signed_smul, ← signed_cast]
    have bound : (s : ℝ) ≤ ((signedAxisScore S u : ℤ) : ℝ) := by exact_mod_cast score S hS
    linarith [proves S hS]



private theorem grid_score_exists {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (n : ℕ) :
    ∃ G, groupedBest M (2*n+1) rows = some G := by
  have rOdd : (2*n+1)%2=1 := by omega
  have lower := grouped_grid_score_of_axis_labels M (2*n+1) rows complete (-(k : ℤ)) (fun _ => 1)
  apply Exists.imp (fun _ h => h.1) (lower (fun _ => by rw [rOdd]; simp [parityOK]) ?_)
  intro S _
  unfold signedAxisScore
  calc
    -(k : ℤ) = ∑ _ : Fin k, (-1 : ℤ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      by_cases h : i ∈ S <;> simp [h]

private theorem grid_score_shift {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (n q : ℕ)
    (u : Fin k → ℤ) (s : ℤ) (box : ∀ i, 0 ≤ u i ∧ u i ≤ q)
    (score : ∀ S ∈ M, s ≤ signedAxisScore S u) :
    (groupedBest M (2*n+1) rows).getD 0 + 2*s ≤ (groupedBest M (2*(n+q)+1) rows).getD 0 := by
  obtain ⟨G, hG⟩ := grid_score_exists M rows complete n
  rw [hG]
  obtain ⟨y, fit, good⟩ := (groupedBest_correct M (2*n+1) rows complete G).mp ⟨G, hG, le_rfl⟩
  let shift (W : Finset (Finset (Fin k))) := 2 * ∑ i ∈ axesAt M W, u i
  have atLeast : achieves (groupedBest M (2*(n+q)+1) rows) (G + 2*s) := by
    apply (groupedBest_correct _ _ _ complete _).mpr
    refine ⟨fun W => y W + shift W, fun W hW => ?_, fun S hS => ?_⟩
    · have p (j : ℕ) : (2*j+1)%2=1 := by omega
      have goodBox := fit W hW
      simp only [low, high, p, Nat.cast_one, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at goodBox ⊢
      have nonneg : 0 ≤ ∑ i ∈ axesAt M W, u i := sum_nonneg fun i _ => (box i).1
      have upper : ∑ i ∈ axesAt M W, u i ≤ (axesAt M W).card * (q : ℤ) := by
        simpa using (sum_le_sum (s := axesAt M W) fun i _ => (box i).2)
      have cap : ((axesAt M W).card : ℤ) * (2 * ((n : ℤ) + q) + 1) =
          (axesAt M W).card * (2 * (n : ℤ) + 1) + 2 * ((axesAt M W).card * (q : ℤ)) := by ring
      rw [cap]
      dsimp only [shift]
      omega
    · let sign (W : Finset (Finset (Fin k))) : ℤ := if S ∈ W then 1 else -1
      change G + 2*s ≤ ∑ W ∈ groups M, sign W * (y W + shift W)
      have row : signedAxisScore S u = ∑ W ∈ groups M, sign W * ∑ i ∈ axesAt M W, u i :=
        axis_score_by_groups M S hS u
      have moved : ∑ W ∈ groups M, sign W * shift W = 2 * signedAxisScore S u := by
        rw [row, mul_sum]
        apply sum_congr rfl
        intro W _
        unfold shift
        ring
      simp only [mul_add, Finset.sum_add_distrib]
      rw [moved]
      have bound := score S hS
      exact add_le_add (good S hS) (by omega : 2*s ≤ 2 * signedAxisScore S u)
  obtain ⟨H, hH, le⟩ := atLeast
  simpa [hH] using le

private theorem real_score_upper {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m+1) → ↥M) (complete : Function.Surjective rows) (q : ℕ) (qPos : 0 < q)
    (s : ℤ) (upper : ∀ (n : ℕ) (y : Fin k → ℝ) (z : ℝ),
        (∀ i, 0 ≤ y i ∧ y i ≤ (n : ℝ)) →
        (∀ S ∈ M, z ≤ signedAxisScore S y) →
        (q : ℝ) * z ≤ n * (s : ℝ)) (n : ℕ) :
    (q : ℝ) * (sSup (realScores M (2*n+1) rows) - k) ≤ 2*(n : ℝ)*s := by
  have posR : 0 < (q : ℝ) := by exact_mod_cast qPos
  have all : ∀ z ∈ realScores M (2*n+1) rows, z ≤ k + (2*(n : ℝ)*s)/(q : ℝ) := by
    intro z hz
    obtain ⟨x, fit, rowsBound⟩ := (real_score_iff_axis_labels M (2*n+1) rows complete z).mp hz
    let y (i : Fin k) := (x i - 1)/2
    have bounds (i : Fin k) : 0 ≤ y i ∧ y i ≤ n := by
      have odd : (2*n+1)%2=1 := by omega
      have f := fit i
      simp only [odd, Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at f
      dsimp [y]
      constructor <;> linarith
    have score (A : Finset (Fin k)) (hA : A ∈ M) :
        (z - (k : ℝ))/2 ≤ signedAxisScore A y := by
      have offset : signedAxisScore A (fun _ => (1 : ℝ)) ≤ (k : ℝ) := by
        unfold signedAxisScore
        calc
          _ ≤ ∑ _ : Fin k, (1 : ℝ) := by
            apply sum_le_sum
            intro i _
            by_cases h : i ∈ A <;> simp [h]
          _ = _ := by simp
      let shifted : Fin k → ℝ := x - (fun _ => 1)
      have read : y = (fun i => (1/2 : ℝ) * shifted i) := by
        funext i
        simp only [y, shifted, Pi.sub_apply]
        ring
      rw [read, signed_smul]
      unfold shifted
      rw [signed_sub]
      linarith [rowsBound A hA]
    have bound := upper n y ((z - (k : ℝ))/2) bounds score
    rw [← sub_le_iff_le_add', le_div_iff₀ posR]
    nlinarith only [bound]
  have sup := csSup_le (real_interval_scores M rows complete (2*n+1)).1 all
  have bound : sSup (realScores M (2*n+1) rows) - k ≤ (2*(n : ℝ)*s)/(q : ℝ) := by linarith
  rw [le_div_iff₀ posR] at bound
  simpa [mul_comm] using bound



private theorem floor_gap_eventual_odd_period_of_witness {k m : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows)
    (q : ℕ) (qPos : 0 < q) (s : ℤ) (u : Fin k → ℤ)
    (box : ∀ i, 0 ≤ u i ∧ u i ≤ (q : ℤ))
    (rowBound : ∀ S ∈ M, s ≤ signedAxisScore S u)
    (upper : ∀ (n : ℕ) (y : Fin k → ℝ) (z : ℝ),
      (∀ i, 0 ≤ y i ∧ y i ≤ (n : ℝ)) → (∀ S ∈ M, z ≤ signedAxisScore S y) →
      (q : ℝ) * z ≤ n * (s : ℝ)) :
    ∃ K : ℕ, ∀ n ≥ K, floorGap M rows (2 * (n + q) + 1) = floorGap M rows (2 * n + 1) := by
  let realValue (n : ℕ) := sSup (realScores M (2*n+1) rows)
  let gridValue (n : ℕ) := (groupedBest M (2*n+1) rows).getD 0
  let realShifted (n : ℕ) := ⌊realValue n⌋ - (k : ℤ)
  let gridShifted (n : ℕ) := gridValue n - (k : ℤ)
  have qNonneg : 0 ≤ (q : ℝ) := by positivity
  have realUpper (n : ℕ) : (q : ℤ) * realShifted n ≤ (n : ℤ) * (2*s) := by
    have le := Int.floor_le (realValue n)
    have transit := (mul_le_mul_of_nonneg_left (sub_le_sub_right le (k : ℝ)) qNonneg).trans
      (real_score_upper M rows complete q qPos s upper n)
    have casted : (q : ℝ) * (realShifted n : ℝ) ≤ (n : ℝ) * ((2*s : ℤ) : ℝ) := by
      push_cast [realShifted]
      convert transit using 1; ring
    exact_mod_cast casted
  have gridUpper (n : ℕ) : (q : ℤ) * gridShifted n ≤ (n : ℤ) * (2*s) := by
    obtain ⟨G, hG⟩ := grid_score_exists M rows complete n
    have grid_le : (gridValue n : ℝ) ≤ realValue n := by
      have feasible := grid_threshold_real M rows (2*n+1) complete G ⟨G, hG, le_rfl⟩
      have upperR := (real_interval_scores M rows complete (2*n+1)).2
      simpa only [realValue, gridValue, hG, Option.getD] using le_csSup upperR feasible
    have integer_le : gridValue n ≤ ⌊realValue n⌋ := Int.le_floor.mpr grid_le
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right integer_le (k : ℤ)) (by positivity)).trans
      (realUpper n)
  have realAdvance (n : ℕ) : realShifted n + 2*s ≤ realShifted (n+q) := by
    have shift := real_score_shift M rows complete n q u s box rowBound
    have intShift : ⌊realValue n⌋ + 2*s ≤ ⌊realValue (n+q)⌋ := by
      rw [← Int.floor_add_intCast]
      apply Int.floor_mono
      simpa [realValue] using shift
    dsimp only [realShifted]
    omega
  have gridAdvance (n : ℕ) : gridShifted n + 2*s ≤ gridShifted (n+q) := by
    have shift := grid_score_shift M rows complete n q u s box rowBound
    dsimp only [gridShifted, gridValue]
    omega
  obtain ⟨Kr, nextR⟩ := eventual_integer_increment realShifted q (2*s) qPos realUpper realAdvance
  obtain ⟨Kg, nextG⟩ := eventual_integer_increment gridShifted q (2*s) qPos gridUpper gridAdvance
  refine ⟨max Kr Kg, fun n hn => ?_⟩
  have score (p : ℕ) : floorGap M rows (2*p+1) = (realShifted p - gridShifted p)/2 := by
    change ⌊(realValue p - (gridValue p : ℝ)) / (2 : ℝ)⌋ = _
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Int.floor_div_natCast,
      Int.floor_sub_intCast]
    congr 1
    dsimp [realShifted, gridShifted]
    ring
  rw [score, score, nextR n ((le_max_left _ _).trans hn), nextG n ((le_max_right _ _).trans hn)]
  congr 1
  ring



theorem floor_gap_eventual_odd_period {k m : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) :
    ∃ q : ℕ, 0 < q ∧ ∃ K : ℕ, ∀ n ≥ K,
      floorGap M rows (2*(n+q)+1) = floorGap M rows (2*n+1) := by
  obtain ⟨q, qPos, s, u, _, box, rowBound, upper⟩ :=
    row_cone_witness M ⟨(rows 0).val, (rows 0).property⟩
  exact ⟨q, qPos, floor_gap_eventual_odd_period_of_witness
    M rows complete q qPos s u box rowBound upper⟩


namespace Score

export ArbitraryCoverOddPeriod (rowCoefficients signed_add signed_smul signed_cast
  real_score_upper real_score_shift grid_score_exists real_interval_scores grid_score_shift
  floor_gap_eventual_odd_period_of_witness)

end Score

end D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod
