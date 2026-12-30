/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/OddPeriodScoreWitness
   generality: I
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The grouped real scores have integer witnesses at a common scale. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPeriodVertexBound
import D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod
import D5.S3.Combinatorics.Polycubes.GroupedRounding.ScoreGapPeriodicity

/-! Scaled optima in the unit box and in the grouped parity box. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPeriodScoreWitness

open Matrix Finset Set
open scoped Matrix Nat

open OddPeriodVertexBound UnitScoreOptimization AxisScoreBounds
open GroupedFillTick IntervalGroupedScore IntervalRowFiber
open D5.S3.LinearAlgebra.Matrix.BinaryMinorDenominators

open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.RationalShift
open D5.S3.Combinatorics.Polycubes.GroupedRounding

private theorem bounded_box_witness {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (I → ℤ)) (inhabited : A.Nonempty)
    (coeff : ∀ σ ∈ A, ∀ i, σ i = 1 ∨ σ i = -1) (N : ℕ)
    (clear : ∀ (B : ℤ) (x : Option I → ℝ),
      x ∈ (halfspaces (scoreMatrix A) (integerBoxScoreRhs A (fun _ => 0) (fun _ => 1) B)).extremePoints ℝ →
      |x none| < (B : ℝ) → ∃ v : Option I → ℤ, ∀ j, (divisorLcm N : ℝ) * x j = v j) :
    ∃ s : ℤ, 0 ≤ s ∧ ∃ u : I → ℤ,
      (∀ i, 0 ≤ u i ∧ u i ≤ ((divisorLcm N : ℕ) : ℤ)) ∧
      (∀ σ ∈ A, s ≤ ∑ i, σ i * u i) ∧
      (∀ (n : ℕ) (y : I → ℝ) (z : ℝ),
        (∀ i, 0 ≤ y i ∧ y i ≤ (n : ℝ)) →
        (∀ σ ∈ A, z ≤ ∑ i, (σ i : ℝ) * y i) →
        z ≤ n * Fintype.card I →
        ((divisorLcm N : ℕ) : ℝ) * z ≤ n * (s : ℝ)) := by
  classical
  let B := Fintype.card I + 1
  let b := integerBoxScoreRhs A (fun _ => 0) (fun _ => 1) B
  let C := halfspaces (scoreMatrix A) b
  have constraints (x : Option I → ℝ) : x ∈ C ↔
      |x none| ≤ (B : ℝ) ∧ (∀ i, 0 ≤ x (some i) ∧ x (some i) ≤ 1) ∧
      ∀ σ ∈ A, x none ≤ ∑ i, (σ i : ℝ) * x (some i) := by
    simpa using boxed_score_constraints A (fun _ => 0) (fun _ => 1) B x
  have compact : IsCompact C := boxed_score_polytope_compact A (fun _ => 0) (fun _ => 1) B
  have origin : (0 : Option I → ℝ) ∈ C := (constraints 0).mpr (by simp)
  obtain ⟨x, hx, optimum⟩ := max_coordinate_extremePoint _ _ none compact ⟨0, origin⟩
  have mem := extremePoints_subset hx
  have h := (constraints x).mp mem
  have s0 : 0 ≤ x none := optimum 0 origin
  have upper : x none ≤ (Fintype.card I : ℝ) := by
    obtain ⟨σ, member⟩ := inhabited
    refine (h.2.2 σ member).trans ?_
    calc
      _ ≤ ∑ _ : I, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        obtain a | a := coeff σ member i
        · simpa [a] using (h.2.1 i).2
        · simp [a]
          linarith [(h.2.1 i).1]
      _ = _ := by simp
  have interior : |x none| < (B : ℝ) := by
    rw [abs_of_nonneg s0]
    push_cast [B]
    linarith
  obtain ⟨v, integer⟩ := clear B x hx (by exact_mod_cast interior)
  have hB : Fintype.card I ≤ B := Nat.le_succ _
  obtain ⟨nonnegative, box, scores, upper⟩ :=
    scaled_unit_box_witness A B _ C hB (divisor_lcm_pos N) constraints x mem optimum v integer
  exact ⟨v none, nonnegative, fun i => v (some i), box, scores, upper⟩


open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill ParityScoreRounding
open GroupedRounding.FourAxisOddRadiusOnset GroupedRounding.RealAxisScores
open GroupedRounding.FiniteOddRadiusOnset GroupedRounding.OddRadiusOneExceptionEventual


theorem axis_shift_witness {k : ℕ}
    (M : Finset (Finset (Fin k))) (inhabited : M.Nonempty) (N : ℕ)
    (clear : ∀ (A : Finset (Fin k → ℤ)), (∀ σ ∈ A, ∀ i, σ i = 1 ∨ σ i = -1) →
      ∀ (B : ℤ) (x : Option (Fin k) → ℝ),
        x ∈ (halfspaces (scoreMatrix A) (integerBoxScoreRhs A (fun _ => 0) (fun _ => 1) B)).extremePoints ℝ →
        |x none| < (B : ℝ) → ∃ v : Option (Fin k) → ℤ, ∀ j, (divisorLcm N : ℝ) * x j = v j) :
    ∃ s : ℤ, ∃ u : Fin k → ℤ,
      0 ≤ s ∧ (∀ i, 0 ≤ u i ∧ u i ≤ (divisorLcm N : ℤ)) ∧
      (∀ σ ∈ M, s ≤ signedAxisScore σ u) ∧
      (∀ (n : ℕ) (y : Fin k → ℝ) (z : ℝ),
        (∀ i, 0 ≤ y i ∧ y i ≤ (n : ℝ)) →
        (∀ σ ∈ M, z ≤ signedAxisScore σ y) →
        (divisorLcm N : ℝ) * z ≤ n * (s : ℝ)) := by
  let A := M.image ArbitraryCoverOddPeriod.Score.rowCoefficients
  have coeff : ∀ σ ∈ A, ∀ i, σ i = 1 ∨ σ i = -1 := by
    intro σ hσ i
    obtain ⟨S, _, rfl⟩ := mem_image.mp hσ
    by_cases hi : i ∈ S <;> norm_num [ArbitraryCoverOddPeriod.Score.rowCoefficients, hi]
  obtain ⟨s, sPos, u, box, lower, upper⟩ := bounded_box_witness A (inhabited.image _) coeff N (clear A coeff)
  refine ⟨s, u, sPos, box, (signed_row_image_iff M u s).mp lower, ?_⟩
  intro n y z allowed bound
  refine upper n y z allowed ((signed_row_image_iff M y z).mpr bound) ?_
  obtain ⟨S, hS⟩ := inhabited
  refine (bound S hS).trans ((le_abs_self _).trans ?_)
  simpa [mul_comm] using abs_signed_axis_score_le y n allowed S

/-- A common scaled score direction supplies an eventual period for the grouped floor gap. -/
theorem floor_gap_eventual_period_of_shift {k m : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (q : ℕ) (positive : 0 < q)
    (s : ℤ) (u : Fin k → ℤ) (box : ∀ i, 0 ≤ u i ∧ u i ≤ (q : ℤ))
    (lower : ∀ S ∈ M, s ≤ signedAxisScore S u)
    (upper : ∀ (n : ℕ) (y : Fin k → ℝ) (z : ℝ),
      (∀ i, 0 ≤ y i ∧ y i ≤ (n : ℝ)) →
      (∀ S ∈ M, z ≤ signedAxisScore S y) →
      (q : ℝ) * z ≤ n * (s : ℝ)) :
    ∃ K : ℕ, ∀ n ≥ K,
      floorGap M rows (2 * (n + q) + 1) = floorGap M rows (2 * n + 1) := by
  refine ScoreGapPeriodicity.eventual_floor_gap_period
    (fun n => sSup (realScores M (2 * n + 1) rows))
    (fun n => (groupedBest M (2 * n + 1) rows).getD 0) q positive (2 * s) k ?_ ?_ ?_ ?_
  · intro n
    obtain ⟨g, hg⟩ := ArbitraryCoverOddPeriod.Score.grid_score_exists M rows complete n
    have feasible := OddRadiusOneExceptionEventual.grid_threshold_real M rows (2 * n + 1)
      complete g ⟨g, hg, le_rfl⟩
    have bounded := (ArbitraryCoverOddPeriod.Score.real_interval_scores M rows complete (2 * n + 1)).2
    simpa only [hg, Option.getD] using le_csSup bounded feasible
  · intro n
    have estimate := ArbitraryCoverOddPeriod.Score.real_score_upper M rows complete q
      positive s upper n
    rw [mul_comm (2 : ℝ) n, mul_assoc] at estimate
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_ofNat] using estimate
  · intro n
    simpa only [Int.cast_mul, Int.cast_ofNat] using
      ArbitraryCoverOddPeriod.Score.real_score_shift M rows complete n q u s box lower
  · exact fun n => ArbitraryCoverOddPeriod.Score.grid_score_shift M rows complete n q u s box lower

theorem fixed_shift_witness {k : ℕ} (M : Finset (Finset (Fin k))) (inhabited : M.Nonempty) :
    ∃ s : ℤ, ∃ u : Fin k → ℤ,
      0 ≤ s ∧ (∀ i, 0 ≤ u i ∧ u i ≤ (halfPeriod k : ℤ)) ∧
      (∀ σ ∈ M, s ≤ signedAxisScore σ u) ∧
      (∀ (n : ℕ) (y : Fin k → ℝ) (z : ℝ),
        (∀ i, 0 ≤ y i ∧ y i ≤ (n : ℝ)) →
        (∀ σ ∈ M, z ≤ signedAxisScore σ y) →
        (halfPeriod k : ℝ) * z ≤ n * (s : ℝ)) := by
  refine axis_shift_witness M inhabited (dimensionDenominatorBound k) ?_
  intro A signs B x extreme interior
  simpa only [Fintype.card_fin] using
    interior_score_vertex_lcm_clears A signs (fun _ => 0) (fun _ => 1) B x extreme interior

/-- A homogeneous score optimizer needs one fewer free label to clear its denominators. -/
theorem homogeneous_shift_witness {k : ℕ} (positive : 0 < k)
    (M : Finset (Finset (Fin k))) (inhabited : M.Nonempty) :
    ∃ s : ℤ, ∃ u : Fin k → ℤ,
      0 ≤ s ∧ (∀ i, 0 ≤ u i ∧ u i ≤ (halfPeriod (k - 1) : ℤ)) ∧
      (∀ σ ∈ M, s ≤ signedAxisScore σ u) ∧
      (∀ (n : ℕ) (y : Fin k → ℝ) (z : ℝ),
        (∀ i, 0 ≤ y i ∧ y i ≤ (n : ℝ)) →
        (∀ σ ∈ M, z ≤ signedAxisScore σ y) →
        (halfPeriod (k - 1) : ℝ) * z ≤ n * (s : ℝ)) := by
  let : Nonempty (Fin k) := ⟨⟨0, positive⟩⟩
  refine axis_shift_witness M inhabited (dimensionDenominatorBound (k - 1)) ?_
  intro A signs B x extreme interior
  simpa only [Fintype.card_fin, halfPeriod] using
    unit_box_vertex_lcm_clears A signs B x extreme interior

private theorem rational_axis_optimum {k m : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (r : ℕ) :
    ∃ x : Fin k → ℝ, ∃ z : ℝ, ∃ v : Fin k → ℤ,
      (∀ i, ((r % 2 : ℕ) : ℝ) ≤ x i ∧ x i ≤ (r : ℝ)) ∧
      (∀ S ∈ M, z ≤ signedAxisScore S x) ∧
      IsGreatest (realScores M r rows) z ∧
      (∀ i, (halfPeriod k : ℝ) * x i = v i) := by
  classical
  let A := M.image ArbitraryCoverOddPeriod.Score.rowCoefficients
  let H := k * r
  let B := H + 1
  let b := integerBoxScoreRhs A (fun _ => Int.ofNat (r % 2)) (fun _ => (r : ℤ)) B
  let space := halfspaces (scoreMatrix A) b
  have convert (x : Option (Fin k) → ℝ) : x ∈ space ↔
      |x none| ≤ (B : ℝ) ∧
      (∀ i, ((r % 2 : ℕ) : ℝ) ≤ x (some i) ∧ x (some i) ≤ (r : ℝ)) ∧
      ∀ S ∈ M, x none ≤ signedAxisScore S (fun i => x (some i)) := by
    have box := boxed_score_constraints A (fun _ => Int.ofNat (r % 2))
      (fun _ => (r : ℤ)) B x
    have score : (∀ σ ∈ A, x none ≤ ∑ i, (σ i : ℝ) * x (some i)) ↔
        ∀ S ∈ M, x none ≤ signedAxisScore S (fun i => x (some i)) :=
      signed_row_image_iff M (fun i => x (some i)) (x none)
    rw [score] at box
    have cast_lower : ((Int.ofNat (r % 2) : ℤ) : ℝ) = ((r % 2 : ℕ) : ℝ) :=
      Int.cast_natCast _
    simpa only [cast_lower, Int.cast_natCast] using box
  have score_bound (x : Fin k → ℝ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ (r : ℝ))
      (S : Finset (Fin k)) : |signedAxisScore S x| ≤ (H : ℝ) := by
    simpa [H] using abs_signed_axis_score_le x r box S
  let baseline (p : Option (Fin k)) : ℝ := p.elim (-(H : ℝ)) (fun _ => (r % 2 : ℕ))
  have rlo : ((r % 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.mod_le r 2
  have Hlt : (H : ℝ) < (B : ℝ) := by simp [B]
  have minimal : baseline ∈ space :=
    (convert baseline).mpr ⟨by simpa [baseline] using Hlt.le, fun _ => ⟨le_rfl, rlo⟩,
      fun S _ => (abs_le.mp (score_bound _ (fun _ => ⟨by positivity, rlo⟩) S)).1⟩
  obtain ⟨x, extreme, optimal⟩ :=
    max_coordinate_extremePoint (scoreMatrix A) b none
      (boxed_score_polytope_compact A (fun _ => Int.ofNat (r % 2)) (fun _ => (r : ℤ)) B)
      ⟨baseline, minimal⟩
  have opt := (convert x).mp (extremePoints_subset extreme)
  have low : -(H : ℝ) ≤ x none := optimal baseline minimal
  have high : x none ≤ (H : ℝ) :=
    (opt.2.2 _ (rows 0).property).trans
      (abs_le.mp (score_bound _ (fun i => ⟨by linarith [(opt.2.1 i).1], (opt.2.1 i).2⟩)
        (rows 0).val)).2
  have strict : |x none| < (B : ℝ) := abs_lt.mpr ⟨by linarith, high.trans_lt Hlt⟩
  have signs : ∀ σ ∈ A, ∀ i, σ i = 1 ∨ σ i = -1 := by
    intro σ member i
    obtain ⟨S, _, rfl⟩ := mem_image.mp member
    by_cases hi : i ∈ S <;> simp [ArbitraryCoverOddPeriod.Score.rowCoefficients, hi]
  obtain ⟨v, scaled⟩ := interior_score_vertex_lcm_clears A signs _ _ B x extreme (by exact_mod_cast strict)
  refine ⟨fun i => x (some i), x none, fun i => v (some i), opt.2.1, opt.2.2, ?_,
    fun i => by simpa [halfPeriod, dimensionDenominatorBound] using scaled (some i)⟩
  constructor
  · exact (real_score_iff_axis_labels M r rows complete _).mpr ⟨_, opt.2⟩
  · intro z feasible
    by_cases low : z ≤ -(H : ℝ)
    · exact low.trans (optimal baseline minimal)
    obtain ⟨y, fit, score⟩ := (real_score_iff_axis_labels M r rows complete _).mp feasible
    have hi : z ≤ (H : ℝ) :=
      (score _ (rows 0).property).trans ((abs_le.mp (score_bound y
        (fun i => ⟨(by positivity : (0:ℝ) ≤ ((r % 2 : ℕ) : ℝ)).trans (fit i).1, (fit i).2⟩)
          (rows 0).val)).2)
    let Y (i : Option (Fin k)) : ℝ := i.elim z y
    have lowerB : -(B : ℝ) ≤ z := (neg_le_neg Hlt.le).trans (le_of_not_ge low)
    exact optimal Y ((convert Y).mpr ⟨abs_le.mpr ⟨lowerB, hi.trans Hlt.le⟩, fit, score⟩)




theorem floored_real_threshold_iff_scaled {k m : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (n : ℕ) (t : ℤ) :
    t ≤ ⌊sSup (realScores M (2 * n + 1) rows)⌋ ↔
      ∃ v : Fin k → ℕ, (∀ i, v i ≤ 2 * halfPeriod k * n) ∧
        ∀ S ∈ M, (halfPeriod k : ℤ) * (t - signedAxisScore S (fun _ => (1 : ℤ))) ≤
          signedAxisScore S (fun i => (v i : ℤ)) := by
  let q := halfPeriod k
  let r := 2 * n + 1
  have qpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (show 0 < q from divisor_lcm_pos (dimensionDenominatorBound k))
  have odd : r % 2 = 1 := by dsimp [r]; omega
  obtain ⟨x, best, scaled, box, scores, optimum, exactScale⟩ := rational_axis_optimum M rows complete r
  have low (i : Fin k) : (1 : ℝ) ≤ x i := by simpa only [odd, Nat.cast_one] using (box i).1
  change t ≤ ⌊sSup (realScores M r rows)⌋ ↔ _
  rw [optimum.csSup_eq]
  constructor
  · intro bound
    let v (i : Fin k) := (scaled i - (q : ℤ)).toNat
    have nz (i : Fin k) : 0 ≤ scaled i - (q : ℤ) := by
      have le := mul_le_mul_of_nonneg_left (low i) qpos.le
      rw [mul_one, exactScale i] at le
      exact sub_nonneg.mpr (by exact_mod_cast le)
    have value (i : Fin k) : (v i : ℝ) = (q : ℝ) * x i - q := by
      have eq := Int.toNat_of_nonneg (nz i)
      change (v i : ℤ) = _ at eq
      exact_mod_cast (show ((v i : ℤ) : ℝ) = (q : ℝ) * x i - q from by
        rw [eq, Int.cast_sub, Int.cast_natCast, exactScale i])
    refine ⟨v, ?_, ?_⟩
    · intro i
      have upper : (v i : ℝ) ≤ (2 * (q : ℝ) * n) := by
        rw [value]
        have high := mul_le_mul_of_nonneg_left (box i).2 qpos.le
        simp only [r, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at high
        linarith
      exact_mod_cast upper
    · intro S hS
      have th := (Int.le_floor.mp bound).trans (scores S hS)
      have le := mul_le_mul_of_nonneg_left th qpos.le
      rw [← ArbitraryCoverOddPeriod.Score.signed_smul] at le
      have scale_eq : (fun i => (q : ℝ) * x i) = (fun _ => (q : ℝ)) + (fun i => (v i : ℝ)) := by
        funext i
        simp only [Pi.add_apply, value]
        ring
      rw [scale_eq, ArbitraryCoverOddPeriod.Score.signed_add,
        show (fun _ : Fin k => (q : ℝ)) = (fun _ => (q : ℝ) * 1) by simp,
        ArbitraryCoverOddPeriod.Score.signed_smul] at le
      have h : (q : ℝ) * ((t : ℝ) - signedAxisScore S (fun _ => (1 : ℝ))) ≤
          signedAxisScore S (fun i => (v i : ℝ)) := by
        rw [mul_sub]
        exact sub_le_iff_le_add.mpr (le.trans_eq (add_comm _ _))
      have signed_one := ArbitraryCoverOddPeriod.Score.signed_cast S (fun _ => (1 : ℤ))
      have signed_v := ArbitraryCoverOddPeriod.Score.signed_cast S (fun i => (v i : ℤ))
      simp only [Int.cast_one, Int.cast_natCast] at signed_one signed_v
      rw [← signed_one, ← signed_v] at h
      exact_mod_cast h
  · rintro ⟨v, boxV, scoreV⟩
    let y (i : Fin k) := (1 : ℝ) + (v i : ℝ) / q
    have fit (i : Fin k) : ((r % 2 : ℕ) : ℝ) ≤ y i ∧ y i ≤ (r : ℝ) := by
      have upper : (v i : ℝ) ≤ 2 * (q : ℝ) * n := by exact_mod_cast boxV i
      have scaledUpper : (v i : ℝ) / q ≤ 2 * (n : ℝ) := (div_le_iff₀ qpos).mpr (by
        simpa only [mul_right_comm] using upper)
      simp only [odd, Nat.cast_one, r, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      exact ⟨le_add_of_nonneg_right (div_nonneg (by positivity) qpos.le), by dsimp [y]; linarith⟩
    apply Int.le_floor.mpr
    apply optimum.2
    refine (real_score_iff_axis_labels M r rows complete _).mpr ⟨y, fit, fun S hS => ?_⟩
    have int := scoreV S hS
    have cast : (q : ℝ) * ((t : ℝ) - ((signedAxisScore S (fun _ => (1 : ℤ)) : ℤ) : ℝ)) ≤
        ((signedAxisScore S (fun i => (v i : ℤ)) : ℤ) : ℝ) := by exact_mod_cast int
    rw [ArbitraryCoverOddPeriod.Score.signed_cast, ArbitraryCoverOddPeriod.Score.signed_cast] at cast
    have compare : (t : ℝ) - signedAxisScore S (fun _ => ((1 : ℤ) : ℝ)) ≤
        signedAxisScore S (fun i => ((v i : ℤ) : ℝ)) / q := by
      rw [le_div_iff₀ qpos, mul_comm]
      exact cast
    have y_eq : y = (fun _ => (1 : ℝ)) + (fun i => (q : ℝ)⁻¹ * (v i : ℝ)) := by
      funext i
      simp only [y, Pi.add_apply, div_eq_mul_inv, mul_comm]
    rw [y_eq, ArbitraryCoverOddPeriod.Score.signed_add, ArbitraryCoverOddPeriod.Score.signed_smul]
    simpa only [Int.cast_one, Int.cast_natCast, div_eq_mul_inv, mul_comm, add_comm] using
      (sub_le_iff_le_add.mp compare)


end D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPeriodScoreWitness
