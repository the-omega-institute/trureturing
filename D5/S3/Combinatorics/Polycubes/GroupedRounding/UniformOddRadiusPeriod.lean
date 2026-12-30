/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The odd-radius floor discrepancy has a uniform period and onset. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPeriodThresholdWitness
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SortedCoverCutoff

/-! Explicit periods and a finite comparison window for the odd-radius floor gap. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod

open Finset
open scoped Nat BigOperators
open D5.S3.Combinatorics.Polycubes
open SmallIntegerSolutionExact
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open GroupedRounding.FiniteOddRadiusOnset GroupedRounding.RealAxisScores
open GroupedRounding.FourAxisOddRadiusOnset
open private divisor_lcm_pos dimensionDenominatorBound from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPeriodVertexBound
open private fixed_shift_witness from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPeriodScoreWitness
open private SmallIntegerSolutionExact.grid_threshold_small_parameter
  real_threshold_small_parameter from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPeriodThresholdWitness

private theorem affine_threshold_stable (f : ℕ → ℤ) (S lo hi : ℤ) (B : ℕ)
    (step : ∀ h, f h + S ≤ f (h + 1))
    (lower : lo ≤ f 0)
    (upper : ∀ h, f h - S * (h : ℤ) ≤ hi)
    (small : ∀ b, lo ≤ b → b ≤ hi →
      (∃ t : ℕ, S * (t : ℤ) + b ≤ f t) → ∃ t ≤ B, S * (t : ℤ) + b ≤ f t) :
    ∀ h ≥ B, f (h + 1) = f h + S := by
  have shifted (t d : ℕ) : f t + S * (d : ℤ) ≤ f (t + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      exact (add_le_add_left ih S).trans (step (t + d))
  intro h hh
  let b := f (h + 1) - S * ((h + 1 : ℕ) : ℤ)
  have hb : lo ≤ b := by
    have hl := (add_le_add_left lower (S * ((h + 1 : ℕ) : ℤ))).trans (shifted 0 (h + 1))
    rw [zero_add] at hl
    exact le_sub_iff_add_le.mpr hl
  have cap : b ≤ hi := upper (h + 1)
  obtain ⟨t, ht, threshold⟩ := small b hb cap ⟨h + 1, by dsimp [b]; omega⟩
  have enough : t ≤ h := ht.trans hh
  have active : S * (h : ℤ) + b ≤ f h := by
    have advance := shifted t (h - t)
    rw [Nat.add_sub_of_le enough, Nat.cast_sub enough] at advance
    linarith only [advance, threshold]
  have goal : f (h + 1) ≤ f h + S := by
    dsimp [b] at active
    rw [mul_add, mul_one] at active
    omega
  exact le_antisymm goal (step h)

private def magnitude (k : ℕ) : ℕ := 8 * (k + 1) * (halfPeriod k) ^ 2
def smallBound (k : ℕ) : ℕ :=
  (2 * ((1 + 2 * k + 2 ^ k + 1) * magnitude k) + 1) ^ (k + 2 ^ k)

private theorem coefficients_bounded (k : ℕ) (a : ℕ) (s b : ℤ)
    (ha : a < halfPeriod k) (hs : 0 ≤ s) (hsup : s ≤ (k : ℤ) * (halfPeriod k : ℤ))
    (blo : -(k : ℤ) ≤ b) (bhi : b ≤ (k : ℤ) + 2 * (k : ℤ) * (halfPeriod k : ℤ)) :
    2 ≤ magnitude k ∧ k * halfPeriod k ≤ magnitude k ∧ k * a ≤ magnitude k ∧
    |2 * s| ≤ (magnitude k : ℤ) ∧ |b| + k ≤ (magnitude k : ℤ) ∧
    2 * halfPeriod k * halfPeriod k ≤ magnitude k ∧ 2 * halfPeriod k * a ≤ magnitude k ∧
    |2 * (halfPeriod k : ℤ) * s| ≤ (magnitude k : ℤ) ∧
    (halfPeriod k : ℤ) * (|b|+k) ≤ (magnitude k : ℤ) := by
  let q : ℤ := (halfPeriod k : ℤ)
  let K : ℤ := k
  have Q : 1 ≤ q := Int.ofNat_le.mpr (divisor_lcm_pos (dimensionDenominatorBound k))
  have kn : 0 ≤ K := by positivity
  have alo : (0 : ℤ) ≤ (a : ℤ) := by positivity
  have ahi : (a : ℤ) ≤ q := Int.ofNat_le.mpr ha.le
  change s ≤ K * q at hsup
  change -K ≤ b at blo
  change b ≤ K + 2 * K * q at bhi
  have absB : |b| ≤ K + 2 * K * q := abs_le.mpr ⟨by nlinarith [mul_nonneg kn (show 0 ≤ q by omega)], bhi⟩
  have mulQ (x : ℤ) (h : 0 ≤ x) : x ≤ x * q :=
    (mul_one x).symm.le.trans (mul_le_mul_of_nonneg_left Q h)
  have Qsq : q ≤ q ^ 2 := by simpa only [pow_two] using mulQ q (by omega)
  have KQ : K * q ≤ K * q ^ 2 := mul_le_mul_of_nonneg_left Qsq kn
  have KC : K ≤ K * q := mulQ K kn
  have rhs : (magnitude k : ℤ) = 8 * (K + 1) * q ^ 2 := by push_cast [magnitude, K, q]; ring
  have two : (2 : ℤ) ≤ magnitude k := by rw [rhs]; nlinarith [mul_nonneg kn (sq_nonneg q)]
  have kq : K * q ≤ magnitude k := by rw [rhs]; nlinarith [mul_nonneg kn (sq_nonneg q)]
  have ka : K * (a : ℤ) ≤ magnitude k := (mul_le_mul_of_nonneg_left ahi kn).trans kq
  have twos : |2 * s| ≤ (magnitude k : ℤ) := by
    rw [abs_of_nonneg (by positivity), rhs]
    nlinarith [mul_nonneg kn (sq_nonneg q)]
  have bb : |b|+K ≤ (magnitude k : ℤ) := by
    rw [rhs]
    nlinarith [mul_nonneg kn (sq_nonneg q)]
  have qs : 2 * q * q ≤ (magnitude k : ℤ) := by
    rw [rhs]
    nlinarith [mul_nonneg kn (sq_nonneg q)]
  have qa : 2 * q * (a : ℤ) ≤ (magnitude k : ℤ) :=
    (mul_le_mul_of_nonneg_left ahi (by positivity)).trans qs
  have sq : |2 * q * s| ≤ (magnitude k : ℤ) := by
    rw [abs_of_nonneg (by positivity), rhs]
    nlinarith [mul_le_mul_of_nonneg_left hsup (show 0 ≤ 2 * q by positivity),
      mul_nonneg kn (sq_nonneg q)]
  have bq : q * (|b|+K) ≤ (magnitude k : ℤ) := by
    rw [rhs]
    nlinarith [mul_le_mul_of_nonneg_left absB (show 0 ≤ q by positivity),
      mul_nonneg kn (sq_nonneg q)]
  dsimp only [K, q] at kq ka qs qa
  exact ⟨by exact_mod_cast two, by exact_mod_cast kq, by exact_mod_cast ka,
    twos, bb, by exact_mod_cast qs, by exact_mod_cast qa, sq, bq⟩



open GroupedRounding.OddRadiusOneExceptionEventual ParityScoreRounding
open private ArbitraryCoverOddPeriod.real_score_upper ArbitraryCoverOddPeriod.real_score_shift
  ArbitraryCoverOddPeriod.grid_score_exists ArbitraryCoverOddPeriod.real_interval_scores
  ArbitraryCoverOddPeriod.grid_score_shift from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod

theorem explicit_common_odd_onset (k : ℕ) :
    ∀ (M : Finset (Finset (Fin k))) (m : ℕ) (rows : Fin (m + 1) → ↥M),
      Function.Surjective rows → ∀ n ≥ halfPeriod k * smallBound k,
      floorGap M rows (2 * (n + halfPeriod k) + 1) = floorGap M rows (2 * n + 1) := by
  intro M m rows complete n hn
  let q := halfPeriod k
  have qpos : 0 < q := divisor_lcm_pos (dimensionDenominatorBound k)
  have qR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast qpos
  obtain ⟨s, u, spos, ubox, good, optimal⟩ := fixed_shift_witness M ⟨_, (rows 0).property⟩
  have supS : s ≤ (k : ℤ) * (q : ℤ) := by
    refine (good _ (rows 0).property).trans ?_
    unfold signedAxisScore
    calc
      _ ≤ ∑ _ : Fin k, (q : ℤ) := by
        apply sum_le_sum
        intro i _
        by_cases member : i ∈ (rows 0).val
        · simpa [member] using (ubox i).2
        · simp [member]
          linarith [(ubox i).1, show (0 : ℤ) ≤ (q : ℤ) by positivity]
      _ = _ := by simp
  let a := n % q
  let H := n / q
  have aLt : a < q := Nat.mod_lt _ qpos
  have atN : a + q * H = n := Nat.mod_add_div _ _
  have enough : smallBound k ≤ H := (Nat.le_div_iff_mul_le qpos).mpr (by
    simpa only [mul_comm] using hn)
  let R (h : ℕ) : ℝ := sSup (realScores M (2 * (a + q * h) + 1) rows)
  let F (h : ℕ) : ℤ := ⌊R h⌋
  let G (h : ℕ) : ℤ := (groupedBest M (2 * (a + q * h) + 1) rows).getD 0
  have advance_arg (h : ℕ) : a + q * (h + 1) = a + q * h + q := by ring
  have advanceR (h : ℕ) : F h + 2 * s ≤ F (h + 1) := by
    have shift := ArbitraryCoverOddPeriod.real_score_shift M rows complete (a + q * h) q u s ubox good
    change ⌊R h⌋ + 2 * s ≤ ⌊R (h + 1)⌋
    rw [← Int.floor_add_intCast]
    apply Int.floor_mono
    simpa only [R, advance_arg, Int.cast_mul, Int.cast_ofNat] using shift
  have advanceG (h : ℕ) : G h + 2 * s ≤ G (h + 1) := by
    have shift := ArbitraryCoverOddPeriod.grid_score_shift M rows complete (a + q * h) q u s ubox good
    simpa only [G, advance_arg] using shift
  have grid_iff (h : ℕ) (t : ℤ) :
      t ≤ G h ↔ achieves (groupedBest M (2 * (a + q * h) + 1) rows) t := by
    obtain ⟨value, hValue⟩ := ArbitraryCoverOddPeriod.grid_score_exists M rows complete (a + q * h)
    constructor
    · intro bound
      exact ⟨value, hValue, by simpa [G, hValue] using bound⟩
    · rintro ⟨w, hw, bound⟩
      simpa [G, hw] using bound
  have initialG : -(k : ℤ) ≤ G 0 := by
    apply (grid_iff 0 _).mpr
    have odd : (2 * (a + q * 0) + 1) % 2 = 1 := by omega
    apply grouped_grid_score_of_axis_labels M _ rows complete _ (fun _ => 1)
    · intro i
      rw [odd]
      simp [parityOK]
    · intro S _
      unfold signedAxisScore
      calc
        -(k : ℤ) = ∑ _ : Fin k, (-1 : ℤ) := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro i _
          by_cases member : i ∈ S <;> simp [member]
  have G_le_F (h : ℕ) : G h ≤ F h := by
    apply Int.le_floor.mpr
    have admissible := grid_threshold_real M rows (2 * (a + q * h) + 1) complete (G h)
      ((grid_iff h _).mp le_rfl)
    exact le_csSup (ArbitraryCoverOddPeriod.real_interval_scores M rows complete _).2 admissible
  have slopeR : (s : ℝ) ≤ (k : ℝ) * (q : ℝ) := by exact_mod_cast supS
  have aR : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast aLt.le
  have floor_upper (h : ℕ) : F h - (2 * s) * (h : ℤ) ≤ (k : ℤ) + 2 * (k : ℤ) * (q : ℤ) := by
    have bound := ArbitraryCoverOddPeriod.real_score_upper M rows complete q qpos s optimal (a + q * h)
    change (q : ℝ) * (R h - k) ≤ 2 * ((a + q * h : ℕ) : ℝ) * (s : ℝ) at bound
    have aTerm : (a : ℝ) * (2 * (s : ℝ)) ≤ (a : ℝ) * (2 * (k : ℝ) * q) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [slopeR]
    have cancel : (q : ℝ) * (R h - k) ≤
        (q : ℝ) * (2 * (s : ℝ) * h + 2 * (k : ℝ) * a) := by
      push_cast at bound
      linarith only [bound, aTerm]
    have raw := le_of_mul_le_mul_left cancel qR
    have leReal : (F h : ℝ) ≤ 2 * (s : ℝ) * h + ((k : ℝ) + 2 * (k : ℝ) * q) := by
      refine (Int.floor_le (R h)).trans ?_
      have aCap := mul_le_mul_of_nonneg_left aR (show 0 ≤ 2 * (k : ℝ) by positivity)
      linarith only [raw, aCap]
    have leInt : F h ≤ (2 * s) * (h : ℤ) + ((k : ℤ) + 2 * (k : ℤ) * (q : ℤ)) := by
      exact_mod_cast leReal
    exact sub_le_iff_le_add.mpr (leInt.trans_eq (add_comm _ _))
  let hi : ℤ := (k : ℤ) + 2 * (k : ℤ) * (q : ℤ)
  have Fstable : ∀ h ≥ smallBound k, F (h + 1) = F h + 2 * s := by
    apply affine_threshold_stable F (2 * s) (-(k : ℤ)) hi _ advanceR
      (initialG.trans (G_le_F 0)) floor_upper
    intro b lo bHi existsWitness
    obtain ⟨nonzero, _, _, _, _, bq, ba, bs, bb⟩ :=
      coefficients_bounded k a s b aLt spos supS lo bHi
    exact real_threshold_small_parameter M rows complete a s b (magnitude k)
      nonzero bq ba bs bb existsWitness
  have Gstable : ∀ h ≥ smallBound k, G (h + 1) = G h + 2 * s := by
    apply affine_threshold_stable G (2 * s) (-(k : ℤ)) hi _ advanceG initialG
    · intro h
      exact (sub_le_sub_right (G_le_F h) _).trans (floor_upper h)
    · intro b lo bHi existsWitness
      obtain ⟨nonzero, bq, ba, bs, bb, _, _, _, _⟩ :=
        coefficients_bounded k a s b aLt spos supS lo bHi
      obtain ⟨h, ht⟩ := existsWitness
      obtain ⟨t, small, proof⟩ := SmallIntegerSolutionExact.grid_threshold_small_parameter
        M rows complete a q s b (magnitude k) nonzero bq ba bs bb ⟨h, (grid_iff h _).mp ht⟩
      exact ⟨t, small, (grid_iff t _).mpr proof⟩
  have eq (h : ℕ) : floorGap M rows (2 * (a + q * h) + 1) = (F h - G h)/2 := by
    change ⌊(R h - (G h : ℝ))/2⌋ = _
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Int.floor_div_natCast, Int.floor_sub_intCast]
    rfl
  have compare := congrArg (fun z : ℤ => z / 2)
    (show F (H + 1) - G (H + 1) = F H - G H by rw [Fstable H enough, Gstable H enough]; omega)
  rw [← eq, ← eq, advance_arg, atN] at compare
  exact compare



open CooperativeFillTime ConvexFillRate
open private FiniteOddRadiusOnset.physicalGap_eq_floorGap from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset

theorem explicit_common_physical_onset
    {d k m : ℕ} (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (reachable : (feasibleVectors L R D).Nonempty) (enough : k ≤ D)
    (cover : ExactCover L R D e M) (complete : Function.Surjective rows)
    (n : ℕ) (hn : halfPeriod k * smallBound k ≤ n) :
    ∃ first next,
      IsLeast {t | AttainableBy L R (2 * n + 1 + 1) D t} first ∧
      IsLeast {t | AttainableBy L R (2 * (n + halfPeriod k) + 1 + 1) D t} next ∧
      physicalGap D M rows (2 * (n + halfPeriod k) + 1) next = physicalGap D M rows (2 * n + 1) first := by
  have axes : (bilateralAxes L R).card = k := by
    simpa [Axis] using (Fintype.card_congr e).symm
  obtain ⟨_, _, _, _, ticks, leastTick, _⟩ := optimal_fill_rate L R D (axes ▸ enough) reachable
  have first := leastTick (2 * n + 1 + 1) (by omega)
  have next := leastTick (2 * (n + halfPeriod k) + 1 + 1) (by omega)
  have f : IsLeast {t | AttainableBy L R (2 * n + 1 + 1) D t} _ := ⟨first.1, first.2.1⟩
  have g : IsLeast {t | AttainableBy L R (2 * (n + halfPeriod k) + 1 + 1) D t} _ := ⟨next.1, next.2.1⟩
  refine ⟨_, _, f, g, ?_⟩
  rw [FiniteOddRadiusOnset.physicalGap_eq_floorGap L R D e reachable enough M rows complete cover _ _ g,
    FiniteOddRadiusOnset.physicalGap_eq_floorGap L R D e reachable enough M rows complete cover _ _ f]
  exact explicit_common_odd_onset k M m rows complete n hn



open GroupedRounding.SmallOddRadiusOnset
open GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
open private MinimalCoverCutoff.score_transport from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.MinimalCoverCutoff

def PhysicalCommonPeriod (k p : ℕ) : Prop :=
  ∃ K : ℕ, ∀ (d : ℕ) (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (M : Finset (Finset (Fin k))) (m : ℕ) (rows : Fin (m + 1) → ↥M),
    (feasibleVectors L R D).Nonempty → k ≤ D → ExactCover L R D e M →
    Function.Surjective rows → ∀ n ≥ K, ∀ first next,
    IsLeast {t | AttainableBy L R (2 * n + 1 + 1) D t} first →
    IsLeast {t | AttainableBy L R (2 * (n + p) + 1 + 1) D t} next →
    physicalGap D M rows (2 * (n + p) + 1) next = physicalGap D M rows (2 * n + 1) first

private def MinimalThresholdWindow (k p : ℕ) : Prop :=
  ∀ (M : Finset (Finset (Fin k))), M.Nonempty → NaturalThreshold M →
    IsAntichain (· ⊆ ·) (↑M : Set (Finset (Fin k))) →
    ∃ (m : ℕ) (rows : Fin (m + 1) → ↥M), Function.Bijective rows ∧
      ∀ n, halfPeriod k * smallBound k ≤ n →
        n < halfPeriod k * smallBound k + halfPeriod k →
        floorGap M rows (2 * (n + p) + 1) = floorGap M rows (2 * n + 1)

private theorem physical_common_period_iff_minimal_threshold_window (k p : ℕ) :
    PhysicalCommonPeriod k p ↔ MinimalThresholdWindow k p := by
  classical
  let q := halfPeriod k
  let K := q * smallBound k
  have qpos : 0 < q := divisor_lcm_pos (dimensionDenominatorBound k)
  have advance (M : Finset (Finset (Fin k))) (m : ℕ) (rows : Fin (m + 1) → ↥M)
      (complete : Function.Surjective rows) (n : ℕ) (hn : K ≤ n) (d : ℕ) :
      floorGap M rows (2 * (n + q * d) + 1) = floorGap M rows (2 * n + 1) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.mul_succ, ← add_assoc]
      exact (explicit_common_odd_onset k M m rows complete (n + q * d)
        (hn.trans (Nat.le_add_right _ _))).trans ih
  constructor
  · rintro ⟨onset, period⟩ M nonempty threshold _
    obtain ⟨d, L, R, D, e, reachable, enough, cover⟩ :=
      (natural_threshold_iff_reachable_cover M nonempty).mp threshold
    have axes : (bilateralAxes L R).card = k := by
      simpa [Axis] using (Fintype.card_congr e).symm
    obtain ⟨_, _, _, _, ticks, least, _⟩ := optimal_fill_rate L R D (axes ▸ enough) reachable
    have positive : 0 < M.card := Finset.card_pos.mpr nonempty
    let m := M.card - 1
    let order : Fin (m + 1) ≃ ↥M :=
      (Finset.equivFinOfCardEq (by dsimp [m]; omega)).symm
    refine ⟨m, order, order.bijective, fun n hn _ => ?_⟩
    let far := n + q * onset
    have enoughFar : onset ≤ far := by
      have mult : onset ≤ q * onset :=
        by simpa using Nat.mul_le_mul_right onset (show 1 ≤ q by omega)
      dsimp [far]
      omega
    have first := least (2 * far + 1 + 1) (by omega)
    have next := least (2 * (far + p) + 1 + 1) (by omega)
    have firstLeast : IsLeast {t | AttainableBy L R (2 * far + 1 + 1) D t} _ :=
      ⟨first.1, first.2.1⟩
    have nextLeast : IsLeast {t | AttainableBy L R (2 * (far + p) + 1 + 1) D t} _ :=
      ⟨next.1, next.2.1⟩
    have eq := period d L R D e M m order reachable enough cover order.surjective
      far enoughFar _ _ firstLeast nextLeast
    rw [FiniteOddRadiusOnset.physicalGap_eq_floorGap L R D e reachable enough M order
      order.surjective cover _ _ nextLeast,
      FiniteOddRadiusOnset.physicalGap_eq_floorGap L R D e reachable enough M order
        order.surjective cover _ _ firstLeast] at eq
    change floorGap M order (2 * ((n + q * onset) + p) + 1) =
      floorGap M order (2 * (n + q * onset) + 1) at eq
    have hnK : K ≤ n := hn
    rw [show (n + q * onset) + p = (n + p) + q * onset by omega,
      advance M m order order.surjective (n + p) (by omega) onset,
      advance M m order order.surjective n hnK onset] at eq
    exact eq
  · intro window
    refine ⟨K, fun d L R D e M m rows reachable enough cover full n hn first next
      firstLeast nextLeast => ?_⟩
    have nonempty : M.Nonempty := ⟨_, (rows 0).property⟩
    have threshold : NaturalThreshold M :=
      (natural_threshold_iff_reachable_cover M nonempty).mpr ⟨d, L, R, D, e, reachable, enough, cover⟩
    let N := essentialRows M
    have subset : N ⊆ M := fun S hS => ((mem_essentialRows M S).mp hS).prop
    have generates : ∀ S ∈ M, ∃ T ∈ N, T ⊆ S := fun _ hS => essentialRows_cover M hS
    obtain ⟨T, hT, _⟩ := generates _ (rows 0).property
    have antichain : IsAntichain (· ⊆ ·) (↑N : Set (Finset (Fin k))) := by
      intro A hA B hB different incl
      have a := ((mem_essentialRows M A).mp hA).prop
      have b := (mem_essentialRows M B).mp hB
      exact different (b.eq_of_le a incl)
    have thresholdN : NaturalThreshold N := by
      obtain ⟨w, quota, h⟩ := threshold
      refine ⟨w, quota, fun S => ?_⟩
      rw [← h S]
      constructor
      · rintro ⟨U, hu, incl⟩
        exact ⟨U, subset hu, incl⟩
      · rintro ⟨U, hu, incl⟩
        obtain ⟨V, hv, hVU⟩ := generates U hu
        exact ⟨V, hv, hVU.trans incl⟩
    obtain ⟨t, order, bij, check⟩ := window N ⟨T, hT⟩ thresholdN antichain
    have transport (r : ℕ) : floorGap M rows r = floorGap N order r :=
      MinimalCoverCutoff.score_transport M N r rows order full bij.surjective subset generates threshold
    let b := K + (n - K) % q
    let a := (n - K)/q
    have lo : K ≤ b := Nat.le_add_right _ _
    have hi : b < K + q := Nat.add_lt_add_left (Nat.mod_lt _ qpos) K
    have recover : b + q * a = n := by
      dsimp [b, a]
      rw [add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hn]
    have compare := check b lo hi
    have before := advance N t order bij.surjective b lo a
    have after := advance N t order bij.surjective (b + p) (by omega) a
    rw [show b + p + q * a = n + p by omega] at after
    rw [recover] at before
    rw [FiniteOddRadiusOnset.physicalGap_eq_floorGap L R D e reachable enough M rows
      full cover _ _ nextLeast,
      FiniteOddRadiusOnset.physicalGap_eq_floorGap L R D e reachable enough M rows
        full cover _ _ firstLeast,
      transport, transport]
    exact after.trans (compare.trans before.symm)


open private SortedCoverCutoff.relabel SortedCoverCutoff.rowEquiv
  SortedCoverCutoff.winning_relabel SortedCoverCutoff.real_relabel
  SortedCoverCutoff.grid_relabel from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.SortedCoverCutoff

def SortedThresholdWindow (k p : ℕ) : Prop :=
  ∀ (M : Finset (Finset (Fin k))), M.Nonempty →
    IsAntichain (· ⊆ ·) (↑M : Set (Finset (Fin k))) →
    ∀ (w : Fin k → ℕ) (quota : ℕ), Antitone w →
    (∀ S, (∃ U ∈ M, U ⊆ S) ↔ IntervalThresholdObstruction.winning w quota S) →
    ∃ (m : ℕ) (rows : Fin (m + 1) → ↥M), Function.Bijective rows ∧
      ∀ n, halfPeriod k * smallBound k ≤ n →
        n < halfPeriod k * smallBound k + halfPeriod k →
        floorGap M rows (2 * (n + p) + 1) = floorGap M rows (2 * n + 1)

theorem physical_common_period_iff_sorted_threshold_window (k p : ℕ) :
    PhysicalCommonPeriod k p ↔ SortedThresholdWindow k p := by
  rw [physical_common_period_iff_minimal_threshold_window]
  constructor
  · intro test M nonempty anti w quota _ represents
    exact test M nonempty ⟨w, quota, represents⟩ anti
  · rintro test M nonempty ⟨w, quota, represents⟩ anti
    let sort := (Fin.revPerm : Equiv.Perm (Fin k)).trans (Tuple.sort w)
    let e := sort.symm
    let N := SortedCoverCutoff.relabel e M
    have sorted : Antitone (w ∘ e.symm) :=
      (Tuple.monotone_sort w).comp_antitone Fin.rev_anti
    have nonemptyN : N.Nonempty := by
      obtain ⟨S, hS⟩ := nonempty
      exact ⟨e.finsetCongr S, mem_map_of_mem _ hS⟩
    have antiN : IsAntichain (· ⊆ ·) (↑N : Set (Finset (Fin k))) := by
      intro A hA B hB different incl
      obtain ⟨S, hS, rfl⟩ := mem_map.mp hA
      obtain ⟨T, hT, rfl⟩ := mem_map.mp hB
      exact anti hS hT (fun h => different (congrArg _ h)) (map_subset_map.mp incl)
    have representsN (S : Finset (Fin k)) :
        (∃ U ∈ N, U ⊆ S) ↔ IntervalThresholdObstruction.winning (w ∘ e.symm) quota S := by
      obtain ⟨T, rfl⟩ := e.finsetCongr.surjective S
      rw [SortedCoverCutoff.winning_relabel, ← represents]
      constructor
      · rintro ⟨U, hU, incl⟩
        obtain ⟨V, hv, rfl⟩ := mem_map.mp hU
        exact ⟨V, hv, map_subset_map.mp incl⟩
      · rintro ⟨U, hU, incl⟩
        exact ⟨e.finsetCongr U, mem_map_of_mem _ hU, map_subset_map.mpr incl⟩
    obtain ⟨m, rowsN, bijN, check⟩ := test N nonemptyN antiN (w ∘ e.symm) quota
      sorted representsN
    let equiv := SortedCoverCutoff.rowEquiv e M
    let rows : Fin (m + 1) → ↥M := equiv.symm ∘ rowsN
    have bij : Function.Bijective rows := equiv.symm.bijective.comp bijN
    have same_rows : equiv ∘ rows = rowsN := by
      funext i
      exact equiv.apply_symm_apply (rowsN i)
    have same (r : ℕ) : floorGap N rowsN r = floorGap M rows r := by
      rw [← same_rows]
      change floorGap (SortedCoverCutoff.relabel e M)
        (SortedCoverCutoff.rowEquiv e M ∘ rows) r = floorGap M rows r
      simp only [floorGap, SortedCoverCutoff.real_relabel e M rows bij.surjective,
        SortedCoverCutoff.grid_relabel e M rows bij.surjective]
    exact ⟨m, rows, bij, fun n lo hi => by rw [← same, ← same]; exact check n lo hi⟩


private theorem six_axis_half_period : halfPeriod 6 = 360360 := by
  decide +kernel

theorem six_axis_physical_period : PhysicalCommonPeriod 6 360360 := by
  rw [← six_axis_half_period]
  refine ⟨halfPeriod 6 * smallBound 6, ?_⟩
  intro d L R D e M m rows reachable enough cover complete n hn first next firstLeast nextLeast
  rw [FiniteOddRadiusOnset.physicalGap_eq_floorGap L R D e reachable enough M rows
    complete cover _ _ nextLeast,
    FiniteOddRadiusOnset.physicalGap_eq_floorGap L R D e reachable enough M rows
      complete cover _ _ firstLeast]
  exact explicit_common_odd_onset 6 M m rows complete n hn



end D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
