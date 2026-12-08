/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/ProbabilityInstability
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/ProbabilityInstability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit finite discrepancies show unbounded inverse amplification even for two probability laws. -/

import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.CharacterCertificate

open scoped BigOperators

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

noncomputable def prefixCharacter (σ : ℝ) (cutoff i : ℕ) : ℝ :=
  if i ≤ cutoff then character σ i else 0

private theorem weighted_row_zero {q σ : ℝ} (zero : characterValue q σ = 0) (j : ℕ) :
    normalizedJump q (character σ) j = 0 := by
  calc
    normalizedJump q (character σ) j =
        ∑' n, character σ j * (coefficient q n * character σ (n+1)) := by
      unfold normalizedJump
      apply tsum_congr
      intro n
      rw [character_mul]
      ring
    _ = character σ j * characterValue q σ := by rw [characterValue, tsum_mul_left]
    _ = 0 := by rw [zero, mul_zero]

/-- A zero of the completely multiplicative character sum gives a sequence
of explicit finite near-kernel vectors, with a power-law loss at every cutoff. -/
theorem low_prime_witness_bound {q σ : ℝ}
    (q0 : 0 ≤ q) (q1 : q < 1) (σpos : 0 < σ) (zero : characterValue q σ = 0)
    {cutoff : ℕ} (positive : 0 < cutoff) (j : ℕ) :
    |normalizedJump q (prefixCharacter σ cutoff) j| ≤
      (1/(1-q)^2) * (cutoff : ℝ)^(-σ) := by
  classical
  let error (n : ℕ) := if cutoff < j*(n+1) then coefficient q n * character σ (j*(n+1)) else 0
  have co := (coefficient_sum (q := q) (by rwa [abs_of_nonneg q0])).summable
  have cap0 : 0 ≤ (cutoff : ℝ)^(-σ) := Real.rpow_nonneg (by positivity) _
  have e_bound (n : ℕ) : ‖error n‖ ≤ coefficient q n * (cutoff : ℝ)^(-σ) := by
    unfold error
    split
    · rename_i beyond
      have nonzero : j*(n+1) ≠ 0 := by omega
      have cutoffR : (0:ℝ) < cutoff := by exact_mod_cast positive
      have v : (cutoff : ℝ) ≤ ((j*(n+1) : ℕ) : ℝ) := by exact_mod_cast beyond.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by unfold coefficient; positivity),
        character_abs σ nonzero]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos cutoffR v (neg_nonpos.mpr σpos.le))
        (by unfold coefficient; positivity)
    · rw [norm_zero]
      exact mul_nonneg (by unfold coefficient; positivity) cap0
  have e_summable : Summable (fun n => ‖error n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) e_bound (co.mul_right _)
  have all_sum : Summable (fun n : ℕ => coefficient q n * character σ (j*(n+1))) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ co
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by unfold coefficient; positivity)]
    exact mul_le_of_le_one_right (by unfold coefficient; positivity) (character_cap σpos.le _)
  have decomp :
      normalizedJump q (prefixCharacter σ cutoff) j =
        normalizedJump q (character σ) j - ∑' n, error n := by
    unfold normalizedJump
    rw [← all_sum.tsum_sub e_summable.of_norm]
    apply tsum_congr
    intro n
    simp only [prefixCharacter, error]
    by_cases h : cutoff < j*(n+1)
    · simp [h, not_le_of_gt h]
    · simp [h, le_of_not_gt h]
  rw [decomp, weighted_row_zero zero j, zero_sub, abs_neg, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm e_summable).trans ?_
  rw [← ((coefficient_sum (q := q) (by rwa [abs_of_nonneg q0])).mul_right
    ((cutoff : ℝ)^(-σ))).tsum_eq]
  exact e_summable.tsum_le_tsum e_bound (co.mul_right _)

theorem witness_first {σ : ℝ} {cutoff : ℕ} (positive : 0 < cutoff) :
    prefixCharacter σ cutoff 1 = 1 := by
  simp [prefixCharacter, Nat.succ_le_of_lt positive, character_one]

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

open Finset

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

/-- A positive-lag law has zero mass at zero and above its declared horizon. -/
def LagLaw (horizon : ℕ) (a : ℕ → ℝ) : Prop :=
  a 0 = 0 ∧ (∀ j, horizon < j → a j = 0) ∧
    (∀ j, 0 ≤ a j) ∧ ∑ j ∈ range (horizon+1), a j = 1

theorem normalizedJump_scale (q c : ℝ) (x : ℕ → ℝ) (j : ℕ) :
    normalizedJump q (fun k => c*x k) j = c * normalizedJump q x j := by
  unfold normalizedJump
  rw [← tsum_mul_left]
  exact tsum_congr fun n => by ring

/-- Positive and negative parts turn a zero-sum discrepancy into two genuine
preparations, without altering any ratio of input to output differences. -/
theorem realize_probability_difference {horizon : ℕ} (h1 : 1 ≤ horizon) {x : ℕ → ℝ}
    (x0 : x 0 = 0) (x1 : x 1 = 1) (support : ∀ j, horizon < j → x j = 0)
    (cancel : ∑ j ∈ range (horizon+1), x j = 0) :
    ∃ a b : ℕ → ℝ, LagLaw horizon a ∧ LagLaw horizon b ∧
      ∃ scale : ℝ, 0 < scale ∧ ∀ j, a j - b j = scale * x j := by
  let pos (j : ℕ) := max (x j) 0
  let neg (j : ℕ) := max (-(x j)) 0
  let mass : ℝ := ∑ j ∈ range (horizon+1), pos j
  have difference (j : ℕ) : pos j - neg j = x j := by
    by_cases h : 0 ≤ x j
    · simp [pos, neg, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · have h' := le_of_not_ge h
      simp [pos, neg, max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
  have same_mass : ∑ j ∈ range (horizon+1), neg j = mass := by
    have he := sum_congr rfl (fun j (_ : j ∈ range (horizon+1)) => difference j)
    rw [sum_sub_distrib, cancel] at he
    exact (sub_eq_zero.mp he).symm
  have mass1 : 1 ≤ mass := by
    have h := single_le_sum (s := range (horizon+1))
      (f := pos) (fun j _ => le_max_right _ _) (a := 1) (by simp; omega)
    simpa [pos, x1] using h
  have mass_pos : 0 < mass := by linarith
  have pos_law : LagLaw horizon (fun j => pos j * mass⁻¹) := by
    refine ⟨by simp [pos, x0], ?_, fun _ => mul_nonneg (le_max_right _ _) (by positivity), ?_⟩
    · intro j outside
      simp [pos, support j outside]
    · rw [← sum_mul]
      exact mul_inv_cancel₀ mass_pos.ne'
  have neg_law : LagLaw horizon (fun j => neg j * mass⁻¹) := by
    refine ⟨by simp [neg, x0], ?_, fun _ => mul_nonneg (le_max_right _ _) (by positivity), ?_⟩
    · intro j outside
      simp [neg, support j outside]
    · rw [← sum_mul, same_mass]
      exact mul_inv_cancel₀ mass_pos.ne'
  refine ⟨_, _, pos_law, neg_law, mass⁻¹, inv_pos.mpr mass_pos, fun j => ?_⟩
  rw [← sub_mul, difference, mul_comm]

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

open Finset

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

theorem normalizedJump_uniform_cap {q c : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    {v : ℕ → ℝ} (v_bound : ∀ j, |v j| ≤ c) (j : ℕ) :
    |normalizedJump q v j| ≤ (1/(1-q)^2) * c := by
  let f (n : ℕ) := coefficient q n * v (j*(n+1))
  have co := (coefficient_sum (q := q) (by rwa [abs_of_nonneg q0])).mul_right c
  have bound (n : ℕ) : ‖f n‖ ≤ coefficient q n * c := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by unfold coefficient; positivity)]
    exact mul_le_mul_of_nonneg_left (v_bound _) (by unfold coefficient; positivity)
  have fs := Summable.of_nonneg_of_le (fun n => norm_nonneg (f n)) bound co.summable
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm fs).trans ((fs.tsum_le_tsum bound co.summable).trans_eq co.tsum_eq)

theorem normalizedJump_add {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    {x y : ℕ → ℝ} {c d : ℝ} (x_bound : ∀ j, |x j| ≤ c) (y_bound : ∀ j, |y j| ≤ d) (j : ℕ) :
    normalizedJump q (fun k => x k + y k) j = normalizedJump q x j + normalizedJump q y j := by
  have term_sum {v : ℕ → ℝ} {m : ℝ} (hv : ∀ k, |v k| ≤ m) :
      Summable (fun n => coefficient q n * v (j*(n+1))) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      ((coefficient_sum (q := q) (by rwa [abs_of_nonneg q0])).summable.mul_right m)
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by unfold coefficient; positivity)]
    exact mul_le_mul_of_nonneg_left (hv _) (by unfold coefficient; positivity)
  unfold normalizedJump
  simp_rw [mul_add (coefficient q _)]
  exact (term_sum x_bound).tsum_add (term_sum y_bound)

/-- Add a constant on a disjoint block so that the completed discrepancy
has mass zero and the added coordinates are bounded by a prescribed error. -/
theorem zero_sum_padding {n : ℕ} {x : ℕ → ℝ} (outside : ∀ j, n < j → x j = 0)
    {ε : ℝ} (εpos : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ ∃ tail : ℕ → ℝ,
      (∀ j, j ≤ n → tail j = 0) ∧ (∀ j, n+r < j → tail j = 0) ∧
      (∀ j, |tail j| ≤ ε) ∧ ∑ j ∈ range (n+r+1), (x j + tail j) = 0 := by
  let sum : ℝ := ∑ j ∈ range (n+1), x j
  obtain ⟨r, large⟩ := exists_nat_gt (|sum|/ε)
  have rposR : (0:ℝ) < r := (div_nonneg (abs_nonneg _) εpos.le).trans_lt large
  have rpos : 0 < r := by exact_mod_cast rposR
  let tail (j : ℕ) : ℝ := if j ∈ Ico (n+1) (n+r+1) then -sum/r else 0
  have tz (j : ℕ) (hj : j ≤ n) : tail j = 0 := by
    apply ite_eq_right
    rw [mem_Ico]
    omega
  have te (j : ℕ) (hj : n+r < j) : tail j = 0 := by
    apply ite_eq_right
    rw [mem_Ico]
    omega
  have tcap (j : ℕ) : |tail j| ≤ ε := by
    unfold tail
    split
    · rw [abs_div, abs_neg, abs_of_pos rposR, div_le_iff₀ rposR]
      have h := (div_lt_iff₀ εpos).mp large
      linarith only [h]
    · simpa using εpos.le
  refine ⟨r, rpos, tail, tz, te, tcap, ?_⟩
  rw [sum_add_distrib]
  have head_sum : ∑ j ∈ range (n+r+1), x j = sum := by
    symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    exact outside j (by simpa [mem_range] using hj)
  have added_sum : ∑ j ∈ range (n+r+1), tail j = -sum := by
    calc
      _ = ∑ j ∈ Ico (n+1) (n+r+1), tail j := by
        symm
        apply sum_subset
        · intro j hj
          exact mem_range.mpr (mem_Ico.mp hj).2
        · intro j hj no
          apply tz
          have hi := mem_range.mp hj
          rw [mem_Ico] at no
          omega
      _ = ∑ _j ∈ Ico (n+1) (n+r+1), -sum/r := by
        exact sum_congr rfl (fun j hj => ite_eq_left hj)
      _ = -sum := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show n+r+1-(n+1) = r by omega]
        field_simp
  rw [head_sum, added_sum, add_neg_cancel]

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

open Finset

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

/-- At a zero of the damped character series, some two valid preparations
violate any proposed horizon-independent inverse bound. -/
theorem probability_instability {q σ : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    (σpos : 0 < σ) (zero : characterValue q σ = 0) (C : ℝ) :
    ∃ horizon : ℕ, 0 < horizon ∧ ∃ a b : ℕ → ℝ,
      LagLaw horizon a ∧ LagLaw horizon b ∧
      ∀ j, C * |normalizedJump q (fun k => a k - b k) j| < |a 1 - b 1| := by
  let A : ℝ := 1/(1-q)^2
  have Apos : 0 < A := by dsimp [A]; positivity
  let B := max C 1
  have Bpos : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  let ε := 1/(4*B*A)
  have εpos : 0 < ε := by dsimp [ε]; positivity
  have εeq : 4*B*A*ε = 1 := by dsimp [ε]; field_simp
  have threshold : 0 ≤ (1/ε : ℝ)^(1/σ) := Real.rpow_nonneg (by positivity) _
  obtain ⟨n, large⟩ := exists_nat_gt ((1/ε : ℝ)^(1/σ))
  have nposR : (0:ℝ) < n := threshold.trans_lt large
  have npos : 0 < n := by exact_mod_cast nposR
  have ntiny : (n:ℝ)^(-σ) < ε := by
    have p := Real.rpow_lt_rpow threshold large σpos
    have identity : (((1/ε:ℝ)^(1/σ))^σ) = 1/ε := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel σpos.ne', Real.rpow_one]
    rw [identity] at p
    rw [Real.rpow_neg nposR.le]
    have g := inv_strictAnti₀ (by positivity : 0 < 1/ε) p
    simpa [one_div] using g
  let x := prefixCharacter σ n
  have x_outside (j : ℕ) (h : n < j) : x j = 0 := by
    simp [x, prefixCharacter, not_le_of_gt h]
  have x_cap (j : ℕ) : |x j| ≤ 1 := by
    unfold x prefixCharacter
    split
    · exact character_cap σpos.le _
    · norm_num
  have x0 : x 0 = 0 := by
    simp [x, prefixCharacter, character, liouville]
  obtain ⟨r, _, z, z_before, z_after, z_cap, sum_zero⟩ :=
    zero_sum_padding x_outside εpos
  let v (j : ℕ) := x j + z j
  have v0 : v 0 = 0 := by simp [v, x0, z_before 0 (by omega)]
  have v1 : v 1 = 1 := by simp [v, x, witness_first npos, z_before 1 (by omega)]
  have v_support (j : ℕ) (h : n+r < j) : v j = 0 := by
    simp [v, x_outside j (by omega), z_after j h]
  have v_bound (j : ℕ) : |normalizedJump q v j| ≤ 2*A*ε := by
    unfold v
    rw [normalizedJump_add q0 q1 x_cap z_cap]
    have bx := low_prime_witness_bound q0 q1 σpos zero npos j
    have bz := normalizedJump_uniform_cap q0 q1 z_cap j
    have xj : |normalizedJump q x j| ≤ A*ε := bx.trans (mul_le_mul_of_nonneg_left ntiny.le Apos.le)
    exact (abs_add_le _ _).trans (by linarith only [xj, bz, show A*ε = 1/(1-q)^2*ε by rfl])
  obtain ⟨a,b,ha,hb,scale,hscale,related⟩ :=
    realize_probability_difference (show 1 ≤ n+r by omega) v0 v1 v_support sum_zero
  refine ⟨n+r, by omega, a,b,ha,hb, fun j => ?_⟩
  have diff : (fun k => a k - b k) = fun k => scale*v k := funext related
  rw [diff, normalizedJump_scale, abs_mul, abs_of_pos hscale,
    related 1, v1, mul_one, abs_of_pos hscale]
  have cb := mul_le_mul_of_nonneg_right (le_max_left C (1:ℝ)) (abs_nonneg (normalizedJump q v j))
  have dv := mul_le_mul_of_nonneg_left (v_bound j) Bpos.le
  have half : B * (2*A*ε) = 1/2 := by linarith only [show 2*(B*(2*A*ε)) = 4*B*A*ε by ring, εeq]
  have bound : C*|normalizedJump q v j| ≤ 1/2 := cb.trans (dv.trans_eq half)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left bound hscale.le).trans_lt (by linarith)

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit
