/- GID: D5/S3/Combinatorics/SquareTilings/LowerProbabilityBounds
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop lower probability bounds for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.LowerScheduleAsymptotics

/-! Develop lower probability bounds for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter Topology

namespace GKWSquareStage

noncomputable def squareLocalError (d : ℕ) : ℝ :=
  4 * Real.exp (-((d : ℝ) ^ (1 / 2 : ℝ)))

noncomputable def squareCountExponent (d : ℕ) : ℝ :=
  2^d / (d : ℝ)^20

noncomputable def squareStageMass (d : ℕ) : ℝ :=
  Real.exp (-2 * squareLocalError d * (2 : ℝ)^d) / 2

theorem square_eventually_pow_le_exp_sqrt (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, (d : ℝ)^k ≤ c * Real.exp ((d : ℝ) ^ (1 / 2 : ℝ)) := by
  have hu := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  have h := (isLittleO_rpow_exp_atTop (2 * k : ℝ)).bound hc
  filter_upwards [hu.eventually h] with d hd
  change ‖((d : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * k : ℝ)‖ ≤ c * ‖Real.exp ((d : ℝ) ^ (1 / 2 : ℝ))‖ at hd
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _),
    Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)] at hd
  rw [show (1 / 2 : ℝ) * (2 * k) = (k : ℝ) by ring, Real.rpow_natCast] at hd
  exact hd

theorem square_eventually_pow_le_vertex_count (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, (d : ℝ)^k ≤ c * (2 : ℝ)^d := by
  have h := (isLittleO_pow_exp_pos_mul_atTop k (Real.log_pos (by norm_num : (1 : ℝ) < 2))).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with d hd
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm (Real.log 2),
    Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hd
  exact hd

theorem squareStage_p_bounds {d i : ℕ} (hd : 1 < d)
    (hr : squareMarkRate d ≤ 1 / 2) (hc : 0 < (squareStage d i).center) :
    0 < (squareStage d i).p ∧ (squareStage d i).p ≤ squareMarkRate d := by
  change 0 < squareMarkRate d / ((squareStage d i).center : ℝ) ∧
    squareMarkRate d / ((squareStage d i).center : ℝ) ≤ squareMarkRate d
  exact ⟨div_pos (squareMarkRate_pos hd) (by exact_mod_cast hc),
    div_le_self (squareMarkRate_pos hd).le (by exact_mod_cast hc)⟩

theorem squareStage_p_maxDegree {d i : ℕ} (hr : squareMarkRate d ≤ 1 / 2)
    (hc : 0 < (squareStage d i).center)
    (hg : ((squareStage d i).gap : ℝ) ≤ squareMarkRate d * (squareStage d i).center) :
    (squareStage d i).p * (squareStage d i).maxDegree ≤ 2 * squareMarkRate d := by
  let q := squareStage d i
  let r := squareMarkRate d
  have hC : 0 < (q.center : ℝ) := by exact_mod_cast hc
  have hG : (q.gap : ℝ) ≤ q.center := hg.trans (mul_le_of_le_one_left hC.le (by linarith only [hr]))
  have hMax : (q.maxDegree : ℝ) ≤ 2 * q.center := by
    rw [StageParameters.maxDegree, Nat.cast_add]
    linarith only [hG]
  change (r / (q.center : ℝ)) * (q.maxDegree : ℝ) ≤ 2 * r
  refine (mul_le_mul_of_nonneg_left hMax (by dsimp [r, squareMarkRate]; positivity)).trans_eq ?_
  field_simp
  <;> ring

theorem squareStage_eventually_local :
    ∀ᶠ d : ℕ in atTop, 0 ≤ squareLocalError d ∧ squareLocalError d ≤ 1 / 2 ∧
      ∀ i ≤ squareRounds d,
        squareLocalError d * ((48 * (squareStage d i).maxDegree ^ 3 : ℕ) : ℝ) ≤ 1 / 2 ∧
          (squareStage d i).degreeTail ≤ squareLocalError d / Real.exp 1 := by
  have hScale := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [squareStage_eventually_degree, hScale.eventually_ge_atTop (800 : ℝ),
    square_eventually_pow_le_exp_sqrt 6 (show (0 : ℝ) < 1 / 384 by norm_num)]
    with d hDeg hScale hExp
  obtain ⟨hd, hs, hDeg⟩ := hDeg
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hExpSmall : 384 ≤ Real.exp ((d : ℝ) ^ (1 / 2 : ℝ)) := by
    have hOne : 1 ≤ (d : ℝ)^6 := one_le_pow₀ (by linarith only [hdR])
    linarith only [hOne, hExp]
  have hx : 0 ≤ squareLocalError d := by unfold squareLocalError; positivity
  have hxHalf : squareLocalError d ≤ 1 / 2 := by
    rw [squareLocalError, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    linarith only [hExpSmall]
  refine ⟨hx, hxHalf, ?_⟩
  intro i hi
  obtain ⟨_, hc, hg, hDev, hMax⟩ := hDeg i hi
  let q := squareStage d i
  let a := (d : ℝ) ^ (1 / 2 : ℝ)
  have hr := squareMarkRate_le_half hs
  have hp := (squareStage_p_bounds (by omega : 1 < d) hr hc).1.le
  have hMean := (squareStage_p_maxDegree hr hc hg).trans (show 2 * squareMarkRate d ≤ 2 by linarith only [hr])
  have hTail : q.degreeTail ≤ 2 * Real.exp (-(2 * a)) := by
    apply degreeTail_le_exp q hp (by change 0 < d; omega) (by
      change 0 < squareDegreeDeviation d
      unfold squareDegreeDeviation
      exact Real.rpow_pos_of_pos (by linarith only [hdR]) _)
      (hDev.trans (by
        change ((q.center : ℝ)) ≤ (q.maxDegree : ℝ)
        exact_mod_cast Nat.le_add_right q.center q.gap)) hMean (by dsimp [a]; positivity)
    change (2 * a) * (400 * (d : ℝ) * (q.maxDegree : ℝ)) ≤ squareDegreeDeviation d ^ 2
    have hD : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hDpos : (0 : ℝ) < d := by linarith only [hdR]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMax (by positivity)) (by dsimp [a]; positivity)
      |>.trans ?_
    unfold squareDegreeDeviation
    rw [← Real.rpow_mul_natCast hD]
    dsimp [a]
    calc
      _ = 800 * ((d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ)^3) := by ring
      _ = 800 * (d : ℝ) ^ (7 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_add hDpos]
        norm_num
      _ ≤ (d : ℝ) ^ (1 / 10 : ℝ) * (d : ℝ) ^ (7 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hScale (by positivity)
      _ = _ := by rw [← Real.rpow_add hDpos]; norm_num
  refine ⟨?_, ?_⟩
  ·
    change squareLocalError d * ((48 * q.maxDegree ^ 3 : ℕ) : ℝ) ≤ 1 / 2
    push_cast
    have hCube : (q.maxDegree : ℝ)^3 ≤ (d : ℝ)^6 := by
      convert pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) q.maxDegree) hMax 3 using 1
      ring
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCube (by norm_num)) hx).trans ?_
    rw [squareLocalError, Real.exp_neg]
    have hP : 0 < Real.exp a := Real.exp_pos _
    calc
      _ = (192 * (d : ℝ)^6) / Real.exp a := by dsimp [a]; ring
      _ ≤ _ := by apply (div_le_iff₀ hP).2; linarith only [hExp]
  · refine hTail.trans ?_
    change 2 * Real.exp (-(2 * a)) ≤ 4 * Real.exp (-a) / Real.exp 1
    have ha : 1 ≤ a := by
      dsimp [a]
      exact Real.one_le_rpow (by linarith only [hdR]) (by norm_num)
    calc
      _ ≤ 4 * Real.exp (-a - 1) := by
        have h := Real.exp_le_exp.mpr (show -(2 * a) ≤ -a - 1 by linarith only [ha])
        linarith only [h, Real.exp_pos (-a - 1)]
      _ = _ := by rw [Real.exp_sub, mul_div_assoc]

theorem squareStage_eventually_countDeviation :
    ∀ᶠ d : ℕ in atTop, 2 ≤ d ∧
      ∀ i ≤ squareRounds d, (2 : ℝ)^d / (d : ℝ)^2 ≤ (squareStage d i).markDeviation ∧
        (squareStage d i).markDeviation ≤ (2 : ℝ)^d := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), squareLog_atTop.eventually_ge_atTop 2,
    square_eventually_log_pow_le 10 (show (0 : ℝ) < 2 by norm_num)
      (show 0 < Real.exp (-1) / 2 by positivity)] with d hd hLog hSmall
  refine ⟨hd, ?_⟩
  intro i hi
  let r := squareMarkRate d
  let s := Real.log (d : ℝ)
  have hs : 0 < s := by dsimp [s]; linarith only [hLog]
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 ≤ r := (squareMarkRate_pos (by omega)).le
  have hr₁ : r ≤ 1 := (squareMarkRate_le_half hLog).trans (by norm_num)
  have hRef := (squareStage_lower_refs (by linarith only [hLog]) hi).1
  have hLo : (2 : ℝ)^d * Real.exp (-1) / s^2 ≤ squareVertexRef d i := by
    apply le_trans _ hRef
    gcongr
  have hHi : squareVertexRef d i ≤ (2 : ℝ)^d := by
    unfold squareVertexRef
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    have h := mul_nonneg hr (Nat.cast_nonneg (α := ℝ) i)
    change -r * i ≤ 0
    linarith only [h]
  change (2 : ℝ)^d / (d : ℝ)^2 ≤ r^2 * squareVertexRef d i / 2 ∧
    r^2 * squareVertexRef d i / 2 ≤ (2 : ℝ)^d
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLo (sq_nonneg r)) (by norm_num))
    rw [show r = (s^4)⁻¹ from squareMarkRate_eq_inv_pow d]
    have hEq : ((s^4)⁻¹)^2 * ((2 : ℝ)^d * Real.exp (-1) / s^2) / 2 =
        ((2 : ℝ)^d * Real.exp (-1) / 2) / s^10 := by
      field_simp
      <;> ring
    rw [hEq]
    rw [Real.rpow_two] at hSmall
    apply (div_le_div_iff₀ (by positivity : 0 < (d : ℝ)^2) (by positivity : 0 < s^10)).2
    have h := mul_le_mul_of_nonneg_left hSmall (show (0 : ℝ) ≤ 2^d by positivity)
    nlinarith only [h]
  · have hRateSq : r^2 ≤ 1 := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr₁), hr₁]
    have h := mul_le_mul hRateSq hHi (show 0 ≤ squareVertexRef d i by unfold squareVertexRef; positivity)
      (by norm_num)
    linarith only [h, show (0 : ℝ) ≤ 2^d by positivity]


end GKWSquareStage

end GKW
