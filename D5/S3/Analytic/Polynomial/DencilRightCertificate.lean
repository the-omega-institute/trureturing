/- GID: D5/S3/Analytic/Polynomial/DencilRightCertificate
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilRightCertificate.endpoint_minimum_right; instance=D5/S3/Analytic/Polynomial/DencilRightCertificate.chebyshevPartial_ge_right_finite
   digest: Exact finite Chebyshev partial-sum bounds on Dencil's right interval. -/

import D5.S3.Analytic.Polynomial.DencilRightBound
import D5.S3.Analytic.Polynomial.DencilIntegerBernstein
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Data.List.GetD

/-!
# Integer certificates for the right-interval Chebyshev partial sums

Set `x = (3 + y) / 4`. In the power basis the polynomials
`2^d U_d(x)` obey a recurrence with multipliers `3 + y` and `-4`.
A common multiple of the reciprocal weights clears the remaining denominators.
The resulting integer polynomials are checked in the Bernstein basis on
the unit interval and its midpoint subdivisions.
-/

open Finset Polynomial
open scoped BigOperators

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

private def commonMultiple : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (commonMultiple n) (n + 1)

private theorem dvd_commonMultiple {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    k ∣ commonMultiple n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | h
    · exact Nat.dvd_lcm_right _ _
    · exact (ih (Nat.le_of_lt_succ h)).trans (Nat.dvd_lcm_left _ _)

private def capDenominator : ℕ := commonMultiple 91

private theorem capDenominator_pos : 0 < capDenominator := by cbv

private def addCoeffs (p q : List ℤ) : List ℤ :=
  List.zipWithAll (fun a b => a.getD 0 + b.getD 0) p q

private def subCoeffs (p q : List ℤ) : List ℤ :=
  List.zipWithAll (fun a b => a.getD 0 - b.getD 0) p q

private def chebyshevStep (p : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (p.2, subCoeffs (addCoeffs (p.2.map (3 * ·)) (0 :: p.2)) (p.1.map (4 * ·)))

private def scaledChebyshev : ℕ → List ℤ × List ℤ
  | 0 => ([], [1])
  | d + 1 => chebyshevStep (scaledChebyshev d)

private def partialStep (d : ℕ) (cur total : List ℤ) : List ℤ :=
  addCoeffs (total.map (2 * ·)) (cur.map (((capDenominator / (d + 3) : ℕ) : ℤ) * ·))

private def scaledPartial : ℕ → List ℤ
  | 0 => [(capDenominator / 2 : ℕ)]
  | d + 1 => partialStep d (scaledChebyshev (d + 1)).2 (scaledPartial d)

private def capState : ℕ → (List ℤ × List ℤ) × List ℤ
  | 0 => (([], [1]), [(capDenominator / 2 : ℕ)])
  | d + 1 =>
    let prev := capState d
    let cur := chebyshevStep prev.1
    (cur, partialStep d cur.2 prev.2)

private theorem capState_eq (d : ℕ) : capState d = (scaledChebyshev d, scaledPartial d) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [capState, ih, scaledPartial, scaledChebyshev]

private def capCoeffs (d : ℕ) : List ℤ :=
  subCoeffs ((capState d).2.map (100 * ·)) [(71 : ℤ) * capDenominator * 2 ^ d]

private noncomputable def evalCoeffs (p : List ℤ) (y : ℝ) : ℝ :=
  (ofCoeffList p).eval₂ (Int.castRingHom ℝ) y

private theorem evalCoeffs_add (p q : List ℤ) (y : ℝ) :
    evalCoeffs (addCoeffs p q) y = evalCoeffs p y + evalCoeffs q y := by
  simp [evalCoeffs, addCoeffs, ofCoeffList_zipWithAll_add, eval₂_add]

private theorem evalCoeffs_sub (p q : List ℤ) (y : ℝ) :
    evalCoeffs (subCoeffs p q) y = evalCoeffs p y - evalCoeffs q y := by
  simp [evalCoeffs, subCoeffs, ofCoeffList_zipWithAll_sub, eval₂_sub]

private theorem evalCoeffs_scale (c : ℤ) (p : List ℤ) (y : ℝ) :
    evalCoeffs (p.map (c * ·)) y = (c : ℝ) * evalCoeffs p y := by
  unfold evalCoeffs
  rw [ofCoeffList_map_mul, eval₂_mul, eval₂_C]
  rfl

private theorem evalCoeffs_shift (p : List ℤ) (y : ℝ) :
    evalCoeffs (0 :: p) y = y * evalCoeffs p y := by
  simp [evalCoeffs, ofCoeffList_zero_cons, eval₂_mul]

private theorem evalCoeffs_singleton (c : ℤ) (y : ℝ) :
    evalCoeffs [c] y = c := by
  simp only [evalCoeffs, ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero, eval₂_C]
  rfl

private theorem eval_scaledChebyshev (d : ℕ) (y : ℝ) :
    evalCoeffs (scaledChebyshev d).2 y =
      (2 : ℝ)^d * (Chebyshev.U ℝ (d : ℤ)).eval ((3 + y) / 4) := by
  induction d using Nat.twoStepInduction with
  | zero => simp [scaledChebyshev, evalCoeffs_singleton, Chebyshev.U_zero]
  | one =>
    simp [scaledChebyshev, chebyshevStep, addCoeffs, subCoeffs, evalCoeffs, ofCoeffList_cons,
      eval₂_add, Chebyshev.U_one]
    ring
  | more d ih₀ ih₁ =>
    change evalCoeffs
      (subCoeffs (addCoeffs (List.map (3 * ·) (scaledChebyshev (d + 1)).2)
        (0 :: (scaledChebyshev (d + 1)).2)) (List.map (4 * ·) (scaledChebyshev d).2)) y = _
    simp only [evalCoeffs_sub, evalCoeffs_add, evalCoeffs_shift, evalCoeffs_scale,
      Int.cast_ofNat, ih₀, ih₁, Nat.cast_add, Nat.cast_one]
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl, Chebyshev.U_add_two]
    simp only [eval_sub, eval_mul, eval_X, eval_ofNat, pow_succ]
    ring

private theorem partial_succ (i : ℕ) (x : ℝ) :
    chebyshevPartial (i + 1) x = chebyshevPartial i x +
      (Chebyshev.U ℝ (i : ℤ)).eval x / ((i : ℝ) + 2) :=
  sum_range_succ _ _

private theorem eval_scaledPartial (d : ℕ) (hd : d ≤ 88) (y : ℝ) :
    evalCoeffs (scaledPartial d) y =
      (capDenominator : ℝ) * 2^d * chebyshevPartial (d + 1) ((3 + y) / 4) := by
  induction d with
  | zero =>
    have h : ((capDenominator / 2 : ℕ) : ℝ) * 2 = capDenominator := by
      have hdvd : 2 ∣ capDenominator := dvd_commonMultiple (n := 91) (by omega) (by omega)
      have hn := congrArg (fun k : ℕ => (k : ℝ)) (Nat.div_mul_cancel hdvd)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hn
    simp only [scaledPartial, evalCoeffs_singleton, Int.cast_natCast, pow_zero, mul_one,
      Nat.zero_add, chebyshevPartial_one]
    linarith
  | succ d ih =>
    have h : ((capDenominator / (d + 3) : ℕ) : ℝ) * ((d : ℝ) + 3) = capDenominator := by
      have hdvd : d + 3 ∣ capDenominator :=
        dvd_commonMultiple (n := 91) (by omega) (by omega)
      have hn := congrArg (fun k : ℕ => (k : ℝ)) (Nat.div_mul_cancel hdvd)
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hn
    rw [scaledPartial, partialStep, evalCoeffs_add, evalCoeffs_scale, evalCoeffs_scale,
      eval_scaledChebyshev, ih (by omega), partial_succ (d + 1)]
    have hdiv : ((capDenominator / (d + 3) : ℕ) : ℝ) =
        capDenominator / ((d : ℝ) + 3) := (eq_div_iff (by positivity)).mpr h
    simp only [Int.cast_natCast, Int.cast_ofNat, Nat.cast_add, Nat.cast_one]
    rw [hdiv, pow_succ]
    ring

private theorem eval_capCoeffs (d : ℕ) (hd : d ≤ 88) (y : ℝ) :
    evalCoeffs (capCoeffs d) y =
      (100 * (capDenominator : ℝ) * 2^d) *
        (chebyshevPartial (d + 1) ((3 + y) / 4) - 71 / 100) := by
  rw [capCoeffs, capState_eq, evalCoeffs_sub, evalCoeffs_scale, evalCoeffs_singleton,
    eval_scaledPartial d hd]
  push_cast
  ring

private theorem length_zipWithAll (f : Option ℤ → Option ℤ → ℤ) (p q : List ℤ) :
    (List.zipWithAll f p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp
  | cons a p ih =>
    cases q with
    | nil => simp
    | cons b q => simp [ih, Nat.succ_max_succ]

private theorem length_scaledChebyshev (d : ℕ) :
    (scaledChebyshev d).1.length = d ∧ (scaledChebyshev d).2.length = d + 1 := by
  induction d with
  | zero => simp [scaledChebyshev]
  | succ d ih =>
    simp [scaledChebyshev, chebyshevStep, addCoeffs, subCoeffs, length_zipWithAll, ih.1, ih.2]
    omega

private theorem length_scaledPartial (d : ℕ) : (scaledPartial d).length = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [scaledPartial]
    simp only [partialStep, addCoeffs, length_zipWithAll, List.length_map, ih,
      (length_scaledChebyshev (d + 1)).2, Nat.max_eq_right (Nat.le_succ _)]

private theorem capCoeffs_natDegree_le (d : ℕ) : (ofCoeffList (capCoeffs d)).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_ofCoeffList]
  apply List.getD_eq_default
  simp only [capCoeffs, capState_eq, subCoeffs, length_zipWithAll, List.length_map,
    length_scaledPartial, List.length_cons, List.length_nil,
    Nat.max_eq_left (Nat.succ_le_succ (Nat.zero_le d))]
  omega

private def adjacentRow (p : List ℤ) : List ℤ :=
  List.zipWith (· + ·) p p.tail

private theorem length_adjacentRow (p : List ℤ) :
    (adjacentRow p).length = p.length - 1 := by
  simp [adjacentRow]

private theorem get_adjacentRow (p : List ℤ) {i : ℕ} (hi : i + 1 < p.length) :
    (adjacentRow p).getD i 0 = p.getD i 0 + p.getD (i + 1) 0 := by
  have hip : i < p.length := by omega
  simp only [adjacentRow, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_tail,
    getElem?_pos p i hip, getElem?_pos p (i + 1) hi, Option.getD_some]

private theorem adjacentSumIterate_adjacentRow (p : List ℤ) (n i : ℕ)
    (h : i + n + 1 < p.length) :
    adjacentSumIterate ((adjacentRow p).getD · 0) n i =
      adjacentSumIterate (p.getD · 0) (n + 1) i := by
  induction n generalizing i with
  | zero => exact get_adjacentRow p (by omega)
  | succ n ih =>
    rw [adjacentSumIterate, adjacentSumIterate, ih i (by omega), ih (i + 1) (by omega)]

private def leftEdge : ℕ → List ℤ → List ℤ
  | 0, p => [p.getD 0 0]
  | d + 1, p => p.getD 0 0 :: leftEdge d (adjacentRow p)

private theorem length_leftEdge (d : ℕ) (p : List ℤ) : (leftEdge d p).length = d + 1 := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih => simp [leftEdge, ih]

private theorem get_leftEdge (d : ℕ) (p : List ℤ) {i : ℕ}
    (hp : d < p.length) (hi : i ≤ d) :
    (leftEdge d p).getD i 0 = adjacentSumIterate (p.getD · 0) i 0 := by
  induction d generalizing p i with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (leftEdge d (adjacentRow p)).getD i 0 = _
      rw [ih _ (by rw [length_adjacentRow]; omega) (by omega),
        adjacentSumIterate_adjacentRow p i 0 (by omega)]

private def factorialWeightedCoeffs (d : ℕ) (p : List ℤ) : List ℤ :=
  (List.range (d + 1)).map fun k => p.getD k 0 * ((k.factorial * (d - k).factorial : ℕ) : ℤ)

/-- The degree factorial clears every binomial denominator. -/
private def bernsteinRow (d : ℕ) (p : List ℤ) : List ℤ :=
  leftEdge d (factorialWeightedCoeffs d p)

private theorem choose_dvd_factorial {k d : ℕ} (hk : k ≤ d) : d.choose k ∣ d.factorial :=
  ⟨k.factorial * (d-k).factorial,
    by rw [← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial hk]⟩

private theorem bernsteinRow_eq (d : ℕ) (p : List ℤ) {i : ℕ} (hi : i ≤ d) :
    (bernsteinRow d p).getD i 0 = integerBernstein d d.factorial i (ofCoeffList p) := by
  rw [bernsteinRow, get_leftEdge _ _ (by simp [factorialWeightedCoeffs]) hi,
    adjacentSumIterate_zero_eq_sum, integerBernstein,
    ← Finset.sum_subset (range_mono (by omega : i + 1 ≤ d + 1))]
  · apply sum_congr rfl
    intro k hk
    have hki : k ≤ i := by simpa using hk
    have hkd := hki.trans hi
    have hit : k < (factorialWeightedCoeffs d p).length := by
      simpa [factorialWeightedCoeffs] using hkd
    have hdiv : d.factorial / d.choose k = k.factorial * (d-k).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial hkd
      rw [Nat.mul_assoc] at h
      rw [← h, Nat.mul_div_cancel_left _ (Nat.choose_pos hkd)]
    rw [List.getD_eq_getElem _ _ hit, coeff_ofCoeffList, hdiv]
    simp only [factorialWeightedCoeffs, List.getElem_map, List.getElem_range]
    ring
  · intro k _ hk
    have hki : i < k := by simpa using hk
    simp [Nat.choose_eq_zero_of_lt hki]

/-- The two scaled midpoint rows are read off the edges of the triangle of adjacent sums. -/
private def midpointRows : ℕ → List ℤ → List ℤ × List ℤ
  | 0, p => ([p.getD 0 0], [p.getD 0 0])
  | d + 1, p =>
    let children := midpointRows d (adjacentRow p)
    (2^(d + 1) * p.getD 0 0 :: children.1, children.2 ++ [2^(d + 1) * p.getD (d+1) 0])

private theorem length_midpointRows (d : ℕ) (p : List ℤ) :
    (midpointRows d p).1.length = d + 1 ∧ (midpointRows d p).2.length = d + 1 := by
  induction d generalizing p with
  | zero => simp [midpointRows]
  | succ d ih => simp [midpointRows, (ih _).1, (ih _).2]

private theorem midpointRows_eq (d : ℕ) (p : List ℤ) (hp : p.length = d + 1)
    (right : Bool) {i : ℕ} (hi : i ≤ d) :
    (if right then (midpointRows d p).2 else (midpointRows d p).1).getD i 0 =
      midpointRow d right (p.getD · 0) i := by
  induction d generalizing p i with
  | zero =>
    have : i = 0 := by omega
    subst i
    cases right <;> simp [midpointRows, midpointRow, adjacentSumIterate]
  | succ d ih =>
    have ha : (adjacentRow p).length = d + 1 := by simp [length_adjacentRow, hp]
    cases right
    · cases i with
      | zero => simp [midpointRows, midpointRow, adjacentSumIterate]
      | succ i =>
        change (midpointRows d (adjacentRow p)).1.getD i 0 = _
        rw [show (midpointRows d (adjacentRow p)).1.getD i 0 =
            midpointRow d false ((adjacentRow p).getD · 0) i from ih _ ha (by omega)]
        simp only [midpointRow, Bool.false_eq_true, ite_false, Nat.add_sub_add_right]
        rw [adjacentSumIterate_adjacentRow p i 0 (by omega)]
    · change ((midpointRows d (adjacentRow p)).2 ++
          [2^(d + 1) * p.getD (d + 1) 0]).getD i 0 = _
      have hlen := (length_midpointRows d (adjacentRow p)).2
      rcases eq_or_lt_of_le hi with rfl | hlt
      · rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        simp [midpointRow, adjacentSumIterate]
      · rw [List.getD_append _ _ _ _ (by omega)]
        rw [show (midpointRows d (adjacentRow p)).2.getD i 0 =
            midpointRow d true ((adjacentRow p).getD · 0) i from ih _ ha (by omega)]
        simp only [midpointRow, ite_true]
        rw [adjacentSumIterate_adjacentRow p (d-i) i (by omega),
          show d + 1 - i = (d - i) + 1 by omega]

private def verifyRow (d : ℕ) : ℕ → List ℤ → Bool
  | 0, p => p.all (fun c => decide (0 ≤ c))
  | depth + 1, p =>
    p.all (fun c => decide (0 ≤ c)) ||
      (let children := midpointRows d p
       verifyRow d depth children.1 && verifyRow d depth children.2)

private theorem verifyRow_sound {d depth : ℕ} {p : List ℤ}
    (hp : p.length = d + 1) (h : verifyRow d depth p = true) :
    IntegerBernsteinCertificate d (p.getD · 0) := by
  have row {q : List ℤ} (hq : q.length = d + 1)
      (hr : q.all (fun c => decide (0 ≤ c)) = true) :
      IntegerBernsteinCertificate d (q.getD · 0) := by
    apply IntegerBernsteinCertificate.row
    intro i hi
    have hit : i < q.length := by omega
    rw [List.getD_eq_getElem q 0 hit]
    simpa using List.all_eq_true.mp hr q[i] (List.getElem_mem hit)
  induction depth generalizing p with
  | zero => exact row hp h
  | succ depth ih =>
    rw [verifyRow, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with hr | ⟨hl, hr⟩
    · exact row hp hr
    · apply IntegerBernsteinCertificate.bisect
      · exact (ih (length_midpointRows d p).1 hl).congr
          (fun i hi => midpointRows_eq d p hp false hi)
      · exact (ih (length_midpointRows d p).2 hr).congr
          (fun i hi => midpointRows_eq d p hp true hi)

private def checkCap (d : ℕ) : Bool :=
  verifyRow d 2 (bernsteinRow d (capCoeffs d))

private theorem chebyshevPartial_ge_of_checkCap {d : ℕ} {x : ℝ}
    (hd : d ≤ 88) (h : checkCap d = true) (hx : 3 / 4 ≤ x) (hx₁ : x ≤ 1) :
    (71 : ℝ) / 100 ≤ chebyshevPartial (d + 1) x := by
  let y := 4*x - 3
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hx' : (3+y)/4 = x := by dsimp [y]; ring
  have cert := verifyRow_sound (d := d) (p := bernsteinRow d (capCoeffs d))
    (by simp [bernsteinRow, length_leftEdge]) h
  have cert' : IntegerBernsteinCertificate d
      (fun i ↦ integerBernstein d d.factorial i (ofCoeffList (capCoeffs d))) := by
    apply cert.congr
    intro i hi
    exact bernsteinRow_eq d _ hi
  have he := cert'.polynomial_nonneg (capCoeffs_natDegree_le d) (Nat.factorial_pos d)
    (fun _ hi ↦ choose_dvd_factorial hi) hy
  change 0 ≤ evalCoeffs (capCoeffs d) y at he
  rw [eval_capCoeffs d hd, hx'] at he
  have hpos : 0 < 100 * (capDenominator : ℝ) * 2^d := by
    have := Nat.cast_pos (α := ℝ).mpr capDenominator_pos
    positivity
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hpos).mp he)

-- Each closed arithmetic check covers one degree. The cases below group the
-- checks before and after each subdivision depth first occurs.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The independent kernel reductions in each finite block share an elaboration budget.
private theorem checkCap_through_29 (d : ℕ) (hlo : 1 ≤ d) (hhi : d ≤ 29) :
    checkCap d = true := by
  interval_cases d <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The independent kernel reductions in each finite block share an elaboration budget.
private theorem checkCap_through_65 (d : ℕ) (hlo : 30 ≤ d) (hhi : d ≤ 65) :
    checkCap d = true := by
  interval_cases d <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The independent kernel reductions in each finite block share an elaboration budget.
private theorem checkCap_through_88 (d : ℕ) (hlo : 66 ≤ d) (hhi : d ≤ 88) :
    checkCap d = true := by
  interval_cases d <;> decide +kernel

/-- Exact finite cap for the right interval, including both endpoints. -/
theorem chebyshevPartial_ge_right_finite {i : ℕ} {x : ℝ} (hi : 2 ≤ i) (hi' : i < 90)
    (hx : 3 / 4 ≤ x) (hx₁ : x ≤ 1) : (71 : ℝ) / 100 ≤ chebyshevPartial i x := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, i = d + 1 := ⟨i - 1, by omega⟩
  apply chebyshevPartial_ge_of_checkCap (by omega) _ hx hx₁
  by_cases h29 : d ≤ 29
  · exact checkCap_through_29 d (by omega) h29
  by_cases h65 : d ≤ 65
  · exact checkCap_through_65 d (by omega) h65
  · exact checkCap_through_88 d (by omega) (by omega)

/-- A proportional margin is bounded by one hundredth of the second lag weight. -/
theorem proportional_margin_le_second_lag_cent_of_margin {α x c : ℝ} {n : ℕ}
    (hα : 1 < α) (hα₂ : α < 2) (hn : 11 ≤ n) (hx : -1 ≤ x) (hx₁ : x ≤ 1)
    (hc : c ≤ 81 / 40000) :
    normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * c ≤
      lagWeight α n 2 / 100 := by
  have hn' : (11 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : 0 < normalizer α n := by
    unfold normalizer
    exact div_pos (by positivity) (by linarith)
  have hA₂ : normalizer α n ≤ 2 := by
    unfold normalizer
    apply (div_le_iff₀ (show 0 < α + n - 1 by linarith)).2
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ 2 - α by linarith)]
  let d₁ : ℝ := ((n : ℝ) - 1) / ((n : ℝ) - 1 + α - 1)
  let d₂ : ℝ := ((n : ℝ) - 2) / ((n : ℝ) - 2 + α - 1)
  have hd₁ : (9 / 10 : ℝ) ≤ d₁ := by
    dsimp [d₁]
    apply (le_div_iff₀ (by linarith : 0 < (n : ℝ) - 1 + α - 1)).2
    linarith
  have hd₂ : (9 / 10 : ℝ) ≤ d₂ := by
    dsimp [d₂]
    apply (le_div_iff₀ (by linarith : 0 < (n : ℝ) - 2 + α - 1)).2
    linarith
  have hprod := mul_le_mul hd₁ hd₂
    (show (0 : ℝ) ≤ 9 / 10 by norm_num) (by linarith : 0 ≤ d₁)
  have hg := mul_le_mul hA₂ (show x + 1 ≤ 2 by linarith)
    (show 0 ≤ x + 1 by linarith) (show (0 : ℝ) ≤ 2 by norm_num)
  have hCompare : normalizer α n * (x + 1) * c ≤ d₁ * d₂ / 100 := calc
    _ ≤ normalizer α n * (x + 1) * (81 / 40000) :=
      mul_le_mul_of_nonneg_left hc (mul_nonneg hA.le (by linarith))
    _ ≤ _ := by linarith only [hg, hprod]
  have hScale : 0 ≤ normalizer α n * (α - 1) * (2 - α) := by positivity
  have hCoeff : 6 * coeff α n 3 =
      normalizer α n * (α - 1) * (2 - α) * (d₁ * d₂) := by
    have hone : coeff α n 1 = -normalizer α n := by rw [coeff_one, normalizer, neg_div]
    rw [show (3 : ℕ) = 2 + 1 by rfl, coeff_succ_terminating hα (by omega : 2 ≤ n),
      show (2 : ℕ) = 1 + 1 by rfl, coeff_succ_terminating hα (by omega : 1 ≤ n), hone]
    dsimp [d₁, d₂]
    ring
  calc
    _ = normalizer α n * (α - 1) * (2 - α) *
        (normalizer α n * (x + 1) * c) := by ring
    _ ≤ normalizer α n * (α - 1) * (2 - α) * (d₁ * d₂ / 100) :=
      mul_le_mul_of_nonneg_left hCompare hScale
    _ = (normalizer α n * (α - 1) * (2 - α) * (d₁ * d₂)) / 100 := by ring
    _ ≤ lagWeight α n 2 / 100 := by
      rw [← hCoeff, show lagWeight α n 2 = 6 * beta α n 2 by norm_num [lagWeight]]
      have h := coeff_le_beta hα hα₂ (by decide : 1 ≤ 2) (by omega : 2 < n)
      linarith only [h]

/-- Dencil's endpoint inequality on the right interval, for every degree at least three. -/
theorem endpoint_minimum_right {α x : ℝ} {n : ℕ} (hn : 3 ≤ n)
    (hα : 1 < α) (hα₂ : α ≤ 2) (hx : 3 / 4 ≤ x) (hx₁ : x ≤ 1) :
    (Q α n).eval (-1) ≤ (Q α n).eval x := by
  rcases hα₂.eq_or_lt with rfl | hα₂
  · exact (param_two_endpoint_minimum (by omega) x).le
  have margin := Q_sub_eval_neg_one_ge_cent_of_partial hα hα₂ (by omega : 2 ≤ n)
    (fun i hi _ => chebyshevPartial_ge_right_of_cap hi hx hx₁
      (fun hi' _ => chebyshevPartial_ge_right_finite hi hi' hx hx₁))
  have hb : 0 ≤ beta α n 2 :=
    (coeff_pos hα hα₂ (by omega : 2 ≤ 3) hn).le.trans
      (coeff_le_beta hα hα₂ (by omega : 1 ≤ 2) (by omega))
  have hw : 0 ≤ lagWeight α n 2 := by
    unfold lagWeight
    positivity
  exact sub_nonneg.mp ((mul_nonneg (by norm_num) hw).trans margin)

#print axioms chebyshevPartial_ge_right_finite
#print axioms endpoint_minimum_right

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
