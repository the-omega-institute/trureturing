/- GID: D5/S3/Geometry/ProbabilityTransport/TwoActiveClockCertificateRefutation
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/TwoActiveClockCertificateRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Geometry/ProbabilityTransport/TwoActiveClockCertificateRefutation.claim; result=D5/S3/Geometry/ProbabilityTransport/TwoActiveClockCertificateRefutation.result; claim=D5/S3/Geometry/ProbabilityTransport/TwoActiveClockCertificateRefutation.claim
   digest: Two active clock columns can require more than two interval certificates. -/

module

public import D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation
import all D5.S3.Geometry.ProbabilityTransport.ClockOffsetHull
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A point readout misses every fixed-offset triangle but belongs to the hulls on both sides
of one offset. -/

set_option autoImplicit false

public section

open Real Set
open D5.S3.Geometry.ProbabilityTransport.ClockOffsetHull (pairingMap)
open D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation (pairing)

namespace D5.S3.Geometry.ProbabilityTransport.TwoActiveClockCertificateRefutation

noncomputable section

private def scale : ℝ := 5 / 4
private def splitSlope : ℝ := scale ^ 6
private def fastHeight : ℝ := splitSlope - 1 / splitSlope
private def slowLinear : ℝ := (scale - splitSlope) / 4
private def slowInverse : ℝ := splitSlope - 1 / scale
private def left : ℝ := 201 / 100
private def cut : ℝ := 83 / 40
private def right : ℝ := 47 / 20

private def responseCoordinate (n : ℕ) (z : ℝ) : ℝ := z^n/4 - 1/z^n
private def fast (z : ℝ) : Fin 2 → ℝ :=
  ![responseCoordinate 6 z, splitSlope * responseCoordinate 6 z + fastHeight / z^6]
private def slow (z : ℝ) : Fin 2 → ℝ :=
  ![responseCoordinate 1 z, splitSlope * responseCoordinate 1 z + (slowLinear * z + slowInverse / z)]
private def readout : Fin 2 → ℝ := ![16, splitSlope * 16 + 3/40]

private def clearingPolynomial (z : ℝ) : ℝ :=
  (3 / 40) * z * (z ^ 12 - z ^ 7 + 4 * z ^ 5 - 4) -
    (z ^ 12 - 64 * z ^ 6 - 4) * (slowLinear * z ^ 2 + slowInverse) -
    (64 * z - z ^ 2 + 4) * fastHeight

-- Translate by 2 and bound the first three coefficients by a positive quadratic.
private theorem clearing_polynomial_pos {z : ℝ} (hz : 2 ≤ z) :
    0 < clearingPolynomial z := by
  let t := z - 2
  have ht : 0 ≤ t := sub_nonneg.mpr hz
  have htz : z = 2 + t := by dsimp [t]; ring
  have heq : clearingPolynomial (2+t) =
      (80436591 / 500000 : ℝ) +
        (-355782397 / 200000 : ℝ) * t^1 +
        (1245849241 / 62500 : ℝ) * t^2 +
        (1176159 / 10 : ℝ) * t^3 +
        (4291259 / 16 : ℝ) * t^4 +
        (7204261 / 20 : ℝ) * t^5 +
        (26135973 / 80 : ℝ) * t^6 +
        (17027189 / 80 : ℝ) * t^7 +
        (131071823 / 1280 : ℝ) * t^8 +
        (9376851 / 256 : ℝ) * t^9 +
        (49381211 / 5120 : ℝ) * t^10 +
        (581807 / 320 : ℝ) * t^11 +
        (475797 / 2048 : ℝ) * t^12 +
        (369211 / 20480 : ℝ) * t^13 +
        (10505 / 16384 : ℝ) * t^14 := by
    norm_num [clearingPolynomial, scale, splitSlope, fastHeight, slowLinear, slowInverse]
    ring
  have h0 : (160 : ℝ) < (80436591 / 500000 : ℝ) := by norm_num
  have h1 : (-1800 : ℝ) ≤ (-355782397 / 200000 : ℝ) := by norm_num
  have h2 : (19000 : ℝ) ≤ (1245849241 / 62500 : ℝ) := by norm_num
  have hlinear := mul_le_mul_of_nonneg_right h1 ht
  have hquadratic := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
  have hpositive : (0 : ℝ) < 160 + (-1800)*t + 19000*t^2 := by
    nlinarith only [sq_nonneg (190*t-9)]
  have hp3 : 0 ≤ (1176159 / 10 : ℝ) * t^3 := mul_nonneg (by norm_num) (pow_nonneg ht _)
  have hp4 : 0 ≤ (4291259 / 16 : ℝ) * t^4 := mul_nonneg (by norm_num) (pow_nonneg ht _)
  have hp5 : 0 ≤ (7204261 / 20 : ℝ) * t^5 := mul_nonneg (by norm_num) (pow_nonneg ht _)
  have hp6 : 0 ≤ (26135973 / 80 : ℝ) * t^6 := mul_nonneg (by norm_num) (pow_nonneg ht _)
  have hp7 : 0 ≤ (17027189 / 80 : ℝ) * t^7 := mul_nonneg (by norm_num) (pow_nonneg ht _)
  have hp8 : 0 ≤ (131071823 / 1280 : ℝ) * t^8 := mul_nonneg (by norm_num) (pow_nonneg ht _)
  have hp9 : 0 ≤ (9376851 / 256 : ℝ) * t^9 := mul_nonneg (by norm_num) (pow_nonneg ht _)
  have hp10 : 0 ≤ (49381211 / 5120 : ℝ) * t^10 := mul_nonneg (by norm_num) (pow_nonneg ht _)
  have hp11 : 0 ≤ (581807 / 320 : ℝ) * t^11 := mul_nonneg (by norm_num) (pow_nonneg ht _)
  have hp12 : 0 ≤ (475797 / 2048 : ℝ) * t^12 := mul_nonneg (by norm_num) (pow_nonneg ht _)
  have hp13 : 0 ≤ (369211 / 20480 : ℝ) * t^13 := mul_nonneg (by norm_num) (pow_nonneg ht _)
  have hp14 : 0 ≤ (10505 / 16384 : ℝ) * t^14 := mul_nonneg (by norm_num) (pow_nonneg ht _)
  rw [htz, heq]
  linarith only [h0, hlinear, hquadratic, hpositive, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14]

private theorem dot_coordinates (w a : Fin 2 → ℝ) :
    pairing w a = w 0 * a 0 + w 1 * a 1 := by
  simp [pairing, Fin.sum_univ_two]

-- The polynomial is the numerator of the strict vertical chord gap.
private theorem excludes_fixed_hull {z : ℝ} (hz : z ∈ Icc left right) :
    readout ∉ convexHull ℝ ({0, fast z, slow z} : Set (Fin 2 → ℝ)) := by
  have hz₂ : 2 ≤ z := (by norm_num [left] : (2 : ℝ) ≤ left).trans hz.1
  have hzp : 0 < z := (by norm_num : (0 : ℝ) < 2).trans_le hz₂
  have hz₆ : left^6 ≤ z^6 := pow_le_pow_left₀ (by norm_num [left]) hz.1 6
  have hInv : 1/z^6 ≤ 1/left^6 := one_div_le_one_div_of_le (by norm_num [left]) hz₆
  let xFast := responseCoordinate 6 z
  let xSlow := responseCoordinate 1 z
  let yFast := fastHeight / z^6
  let ySlow := slowLinear * z + slowInverse / z
  have hFast : 16 < xFast := by
    have h16 : (16 : ℝ) < left^6/4 - 1/left^6 := by norm_num [left]
    dsimp [xFast, responseCoordinate]
    linarith only [h16, hz₆, hInv]
  have hSlow : xSlow < 16 := by
    have hR : right < (64 : ℝ) := by norm_num [right]
    dsimp [xSlow, responseCoordinate]
    rw [pow_one]
    linarith only [hz.2, hR, one_div_pos.mpr hzp]
  have hyFast : yFast < 3/40 := by
    have hpos : 0 ≤ fastHeight := by norm_num [fastHeight, splitSlope, scale]
    have h0 : fastHeight * (1/left^6) < (3/40 : ℝ) := by
      norm_num [fastHeight, splitSlope, scale, left]
    rw [show yFast = fastHeight * (1/z^6) by simp [yFast, div_eq_mul_inv]]
    exact (mul_le_mul_of_nonneg_left hInv hpos).trans_lt h0
  have hclear :
      4*z^7 * ((3/40) * (xFast-xSlow) -
        (xFast-16)*ySlow - (16-xSlow)*yFast) = clearingPolynomial z := by
    dsimp [xFast, xSlow, yFast, ySlow, responseCoordinate, clearingPolynomial]
    rw [pow_one]
    field_simp [hzp.ne']
    ring
  have hpos : 0 < (3/40) * (xFast-xSlow) -
      (xFast-16)*ySlow - (16-xSlow)*yFast := by
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 4*z^7)
    rw [hclear]
    exact clearing_polynomial_pos hz₂
  let lo := (yFast-3/40)/(xFast-16)
  let hi := (3/40-ySlow)/(16-xSlow)
  have hlo : lo < hi := by
    apply (div_lt_div_iff₀ (sub_pos.mpr hFast) (sub_pos.mpr hSlow)).2
    nlinarith only [hpos]
  have hlo0 : lo < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hyFast) (sub_pos.mpr hFast)
  let m := (lo + min 0 hi)/2
  have hm1 : lo < m := by dsimp [m]; linarith only [lt_min hlo0 hlo]
  have hm2 : m < hi := by
    have hm : m < min 0 hi := by dsimp [m]; linarith only [lt_min hlo0 hlo]
    exact hm.trans_le (min_le_right _ _)
  have hm0 : m < 0 := by
    have hm : m < min 0 hi := by dsimp [m]; linarith only [lt_min hlo0 hlo]
    exact hm.trans_le (min_le_left _ _)
  let w : Fin 2 → ℝ := ![-splitSlope-m, 1]
  let lower := {a | pairingMap w a < pairing w readout}
  have hConvex : Convex ℝ lower := convex_halfSpace_lt (pairingMap w).isLinear _
  have hF : yFast-3/40 < m*(xFast-16) := (div_lt_iff₀ (sub_pos.mpr hFast)).1 hm1
  have hS : m*(16-xSlow) < 3/40-ySlow := (lt_div_iff₀ (sub_pos.mpr hSlow)).1 hm2
  have hvertices : ({0, fast z, slow z} : Set (Fin 2 → ℝ)) ⊆ lower := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    change pairing w a < pairing w readout
    rcases ha with rfl|rfl|rfl
    · rw [dot_coordinates, dot_coordinates]
      change (-splitSlope-m)*0+1*0 < (-splitSlope-m)*16+1*(splitSlope*16+3/40)
      linarith only [hm0]
    · rw [dot_coordinates, dot_coordinates]
      change (-splitSlope-m)*xFast+1*(splitSlope*xFast+yFast) <
        (-splitSlope-m)*16+1*(splitSlope*16+3/40)
      nlinarith only [hF]
    · rw [dot_coordinates, dot_coordinates]
      change (-splitSlope-m)*xSlow+1*(splitSlope*xSlow+ySlow) <
        (-splitSlope-m)*16+1*(splitSlope*16+3/40)
      nlinarith only [hS]
  intro hmem
  exact (lt_irrefl (pairing w readout)) (convexHull_min hvertices hConvex hmem)

private theorem between_ray_and_chord {a b r : Fin 2 → ℝ}
    (hx : 0 < r 0) (ha : a 0 < r 0) (hb : r 0 < b 0)
    (hLow : (r 0 / b 0) * b 1 ≤ r 1)
    (hHigh : r 1 ≤ (1 - (r 0-a 0)/(b 0-a 0))*a 1 + (r 0-a 0)/(b 0-a 0)*b 1) :
    r ∈ convexHull ℝ ({0, a, b} : Set (Fin 2 → ℝ)) := by
  let S : Set (Fin 2 → ℝ) := convexHull ℝ {0, a, b}
  have hS : Convex ℝ S := convex_convexHull ℝ _
  have haS : a ∈ S := subset_convexHull ℝ _ (by simp)
  have hbS : b ∈ S := subset_convexHull ℝ _ (by simp)
  have h0S : (0 : Fin 2 → ℝ) ∈ S := subset_convexHull ℝ _ (by simp)
  let p := r 0/b 0
  let q := (r 0-a 0)/(b 0-a 0)
  have hbp := hx.trans hb
  have hab := ha.trans hb
  have hden := sub_pos.mpr hab
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.le hbp.le, (div_le_one hbp).mpr hb.le⟩
  have hq : q ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ha.le) hden.le, (div_le_one hden).mpr (by linarith only [hb])⟩
  let low := p • b
  let high := (1-q) • a + q • b
  have hlow : low ∈ S := hS.smul_mem_of_zero_mem h0S hbS hp
  have hhigh : high ∈ S := hS haS hbS (sub_nonneg.mpr hq.2) hq.1 (by ring)
  have hlow0 : low 0 = r 0 := div_mul_cancel₀ _ hbp.ne'
  have hhigh0 : high 0 = r 0 := by
    have hqb : q*(b 0-a 0)=r 0-a 0 := div_mul_cancel₀ _ hden.ne'
    change (1-q)*a 0+q*b 0=r 0
    linarith only [hqb]
  have hLow' : low 1 ≤ r 1 := hLow
  have hHigh' : r 1 ≤ high 1 := hHigh
  rcases lt_or_ge (low 1) (high 1) with hlt|hle
  · let t := (r 1-low 1)/(high 1-low 1)
    have hden' := sub_pos.mpr hlt
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hLow') hden'.le, (div_le_one hden').mpr (by linarith only [hHigh'])⟩
    have hmem := hS hlow hhigh (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
    have hre : (1-t) • low + t • high = r := by
      funext i
      fin_cases i
      · change (1-t)*low 0+t*high 0=r 0
        rw [hlow0,hhigh0]
        ring
      · have ht' : t*(high 1-low 1)=r 1-low 1 := div_mul_cancel₀ _ hden'.ne'
        change (1-t)*low 1+t*high 1=r 1
        linarith only [ht']
    exact hre ▸ hmem
  · have heq : low 1 = r 1 := le_antisymm hLow' (hHigh'.trans hle)
    have hh : low = r := by
      funext i
      fin_cases i
      · exact hlow0
      · exact heq
    exact hh ▸ hlow

private theorem left_hull : readout ∈
    convexHull ℝ ({0, slow left, fast cut} : Set (Fin 2 → ℝ)) := by
  apply between_ray_and_chord <;>
    norm_num [slow, fast, readout, responseCoordinate, splitSlope, scale, fastHeight,
      slowLinear, slowInverse, left, cut]

private theorem right_hull : readout ∈
    convexHull ℝ ({0, slow cut, fast right} : Set (Fin 2 → ℝ)) := by
  apply between_ray_and_chord <;>
    norm_num [slow, fast, readout, responseCoordinate, splitSlope, scale, fastHeight,
      slowLinear, slowInverse, cut, right]

private def response (J h T s u : ℝ) : Fin 2 → ℝ :=
  fun i => J * sinh (s * (T + u + (i.val : ℝ) * h) - log 2)

private def offsetHull (J h T s₁ s₂ u : ℝ) : Set (Fin 2 → ℝ) :=
  convexHull ℝ {0, response J h T s₁ u, response J h T s₂ u}

private def windowRadius : ℝ := (log right - log left)/2
private def command : ℝ := (log right + log left)/2
private def delay : ℝ := log scale
private def splitOffset : ℝ := log cut-command

private theorem sinh_coordinate (n : ℕ) (t : ℝ) :
    sinh ((n : ℝ)*t-log 2) = responseCoordinate n (exp t) := by
  have he : exp ((n:ℝ)*t-log 2) = (exp t)^n/2 := by
    rw [exp_sub, exp_nat_mul, exp_log (by norm_num : 0 < (2 : ℝ))]
  rw [sinh_eq, exp_neg, he]
  unfold responseCoordinate
  field_simp [(exp_pos t).ne']
  ring

private theorem fast_response (u : ℝ) :
    response 1 delay command 6 u = fast (exp (command+u)) := by
  have h1 : sinh (6*(command+u+delay)-log 2) =
      responseCoordinate 6 (exp (command+u)*scale) := by
    have h := sinh_coordinate 6 (command+u+delay)
    rw [exp_add, show exp delay = scale by exact exp_log (by norm_num [scale])] at h
    simpa using h
  have h2 : responseCoordinate 6 (exp (command+u)*scale) =
      splitSlope * responseCoordinate 6 (exp (command+u)) + fastHeight / (exp (command+u))^6 := by
    unfold responseCoordinate fastHeight splitSlope
    rw [mul_pow]
    field_simp [(by norm_num [scale] : scale ≠ 0), (exp_pos (command+u)).ne']
    ring
  funext i
  fin_cases i
  · simpa [response, fast] using sinh_coordinate 6 (command+u)
  · simpa [response, fast] using h1.trans h2

private theorem slow_response (u : ℝ) :
    response 1 delay command 1 u = slow (exp (command+u)) := by
  have h1 : sinh (command+u+delay-log 2) =
      responseCoordinate 1 (exp (command+u)*scale) := by
    have h := sinh_coordinate 1 (command+u+delay)
    rw [exp_add, show exp delay = scale by exact exp_log (by norm_num [scale])] at h
    simpa using h
  have h2 : responseCoordinate 1 (exp (command+u)*scale) =
      splitSlope * responseCoordinate 1 (exp (command+u)) +
        (slowLinear * exp (command+u) + slowInverse / exp (command+u)) := by
    unfold responseCoordinate slowLinear slowInverse
    rw [pow_one, pow_one]
    field_simp [(by norm_num [scale] : scale ≠ 0), (exp_pos (command+u)).ne']
    ring
  funext i
  fin_cases i
  · simpa [response, slow] using sinh_coordinate 1 (command+u)
  · simpa [response, slow] using h1.trans h2

private theorem impossible_weight {w a b r : Fin 2 → ℝ}
    (hr : r ∈ convexHull ℝ ({0,a,b} : Set (Fin 2 → ℝ)))
    (h0 : pairing w 0 < pairing w r)
    (ha : pairing w a < pairing w r)
    (hb : pairing w b < pairing w r) : False := by
  let low := {v | pairingMap w v < pairing w r}
  have hconv : Convex ℝ low := convex_halfSpace_lt (pairingMap w).isLinear _
  have hs : ({0,a,b} : Set (Fin 2 → ℝ)) ⊆ low := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl
    · exact h0
    · exact ha
    · exact hb
  exact (lt_irrefl (pairing w r)) (convexHull_min hs hconv hr)

/-- Every infeasible box for two always-active columns admits two uniform interval weights. -/
def claim : Prop :=
  ∀ (J b h s₁ s₂ T : ℝ), 0 < J → 0 < b → 0 < h →
    0 < s₂ → s₂ < s₁ → log 2 < s₂ * (T-b) →
    ∀ (l r : Fin 2 → ℝ), l ≤ r →
      (∀ u ∈ Icc (-b) b, Disjoint (Icc l r) (offsetHull J h T s₁ s₂ u)) →
      ∃ u₀ ∈ Icc (-b) b, ∃ wEarly wLate : Fin 2 → ℝ,
        (∀ u ∈ Icc (-b) u₀, ∀ a ∈ offsetHull J h T s₁ s₂ u,
          ∀ z ∈ Icc l r, pairing wEarly a < pairing wEarly z) ∧
        (∀ u ∈ Icc u₀ b, ∀ a ∈ offsetHull J h T s₁ s₂ u,
          ∀ z ∈ Icc l r, pairing wLate a < pairing wLate z)

/-- One point box rules out the two-interval bound for two active cells. -/
theorem result : ¬ claim := by
  intro h
  have hLeft : 0 < left := by norm_num [left]
  have hCut : 0 < cut := by norm_num [cut]
  have hRight : 0 < right := by norm_num [right]
  have hlogL : log left < log cut := log_lt_log hLeft (by norm_num [left, cut])
  have hlogR : log cut < log right := log_lt_log hCut (by norm_num [right, cut])
  have hRadius : 0 < windowRadius := by dsimp [windowRadius]; linarith only [hlogL, hlogR]
  have hDelay : 0 < delay := log_pos (by norm_num [scale])
  have hCommandL : command - windowRadius = log left := by
    dsimp [command, windowRadius]
    ring
  have hCommandR : command + windowRadius = log right := by
    dsimp [command, windowRadius]
    ring
  have hAct : log 2 < 1 * (command-windowRadius) := by
    rw [one_mul,hCommandL]
    exact log_lt_log (by norm_num) (by norm_num [left])
  have hCutMem : splitOffset ∈ Icc (-windowRadius) windowRadius := by
    dsimp [splitOffset, command, windowRadius]
    exact ⟨by linarith only [hlogL], by linarith only [hlogR]⟩
  have hExpL : exp (command + (-windowRadius)) = left := by
    rw [← sub_eq_add_neg,hCommandL,exp_log hLeft]
  have hExpR : exp (command + windowRadius) = right := by
    rw [hCommandR,exp_log hRight]
  have hExpC : exp (command + splitOffset) = cut := by
    have he : command + splitOffset = log cut := by dsimp [splitOffset]; ring
    rw [he,exp_log hCut]
  have hdis (u : ℝ) (hu : u ∈ Icc (-windowRadius) windowRadius) :
      Disjoint (Icc readout readout) (offsetHull 1 delay command 6 1 u) := by
    rw [Set.disjoint_left]
    intro v hv hfit
    have hEq : v = readout := le_antisymm hv.2 hv.1
    subst v
    unfold offsetHull at hfit
    rw [fast_response,slow_response] at hfit
    apply excludes_fixed_hull _ hfit
    refine ⟨?_,?_⟩
    · rw [← hExpL]
      exact exp_le_exp.mpr (by linarith only [hu.1])
    · rw [← hExpR]
      exact exp_le_exp.mpr (by linarith only [hu.2])
  obtain ⟨u₀, hu₀, wEarly, wLate, hEarly, hLate⟩ := h 1 windowRadius delay 6 1 command
    one_pos hRadius hDelay one_pos (by norm_num) hAct readout readout le_rfl hdis
  have hRead : readout ∈ Icc readout readout := ⟨le_rfl,le_rfl⟩
  by_cases hsplit : splitOffset ≤ u₀
  · have hEarlyL := hEarly (-windowRadius) ⟨le_rfl,hu₀.1⟩
    have hEarlyC := hEarly splitOffset ⟨hCutMem.1,hsplit⟩
    apply impossible_weight left_hull
    · exact hEarlyL 0 (subset_convexHull ℝ _ (by simp)) readout hRead
    · apply hEarlyL (slow left) _ readout hRead
      unfold offsetHull
      rw [← hExpL, ← slow_response]
      exact subset_convexHull ℝ _ (by simp)
    · apply hEarlyC (fast cut) _ readout hRead
      unfold offsetHull
      rw [← hExpC, ← fast_response]
      exact subset_convexHull ℝ _ (by simp)
  · have hLateC := hLate splitOffset ⟨le_of_not_ge hsplit,hCutMem.2⟩
    have hLateR := hLate windowRadius ⟨hu₀.2,le_rfl⟩
    apply impossible_weight right_hull
    · exact hLateC 0 (subset_convexHull ℝ _ (by simp)) readout hRead
    · apply hLateC (slow cut) _ readout hRead
      unfold offsetHull
      rw [← hExpC, ← slow_response]
      exact subset_convexHull ℝ _ (by simp)
    · apply hLateR (fast right) _ readout hRead
      unfold offsetHull
      rw [← hExpR, ← fast_response]
      exact subset_convexHull ℝ _ (by simp)

end

end D5.S3.Geometry.ProbabilityTransport.TwoActiveClockCertificateRefutation
