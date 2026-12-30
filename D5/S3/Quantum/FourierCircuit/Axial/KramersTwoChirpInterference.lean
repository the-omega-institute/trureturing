/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersTwoChirpInterference
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersTwoChirpInterference
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Two actual cubic-root phase rows with distinct interference cannot have zero cyclic autocorrelation. -/
import D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersTwoChirpInterference
open KramersCommonPhaseAutocorrelation

/-- Literal two-term row in the normalized nontrivial cubic character chart. -/
def twoTermRow (w A B : ℂ) (r s : Fin 3) (i : Fin 3) : ℂ :=
  if i = 0 then A + B else if i = 1 then w ^ r.val * (A + B * w) else w ^ s.val * (A + B * w ^ 2)


private def crossValue (w A B : ℂ) (r s : Fin 3) : ℂ :=
  if r = 0 then
    if s = 0 then 3 * (A * conj A - B * conj B * w
        - B * conj B) else if s = 1 then 3 * B * conj A else -3 * A * conj B * (w + 1)
  else if r = 1 then
    if s = 0 then -3 * B * conj A * (w + 1) else if s = 1 then 3 * A * conj B * w else
        - 3 * (A * conj A * w + A * conj A - B * conj B * w)
  else
    if s = 0 then 3 * A * conj B else if s = 1 then 3 * (A * conj A * w
        + B * conj B) else 3 * B * conj A * w

private theorem cross_eq_value (w A B : ℂ) (r s : Fin 3)
    (hw : w ^ 2 + w + 1 = 0) (hcw : conj w = w ^ 2) :
    cross (twoTermRow w A B r s) (twoTermRow w A B r s) = crossValue w A B r s := by
  fin_cases r <;> fin_cases s
  · norm_num [cross, twoTermRow, crossValue, map_add, map_mul, map_pow, hcw]
    linear_combination (A * (conj B) * w ^ 2 - A * (conj B) * w + A * (conj B) + B * (conj A)
        + B * (conj B) * w ^ 3 - B * (conj B) * w ^ 2 + 3 * B * (conj B)) * hw
  · norm_num [cross, twoTermRow, crossValue, map_add, map_mul, map_pow, hcw]
    linear_combination (A * (conj A) + A * (conj B) * w ^ 4 - A * (conj B) * w ^ 3
        + A * (conj B) * w + 2 * B * (conj A) * w - 2 * B * (conj A) + B * (conj B) * w ^ 5
        - B * (conj B) * w ^ 4 + B * (conj B) * w ^ 2) * hw
  · norm_num [cross, twoTermRow, crossValue, map_add, map_mul, map_pow, hcw]
    linear_combination (A * (conj A) * w ^ 2 - A * (conj A) * w + A * (conj A)
        + A * (conj B) * w ^ 6 - A * (conj B) * w ^ 5 + A * (conj B) * w ^ 3
        - A * (conj B) * w ^ 2 + 3 * A * (conj B) + B * (conj A) * w ^ 3 - B * (conj A) * w
        + B * (conj A) + B * (conj B) * w ^ 7 - B * (conj B) * w ^ 6 + B * (conj B) * w ^ 4
        - B * (conj B) * w ^ 3 + B * (conj B) * w ^ 2) * hw
  · norm_num [cross, twoTermRow, crossValue, map_add, map_mul, map_pow, hcw]
    linear_combination (A * (conj A) + A * (conj B) * w ^ 3 - A * (conj B) * w + A * (conj B)
        + 3 * B * (conj A) + B * (conj B) * w ^ 4 - B * (conj B) * w ^ 3
        + B * (conj B) * w ^ 2) * hw
  · norm_num [cross, twoTermRow, crossValue, map_add, map_mul, map_pow, hcw]
    linear_combination (A * (conj A) * w + A * (conj B) * w ^ 5 - A * (conj B) * w ^ 4
        + 2 * A * (conj B) * w ^ 2 - 2 * A * (conj B) * w + B * (conj A) * w ^ 2
        + B * (conj B) * w ^ 6 - B * (conj B) * w ^ 5 + B * (conj B) * w ^ 3) * hw
  · norm_num [cross, twoTermRow, crossValue, map_add, map_mul, map_pow, hcw]
    linear_combination (A * (conj A) * w ^ 3 - A * (conj A) * w ^ 2 + 3 * A * (conj A)
        + A * (conj B) * w ^ 7 - A * (conj B) * w ^ 6 + A * (conj B) * w ^ 4
        - A * (conj B) * w ^ 3 + A * (conj B) * w ^ 2 + B * (conj A) * w ^ 4
        - B * (conj A) * w ^ 3 + B * (conj A) * w ^ 2 + B * (conj B) * w ^ 8
        - B * (conj B) * w ^ 7 + B * (conj B) * w ^ 5 - B * (conj B) * w ^ 4
        + 3 * B * (conj B) * w ^ 2 - 3 * B * (conj B) * w) * hw
  · norm_num [cross, twoTermRow, crossValue, map_add, map_mul, map_pow, hcw]
    linear_combination (A * (conj A) * w ^ 2 - A * (conj A) * w + A * (conj A)
        + 2 * A * (conj B) * w ^ 4 - 2 * A * (conj B) * w ^ 3 + 2 * A * (conj B) * w
        - 2 * A * (conj B) + B * (conj A) * w ^ 2 + B * (conj B) * w ^ 5 - B * (conj B) * w ^ 3
        + B * (conj B) * w ^ 2) * hw
  · norm_num [cross, twoTermRow, crossValue, map_add, map_mul, map_pow, hcw]
    linear_combination (2 * A * (conj A) * w ^ 2 - 2 * A * (conj A) * w + A * (conj B) * w ^ 6
        - A * (conj B) * w ^ 5 + A * (conj B) * w ^ 4 - A * (conj B) * w ^ 2 + A * (conj B) * w
        + B * (conj A) * w ^ 3 + B * (conj B) * w ^ 7 - B * (conj B) * w ^ 6
        + 2 * B * (conj B) * w ^ 4 - 2 * B * (conj B) * w ^ 3 + 3 * B * (conj B) * w
        - 3 * B * (conj B)) * hw
  · norm_num [cross, twoTermRow, crossValue, map_add, map_mul, map_pow, hcw]
    linear_combination (A * (conj A) * w ^ 4 - A * (conj A) * w ^ 3 + A * (conj A) * w ^ 2
        + A * (conj B) * w ^ 8 - A * (conj B) * w ^ 7 + A * (conj B) * w ^ 5
        - A * (conj B) * w ^ 3 + A * (conj B) * w ^ 2 + B * (conj A) * w ^ 5
        - B * (conj A) * w ^ 4 + 3 * B * (conj A) * w ^ 2 - 3 * B * (conj A) * w
        + B * (conj B) * w ^ 9 - B * (conj B) * w ^ 8 + B * (conj B) * w ^ 6
        - B * (conj B) * w ^ 5 + B * (conj B) * w ^ 4) * hw

private theorem root_norm_data (w : ℂ) (hw : w ^ 2 + w + 1 = 0) (hcw : conj w = w ^ 2)
    (hwim : w.im ≠ 0) : Complex.normSq w = 1 ∧ Complex.normSq (w + 1) = 1 ∧ w.im ^ 2 = 3 / 4 := by
  have hc : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hn : w * conj w = 1 := by rw [hcw]; linear_combination hc
  rw [Complex.mul_conj] at hn
  have hN : Complex.normSq w = 1 := by exact_mod_cast hn
  have hw21 : w + 1 = -w ^ 2 := by linear_combination hw
  have hN1 : Complex.normSq (w + 1) = 1 := by
    rw [hw21, Complex.normSq_neg, pow_two, Complex.normSq_mul, hN, mul_one]
  have hi := congrArg Complex.im hw
  simp [pow_two, Complex.mul_im, Complex.add_im] at hi
  have hfac : (2 * w.re + 1) * w.im = 0 := by nlinarith only [hi]
  have hre : w.re = -1 / 2 := by
    have hh := (mul_eq_zero.mp hfac).resolve_right hwim
    linarith only [hh]
  refine ⟨hN, hN1, ?_⟩
  rw [Complex.normSq_apply, hre] at hN
  nlinarith only [hN]

private theorem real_mix_bound (w : ℂ) (x y q : ℝ) (hwi : w.im ^ 2 = 3 / 4)
    (hy : q ^ 2 ≤ y ^ 2) :
    4 * q ^ 2 ≤ Complex.normSq (3 * ((x:ℂ) + (y:ℂ) * w)) := by
  let z : ℂ := 3 * ((x:ℂ) + (y:ℂ) * w)
  have hz : z.im = 3 * y * w.im := by simp [z, Complex.mul_im]; ring
  have hsq : z.im ^ 2 = 27 / 4 * y ^ 2 := by
    rw [hz]; linear_combination 9 * y ^ 2 * hwi
  change 4 * q ^ 2 ≤ Complex.normSq z
  rw [Complex.normSq_apply]
  nlinarith only [hsq, hy, sq_nonneg z.re, sq_nonneg q]

private theorem product_bound (A B z : ℂ) (q : ℝ)
    (hq : 0 ≤ q) (hA : q ≤ Complex.normSq A) (hB : q ≤ Complex.normSq B)
    (hz : Complex.normSq z = 1) : 4 * q ^ 2 ≤ Complex.normSq (3 * A * conj B * z) := by
  have h3 : Complex.normSq (3:ℂ) = 9 := by norm_num [Complex.normSq_apply]
  simp only [Complex.normSq_mul, Complex.normSq_conj, hz, mul_one, h3]
  have hmul := mul_le_mul hA hB hq (Complex.normSq_nonneg A)
  nlinarith only [hmul, sq_nonneg q]

/-- Uniform quantitative bound for the actual two-term cubic interference
row, with both squared summand amplitudes bounded below by q. -/
theorem two_chirp_autocorrelation_normSq_lower (w A B : ℂ) (r s : Fin 3) (q : ℝ)
    (hw : w ^ 2 + w + 1 = 0) (hcw : conj w = w ^ 2) (hwim : w.im ≠ 0)
    (hq : 0 ≤ q) (hA : q ≤ Complex.normSq A) (hB : q ≤ Complex.normSq B) :
    4 * q ^ 2 ≤ Complex.normSq (cross (twoTermRow w A B r s) (twoTermRow w A B r s)) := by
  obtain ⟨hwN, hwN1, hwi⟩ := root_norm_data w hw hcw hwim
  have hA2 : q ^ 2 ≤ (Complex.normSq A) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ q + Complex.normSq A by linarith)]
  have hB2 : q ^ 2 ≤ (Complex.normSq B) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ q + Complex.normSq B by linarith)]
  rw [cross_eq_value w A B r s hw hcw]
  fin_cases r <;> fin_cases s
  · change 4 * q ^ 2 ≤ Complex.normSq (3 * (A * conj A - B * conj B * w - B * conj B))
    rw [Complex.mul_conj, Complex.mul_conj]
    have hrew : 3 * ((Complex.normSq A:ℂ) - (Complex.normSq B:ℂ) * w - (Complex.normSq B:ℂ)) =
      3 * (((Complex.normSq A - Complex.normSq B:ℝ):ℂ)
          + ((-Complex.normSq B:ℝ):ℂ) * w) := by push_cast; ring
    rw [hrew]
    apply real_mix_bound w _ _ q hwi
    simpa using hB2
  · simpa [crossValue] using product_bound B A 1 q hq hB hA Complex.normSq_one
  · have h := product_bound A B (w + 1) q hq hA hB hwN1
    simpa [crossValue, Complex.normSq_mul, Complex.normSq_neg] using h
  · have h := product_bound B A (w + 1) q hq hB hA hwN1
    simpa [crossValue, Complex.normSq_mul, Complex.normSq_neg] using h
  · simpa [crossValue] using product_bound A B w q hq hA hB hwN
  · have hfact : -3 * (A * conj A * w + A * conj A - B * conj B * w) = 3 * w ^ 2 * (A * conj A
      + B * conj B * w ^ 2) := by
      linear_combination (-3 * A * conj A - 3 * B * conj B * w ^ 2 + 3 * B * conj B * w) * hw
    change 4 * q ^ 2 ≤ Complex.normSq (-3 * (A * conj A * w + A * conj A - B * conj B * w))
    rw [hfact]
    have hfact' : 3 * w ^ 2 * (A * conj A + B * conj B * w ^ 2) = w ^ 2 * (3 * (A * conj A
        + B * conj B * w ^ 2)) := by ring
    rw [hfact', Complex.normSq_mul, show Complex.normSq (w ^ 2) = 1 by rw [pow_two,
        Complex.normSq_mul, hwN, mul_one], one_mul]
    rw [Complex.mul_conj, Complex.mul_conj]
    have hwi' : (w ^ 2).im ^ 2 = 3 / 4 := by
      rw [show w ^ 2 = -w - 1 by linear_combination hw]
      simp [Complex.sub_im, hwi]
    exact real_mix_bound (w ^ 2) (Complex.normSq A) (Complex.normSq B) q hwi' hB2
  · simpa [crossValue] using product_bound A B 1 q hq hA hB Complex.normSq_one
  · change 4 * q ^ 2 ≤ Complex.normSq (3 * (A * conj A * w + B * conj B))
    rw [Complex.mul_conj, Complex.mul_conj]
    have hrew : 3 * ((Complex.normSq A:ℂ) * w + (Complex.normSq B:ℂ)) =
      3 * ((Complex.normSq B:ℂ) + (Complex.normSq A:ℂ) * w) := by ring
    rw [hrew]
    exact real_mix_bound w (Complex.normSq B) (Complex.normSq A) q hwi hA2
  · simpa [crossValue] using product_bound B A w q hq hB hA hwN

#print axioms two_chirp_autocorrelation_normSq_lower

private def rootPow (w : ℂ) (i : Fin 3) : ℂ := w ^ i.val

private theorem cube_one (w : ℂ) (hw : w ^ 2 + w + 1 = 0) : w ^ 3 = 1 := by
  linear_combination (w - 1) * hw

private theorem rootPow_factor (w : ℂ) (hw : w ^ 3 = 1) (i j : Fin 3) :
    rootPow w j = rootPow w i * rootPow w (j - i) := by
  fin_cases i <;> fin_cases j <;> norm_num [rootPow, Fin.sub_def] <;>
    try solve | ring
  all_goals
    first | linear_combination - hw | linear_combination - w * hw

private theorem rootPow_unit (w : ℂ) (hw : w ^ 3 = 1) (hcw : conj w = w ^ 2)
    (i : Fin 3) : Complex.normSq (rootPow w i) = 1 := by
  have h : w * conj w = 1 := by rw [hcw]; linear_combination hw
  have hunit : Complex.normSq w = 1 := by
    rw [Complex.mul_conj] at h
    exact_mod_cast h
  fin_cases i <;> norm_num [rootPow, pow_two, Complex.normSq_mul, hunit]

private theorem rootPow_invert (w : ℂ) (hw : w ^ 3 = 1) (i : Fin 3) :
    rootPow (w ^ 2) (-i) = rootPow w i := by
  fin_cases i <;> norm_num [rootPow, Fin.neg_def];
    first | solve | ring | linear_combination w * hw


private theorem unit_product (z : ℂ) (h : Complex.normSq z = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, h]; norm_num

private theorem unit_triangle_cubes (u v z : ℂ)
    (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1) (hz : Complex.normSq z = 1)
    (hs : u + v + z = 0) (hp : u * v * z = 1) : u ^ 3 = 1 ∧ v ^ 3 = 1 ∧ z ^ 3 = 1 := by
  have huc := unit_product u hu
  have hvc := unit_product v hv
  have hzc := unit_product z hz
  have hsum := congrArg (fun x : ℂ => conj x) hs
  simp only [map_add, map_zero] at hsum
  have hpair : u * v + u * z + v * z = 0 := by
    linear_combination u * v * z * hsum - v * z * huc - u * z * hvc - u * v * hzc
  refine ⟨?_, ?_, ?_⟩
  · linear_combination u ^ 2 * hs - u * hpair + hp
  · linear_combination v ^ 2 * hs - v * hpair + hp
  · linear_combination z ^ 2 * hs - z * hpair + hp

private theorem rootPow_cover (w z : ℂ) (hw : w ^ 2 + w + 1 = 0) (hz : z ^ 3 = 1) :
    ∃ i : Fin 3, z = rootPow w i := by
  have h : (z - 1) * (z - w) * (z - w ^ 2) = 0 := by
    linear_combination hz + (w * (z - 1) - z ^ 2 + 1) * hw
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact ⟨0, by norm_num [rootPow]; linear_combination h⟩
    · exact ⟨1, by norm_num [rootPow]; linear_combination h⟩
  · exact ⟨2, by norm_num [rootPow]; linear_combination h⟩

/-- A constant positive magnitude actual zero-autocorrelation row has
only cubic-root phase ratios, with its zeroth phase normalized separately. -/
theorem constant_flat_phase_roots (w : ℂ) (a : Fin 3 → ℂ)
    (hw : w ^ 2 + w + 1 = 0) (ha : a 0 ≠ 0)
    (hm : ∀ i, Complex.normSq (a i) = Complex.normSq (a 0))
    (hc : cross a a = 0) :
    ∃ e : Fin 3 → Fin 3, e 0 = 0 ∧ ∀ i, a i = a 0 * w ^ (e i).val := by
  let r := a 1 / a 0
  let s := a 2 / a 0
  have hr : Complex.normSq r = 1 := by
    dsimp [r]; rw [Complex.normSq_div, hm]
    exact div_self (ne_of_gt (Complex.normSq_pos.mpr ha))
  have hs : Complex.normSq s = 1 := by
    dsimp [s]; rw [Complex.normSq_div, hm]
    exact div_self (ne_of_gt (Complex.normSq_pos.mpr ha))
  have hr' : a 1 = a 0 * r := by dsimp [r]; field_simp
  have hs' : a 2 = a 0 * s := by dsimp [s]; field_simp
  have hsum : conj r + r * conj s + s = 0 := by
    unfold cross at hc
    rw [hr', hs'] at hc
    simp only [map_mul] at hc
    have hf : a 0 * conj (a 0) * (conj r + r * conj s + s) = 0 := by linear_combination hc
    exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero ha (by simpa using ha))
  have hprod : conj r * (r * conj s) * s = 1 := by
    calc
      _ = (r * conj r) * (s * conj s) := by ring
      _ = 1 := by rw [unit_product r hr, unit_product s hs]; norm_num
  have hh := unit_triangle_cubes (conj r) (r * conj s) s
    (by simp [Complex.normSq_conj, hr]) (by simp [Complex.normSq_mul, Complex.normSq_conj, hr,
        hs]) hs hsum hprod
  have hr3 : r ^ 3 = 1 := by
    have hc' := congrArg (fun z : ℂ => conj z) hh.1
    simpa [map_pow] using hc'
  obtain ⟨i, hi⟩ := rootPow_cover w r hw hr3
  obtain ⟨j, hj⟩ := rootPow_cover w s hw hh.2.2
  let e : Fin 3 → Fin 3 := fun k => if k = 0 then 0 else if k = 1 then i else j
  refine ⟨e, by simp [e], ?_⟩
  intro k
  change a k = a 0 * rootPow w (e k)
  fin_cases k
  · norm_num [e, rootPow]
  · simpa [e, hi] using hr'
  · simpa [e, hj] using hs'

private theorem rootPow_mul (w : ℂ) (hw : w ^ 3 = 1) (i j : Fin 3) :
    rootPow w i * rootPow w j = rootPow w (i + j) := by
  fin_cases i <;> fin_cases j <;> norm_num [rootPow, Fin.add_def] <;>
    try solve | ring
  all_goals first | linear_combination hw | linear_combination w * hw

private theorem rootPow_conj (w : ℂ) (hw : w ^ 3 = 1) (hcw : conj w = w ^ 2) (i : Fin 3) :
    conj (rootPow w i) = rootPow w (-i) := by
  fin_cases i <;> norm_num [rootPow, map_pow, hcw, Fin.neg_def]; linear_combination w * hw


/-- Actual relative first component with normalized cubic phase terms and
three distinct masses has a quantitative nonzero actual cyclic correlation. -/
theorem actual_first_relative_distinct_chirp_normSq_lower
    (w A B : ℂ) (q : ℝ) (a b c d : Fin 3 → ℂ) (xi psi : Fin 3 → Fin 3)
    (hw : w ^ 2 + w + 1 = 0) (hcw : conj w = w ^ 2) (hwim : w.im ≠ 0)
    (hq : 0 ≤ q) (hA : q ≤ Complex.normSq A) (hB : q ≤ Complex.normSq B) (hx0 : xi 0 = 0)
        (hy0 : psi 0 = 0)
    (hx : ∀ i, conj (a i) * c i = A * w ^ (xi i).val)
    (hy : ∀ i, b i * conj (d i) = B * w ^ (psi i).val)
    (hdist : ∀ i j, i ≠ j → Complex.normSq (firstRelative a b c d 1 1 1 1 i) ≠
      Complex.normSq (firstRelative a b c d 1 1 1 1 j))
    : 4 * q ^ 2 ≤ Complex.normSq (cross (firstRelative a b c d 1 1 1 1) (firstRelative a b c
        d 1 1 1 1)) := by
  let rho : Fin 3 → Fin 3 := fun i => psi i - xi i
  have hw3 := cube_one w hw
  have hr0 : rho 0 = 0 := by simp [rho, hx0, hy0]
  have hrow (i : Fin 3) : firstRelative a b c d 1 1 1 1 i =
      rootPow w (xi i) * (A + B * rootPow w (rho i)) := by
    simp only [firstRelative, one_mul, hx, hy]
    change A * rootPow w (xi i) + B * rootPow w (psi i) = _
    rw [rootPow_factor w hw3 (xi i) (psi i)]
    change A * rootPow w (xi i) + B * (rootPow w (xi i) * rootPow w (rho i)) = _
    ring
  have hnorm (i : Fin 3) : Complex.normSq (firstRelative a b c d 1 1 1 1 i) =
      Complex.normSq (A + B * rootPow w (rho i)) := by
    rw [hrow, Complex.normSq_mul, rootPow_unit w hw3 hcw, one_mul]
  have hrinj : Function.Injective rho := by
    intro i j hh
    by_contra hn
    have h := hdist i j hn
    rw [hnorm, hnorm, hh] at h
    exact h rfl
  have h01 : rho 1 ≠ 0 := fun h => (by decide : (1:Fin 3) ≠ 0) (hrinj (h.trans hr0.symm))
  have h02 : rho 2 ≠ 0 := fun h => (by decide : (2:Fin 3) ≠ 0) (hrinj (h.trans hr0.symm))
  have h12 : rho 1 ≠ rho 2 := fun h => (by decide : (1:Fin 3) ≠ 2) (hrinj h)
  have hcases : (rho 1 = 1 ∧ rho 2 = 2) ∨ (rho 1 = 2 ∧ rho 2 = 1) := by
    generalize h1 : rho 1 = x at *
    generalize h2 : rho 2 = y at *
    fin_cases x <;> fin_cases y <;> simp_all
  rcases hcases with ⟨h1, h2⟩|⟨h1, h2⟩
  · have he : firstRelative a b c d 1 1 1 1 = twoTermRow w A B (xi 1) (xi 2) := by
      funext i
      fin_cases i <;> rw [hrow] <;> norm_num [twoTermRow, rootPow, hr0, hx0, h1, h2]
    rw [he]
    exact two_chirp_autocorrelation_normSq_lower w A B (xi 1) (xi 2) q hw hcw hwim hq hA hB
  · have hw' : (w ^ 2) ^ 2 + w ^ 2 + 1 = 0 := by linear_combination w * hw3 + hw
    have hcw' : conj (w ^ 2) = (w ^ 2) ^ 2 := by simp [map_pow, hcw]
    have hwim' : (w ^ 2).im ≠ 0 := by
      rw [show w ^ 2 = -w - 1 by linear_combination hw]
      simp [Complex.sub_im] at *
      exact hwim
    have he : firstRelative a b c d 1 1 1 1 = twoTermRow (w ^ 2) A B (-(xi 1)) (-(xi 2)) := by
      funext i
      fin_cases i <;> rw [hrow] <;> norm_num [twoTermRow, rootPow, hr0, hx0, h1, h2]
      · have h := rootPow_invert w hw3 (xi 1)
        unfold rootPow at h
        rw [h]
        simp
      · have h := rootPow_invert w hw3 (xi 2)
        unfold rootPow at h
        rw [h]
        rw [show (w ^ 2) ^ 2 = w by linear_combination w * hw3]
    rw [he]
    exact two_chirp_autocorrelation_normSq_lower (w ^ 2) A B (-(xi 1)) (-(xi 2)) q hw' hcw'
        hwim' hq hA hB


/-- Actual relative first component with normalized cubic phase terms and
three distinct masses cannot have the physical separate Fourier closure. -/
theorem actual_first_relative_distinct_chirp_obstruction
    (w A B : ℂ) (a b c d : Fin 3 → ℂ) (xi psi : Fin 3 → Fin 3)
    (hw : w ^ 2 + w + 1 = 0) (hcw : conj w = w ^ 2) (hwim : w.im ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hx0 : xi 0 = 0) (hy0 : psi 0 = 0)
    (hx : ∀ i, conj (a i) * c i = A * w ^ (xi i).val)
    (hy : ∀ i, b i * conj (d i) = B * w ^ (psi i).val)
    (hdist : ∀ i j, i ≠ j → Complex.normSq (firstRelative a b c d 1 1 1 1 i) ≠
      Complex.normSq (firstRelative a b c d 1 1 1 1 j))
    (hflat : cross (firstRelative a b c d 1 1 1 1) (firstRelative a b c d 1 1 1 1) = 0) :
        False := by
  let q := min (Complex.normSq A) (Complex.normSq B)
  have hq : 0 < q := lt_min (Complex.normSq_pos.mpr hA) (Complex.normSq_pos.mpr hB)
  have h := actual_first_relative_distinct_chirp_normSq_lower w A B q a b c d xi psi hw hcw hwim
    hq.le (min_le_left _ _) (min_le_right _ _) hx0 hy0 hx hy hdist
  rw [hflat] at h
  norm_num at h
  nlinarith only [h, sq_pos_of_pos hq]

#print axioms actual_first_relative_distinct_chirp_normSq_lower
#print axioms actual_first_relative_distinct_chirp_obstruction


/-- Four actual separately flat rows of constant positive component magnitude
cannot have a separately flat relative first component with three distinct
masses. This is the finite obstruction used at the asymmetric physical limit. -/
theorem actual_constant_flat_relative_mass_obstruction
    (w : ℂ) (a b c d : Fin 3 → ℂ)
    (hw : w ^ 2 + w + 1 = 0) (hcw : conj w = w ^ 2) (hwim : w.im ≠ 0)
    (ha : a 0 ≠ 0) (hb : b 0 ≠ 0) (hc : c 0 ≠ 0) (hd : d 0 ≠ 0)
    (hma : ∀ i, Complex.normSq (a i) = Complex.normSq (a 0))
    (hmb : ∀ i, Complex.normSq (b i) = Complex.normSq (b 0))
    (hmc : ∀ i, Complex.normSq (c i) = Complex.normSq (c 0))
    (hmd : ∀ i, Complex.normSq (d i) = Complex.normSq (d 0))
    (hfa : cross a a = 0) (hfb : cross b b = 0) (hfc : cross c c = 0) (hfd : cross d d = 0)
    (hdist : ∀ i j, i ≠ j → Complex.normSq (firstRelative a b c d 1 1 1 1 i) ≠
      Complex.normSq (firstRelative a b c d 1 1 1 1 j))
    (hflat : cross (firstRelative a b c d 1 1 1 1) (firstRelative a b c d 1 1 1 1) = 0) :
        False := by
  obtain ⟨ea, ea0, hea⟩ := constant_flat_phase_roots w a hw ha hma hfa
  obtain ⟨eb, eb0, heb⟩ := constant_flat_phase_roots w b hw hb hmb hfb
  obtain ⟨ec, ec0, hec⟩ := constant_flat_phase_roots w c hw hc hmc hfc
  obtain ⟨ed, ed0, hed⟩ := constant_flat_phase_roots w d hw hd hmd hfd
  change ∀ i, a i = a 0 * rootPow w (ea i) at hea
  change ∀ i, b i = b 0 * rootPow w (eb i) at heb
  change ∀ i, c i = c 0 * rootPow w (ec i) at hec
  change ∀ i, d i = d 0 * rootPow w (ed i) at hed
  let xi : Fin 3 → Fin 3 := fun i => -ea i + ec i
  let psi : Fin 3 → Fin 3 := fun i => eb i + -ed i
  have hw3 := cube_one w hw
  apply actual_first_relative_distinct_chirp_obstruction w (conj (a 0) * c 0) (b 0 * conj (d 0))
    a b c d xi psi hw hcw hwim (mul_ne_zero (by simpa using ha) hc)
    (mul_ne_zero hb (by simpa using hd)) (by simp [xi, ea0, ec0]; decide)
    (by simp [psi, eb0, ed0]; decide) ?_ ?_
    hdist hflat
  · intro i
    rw [hea i, hec i, map_mul, rootPow_conj w hw3 hcw]
    change _ = (conj (a 0) * c 0) * rootPow w (xi i)
    dsimp [xi]; rw [←rootPow_mul w hw3]; ring
  · intro i
    rw [heb i, hed i, map_mul, rootPow_conj w hw3 hcw]
    change _ = (b 0 * conj (d 0)) * rootPow w (psi i)
    dsimp [psi]; rw [←rootPow_mul w hw3]; ring

#print axioms constant_flat_phase_roots
#print axioms actual_constant_flat_relative_mass_obstruction


/-- Boundary support is also impossible: the actual three distinct relative
masses imply all four constant-modulus rows are nonzero. -/
theorem actual_all_constant_flat_relative_mass_obstruction
    (w : ℂ) (a b c d : Fin 3 → ℂ)
    (hw : w ^ 2 + w + 1 = 0) (hcw : conj w = w ^ 2) (hwim : w.im ≠ 0)
    (hma : ∀ i, Complex.normSq (a i) = Complex.normSq (a 0))
    (hmb : ∀ i, Complex.normSq (b i) = Complex.normSq (b 0))
    (hmc : ∀ i, Complex.normSq (c i) = Complex.normSq (c 0))
    (hmd : ∀ i, Complex.normSq (d i) = Complex.normSq (d 0))
    (hfa : cross a a = 0) (hfb : cross b b = 0) (hfc : cross c c = 0) (hfd : cross d d = 0)
    (hdist : ∀ i j, i ≠ j → Complex.normSq (firstRelative a b c d 1 1 1 1 i) ≠
      Complex.normSq (firstRelative a b c d 1 1 1 1 j))
    (hflat : cross (firstRelative a b c d 1 1 1 1) (firstRelative a b c d 1 1 1 1) = 0) :
        False := by
  have ha : a 0 ≠ 0 := by
    intro h
    have hz (i : Fin 3) : a i = 0 := by
      apply Complex.normSq_eq_zero.mp
      rw [hma, h]; simp
    apply hdist 0 1 (by decide)
    simp [firstRelative, hz, Complex.normSq_mul, Complex.normSq_conj, hmb, hmd]
  have hb : b 0 ≠ 0 := by
    intro h
    have hz (i : Fin 3) : b i = 0 := by
      apply Complex.normSq_eq_zero.mp
      rw [hmb, h]; simp
    apply hdist 0 1 (by decide)
    simp [firstRelative, hz, Complex.normSq_mul, Complex.normSq_conj, hma, hmc]
  have hc : c 0 ≠ 0 := by
    intro h
    have hz (i : Fin 3) : c i = 0 := by
      apply Complex.normSq_eq_zero.mp
      rw [hmc, h]; simp
    apply hdist 0 1 (by decide)
    simp [firstRelative, hz, Complex.normSq_mul, Complex.normSq_conj, hmb, hmd]
  have hd : d 0 ≠ 0 := by
    intro h
    have hz (i : Fin 3) : d i = 0 := by
      apply Complex.normSq_eq_zero.mp
      rw [hmd, h]; simp
    apply hdist 0 1 (by decide)
    simp [firstRelative, hz, Complex.normSq_mul, Complex.normSq_conj, hma, hmc]
  exact actual_constant_flat_relative_mass_obstruction w a b c d hw hcw hwim ha hb hc hd
    hma hmb hmc hmd hfa hfb hfc hfd hdist hflat

#print axioms actual_all_constant_flat_relative_mass_obstruction

end D5.S3.Quantum.FourierCircuit.Axial.KramersTwoChirpInterference
