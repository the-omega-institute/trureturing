/- GID: D5/S3/Geometry/ProbabilityTransport/FiniteRateDelayStability
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/FiniteRateDelayStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform joint recovery of finite rate laws and a common delay on the probability simplex. -/

module

public import D5.S3.Geometry.ProbabilityTransport.ThreeClockDelay
import all D5.S3.Geometry.ProbabilityTransport.ThreeClockDelay
import all D5.S3.Geometry.ProbabilityTransport.ThreeClockDecoder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two commands after each activation jump separate the two exponential amplitudes per rate. -/

set_option autoImplicit false

public section

namespace D5.S3.Geometry.ProbabilityTransport.FiniteRateDelayStability

open scoped Matrix Matrix.Norms.Operator

noncomputable section

variable {n : ℕ}

/-- First-prime mean of the rate law with a shared additive offset. -/
def finiteMean (rate p : Fin n → ℝ) (offset command : ℝ) : ℝ :=
  Real.log 2 / Real.sqrt 2 * ∑ j, p j *
    Real.sinh (max 0 ((command + offset) * rate j - Real.log 2))

/-- The time at which the rate's first-prime term turns on. -/
@[expose] def activation (rate : Fin n → ℝ) (j : Fin n) : ℝ := Real.log 2 / rate j

/-- Both commands lie after the indexed activation for every allowed offset. -/
@[expose] def pairedCommand (rate : Fin n → ℝ) (radius : ℝ) (index : Fin n × Fin 2) : ℝ :=
  activation rate index.1 + ((index.2.val : ℝ) + 2) * radius

private def amplitude (rate p : Fin n → ℝ) (offset : ℝ) (index : Fin n × Fin 2) : ℝ :=
  p index.1 * Real.exp (if index.2 = 0 then rate index.1 * offset else -(rate index.1 * offset))

private def coefficient (argument : ℝ) (k : Fin 2) : ℝ :=
  if k = 0 then Real.exp argument else -Real.exp (-argument)

private def liftedMatrix (rate : Fin n → ℝ) (radius : ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  fun i j => if j.1 ≤ i.1 then
    coefficient (pairedCommand rate radius i * rate j.1 - Real.log 2) j.2
  else 0

theorem log_positive : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem gain_positive : 0 < Real.log 2 / Real.sqrt 2 :=
  div_pos log_positive (Real.sqrt_pos.2 (by norm_num))

private theorem activation_strict {rate : Fin n → ℝ} (hpos : ∀ j, 0 < rate j)
    (horder : StrictAnti rate) : StrictMono (activation rate) := by
  intro i j hij
  unfold activation
  exact div_lt_div_of_pos_left log_positive (hpos _) (horder hij)

private theorem command_bounds {rate : Fin n → ℝ} {radius offset : ℝ}
    (hb : 0 < radius) (hx : |offset| ≤ radius) (i : Fin n × Fin 2) :
    activation rate i.1 < pairedCommand rate radius i + offset ∧
      pairedCommand rate radius i + offset ≤ activation rate i.1 + 4 * radius := by
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  rcases i with ⟨i, k⟩
  fin_cases k <;> dsimp [pairedCommand] <;> norm_num <;> constructor <;> linarith

private theorem row_model {rate p : Fin n → ℝ} {radius offset : ℝ}
    (hb : 0 < radius) (hx : |offset| ≤ radius)
    (hpos : ∀ j, 0 < rate j) (horder : StrictAnti rate)
    (hgap : ∀ i j, i < j → 4 * radius ≤ activation rate j - activation rate i)
    (i : Fin n × Fin 2) :
    (liftedMatrix rate radius *ᵥ amplitude rate p offset) i =
      (2 / (Real.log 2 / Real.sqrt 2)) * finiteMean rate p offset
        (pairedCommand rate radius i) := by
  have hr := command_bounds (rate := rate) hb hx i
  have hactiv := activation_strict hpos horder
  unfold finiteMean
  rw [← mul_assoc, show (2 / (Real.log 2 / Real.sqrt 2)) * (Real.log 2 / Real.sqrt 2) = 2 by
    field_simp [gain_positive.ne'], Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two]
  change (if j ≤ i.1 then _ else _) * _ + (if j ≤ i.1 then _ else _) * _ = _
  by_cases hj : j ≤ i.1
  · rw [ite_eq_left hj, ite_eq_left hj]
    have ht : activation rate j < pairedCommand rate radius i + offset :=
      (hactiv.monotone hj).trans_lt hr.1
    have ha : 0 ≤ (pairedCommand rate radius i + offset) * rate j - Real.log 2 :=
      (sub_pos.mpr ((div_lt_iff₀ (hpos j)).mp ht)).le
    rw [max_eq_right ha, Real.sinh_eq]
    have he : (pairedCommand rate radius i + offset) * rate j - Real.log 2 =
        pairedCommand rate radius i * rate j - Real.log 2 + rate j * offset := by ring
    rw [he, Real.exp_add, neg_add, Real.exp_add]
    simp only [coefficient, amplitude, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false]
    ring
  · rw [ite_eq_right hj, ite_eq_right hj]
    have hg := hgap i.1 j (lt_of_not_ge hj)
    have ht : pairedCommand rate radius i + offset ≤ activation rate j :=
      hr.2.trans (by linarith)
    have ha : (pairedCommand rate radius i + offset) * rate j - Real.log 2 ≤ 0 :=
      sub_nonpos.mpr ((le_div_iff₀ (hpos j)).mp ht)
    simp [max_eq_left ha]

private def blockIndexEquiv (j : Fin n) : Fin 2 ≃ { i : Fin n × Fin 2 // i.1 = j } where
  toFun k := ⟨(j, k), rfl⟩
  invFun i := i.1.2
  left_inv _ := rfl
  right_inv i := by rcases i with ⟨⟨j', k⟩, h⟩; cases h; rfl

private theorem liftedMatrix_det_ne_zero {rate : Fin n → ℝ} {radius : ℝ}
    (hb : 0 < radius) (hpos : ∀ j, 0 < rate j) : (liftedMatrix rate radius).det ≠ 0 := by
  let M := liftedMatrix rate radius
  have htri : M.BlockTriangular (fun i : Fin n × Fin 2 => OrderDual.toDual i.1) := by
    intro i j hij
    exact ite_eq_right (not_le.mpr hij)
  change M.det ≠ 0
  rw [htri.det_fintype]
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  let j : Fin n := OrderDual.ofDual k
  change (M.toSquareBlock Prod.fst j).det ≠ 0
  rw [← Matrix.det_reindex_self (blockIndexEquiv j).symm, Matrix.det_fin_two]
  let a := pairedCommand rate radius (j, 0) * rate j - Real.log 2
  let b := pairedCommand rate radius (j, 1) * rate j - Real.log 2
  have hab : a < b := by
    apply sub_lt_sub_right (mul_lt_mul_of_pos_right _ (hpos j)) _
    norm_num [pairedCommand]
    linarith
  simp only [Matrix.reindex_apply, Matrix.toSquareBlock_def, Equiv.symm_symm,
    Matrix.submatrix_apply, blockIndexEquiv, Equiv.coe_fn_mk, M,
    Matrix.of_apply, liftedMatrix, le_refl, ite_true, coefficient,
    show (1 : Fin 2) ≠ 0 by decide, ite_false]
  change Real.exp a * (-Real.exp (-b)) - (-Real.exp (-a)) * Real.exp b ≠ 0
  have e : Real.exp a * (-Real.exp (-b)) - (-Real.exp (-a)) * Real.exp b =
      Real.exp (b - a) - Real.exp (a - b) := by
    rw [sub_eq_add_neg b a, sub_eq_add_neg a b, Real.exp_add, Real.exp_add]
    ring
  rw [e]
  exact (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))).ne'

private theorem amplitude_error {rate p q : Fin n → ℝ} {radius x y η : ℝ}
    (hb : 0 < radius) (hx : |x| ≤ radius) (hy : |y| ≤ radius)
    (hpos : ∀ j, 0 < rate j) (horder : StrictAnti rate)
    (hgap : ∀ i j, i < j → 4 * radius ≤ activation rate j - activation rate i)
    (hη : 0 ≤ η)
    (hread : ∀ i, |finiteMean rate p x (pairedCommand rate radius i) -
      finiteMean rate q y (pairedCommand rate radius i)| ≤ η) :
    ‖amplitude rate p x - amplitude rate q y‖ ≤
      ‖(liftedMatrix rate radius)⁻¹‖ * ((2 / (Real.log 2 / Real.sqrt 2)) * η) := by
  let A := liftedMatrix rate radius
  let d := amplitude rate p x - amplitude rate q y
  let scale := 2 / (Real.log 2 / Real.sqrt 2)
  have hs : 0 ≤ scale := div_nonneg (by norm_num) gain_positive.le
  have hvec : ‖A *ᵥ d‖ ≤ scale * η := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hs hη)]
    intro i
    dsimp only [d, A]
    rw [Matrix.mulVec_sub, Pi.sub_apply, Real.norm_eq_abs,
      row_model hb hx hpos horder hgap i, row_model hb hy hpos horder hgap i,
      ← mul_sub, abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (hread i) hs
  have hleft : A⁻¹ *ᵥ (A *ᵥ d) = d := by
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (liftedMatrix_det_ne_zero hb hpos)),
      Matrix.one_mulVec]
  change ‖d‖ ≤ ‖A⁻¹‖ * (scale * η)
  rw [← hleft]
  exact (Matrix.linfty_opNorm_mulVec A⁻¹ (A *ᵥ d)).trans
    (mul_le_mul_of_nonneg_left hvec (norm_nonneg _))

private theorem exp_difference_bounds {bound u v : ℝ} (hu : |u| ≤ bound) (hv : |v| ≤ bound) :
    Real.exp (-bound) * |u - v| ≤ |Real.exp u - Real.exp v| ∧
    |Real.exp u - Real.exp v| ≤ Real.exp bound * |u - v| := by
  have ordered (a b : ℝ) (ha : -bound ≤ a) (hb : b ≤ bound) (hab : a ≤ b) :
      Real.exp (-bound) * (b - a) ≤ Real.exp b - Real.exp a ∧
      Real.exp b - Real.exp a ≤ Real.exp bound * (b - a) := by
    constructor
    · calc
        _ ≤ Real.exp a * (b - a) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (sub_nonneg.mpr hab)
        _ ≤ Real.exp a * (Real.exp (b - a) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (b - a)]) (Real.exp_nonneg _)
        _ = _ := by rw [mul_sub, ← Real.exp_add, show a + (b - a) = b by ring, mul_one]
    · calc
        _ = Real.exp b * (1 - Real.exp (a - b)) := by
          rw [mul_sub, ← Real.exp_add, show b + (a - b) = a by ring, mul_one]
        _ ≤ Real.exp b * (b - a) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a - b)]) (Real.exp_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (sub_nonneg.mpr hab)
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm u v, abs_sub_comm (Real.exp u) (Real.exp v),
      abs_of_nonneg (sub_nonneg.mpr huv), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv))]
    exact ordered u v (abs_le.mp hu).1 (abs_le.mp hv).2 huv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu))]
    exact ordered v u (abs_le.mp hv).1 (abs_le.mp hu).2 hvu

private theorem exists_large_mass [NeZero n] {p : Fin n → ℝ} (hp1 : ∑ i, p i = 1) :
    ∃ i, 1 / (n : ℝ) ≤ p i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  have hsum : 1 ≤ (n : ℝ) * p i := by
    simpa [hp1] using (Finset.sum_le_sum (fun j hj => hi j hj) :
      (∑ j : Fin n, p j) ≤ ∑ _ : Fin n, p i)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact ⟨i, (div_le_iff₀ hn).2 (by linarith)⟩

private theorem offset_from_amplitudes [NeZero n] {rate p q : Fin n → ℝ}
    {radius rateMin rateMax x y error : ℝ}
    (hmin : 0 < rateMin)
    (hlo : ∀ i, rateMin ≤ rate i) (hhi : ∀ i, rate i ≤ rateMax)
    (hp1 : ∑ i, p i = 1) (hx : |x| ≤ radius) (hy : |y| ≤ radius)
    (he : ‖amplitude rate p x - amplitude rate q y‖ ≤ error) :
    |x - y| ≤ (1 + Real.exp (2 * rateMax * radius)) /
      ((1 / (n : ℝ)) * Real.exp (-(rateMax * radius)) *
        (Real.exp (-(2 * rateMax * radius)) * (2 * rateMin))) * error := by
  obtain ⟨i, hmass⟩ := exists_large_mass hp1
  let r := rate i
  let d := amplitude rate p x - amplitude rate q y
  let R := rateMax * radius
  have hr : 0 < r := hmin.trans_le (hlo i)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hδ : 0 ≤ error := (norm_nonneg _).trans he
  have hnorm (k : Fin 2) : |d (i, k)| ≤ error := by
    have h := (norm_le_pi_norm d (i, k)).trans he
    simpa only [Real.norm_eq_abs] using h
  have hsmall (z : ℝ) (hz : |z| ≤ radius) : |r * z| ≤ R := by
    rw [abs_mul, abs_of_pos hr]
    calc
      r * |z| ≤ rateMax * radius := mul_le_mul (hhi i) hz (abs_nonneg _) (hr.le.trans (hhi i))
      _ = R := rfl
  have hsmall' (z : ℝ) (hz : |z| ≤ radius) : |2 * r * z| ≤ 2 * R := by
    rw [show 2 * r * z = 2 * (r * z) by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hsmall z hz) (by norm_num)
  have hxExp : Real.exp (-R) ≤ Real.exp (-(r * x)) := by
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp (hsmall x hx)).2]
  have hyExp : Real.exp (2 * r * y) ≤ Real.exp (2 * R) :=
    Real.exp_le_exp.mpr (abs_le.mp (hsmall' y hy)).2
  have hdExp := (exp_difference_bounds (hsmall' x hx) (hsmall' y hy)).1
  rw [show 2 * r * x - 2 * r * y = (2 * r) * (x - y) by ring, abs_mul,
    abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hr)] at hdExp
  have hdExp' : (Real.exp (-(2 * R)) * (2 * rateMin)) * |x - y| ≤
      |Real.exp (2 * r * x) - Real.exp (2 * r * y)| := by
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hlo i) (by norm_num : (0 : ℝ) ≤ 2))
      (Real.exp_nonneg (-(2 * R)))
    rw [← mul_assoc] at hdExp
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg (x - y))).trans hdExp
  have hprod : d (i, 0) - Real.exp (2 * r * y) * d (i, 1) =
      p i * Real.exp (-(r * x)) * (Real.exp (2 * r * x) - Real.exp (2 * r * y)) := by
    simp only [d, Pi.sub_apply, amplitude, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    change p i * Real.exp (r * x) - q i * Real.exp (r * y) -
      Real.exp (2 * r * y) * (p i * Real.exp (-(r * x)) - q i * Real.exp (-(r * y))) = _
    have he₁ : Real.exp (r * x) = Real.exp (-(r * x)) * Real.exp (2 * r * x) := by
      rw [← Real.exp_add, show -(r * x) + 2 * r * x = r * x by ring]
    have he₂ : Real.exp (r * y) = Real.exp (-(r * y)) * Real.exp (2 * r * y) := by
      rw [← Real.exp_add, show -(r * y) + 2 * r * y = r * y by ring]
    rw [he₁, he₂]
    ring
  have htop : |d (i, 0) - Real.exp (2 * r * y) * d (i, 1)| ≤
      (1 + Real.exp (2 * R)) * error := calc
    _ ≤ |d (i, 0)| + |Real.exp (2 * r * y) * d (i, 1)| := abs_sub _ _
    _ ≤ error + Real.exp (2 * R) * error := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact add_le_add (hnorm 0) (mul_le_mul hyExp (hnorm 1) (abs_nonneg _) (Real.exp_nonneg _))
    _ = _ := by ring
  have hmass' : 0 ≤ p i := (div_nonneg (by norm_num) hn.le).trans hmass
  rw [hprod, abs_mul, abs_mul, abs_of_nonneg hmass', abs_of_pos (Real.exp_pos _)] at htop
  let lower := (1 / (n : ℝ)) * Real.exp (-R) * (Real.exp (-(2 * R)) * (2 * rateMin))
  have hlower : 0 < lower :=
    mul_pos (mul_pos (div_pos (by norm_num) hn) (Real.exp_pos _))
      (mul_pos (Real.exp_pos _) (mul_pos (by norm_num) hmin))
  have hbottom : lower * |x - y| ≤
      p i * Real.exp (-(r * x)) * |Real.exp (2 * r * x) - Real.exp (2 * r * y)| := by
    dsimp only [lower]
    rw [mul_assoc ((1 / (n : ℝ)) * Real.exp (-R))]
    exact mul_le_mul (mul_le_mul hmass hxExp (Real.exp_nonneg _) hmass') hdExp'
      (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (by norm_num) hmin.le)) (abs_nonneg _))
      (mul_nonneg hmass' (Real.exp_nonneg _))
  have hh := hbottom.trans htop
  calc
    |x - y| ≤ (1 + Real.exp (2 * R)) / lower * error := by
      rwa [div_mul_eq_mul_div, le_div_iff₀ hlower, mul_comm |x - y| lower]
    _ = _ := by simp only [R, lower, mul_assoc]

private theorem table_from_amplitudes {rate p q : Fin n → ℝ} {radius rateMax x y error : ℝ}
    (hpos : ∀ i, 0 < rate i) (hhi : ∀ i, rate i ≤ rateMax)
    (hx : |x| ≤ radius) (hy : |y| ≤ radius)
    (he : ‖amplitude rate p x - amplitude rate q y‖ ≤ error) (i : Fin n) :
    |p i - q i| ≤ (1 + Real.exp (2 * (rateMax * radius))) *
      Real.exp (rateMax * radius) * error := by
  let u := rate i * x
  let v := rate i * y
  let R := rateMax * radius
  let d := amplitude rate p x - amplitude rate q y
  have hr := hpos i
  have hsmall (z : ℝ) (hz : |z| ≤ radius) : |rate i * z| ≤ R := by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_mul (hhi i) hz (abs_nonneg _) (hr.le.trans (hhi i))
  have hu := abs_le.mp (hsmall x hx)
  have hv := abs_le.mp (hsmall y hy)
  have hnorm (k : Fin 2) : |d (i, k)| ≤ error := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm d (i, k)).trans he
  have hidentity : (p i - q i) * (Real.exp u + Real.exp v) =
      d (i, 0) + Real.exp (u + v) * d (i, 1) := by
    simp only [d, Pi.sub_apply, amplitude, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    change _ = p i * Real.exp u - q i * Real.exp v +
      Real.exp (u + v) * (p i * Real.exp (-u) - q i * Real.exp (-v))
    have h₁ : Real.exp (u + v) * Real.exp (-u) = Real.exp v := by
      rw [← Real.exp_add, show u + v + -u = v by ring]
    have h₂ : Real.exp (u + v) * Real.exp (-v) = Real.exp u := by
      rw [← Real.exp_add, show u + v + -v = u by ring]
    rw [mul_sub, mul_left_comm _ (p i), mul_left_comm _ (q i), h₁, h₂]
    ring
  have hscale : Real.exp (u + v) ≤ Real.exp (2 * R) :=
    Real.exp_le_exp.mpr (by linarith [hu.2, hv.2])
  have hfloor : Real.exp (-R) ≤ Real.exp u + Real.exp v :=
    (Real.exp_le_exp.mpr hu.1).trans (le_add_of_nonneg_right (Real.exp_nonneg _))
  have hbound : |(p i - q i) * (Real.exp u + Real.exp v)| ≤
      (1 + Real.exp (2 * R)) * error := calc
    _ ≤ |d (i, 0)| + |Real.exp (u + v) * d (i, 1)| := hidentity ▸ abs_add_le _ _
    _ ≤ error + Real.exp (2 * R) * error := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact add_le_add (hnorm 0) (mul_le_mul hscale (hnorm 1) (abs_nonneg _) (Real.exp_nonneg _))
    _ = _ := by ring
  rw [abs_mul, abs_of_nonneg (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))] at hbound
  have hscaled := (mul_le_mul_of_nonneg_left hfloor (abs_nonneg (p i - q i))).trans hbound
  calc
    |p i - q i| = (|p i - q i| * Real.exp (-R)) * Real.exp R := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ ((1 + Real.exp (2 * R)) * error) * Real.exp R :=
      mul_le_mul_of_nonneg_right hscaled (Real.exp_nonneg _)
    _ = _ := by ring

/-- Two specified commands per activation interval give joint uniform stability for normalized tables. -/
theorem uniform_stability_of_gap (rate : Fin n → ℝ) (radius : ℝ)
    (hb : 0 < radius) (hpos : ∀ j, 0 < rate j)
    (hgap : ∀ i j, i < j → 4 * radius ≤ activation rate j - activation rate i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p q : Fin n → ℝ) (x y η : ℝ),
      (∑ i, p i) = 1 → |x| ≤ radius → |y| ≤ radius →
      (∀ i, |finiteMean rate p x (pairedCommand rate radius i) -
        finiteMean rate q y (pairedCommand rate radius i)| ≤ η) →
      |x - y| ≤ C * η ∧ ∀ i, |p i - q i| ≤ C * η := by
  by_cases hn0 : n = 0
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    intro p q x y η hp1
    simp at hp1
  let _ : NeZero n := ⟨hn0⟩
  have horder : StrictAnti rate := by
    intro i j hij
    by_contra! h
    have hle : activation rate j ≤ activation rate i :=
      div_le_div_of_nonneg_left log_positive.le (hpos i) h
    linarith [hgap i j hij]
  obtain ⟨imin, _, hlo⟩ := Finset.exists_min_image Finset.univ rate Finset.univ_nonempty
  obtain ⟨imax, _, hhi⟩ := Finset.exists_max_image Finset.univ rate Finset.univ_nonempty
  let m := rate imin
  let M := rate imax
  let R := M * radius
  let k := ‖(liftedMatrix rate radius)⁻¹‖ * (2 / (Real.log 2 / Real.sqrt 2))
  let Cx := (1 + Real.exp (2 * M * radius)) /
    ((1 / (n : ℝ)) * Real.exp (-R) * (Real.exp (-(2 * M * radius)) * (2 * m)))
  let Ct := (1 + Real.exp (2 * R)) * Real.exp R
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hk : 0 ≤ k := mul_nonneg (norm_nonneg _) (div_nonneg (by norm_num) gain_positive.le)
  have hm : 0 < m := hpos imin
  have hM : 0 < M := hpos imax
  have hCx : 0 ≤ Cx := by
    dsimp only [Cx]
    positivity
  have hCt : 0 ≤ Ct := by
    dsimp only [Ct]
    positivity
  refine ⟨(1 + Cx + Ct) * (1 + k), mul_pos (by linarith) (by linarith), ?_⟩
  intro p q x y η hp1 hx hy hread
  have hη : 0 ≤ η := (abs_nonneg _).trans (hread (0, 0))
  have he : ‖amplitude rate p x - amplitude rate q y‖ ≤ k * η := by
    have h := amplitude_error hb hx hy hpos horder hgap hη hread
    simpa only [k, mul_assoc] using h
  have hdx : |x - y| ≤ Cx * (k * η) :=
    offset_from_amplitudes (hpos imin) (fun i => hlo i (Finset.mem_univ _))
      (fun i => hhi i (Finset.mem_univ _)) hp1 hx hy he
  have hCx' : Cx ≤ 1 + Cx + Ct := by linarith
  have hCt' : Ct ≤ 1 + Cx + Ct := by linarith
  have ht : 0 ≤ 1 + Cx + Ct := by linarith
  have hbound (c : ℝ) (hc : c ≤ 1 + Cx + Ct) :
      c * (k * η) ≤ ((1 + Cx + Ct) * (1 + k)) * η := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hc (by linarith) hk ht) hη
  refine ⟨hdx.trans (hbound Cx hCx'), fun i => ?_⟩
  have hi := table_from_amplitudes hpos (fun j => hhi j (Finset.mem_univ _)) hx hy he i
  exact hi.trans (hbound Ct hCt')

/-- A common positive offset radius exists for any finite strictly ordered positive rates. -/
theorem exists_uniform_stable_schedule (rate : Fin n → ℝ)
    (hpos : ∀ i, 0 < rate i) (horder : StrictAnti rate) :
    ∃ radius : ℝ, 0 < radius ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (p q : Fin n → ℝ) (x y η : ℝ),
      (∑ i, p i) = 1 → |x| ≤ radius → |y| ≤ radius →
      (∀ i, |finiteMean rate p x (pairedCommand rate radius i) -
        finiteMean rate q y (pairedCommand rate radius i)| ≤ η) →
      |x - y| ≤ C * η ∧ ∀ i, |p i - q i| ≤ C * η := by
  classical
  let G := insert (1 : ℝ) (((Finset.univ : Finset (Fin n × Fin n)).filter
     fun pair => pair.1 < pair.2).image (fun pair => activation rate pair.2 - activation rate pair.1))
  have hG : G.Nonempty := Finset.insert_nonempty _ _
  let b := G.min' hG
  have hb : 0 < b := by
    have hmin : b ∈ G := Finset.min'_mem G hG
    rcases Finset.mem_insert.mp hmin with h | h
    · rw [h]; norm_num
    · obtain ⟨⟨i, j⟩, hp, heq⟩ := Finset.mem_image.mp h
      rw [← heq]
      exact sub_pos.mpr (activation_strict hpos horder (Finset.mem_filter.mp hp).2)
  have hgap (i j : Fin n) (hij : i < j) :
      4 * (b / 5) ≤ activation rate j - activation rate i := by
    have hm : activation rate j - activation rate i ∈ G :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)
    linarith [Finset.min'_le _ _ hm]
  have hrad : 0 < b / 5 := by linarith
  exact ⟨b / 5, hrad, uniform_stability_of_gap rate (b / 5) hrad hpos hgap⟩

open ThreeClockDecoder (cellRate cellRateNumerator digit)
open ThreeClockDelay (mean offsetBound)

private theorem numeral_eq {i j : Fin 64} (h : ∀ a : Fin 3, digit a i = digit a j) :
    i = j := by
  have h0 := congrArg Fin.val (h 0)
  have h1 := congrArg Fin.val (h 1)
  have h2 := congrArg Fin.val (h 2)
  change i.val / 16 % 4 = j.val / 16 % 4 at h0
  change i.val / 4 % 4 = j.val / 4 % 4 at h1
  change i.val / 1 % 4 = j.val / 1 % 4 at h2
  simp only [Nat.div_one] at h2
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  omega

private theorem numerator_injective : Function.Injective cellRateNumerator := by
  intro i j h
  let values : Fin 4 → ℤ := ![-6, -1, 1, 6]
  let low (k : Fin 4) : ℤ := (k.val : ℤ) % 2
  let high (k : Fin 4) : ℤ := (k.val : ℤ) / 2
  have value_eq (k : Fin 4) : values k = -6 + 5 * low k + 7 * high k := by
    fin_cases k <;> rfl
  let dl (a : Fin 3) := low (digit a i) - low (digit a j)
  let dh (a : Fin 3) := high (digit a i) - high (digit a j)
  have hb (a : Fin 3) : -1 ≤ dl a ∧ dl a ≤ 1 ∧ -1 ≤ dh a ∧ dh a ≤ 1 := by
    have hi := (digit a i).isLt
    have hj := (digit a j).isLt
    dsimp only [dl, dh, low, high]
    omega
  let a := dl 0 + 2 * dl 1
  let b := dh 0 + 2 * dh 1
  have ha : -3 ≤ a ∧ a ≤ 3 := by
    have h₀ := hb 0
    have h₁ := hb 1
    dsimp only [a]
    omega
  have hbb : -3 ≤ b ∧ b ≤ 3 := by
    have h₀ := hb 0
    have h₁ := hb 1
    dsimp only [b]
    omega
  have heq : 10 * a + 14 * b + 65 * dl 2 + 91 * dh 2 = 0 := by
    change 14592 + 2 * values (digit 0 i) + 4 * values (digit 1 i) + 13 * values (digit 2 i) =
      14592 + 2 * values (digit 0 j) + 4 * values (digit 1 j) + 13 * values (digit 2 j) at h
    simp only [value_eq] at h
    dsimp only [a, b, dl, dh]
    linarith
  -- Parity and the bounded two-bit coordinates rule out a cancellation.
  have hlast : dl 2 = 0 ∧ dh 2 = 0 := by
    have h₂ := hb 2
    omega
  have hfirst : dl 0 = 0 ∧ dl 1 = 0 ∧ dh 0 = 0 ∧ dh 1 = 0 := by
    have hab : a = 0 ∧ b = 0 := by omega
    have h₀ := hb 0
    have h₁ := hb 1
    dsimp only [a, b] at hab
    omega
  apply numeral_eq
  intro k
  have hd : dl k = 0 ∧ dh k = 0 := by
    fin_cases k
    · exact ⟨hfirst.1, hfirst.2.2.1⟩
    · exact ⟨hfirst.2.1, hfirst.2.2.2⟩
    · exact hlast
  apply Fin.ext
  dsimp only [dl, dh, low, high] at hd
  omega

private def rateNumerals : Finset ℤᵒᵈ :=
  Finset.univ.image (OrderDual.toDual ∘ cellRateNumerator)

private theorem rateNumerals_card : rateNumerals.card = 64 := by
  rw [rateNumerals, Finset.card_image_of_injective _ (OrderDual.toDual.injective.comp numerator_injective)]
  simp

private def cellNumeralEquiv : Fin 64 ≃ rateNumerals :=
  Equiv.ofBijective
    (fun i => ⟨OrderDual.toDual (cellRateNumerator i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => numerator_injective (congrArg Subtype.val h), by
      rintro ⟨v, hv⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
      exact ⟨i, Subtype.ext hi⟩⟩

private def descendingOrder : Fin 64 ≃ Fin 64 :=
  (rateNumerals.orderIsoOfFin rateNumerals_card).toEquiv.trans cellNumeralEquiv.symm

private def sortedRate (i : Fin 64) : ℝ := (cellRate (descendingOrder i) : ℝ)

private theorem sorted_rate_gap (i j : Fin 64) (h : i < j) :
    sortedRate j + (1 / 19456 : ℝ) ≤ sortedRate i := by
  have he (k : Fin 64) : cellNumeralEquiv (descendingOrder k) =
      rateNumerals.orderIsoOfFin rateNumerals_card k := cellNumeralEquiv.apply_symm_apply _
  have hi := (rateNumerals.orderIsoOfFin rateNumerals_card).strictMono h
  rw [← he i, ← he j] at hi
  change cellRateNumerator (descendingOrder j) < cellRateNumerator (descendingOrder i) at hi
  have hgap : cellRateNumerator (descendingOrder j) + 1 ≤ cellRateNumerator (descendingOrder i) :=
    Int.add_one_le_iff.mpr hi
  have hcast : (cellRateNumerator (descendingOrder j) : ℝ) + 1 ≤
      (cellRateNumerator (descendingOrder i) : ℝ) := by exact_mod_cast hgap
  simp only [sortedRate, cellRate, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
  linarith

private theorem sorted_rate_positive (i : Fin 64) : 0 < sortedRate i :=
  ThreeClockDelay.rate_positive (descendingOrder i)

private theorem sorted_activation_gap (i j : Fin 64) (hij : i < j) :
    4 * offsetBound < activation sortedRate j - activation sortedRate i := by
  have hi := sorted_rate_positive i
  have hj := sorted_rate_positive j
  have hi1 : sortedRate i ≤ 1 := (ThreeClockDelay.rate_bounds _).2
  have hj1 : sortedRate j ≤ 1 := (ThreeClockDelay.rate_bounds _).2
  have hprod : sortedRate j * sortedRate i ≤ 1 :=
    (mul_le_of_le_one_left hi.le hj1).trans hi1
  have hgap : (1 / 19456 : ℝ) ≤ sortedRate i - sortedRate j := by
    linarith [sorted_rate_gap i j hij]
  have hL : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  unfold activation
  rw [div_sub_div _ _ hj.ne' hi.ne']
  apply (lt_div_iff₀ (mul_pos hj hi)).2
  calc
    _ ≤ 4 * offsetBound := mul_le_of_le_one_right (by norm_num [offsetBound]) hprod
    _ < 1 / 2 * (1 / 19456) := by norm_num [offsetBound]
    _ ≤ Real.log 2 * (sortedRate i - sortedRate j) :=
      mul_le_mul hL hgap (by norm_num) log_positive.le
    _ = _ := by ring

/-- Two commands follow each jump of the existing three-clock rate law. -/
def threeClockCommand (i : Fin 64 × Fin 2) : ℝ :=
  pairedCommand sortedRate offsetBound i

private theorem sorted_mean (p : Fin 64 → ℝ) (x t : ℝ) :
    finiteMean sortedRate (p ∘ descendingOrder) x t = mean p x t := by
  unfold finiteMean mean ThreeClockDelay.responseRow
  simp only [dotProduct]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  apply Fintype.sum_equiv descendingOrder
  intro i
  simp only [Function.comp_apply, sortedRate, mul_comm (p (descendingOrder i))]

/-- The 128 commands give uniform joint stability for three-clock tables with any support. -/
theorem three_clock_uniform_stability :
    ∃ C : ℝ, 0 < C ∧ ∀ (p q : Fin 64 → ℝ) (x y η : ℝ),
      (∑ i, p i) = 1 → |x| ≤ offsetBound → |y| ≤ offsetBound →
      (∀ i, |mean p x (threeClockCommand i) - mean q y (threeClockCommand i)| ≤ η) →
      |x - y| ≤ C * η ∧ ∀ i, |p i - q i| ≤ C * η := by
  obtain ⟨C, hC, hstable⟩ := uniform_stability_of_gap sortedRate offsetBound
    (by norm_num [offsetBound]) sorted_rate_positive (fun i j h => (sorted_activation_gap i j h).le)
  refine ⟨C, hC, ?_⟩
  intro p q x y η hp1 hx hy hread
  have hp1' : ∑ i, (p ∘ descendingOrder) i = 1 :=
    (descendingOrder.sum_comp p).trans hp1
  have h := hstable (p ∘ descendingOrder) (q ∘ descendingOrder) x y η
    hp1' hx hy (fun i => by
      rw [sorted_mean, sorted_mean]
      exact hread i)
  refine ⟨h.1, ?_⟩
  intro i
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h.2 (descendingOrder.symm i)

end

end D5.S3.Geometry.ProbabilityTransport.FiniteRateDelayStability
