/- GID: D5/S3/Fourier/JointCircleRange
   generality: G
   mirror-B: D5/B/S3/Fourier/JointCircleRange
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Weighted Fourier range and minimum transfer energy for joint circle coboundaries. -/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

/-! Actual normalized circle functions, translations, and joint Fourier rows. -/

compile_only_with_mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory AddCircle
open scoped BigOperators ComplexConjugate

namespace D5.S3.Fourier.JointCircleRange

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The complex square-integrable space for probability Haar measure on the unit circle. -/
abbrev H := Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))

/-- Actual negative translation, defined on almost-everywhere equivalence classes. -/
def translate (t : ℝ) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : AddCircle (1 : ℝ) => x - (t : AddCircle (1 : ℝ)))
    (measurePreserving_sub_right AddCircle.haarAddCircle _)

/-- The normalized integral Fourier coefficient. -/
def coeff (f : H) (n : ℤ) : ℂ :=
  (_root_.fourierBasis (T := (1 : ℝ))).repr f n

/-- The negative-translation defect of one Fourier character. -/
def symbol (t : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * n * t) - 1

variable {J : Type*} [Fintype J]

/-- One joint operator acting on a family of actual circle functions. -/
def joint (theta : J → ℝ) (f : J → H) : H := ∑ j, (translate (theta j) (f j) - f j)

/-- Total squared transfer norm. -/
def energy (f : J → H) : ℝ := ∑ j, ‖f j‖ ^ 2

/-- Squared length of a Fourier row, including the zero row. -/
def divisor (theta : J → ℝ) (n : ℤ) : ℝ := ∑ j, ‖symbol (theta j) n‖ ^ 2

private theorem coeff_integral (f : H) (n : ℤ) : coeff f n = fourierCoeff f n :=
  fourierBasis_repr f n

private theorem translate_ae (t : ℝ) (f : H) :
    translate t f =ᵐ[haarAddCircle] fun x => f (x - (t : AddCircle (1 : ℝ))) :=
  Lp.coeFn_compMeasurePreserving f _

private theorem coeff_translate (t : ℝ) (f : H) (n : ℤ) :
    coeff (translate t f) n = (symbol t n + 1) * coeff f n := by
  rw [coeff_integral, coeff_integral]
  have hchar (k : ℤ) (x y : AddCircle (1 : ℝ)) :
      fourier k (x + y) = fourier k x * fourier k y := by
    simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
  have hx (x : AddCircle (1 : ℝ)) :
      fourier (-n) x = fourier (-n) (x - (t : AddCircle (1 : ℝ))) *
        fourier (-n) (t : AddCircle (1 : ℝ)) := by
    rw [← hchar, sub_add_cancel]
  have hc : fourier (-n) (t : AddCircle (1 : ℝ)) = symbol t n + 1 := by
    rw [fourier_coe_apply]
    simp only [symbol, sub_add_cancel, Complex.ofReal_one, div_one, Int.cast_neg]
    congr 1
    ring
  unfold fourierCoeff
  rw [integral_congr_ae ((translate_ae t f).mono (fun x h => by
    simp only [smul_eq_mul]; rw [h]))]
  calc
    (∫ x : AddCircle (1 : ℝ), fourier (-n) x * f (x - (t : AddCircle (1 : ℝ)))
        ∂haarAddCircle) =
      ∫ x : AddCircle (1 : ℝ), fourier (-n) (t : AddCircle (1 : ℝ)) *
        (fourier (-n) (x - (t : AddCircle (1 : ℝ))) *
          f (x - (t : AddCircle (1 : ℝ)))) ∂haarAddCircle := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by dsimp only; rw [hx x]; ring)
    _ = ∫ x : AddCircle (1 : ℝ), fourier (-n) (t : AddCircle (1 : ℝ)) *
        (fourier (-n) x * f x) ∂haarAddCircle :=
      integral_sub_right_eq_self (μ := haarAddCircle)
        (fun x : AddCircle (1 : ℝ) => fourier (-n) (t : AddCircle (1 : ℝ)) *
          (fourier (-n) x * f x)) (t : AddCircle (1 : ℝ))
    _ = (symbol t n + 1) *
        ∫ x : AddCircle (1 : ℝ), fourier (-n) x • f x ∂haarAddCircle := by
      rw [integral_const_mul, hc]
      simp only [smul_eq_mul]

private theorem coeff_joint (theta : J → ℝ) (f : J → H) (n : ℤ) :
    coeff (joint theta f) n = ∑ j, symbol (theta j) n * coeff (f j) n := by
  classical
  simp only [joint, coeff, map_sum, map_sub, lp.coeFn_sum, lp.coeFn_sub,
    Finset.sum_apply, Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro j _
  change coeff (translate (theta j) (f j)) n - coeff (f j) n = _
  rw [coeff_translate]
  simp only [coeff]
  ring

private theorem coeff_hasSum (f : H) :
    HasSum (fun n : ℤ => ‖coeff f n‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [coeff, ENNReal.toReal_ofNat, Real.rpow_two,
    LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal)
      ((_root_.fourierBasis (T := (1 : ℝ))).repr f)

private theorem coeff_ext {f g : H} (h : ∀ n, coeff f n = coeff g n) : f = g :=
  (_root_.fourierBasis (T := (1 : ℝ))).repr.injective (lp.ext (funext h))

private def rowSize (a : J → ℂ) : ℝ := ∑ j, ‖a j‖ ^ 2

private def rowInverse (a : J → ℂ) (z : ℂ) (j : J) : ℂ :=
  conj (a j) * z / (rowSize a : ℂ)

private theorem rowSize_nonneg (a : J → ℂ) : 0 ≤ rowSize a :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem rowSize_zero (a : J → ℂ) (hs : rowSize a = 0) (j : J) : a j = 0 := by
  have hj : ‖a j‖ ^ 2 ≤ rowSize a :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖a i‖) (Finset.mem_univ j)
  rw [hs] at hj
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hj (sq_nonneg _)))

private theorem rowInverse_solves (a : J → ℂ) (z : ℂ)
    (hz : rowSize a = 0 → z = 0) : ∑ j, a j * rowInverse a z j = z := by
  by_cases hs : rowSize a = 0
  · simp [rowInverse, hs, hz hs]
  · have hc : (rowSize a : ℂ) ≠ 0 := by exact_mod_cast hs
    have hsum : ∑ j, a j * conj (a j) = (rowSize a : ℂ) := by
      simp only [rowSize, RCLike.mul_conj, Complex.ofReal_sum, Complex.ofReal_pow]
      rfl
    calc
      ∑ j, a j * rowInverse a z j = (∑ j, a j * conj (a j)) * z / (rowSize a : ℂ) := by
        simp only [rowInverse, mul_div_assoc, ← mul_assoc,
          ← Finset.sum_mul]
      _ = z := by rw [hsum]; field_simp

private theorem rowInverse_energy (a : J → ℂ) (z : ℂ) :
    ∑ j, ‖rowInverse a z j‖ ^ 2 = ‖z‖ ^ 2 / rowSize a := by
  by_cases hs : rowSize a = 0
  · simp [rowInverse, hs]
  · have hn := rowSize_nonneg a
    calc
      ∑ j, ‖rowInverse a z j‖ ^ 2 =
          (∑ j, ‖a j‖ ^ 2) * ‖z‖ ^ 2 / rowSize a ^ 2 := by
        simp only [rowInverse, norm_div, norm_mul, RCLike.norm_conj, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hn, div_pow, mul_pow,
          ← Finset.sum_div, ← Finset.sum_mul]
      _ = ‖z‖ ^ 2 / rowSize a := by
        change rowSize a * _ / _ = _
        field_simp

private theorem row_pythagoras (a x : J → ℂ) (z : ℂ)
    (hx : ∑ j, a j * x j = z) (hz : rowSize a = 0 → z = 0) :
    ∑ j, ‖x j‖ ^ 2 = ‖z‖ ^ 2 / rowSize a +
      ∑ j, ‖x j - rowInverse a z j‖ ^ 2 := by
  let v : EuclideanSpace ℂ J := WithLp.toLp 2 x
  let r : EuclideanSpace ℂ J := WithLp.toLp 2 (rowInverse a z)
  have hsum : ∑ j, a j * (x j - rowInverse a z j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hx, rowInverse_solves a z hz, sub_self]
  have ho : inner ℂ r (v - r) = 0 := by
    calc
      inner ℂ r (v - r) = (conj z / (rowSize a : ℂ)) *
          (∑ j, a j * (x j - rowInverse a z j)) := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [RCLike.inner_apply', r, v, PiLp.sub_apply]
        change conj (rowInverse a z j) * (x j - rowInverse a z j) = _
        dsimp only [rowInverse]
        simp only [map_div₀, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
        ring
      _ = 0 := by rw [hsum, mul_zero]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero r (v - r) ho
  have hv : r + (v - r) = v := by simpa only [add_comm] using sub_add_cancel v r
  rw [hv] at hp
  simp only [← sq] at hp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq] at hp
  simpa only [v, r, PiLp.toLp_apply, PiLp.sub_apply, rowInverse_energy] using hp

/-- The resonance obstruction and the complete weighted square-summability condition. -/
def RangeCondition (theta : J → ℝ) (g : H) : Prop :=
  (∀ n, divisor theta n = 0 → coeff g n = 0) ∧
    Summable (fun n : ℤ => ‖coeff g n‖ ^ 2 / divisor theta n)

/-- Minimum energy among every actual solution family of the same joint equation. -/
def IsMinimum (theta : J → ℝ) (g : H) (f : J → H) : Prop :=
  joint theta f = g ∧ ∀ h : J → H, joint theta h = g → energy f ≤ energy h

private theorem family_hasSum (f : J → H) :
    HasSum (fun n : ℤ => ∑ j, ‖coeff (f j) n‖ ^ 2) (energy f) := by
  classical
  simpa only [energy] using hasSum_sum (s := Finset.univ) (fun j _ => coeff_hasSum (f j))

private theorem energy_nonneg (f : J → H) : 0 ≤ energy f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem energy_zero (f : J → H) (hf : energy f = 0) : f = 0 := by
  funext j
  have hj : ‖f j‖ ^ 2 ≤ energy f :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖f i‖) (Finset.mem_univ j)
  rw [hf] at hj
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hj (sq_nonneg _)))

private theorem necessary (theta : J → ℝ) (g : H) (f : J → H)
    (hf : joint theta f = g) : RangeCondition theta g := by
  have heq (n : ℤ) : ∑ j, symbol (theta j) n * coeff (f j) n = coeff g n := by
    rw [← coeff_joint, hf]
  have hr (n : ℤ) (hs : divisor theta n = 0) : coeff g n = 0 := by
    rw [← heq]
    apply Finset.sum_eq_zero
    intro j _
    rw [rowSize_zero (fun j => symbol (theta j) n) hs j, zero_mul]
  refine ⟨hr, ?_⟩
  apply Summable.of_nonneg_of_le (fun n => div_nonneg (sq_nonneg _)
    (rowSize_nonneg (fun j => symbol (theta j) n))) _ (family_hasSum f).summable
  intro n
  have hp := row_pythagoras (fun j => symbol (theta j) n)
    (fun j => coeff (f j) n) (coeff g n) (heq n) (hr n)
  have hn : 0 ≤ ∑ j, ‖coeff (f j) n -
      rowInverse (fun j => symbol (theta j) n) (coeff g n) j‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change ‖coeff g n‖ ^ 2 / rowSize (fun j => symbol (theta j) n) ≤ _
  linarith

private theorem realize_joint (theta : J → ℝ) (g : H) (hg : RangeCondition theta g) :
    ∃ f : J → H, joint theta f = g ∧
      (∀ j n, coeff (f j) n = conj (symbol (theta j) n) * coeff g n /
        (divisor theta n : ℂ)) ∧
      energy f = ∑' n : ℤ, ‖coeff g n‖ ^ 2 / divisor theta n := by
  classical
  let b (j : J) (n : ℤ) := rowInverse (fun j => symbol (theta j) n) (coeff g n) j
  have hb (j : J) : Summable (fun n : ℤ => ‖b j n‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hg.2
    intro n
    calc
      ‖b j n‖ ^ 2 ≤ ∑ k, ‖b k n‖ ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg ‖b k n‖) (Finset.mem_univ j)
      _ = ‖coeff g n‖ ^ 2 / divisor theta n := rowInverse_energy _ _
  let v (j : J) : lp (fun _ : ℤ => ℂ) 2 :=
    ⟨b j, (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
      (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hb j)⟩
  let f (j : J) : H := (_root_.fourierBasis (T := (1 : ℝ))).repr.symm (v j)
  have hc (j : J) (n : ℤ) : coeff (f j) n = b j n := by
    change (_root_.fourierBasis (T := (1 : ℝ))).repr
      ((_root_.fourierBasis (T := (1 : ℝ))).repr.symm (v j)) n = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  refine ⟨f, ?_, ?_, ?_⟩
  · apply coeff_ext
    intro n
    rw [coeff_joint]
    simp_rw [hc]
    exact rowInverse_solves _ _ (hg.1 n)
  · intro j n
    exact hc j n
  · rw [← (family_hasSum f).tsum_eq]
    apply tsum_congr
    intro n
    simp_rw [hc]
    exact rowInverse_energy _ _

private theorem energy_decomposition (theta : J → ℝ) (g : H) (f r : J → H)
    (hf : joint theta f = g)
    (hr : ∀ j n, coeff (r j) n = conj (symbol (theta j) n) * coeff g n /
      (divisor theta n : ℂ)) :
    energy f = energy r + energy (f - r) := by
  have hg := necessary theta g f hf
  have hrow (n : ℤ) : (∑ j, ‖coeff (f j) n‖ ^ 2) =
      (∑ j, ‖coeff (r j) n‖ ^ 2) + (∑ j, ‖coeff ((f - r) j) n‖ ^ 2) := by
    have hx : ∑ j, symbol (theta j) n * coeff (f j) n = coeff g n := by
      rw [← coeff_joint, hf]
    have hp := row_pythagoras (fun j => symbol (theta j) n)
      (fun j => coeff (f j) n) (coeff g n) hx (hg.1 n)
    simp only [Pi.sub_apply, coeff, map_sub, lp.coeFn_sub, Pi.sub_apply]
    change (∑ j, ‖coeff (f j) n‖ ^ 2) =
      (∑ j, ‖coeff (r j) n‖ ^ 2) + (∑ j, ‖coeff (f j) n - coeff (r j) n‖ ^ 2)
    simp_rw [hr]
    change (∑ j, ‖coeff (f j) n‖ ^ 2) =
      (∑ j, ‖rowInverse (fun j => symbol (theta j) n) (coeff g n) j‖ ^ 2) +
        (∑ j, ‖coeff (f j) n - rowInverse (fun j => symbol (theta j) n) (coeff g n) j‖ ^ 2)
    rw [rowInverse_energy]
    exact hp
  have hh := (family_hasSum r).add (family_hasSum (f - r))
  exact (family_hasSum f).unique (hh.congr_fun hrow)

/-- The full actual joint range, unique minimum-energy solution, and exact Fourier readout. -/
theorem joint_range_and_minimum (theta : J → ℝ) (g : H) :
    ((∃ f : J → H, joint theta f = g) ↔ RangeCondition theta g) ∧
    (RangeCondition theta g →
      (∃! f : J → H, IsMinimum theta g f) ∧
      ∀ f : J → H, IsMinimum theta g f →
        energy f = (∑' n : ℤ, ‖coeff g n‖ ^ 2 / divisor theta n) ∧
        ∀ n j, coeff (f j) n = conj (symbol (theta j) n) * coeff g n /
          (divisor theta n : ℂ)) := by
  constructor
  · constructor
    · rintro ⟨f, hf⟩
      exact necessary theta g f hf
    · intro hg
      obtain ⟨f, hf, _⟩ := realize_joint theta g hg
      exact ⟨f, hf⟩
  · intro hg
    obtain ⟨r, hr, hc, he⟩ := realize_joint theta g hg
    have hmin : IsMinimum theta g r := by
      refine ⟨hr, fun f hf => ?_⟩
      have hp := energy_decomposition theta g f r hf hc
      have hn := energy_nonneg (f - r)
      linarith
    have hu (f : J → H) (hf : IsMinimum theta g f) : f = r := by
      have hp := energy_decomposition theta g f r hf.1 hc
      have hle := hf.2 r hr
      have hn := energy_nonneg (f - r)
      have hz : energy (f - r) = 0 := by linarith
      exact sub_eq_zero.mp (energy_zero (f - r) hz)
    refine ⟨⟨r, hmin, hu⟩, ?_⟩
    intro f hf
    rw [hu f hf]
    exact ⟨he, fun n j => hc j n⟩

#print axioms joint_range_and_minimum

end D5.S3.Fourier.JointCircleRange
