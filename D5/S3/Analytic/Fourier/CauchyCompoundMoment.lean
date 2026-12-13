/- GID: D5/S3/Analytic/Fourier/CauchyCompoundMoment
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompoundMoment
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: The compact continued Cauchy compound and the exact squared Vandermonde moment. -/

import D5.S3.Analytic.Andreief
import D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant
import D5.S3.Combinatorics.Poset.OrderPolytope.CubicalSlice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.Matrix

/-! # Compactification and the squared Vandermonde moment for the continued Cauchy compound -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyCompoundMoment

open MeasureTheory Matrix Equiv Finset Set
open scoped Function
open D5.S3.Analytic.Andreief
open D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant
open scoped BigOperators

noncomputable section

local notation "ν" => (volume.restrict (Icc (0 : ℝ) 1))

private def powers {k : ℕ} (e : Fin k → ℕ) (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of (fun i j => x j ^ e i)

private theorem powers_det_base {k : ℕ} (x : Fin k → ℝ) :
    (powers Fin.val x).det = orderedDifferences x := by
  change (Matrix.vandermonde x).transpose.det = _
  rw [Matrix.det_transpose, Matrix.det_vandermonde]
  rfl

private theorem mixed_power_integral (a b : ℕ) :
    (∫ t : ℝ, t ^ a * t ^ b ∂ν) = ((a : ℝ) + ((b : ℝ) + 1))⁻¹ := by
  simp_rw [← pow_add]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp [Nat.cast_add, add_assoc, one_div]

private theorem mixed_power_integrable (a b : ℕ) :
    Integrable (fun t : ℝ => t ^ a * t ^ b) ν :=
  ((continuous_id.pow a).mul (continuous_id.pow b)).continuousOn.integrableOn_compact
    isCompact_Icc

private theorem integral_powers {k : ℕ} (e d : Fin k → ℕ) :
    (∫ x : Fin k → ℝ, (powers e x).det * (powers d x).det ∂(Measure.pi fun _ => ν)) =
      k.factorial * (cauchyMatrix (fun i => (e i : ℝ)) (fun j => (d j : ℝ) + 1)).det := by
  rw [show (∫ x : Fin k → ℝ, (powers e x).det * (powers d x).det
      ∂(Measure.pi fun _ => ν)) =
      (Fintype.card (Fin k)).factorial *
        (Matrix.of (fun i j => ∫ t : ℝ, t ^ e i * t ^ d j ∂ν)).det from
    integral_det_mul_det ν (fun i t => t ^ e i) (fun j t => t ^ d j)
      (fun i j => mixed_power_integrable (e i) (d j))]
  simp_rw [mixed_power_integral, Fintype.card_fin]
  rfl

private def shift {k : ℕ} (i : Fin k) : Fin k → ℕ :=
  Function.update Fin.val i (i.val + 2)

private theorem power_sum_mul_det {k : ℕ} (x : Fin k → ℝ) :
    (∑ j, x j ^ 2) * (powers Fin.val x).det = ∑ i, (powers (shift i) x).det := by
  simp only [Matrix.det_apply', powers, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum, mul_left_comm]
  congr 1
  rw [Finset.sum_mul]
  conv_rhs => rw [← Equiv.sum_comp σ (fun i => ∏ l, x l ^ shift i (σ l))]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_prod_erase univ (fun l => x l ^ (σ l).val) (mem_univ j),
    ← Finset.mul_prod_erase univ (fun l => x l ^ shift (σ j) (σ l)) (mem_univ j)]
  simp only [shift, Function.update_self]
  rw [pow_add, ← mul_assoc, mul_comm (x j ^ 2)]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  exact congrArg (fun n : ℕ => x l ^ n)
    (Function.update_of_ne (σ.injective.ne (Finset.ne_of_mem_erase hl)) _ _).symm

private theorem differences_last {n : ℕ} (x : Fin (n + 1) → ℝ) :
    orderedDifferences x = orderedDifferences (fun i => x (Fin.castSucc i)) *
      ∏ i : Fin n, (x (Fin.last n) - x i.castSucc) := by
  unfold orderedDifferences
  rw [Fin.prod_univ_castSucc]
  have hlast : Finset.Ioi (Fin.last n) = ∅ := by
    ext j
    simp [not_lt_of_ge (Fin.le_last j)]
  simp only [hlast, Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [← Finset.filter_lt_eq_Ioi, Finset.prod_filter]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_lt_last, Fin.castSucc_lt_castSucc_iff, ite_true]

private theorem ascending_product_shift (n : ℕ) (a : ℝ) :
    (∏ i : Fin n, (a + 2 + i.val)) * (a * (a + 1)) =
    (∏ i : Fin n, (a + i.val)) * ((a + n) * (a + n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
      linear_combination (a + n + 2) * ih

private theorem descending_product_shift (n : ℕ) :
    2 * (∏ i : Fin n, ((n : ℝ) + 2 - i.val)) =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) * ∏ i : Fin n, ((n : ℝ) - i.val) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      simp only [Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_succ,
        sub_zero]
      simp_rw [show ∀ z : ℝ, (n : ℝ) + 1 + 2 - (z + 1) = n + 2 - z by intros; ring,
        show ∀ z : ℝ, (n : ℝ) + 1 - (z + 1) = n - z by intros; ring]
      linear_combination ((n : ℝ) + 3) * ih

private def pairing {k : ℕ} (e : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  cauchyMatrix (fun i => e i) (fun j => (j.val : ℝ) + 1)

private theorem denominator_shift {k : ℕ} (i : Fin k) :
    cauchyDenominator (fun l : Fin k => (l.val : ℝ)) (fun j => (j.val : ℝ) + 1) =
      (((i.val : ℝ) + 1) * (i.val + 2) / ((i.val + 1 + k) * (i.val + 2 + k))) *
        cauchyDenominator (fun l => ((shift i l : ℕ) : ℝ)) (fun j => (j.val : ℝ) + 1) := by
  let F (a : ℝ) := ∏ j : Fin k, (a + ((j.val : ℝ) + 1))
  have hrow : F i.val =
      (((i.val : ℝ) + 1) * (i.val + 2) / ((i.val + 1 + k) * (i.val + 2 + k))) *
        F ((i.val : ℝ) + 2) := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (by positivity)).mpr
    have h := ascending_product_shift k ((i.val : ℝ) + 1)
    convert h.symm using 1 <;> unfold F <;> ring_nf
  change (∏ l : Fin k, F l.val) = _ * ∏ l : Fin k, F (shift i l)
  rw [← Finset.mul_prod_erase univ (fun l : Fin k => F l.val) (mem_univ i),
    ← Finset.mul_prod_erase univ (fun l : Fin k => F (shift i l)) (mem_univ i)]
  have htail :
      (∏ l ∈ univ.erase i, F l.val) = ∏ l ∈ univ.erase i, F (shift i l) := by
    apply Finset.prod_congr rfl
    intro l hl
    simp [shift, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  change F i.val * (∏ l ∈ univ.erase i, F l.val) =
    _ * (F (shift i i) * ∏ l ∈ univ.erase i, F (shift i l))
  rw [htail, hrow]
  simp only [shift, Function.update_self, Nat.cast_add, Nat.cast_ofNat, mul_assoc]

private theorem pairing_shift_of_differences {k : ℕ} (i : Fin k) (a : ℝ)
    (hV : orderedDifferences (fun l => ((shift i l : ℕ) : ℝ)) =
      a * orderedDifferences (fun l : Fin k => (l.val : ℝ))) :
    (pairing (shift i)).det =
      (a * (((i.val : ℝ) + 1) * (i.val + 2) / ((i.val + 1 + k) * (i.val + 2 + k)))) *
        (pairing (k := k) Fin.val).det := by
  unfold pairing
  rw [det_cauchyMatrix _ _ (by intro l j; positivity),
    det_cauchyMatrix _ _ (by intro l j; positivity), hV, denominator_shift i]
  have h : ((i.val : ℝ) + 1) * (i.val + 2) /
      ((i.val + 1 + k) * (i.val + 2 + k)) ≠ 0 := by positivity
  have hd : cauchyDenominator (fun l => ((shift i l : ℕ) : ℝ))
      (fun j => (j.val : ℝ) + 1) ≠ 0 := by
    unfold cauchyDenominator
    exact Finset.prod_ne_zero_iff.mpr (fun l _ =>
      Finset.prod_ne_zero_iff.mpr (fun j _ => by positivity))
  field_simp [h, hd]

private theorem differences_last_shift (n : ℕ) :
    orderedDifferences (fun l => ((shift (Fin.last n) l : ℕ) : ℝ)) =
      (((n : ℝ) + 1) * (n + 2) / 2) *
        orderedDifferences (fun l : Fin (n + 1) => (l.val : ℝ)) := by
  rw [differences_last (fun l => ((shift (Fin.last n) l : ℕ) : ℝ)),
    differences_last (fun l : Fin (n + 1) => (l.val : ℝ))]
  simp only [shift, Function.update_self, Function.update_of_ne (Fin.castSucc_ne_last _),
    Fin.val_last, Fin.val_castSucc, Nat.cast_add, Nat.cast_ofNat]
  linear_combination (orderedDifferences (fun i : Fin n => (i.val : ℝ)) / 2) *
    descending_product_shift n

private theorem differences_penultimate_shift (n : ℕ) :
    orderedDifferences (fun l => ((shift (Fin.last n).castSucc l : ℕ) : ℝ)) =
      -(((n : ℝ) + 1) * (n + 2) / 2) *
        orderedDifferences (fun l : Fin (n + 2) => (l.val : ℝ)) := by
  let p : Fin n → ℝ := fun i => i.val
  have expand (a b : ℝ) :
      orderedDifferences (Fin.snoc (Fin.snoc p a) b) =
        orderedDifferences p * (∏ i : Fin n, (a - i.val)) *
          ((∏ i : Fin n, (b - i.val)) * (b - a)) := by
    rw [differences_last, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [differences_last]
    simp [p]
  have base :
      (fun l : Fin (n + 2) => (l.val : ℝ)) = Fin.snoc (Fin.snoc p n) ((n : ℝ) + 1) := by
    funext l
    refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) i) l
    · simp
    · simp
    · simp [p]
  have shifted : (fun l => ((shift (Fin.last n).castSucc l : ℕ) : ℝ)) =
      Fin.snoc (Fin.snoc p ((n : ℝ) + 2)) ((n : ℝ) + 1) := by
    funext l
    refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) i) l
    · simp [shift, Function.update_of_ne (Fin.castSucc_ne_last _).symm]
    · simp [shift]
    · simp [shift, p]
  rw [base, shifted, expand, expand]
  -- The shifted penultimate exponent is now larger than the last exponent.
  -- Their gap is `-1`, which accounts for the sign of the transposition.
  linear_combination (-orderedDifferences p * (∏ i : Fin n, ((n : ℝ) + 1 - i.val)) / 2) *
    descending_product_shift n

private theorem integral_weighted_powers {k : ℕ} :
    (∫ x : Fin k → ℝ, (∑ i, x i ^ 2) * (powers Fin.val x).det ^ 2
      ∂(Measure.pi fun _ => ν)) =
      k.factorial * ∑ i : Fin k, (pairing (shift i)).det := by
  have hpoint (x : Fin k → ℝ) :
      (∑ i, x i ^ 2) * (powers Fin.val x).det ^ 2 =
        ∑ i : Fin k, (powers (shift i) x).det * (powers Fin.val x).det := by
    rw [pow_two, ← mul_assoc, power_sum_mul_det, Finset.sum_mul]
  simp_rw [hpoint]
  rw [integral_finsetSum]
  · simp_rw [integral_powers]
    rw [Finset.mul_sum]
    rfl
  · intro i _
    have hc (e : Fin k → ℕ) : Continuous (fun x : Fin k → ℝ => (powers e x).det) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro r c
      exact (continuous_apply c).pow (e r)
    rw [← Measure.restrict_pi_pi (μ := fun _ : Fin k => volume)]
    exact ((hc (shift i)).mul (hc Fin.val)).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem pairing_interior_shift {k : ℕ} (i : Fin k) (hi : i.val + 2 < k) :
    (pairing (shift i)).det = 0 := by
  let j : Fin k := ⟨i.val + 2, hi⟩
  have hji : j ≠ i := by
    intro h
    have := congrArg Fin.val h
    change i.val + 2 = i.val at this
    omega
  apply Matrix.det_zero_of_row_eq hji
  funext l
  simp [pairing, cauchyMatrix, shift, Function.update_of_ne hji, j]

private def momentCoefficient (k : ℕ) : ℝ :=
  (k : ℝ) * (3 * (k : ℝ) ^ 2 - 1) / (2 * (4 * (k : ℝ) ^ 2 - 1))

private theorem sum_pairing_shifts (n : ℕ) :
    (∑ i : Fin (n + 1), (pairing (shift i)).det) =
      momentCoefficient (n + 1) * (pairing (Fin.val : Fin (n + 1) → ℕ)).det := by
  rw [Fin.sum_univ_castSucc, pairing_shift_of_differences _ _ (differences_last_shift n)]
  cases n with
  | zero =>
      simp [momentCoefficient]
      norm_num
  | succ n =>
      rw [Fin.sum_univ_castSucc,
        pairing_shift_of_differences _ _ (differences_penultimate_shift n)]
      have hinterior : (∑ i : Fin n, (pairing (shift i.castSucc.castSucc)).det) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact pairing_interior_shift _ (Nat.add_lt_add_right i.isLt 2)
      rw [hinterior, zero_add, ← add_mul]
      congr 1
      simp only [momentCoefficient, Fin.val_last, Fin.val_castSucc, Nat.cast_succ]
      rw [show 4 * ((n : ℝ) + 1 + 1) ^ 2 - 1 =
        (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 5) by ring]
      field_simp (disch := positivity)
      ring

/-- Equation (4) for the squared Vandermonde density on the unit cube, with
the common mass on both sides. The measure is product Lebesgue measure
restricted to the cube. -/
theorem integral_sqVandermonde_secondMoment {k : ℕ} (hk : 0 < k) :
    (∫ x : Fin k → ℝ in Icc 0 1, (∑ i, x i ^ 2) * orderedDifferences x ^ 2) =
      ((k : ℝ) * (3 * (k : ℝ) ^ 2 - 1) / (2 * (4 * (k : ℝ) ^ 2 - 1))) *
        ∫ x : Fin k → ℝ in Icc 0 1, orderedDifferences x ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hcube : (volume : Measure (Fin (n + 1) → ℝ)).restrict (Icc 0 1) =
      Measure.pi (fun _ : Fin (n + 1) => ν) := by
    rw [← Measure.restrict_pi_pi (μ := fun _ : Fin (n + 1) => volume)]
    congr 1
    ext x
    simp [Set.mem_Icc, Pi.le_def]
  rw [hcube]
  simp_rw [← powers_det_base]
  rw [integral_weighted_powers, sum_pairing_shifts]
  simp_rw [pow_two]
  rw [integral_powers]
  simp only [momentCoefficient, pow_two, pairing]
  ring

/-- The continued scalar Cauchy kernel on the two outer coordinates. -/
def continuedCauchy (N b u x : ℝ) : ℝ :=
  ∫ w : ℝ in Set.Ioi 0, ((w + (N - b + u)) * (w + (N + b + x)))⁻¹

/-- The determinant kernel of the finite compound. -/
def continuedCauchyCompound {k : ℕ} (N b : ℝ) (U X : Fin k → ℝ) : ℝ :=
  (Matrix.of fun i j => continuedCauchy N b (U i) (X j)).det

/-- The open chamber of strictly increasing tuples with entries in `(0,m)`. -/
def orderedChamber {k : ℕ} (m : ℝ) : Set (Fin k → ℝ) :=
  {x | StrictMono x ∧ ∀ i, x i ∈ Set.Ioo 0 m}

def reciprocalFactor (a y : ℝ) : ℝ := (1 - a * y)⁻¹

/-- The compact reciprocal product multiplying the squared Vandermonde. -/
def compactTilt {k : ℕ} (a c y : Fin k → ℝ) : ℝ :=
  ∏ i, ∏ j, (reciprocalFactor (a i) (y j) * reciprocalFactor (c i) (y j))

theorem compactDenominator_pos {a y : ℝ} (ha : a < 1) (hy : y ∈ Set.Icc 0 1) :
    0 < 1 - a * y := by
  rcases hy with ⟨hy₀, hy₁⟩
  rcases eq_or_lt_of_le hy₀ with rfl | h
  · simp
  · linarith [mul_lt_mul_of_pos_right ha h]

private theorem reciprocalFactor_continuousOn {a : ℝ} (ha : a < 1) :
    ContinuousOn (reciprocalFactor a) (Set.Icc 0 1) :=
  (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀
    (fun _ hy => (compactDenominator_pos ha hy).ne')

private theorem reciprocal_substitution {M p q : ℝ} (hM : 0 < M) (hp : 0 < p) (hq : 0 < q) :
    (∫ w : ℝ in Set.Ioi 0, ((w + p) * (w + q))⁻¹) =
      M⁻¹ * ∫ y : ℝ in Set.Icc 0 1,
        reciprocalFactor ((M - p) / M) y * reciprocalFactor ((M - q) / M) y := by
  let f (y : ℝ) := M / y - M
  have hf : InjOn f (Set.Ioo 0 1) := by
    intro y hy z hz heq
    change M / y - M = M / z - M at heq
    have h : M / y = M / z := by linarith
    field_simp [hy.1.ne', hz.1.ne'] at h
    exact h.symm
  have himage : f '' Set.Ioo 0 1 = Set.Ioi 0 := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      change 0 < M / y - M
      exact sub_pos.mpr ((lt_div_iff₀ hy.1).mpr (by nlinarith [hy.2]))
    · intro hw
      have hw' : 0 < w := hw
      have hd : 0 < w + M := by positivity
      refine ⟨M / (w + M), ⟨div_pos hM hd, (div_lt_iff₀ hd).mpr (by linarith)⟩, ?_⟩
      dsimp [f]
      field_simp [hM.ne']
      ring
  have hder (y : ℝ) (hy : y ∈ Set.Ioo 0 1) :
      HasDerivWithinAt f (-(M / y ^ 2)) (Set.Ioo 0 1) y := by
    have h := ((hasDerivAt_inv hy.1.ne').const_mul M).sub_const M
    simpa [f, div_eq_mul_inv] using h.hasDerivWithinAt (s := Set.Ioo 0 1)
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hf,
    ← integral_const_mul, ← setIntegral_congr_set
      (Ioo_ae_eq_Icc : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Icc 0 1)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  have hy' : 0 < y := hy.1
  have hp' := compactDenominator_pos (a := (M - p) / M)
    ((div_lt_iff₀ hM).mpr (by linarith)) ⟨hy.1.le, hy.2.le⟩
  have hq' := compactDenominator_pos (a := (M - q) / M)
    ((div_lt_iff₀ hM).mpr (by linarith)) ⟨hy.1.le, hy.2.le⟩
  dsimp only
  rw [abs_neg, abs_of_pos (by positivity : 0 < M / y ^ 2), smul_eq_mul]
  have hp_eq : f y + p = M / y * (1 - (M - p) / M * y) := by
    dsimp [f]
    field_simp
    ring
  have hq_eq : f y + q = M / y * (1 - (M - q) / M * y) := by
    dsimp [f]
    field_simp
    ring
  rw [hp_eq, hq_eq]
  unfold reciprocalFactor
  field_simp

private theorem pair_prod {k : ℕ} (r : Fin k → ℝ) :
    (∏ i, ∏ j ∈ Finset.Ioi i, (r i * r j)) = ∏ i, r i ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
    simp only [Fin.prod_Ioi_succ]
    rw [ih (fun i => r i.succ), Fin.prod_univ_succ, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.succ_sub_one, mul_assoc]
    cases k with
    | zero => simp
    | succ k =>
      congr 1
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      exact (pow_succ' _ _).symm

theorem differences_pos {k : ℕ} {x : Fin k → ℝ} (hx : StrictMono x) :
    0 < orderedDifferences x :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hj => sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

private def reciprocalMatrix {k : ℕ} (a y : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => reciprocalFactor (a i) (y j)

private theorem det_reciprocalMatrix {k : ℕ} (hk : 0 < k) (a y : Fin k → ℝ)
    (ha : ∀ i, a i < 1) (hy : ∀ j, y j ∈ Set.Ioo 0 1) :
    (reciprocalMatrix a y).det =
      orderedDifferences (fun i => -a i) * orderedDifferences (fun j => -y j) *
        (∏ i, ∏ j, reciprocalFactor (a i) (y j)) := by
  let z (j : Fin k) := (y j)⁻¹
  have hy₀ (j) : y j ≠ 0 := (hy j).1.ne'
  have hden (i j) : 1 - a i * y j ≠ 0 :=
    (compactDenominator_pos (ha i) ⟨(hy j).1.le, (hy j).2.le⟩).ne'
  have hsum (i j) : -a i + z j = (1 - a i * y j) / y j := by
    dsimp [z]
    field_simp [hy₀ j]
    ring
  have hmat : reciprocalMatrix a y =
      cauchyMatrix (fun i => -a i) z * Matrix.diagonal z := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (1 - a i * y j)⁻¹ = (-a i + z j)⁻¹ * z j
    rw [hsum, inv_div]
    dsimp [z]
    field_simp [hy₀ j, hden i j]
  have hz : orderedDifferences z =
      orderedDifferences (fun j => -y j) / ∏ j, y j ^ (k - 1) := by
    unfold orderedDifferences
    rw [← pair_prod y]
    simp only [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    dsimp [z]
    field_simp [hy₀ i, hy₀ j]
    ring
  have hd : cauchyDenominator (fun i => -a i) z =
      (∏ i, ∏ j, (1 - a i * y j)) / (∏ j, y j) ^ k := by
    unfold cauchyDenominator
    simp_rw [hsum, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal,
    det_cauchyMatrix _ _ (fun i j => hsum i j ▸ div_ne_zero (hden i j) (hy₀ j)), hz, hd]
  simp only [z, reciprocalFactor, Finset.prod_inv_distrib, Finset.prod_pow]
  have hY : (∏ j, y j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hy₀ j)
  have hD : (∏ i, ∏ j, (1 - a i * y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => hden i j))
  have hpow : (∏ j, y j) ^ k = (∏ j, y j) ^ (k - 1) * (∏ j, y j) := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  rw [hpow]
  field_simp

private theorem differences_neg_sq {k : ℕ} (y : Fin k → ℝ) :
    orderedDifferences (fun j => -y j) ^ 2 = orderedDifferences y ^ 2 := by
  unfold orderedDifferences
  simp_rw [← Finset.prod_pow, show ∀ a b : ℝ, (-b - -a) ^ 2 = (b - a) ^ 2 by
    intros; ring]

private theorem outer_differences {k : ℕ} (M p q : ℝ) (U X : Fin k → ℝ) :
    orderedDifferences (fun i => -((p - U i) / M)) *
      orderedDifferences (fun i => -((q - X i) / M)) =
        orderedDifferences U * orderedDifferences X * (M⁻¹) ^ ((k - 1) * k) := by
  have H : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (M⁻¹ * M⁻¹)) =
      (M⁻¹) ^ ((k - 1) * k) := by
    rw [pair_prod (fun _ : Fin k => M⁻¹), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_mul]
  rw [← H]
  unfold orderedDifferences
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  simp only [div_eq_mul_inv]
  ring

private theorem cube_coordinates {k : ℕ} :
    Set.Icc (0 : Fin k → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc 0 1) := by
  ext y
  simp [Set.mem_Icc, Pi.le_def]

private theorem open_cube_ae_closed {k : ℕ} :
    Set.univ.pi (fun _ : Fin k => Set.Ioo (0 : ℝ) 1) =ᵐ[volume] Set.Icc 0 1 := by
  rw [volume_pi]
  exact Measure.univ_pi_Ioo_ae_eq_Icc

theorem orderedChamber_open {k : ℕ} (m : ℝ) :
    IsOpen (orderedChamber (k := k) m) := by
  have hs : orderedChamber (k := k) m =
      (⋂ i : Fin k, ⋂ j ∈ Finset.Ioi i, {x | x i < x j}) ∩
        (⋂ i : Fin k, (fun x : Fin k → ℝ => x i) ⁻¹' Set.Ioo 0 m) := by
    ext x
    simp [orderedChamber, StrictMono]
  rw [hs]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i => ?_)
    (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i))
  exact isOpen_biInter_finset (fun j _ =>
    isOpen_lt (continuous_apply i) (continuous_apply j))

private theorem differences_eq_zero {k : ℕ} {y : Fin k → ℝ} (hy : ¬ Function.Injective y) :
    orderedDifferences y = 0 := by
  rw [← powers_det_base]
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hy
  exact Matrix.det_zero_of_column_eq hne (by intro l; simp [powers, heq])

private theorem integral_cube_eq_factorial_chamber {k : ℕ}
    (f : (Fin k → ℝ) → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hperm : ∀ (σ : Equiv.Perm (Fin k)) y, f (y ∘ σ) = f y)
    (hzero : ∀ y, ¬ Function.Injective y → f y = 0) :
    (∫ y in Set.Icc 0 1, f y) = k.factorial * ∫ y in orderedChamber 1, f y := by
  classical
  let P (σ : Equiv.Perm (Fin k)) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) σ.symm
  have hP (σ : Equiv.Perm (Fin k)) (y : Fin k → ℝ) : P σ y = y ∘ σ := by
    funext i
    simpa [P] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) σ.symm y (σ i)
  let S (σ : Equiv.Perm (Fin k)) := P σ ⁻¹' orderedChamber 1
  have hS (σ) : MeasurableSet (S σ) :=
    (orderedChamber_open 1).measurableSet.preimage (P σ).measurable
  have hsub (σ) : S σ ⊆ Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    change P σ y ∈ orderedChamber 1 at hy
    rw [hP] at hy
    exact Set.mem_univ_pi.mpr fun j => by simpa using hy.2 (σ.symm j)
  have hdisj : Pairwise (Disjoint on S) := by
    intro σ τ hne
    refine Set.disjoint_left.mpr fun y hy hz => hne ?_
    have hsort (ρ) (h : y ∈ S ρ) : ρ = Tuple.sort y := by
      change P ρ y ∈ orderedChamber 1 at h
      rw [hP] at h
      exact Tuple.eq_sort_iff.mpr ⟨h.1.monotone, fun i j hij hij' =>
        ((h.1 hij).ne hij').elim⟩
    exact (hsort σ hy).trans (hsort τ hz).symm
  have hInt : IntegrableOn f (Set.Icc 0 1) := by
    rw [cube_coordinates] at hf ⊢
    exact hf.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  have hcov : (∫ y in Set.univ.pi (fun _ : Fin k => Set.Ioo (0 : ℝ) 1), f y) =
      ∫ y in ⋃ σ, S σ, f y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
      (Set.iUnion_subset hsub)
    intro y hy
    apply hzero
    intro hinj
    apply hy.2
    apply Set.mem_iUnion.mpr
    refine ⟨Tuple.sort y, ?_⟩
    change P (Tuple.sort y) y ∈ orderedChamber 1
    rw [hP]
    exact ⟨(Tuple.monotone_sort y).strictMono_of_injective (hinj.comp (Tuple.sort y).injective),
      fun i => Set.mem_univ_pi.mp hy.1 (Tuple.sort y i)⟩
  have hsame (σ) : (∫ y in S σ, f y) = ∫ y in orderedChamber 1, f y := by
    have hpres := measurePreserving_piCongrLeft (α := fun _ : Fin k => ℝ)
      (fun _ => volume) σ.symm
    rw [← volume_pi] at hpres
    have h := hpres.setIntegral_preimage_emb (P σ).measurableEmbedding f (orderedChamber 1)
    change (∫ y in S σ, f (P σ y)) = ∫ y in orderedChamber 1, f y at h
    simpa only [hP, hperm] using h
  rw [← setIntegral_congr_set open_cube_ae_closed, hcov,
    integral_iUnion_fintype hS hdisj (fun σ => hInt.mono_set (fun y hy => by
      rw [cube_coordinates]
      exact Set.mem_univ_pi.mpr fun i =>
        ⟨(Set.mem_univ_pi.mp (hsub σ hy) i).1.le, (Set.mem_univ_pi.mp (hsub σ hy) i).2.le⟩))]
  simp [hsame, Fintype.card_perm]

private theorem sqDifferences_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (y : Fin k → ℝ) :
    orderedDifferences (y ∘ σ) ^ 2 = orderedDifferences y ^ 2 := by
  simp only [← powers_det_base]
  have h : powers Fin.val (y ∘ σ) = (powers Fin.val y).submatrix id σ := rfl
  rw [h, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

theorem differences_continuous {k : ℕ} :
    Continuous (orderedDifferences : (Fin k → ℝ) → ℝ) := by
  unfold orderedDifferences
  exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
    (continuous_apply j).sub (continuous_apply i)

private theorem compactTilt_continuousOn {k : ℕ} {a c : Fin k → ℝ}
    (ha : ∀ i, a i < 1) (hc : ∀ i, c i < 1) :
    ContinuousOn (compactTilt a c) (Set.Icc 0 1) := by
  unfold compactTilt
  refine continuousOn_finsetProd _ fun i _ => continuousOn_finsetProd _ fun j _ => ?_
  have hy : Set.MapsTo (fun y : Fin k → ℝ => y j) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun _ hy => ⟨hy.1 j, hy.2 j⟩
  exact ((reciprocalFactor_continuousOn (ha i)).comp (continuous_apply j).continuousOn hy).mul
    ((reciprocalFactor_continuousOn (hc i)).comp (continuous_apply j).continuousOn hy)

theorem compactTilt_pos {k : ℕ} {a c y : Fin k → ℝ}
    (ha : ∀ i, a i < 1) (hc : ∀ i, c i < 1) (hy : y ∈ Set.Icc 0 1) :
    0 < compactTilt a c y :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
    mul_pos (inv_pos.mpr (compactDenominator_pos (ha i) ⟨hy.1 j, hy.2 j⟩))
      (inv_pos.mpr (compactDenominator_pos (hc i) ⟨hy.1 j, hy.2 j⟩))

private theorem compactTilt_perm {k : ℕ} (a c y : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    compactTilt a c (y ∘ σ) = compactTilt a c y := by
  unfold compactTilt
  exact Finset.prod_congr rfl fun i _ =>
    Equiv.prod_comp σ (fun t => reciprocalFactor (a i) (y t) * reciprocalFactor (c i) (y t))

private theorem factorial_mul_compact_integral {k : ℕ} (hk : 0 < k) (a c : Fin k → ℝ)
    (ha : ∀ i, a i < 1) (hc : ∀ i, c i < 1) :
    (k.factorial : ℝ) * (Matrix.of (fun i j => ∫ y : ℝ in Set.Icc 0 1,
        reciprocalFactor (a i) y * reciprocalFactor (c j) y)).det =
      (orderedDifferences (fun i => -a i) * orderedDifferences (fun i => -c i)) *
        ∫ y in Set.Icc 0 1, orderedDifferences y ^ 2 * compactTilt a c y := by
  have hpair (i j : Fin k) :
      Integrable (fun y : ℝ => reciprocalFactor (a i) y * reciprocalFactor (c j) y) ν :=
    ((reciprocalFactor_continuousOn (ha i)).mul
      (reciprocalFactor_continuousOn (hc j))).integrableOn_compact isCompact_Icc
  have hAndreief := integral_det_mul_det ν _ _ hpair
  rw [Fintype.card_fin] at hAndreief
  rw [← hAndreief, ← Measure.restrict_pi_pi (μ := fun _ : Fin k => volume),
    ← volume_pi, ← cube_coordinates, ← integral_const_mul]
  simp only [← Measure.restrict_congr_set (open_cube_ae_closed (k := k))]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  intro y hy
  dsimp only
  change (reciprocalMatrix a y).det * (reciprocalMatrix c y).det = _
  have hy' := Set.mem_univ_pi.mp hy
  rw [det_reciprocalMatrix hk a y ha hy', det_reciprocalMatrix hk c y hc hy',
    ← differences_neg_sq]
  unfold compactTilt
  simp only [Finset.prod_mul_distrib]
  ring

/-- The mass of the compact tilted density on the ordered chamber. -/
def compactNormalizer {k : ℕ} (a c : Fin k → ℝ) : ℝ :=
  ∫ y in orderedChamber 1, orderedDifferences y ^ 2 * compactTilt a c y

theorem chamber_subset_cube {k : ℕ} :
    orderedChamber (k := k) 1 ⊆ Set.Icc 0 1 :=
  fun _ hy => ⟨fun i => (hy.2 i).1.le, fun i => (hy.2 i).2.le⟩

theorem orderedChamber_nonempty {k : ℕ} :
    (orderedChamber (k := k) 1).Nonempty := by
  refine ⟨fun i => ((i.val : ℝ) + 1) / ((k : ℝ) + 1), ?_, ?_⟩
  · intro i j hij
    have h : (i.val : ℝ) < j.val := Nat.cast_lt.mpr hij
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · intro i
    have h : (i.val : ℝ) < k := Nat.cast_lt.mpr i.isLt
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem compactNormalizer_pos {k : ℕ} (a c : Fin k → ℝ)
    (ha : ∀ i, a i < 1) (hc : ∀ i, c i < 1) : 0 < compactNormalizer a c := by
  let f (y : Fin k → ℝ) := orderedDifferences y ^ 2 * compactTilt a c y
  have hpos (y : Fin k → ℝ) (hy : y ∈ orderedChamber 1) : 0 < f y :=
    mul_pos (pow_pos (differences_pos hy.1) _) (compactTilt_pos ha hc (chamber_subset_cube hy))
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    (differences_continuous.pow 2).continuousOn.mul (compactTilt_continuousOn ha hc)
  have hint : IntegrableOn f (Set.Icc 0 1) := by
    rw [cube_coordinates] at hcont ⊢
    exact hcont.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  have hopen := orderedChamber_open (k := k) 1
  change 0 < ∫ y in orderedChamber 1, f y
  apply (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' hopen.measurableSet).mpr (ae_of_all _ fun y hy => (hpos y hy).le))
    (hint.mono_set chamber_subset_cube)).mpr
  rw [Measure.restrict_apply' hopen.measurableSet]
  apply lt_of_lt_of_le (hopen.measure_pos volume orderedChamber_nonempty)
  exact measure_mono (fun y hy => ⟨(hpos y hy).ne', hy⟩)

/-- Compactification on the open parameter region where both real offsets are positive. -/
theorem continuedCauchyCompound_eq_compact_of_pos {k : ℕ} (hk : 0 < k)
    (N m b : ℝ) (hM : 0 < N + m) (U X : Fin k → ℝ)
    (hp : ∀ i, 0 < N - b + U i) (hq : ∀ i, 0 < N + b + X i) :
    let M := N + m
    let a := fun i => (m + b - U i) / M
    let c := fun i => (m - b - X i) / M
    continuedCauchyCompound N b U X =
      (M⁻¹) ^ (k * k) * orderedDifferences U * orderedDifferences X *
        compactNormalizer a c ∧ 0 < compactNormalizer a c := by
  dsimp only
  let M := N + m
  let a (i : Fin k) := (m + b - U i) / M
  let c (i : Fin k) := (m - b - X i) / M
  have ha (i) : a i < 1 :=
    (div_lt_iff₀ hM).mpr (by linarith [hp i])
  have hc (j) : c j < 1 :=
    (div_lt_iff₀ hM).mpr (by linarith [hq j])
  change continuedCauchyCompound N b U X =
    (M⁻¹) ^ (k * k) * orderedDifferences U * orderedDifferences X *
      compactNormalizer a c ∧ 0 < compactNormalizer a c
  refine ⟨?_, compactNormalizer_pos a c ha hc⟩
  let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => ∫ y : ℝ in Set.Icc 0 1,
    reciprocalFactor (a i) y * reciprocalFactor (c j) y
  have hentry (i j) : continuedCauchy N b (U i) (X j) = M⁻¹ * B i j := by
    have ha' : (M - (N - b + U i)) / M = a i := by congr 1; dsimp [M]; ring
    have hc' : (M - (N + b + X j)) / M = c j := by congr 1; dsimp [M]; ring
    unfold continuedCauchy
    rw [reciprocal_substitution hM (hp i) (hq j), ha', hc']
    rfl
  have hmatrix : (Matrix.of fun i j => continuedCauchy N b (U i) (X j)) = M⁻¹ • B := by
    ext i j
    exact hentry i j
  have hsymm := integral_cube_eq_factorial_chamber
    (fun y => orderedDifferences y ^ 2 * compactTilt a c y)
    ((differences_continuous.pow 2).continuousOn.mul (compactTilt_continuousOn ha hc))
    (fun σ y => by rw [sqDifferences_perm, compactTilt_perm])
    (fun y hy => by simp [differences_eq_zero hy])
  have hdet := factorial_mul_compact_integral hk a c ha hc
  change (k.factorial : ℝ) * B.det = _ at hdet
  rw [hsymm, outer_differences M (m + b) (m - b) U X] at hdet
  change (k.factorial : ℝ) * B.det =
    orderedDifferences U * orderedDifferences X * (M⁻¹) ^ ((k - 1) * k) *
      ((k.factorial : ℝ) * compactNormalizer a c) at hdet
  have hB : B.det =
      orderedDifferences U * orderedDifferences X * (M⁻¹) ^ ((k - 1) * k) *
        compactNormalizer a c := by
    apply mul_left_cancel₀ (a := (k.factorial : ℝ)) (by positivity)
    linear_combination hdet
  unfold continuedCauchyCompound
  rw [hmatrix, Matrix.det_smul, Fintype.card_fin, hB]
  have hexp : k + (k - 1) * k = k * k := by
    calc
      k + (k - 1) * k = (1 + (k - 1)) * k := by rw [Nat.add_mul, one_mul]
      _ = _ := by rw [show 1 + (k - 1) = k by omega]
  rw [← hexp, pow_add]
  ring

/-- Compactification of the actual determinant kernel, including both endpoints
of the continuation interval. The compact integral is strictly positive. -/
theorem continuedCauchyCompound_eq_compact {k : ℕ} (hk : 0 < k)
    (N m b : ℝ) (hN : 0 < N) (hm : 0 < m) (hb : b ∈ Set.Icc (-N) N)
    (U X : Fin k → ℝ) (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m) :
    let M := N + m
    let a := fun i => (m + b - U i) / M
    let c := fun i => (m - b - X i) / M
    continuedCauchyCompound N b U X =
      (M⁻¹) ^ (k * k) * orderedDifferences U * orderedDifferences X *
        compactNormalizer a c ∧ 0 < compactNormalizer a c :=
  continuedCauchyCompound_eq_compact_of_pos hk N m b (add_pos hN hm) U X
    (fun i => by linarith [hb.2, (hU.2 i).1]) (fun i => by linarith [hb.1, (hX.2 i).1])

/-- The normalized second moment of the squared Vandermonde law on the open
ordered chamber. The denominator is strictly positive. -/
theorem ordered_sqVandermonde_secondMoment {k : ℕ} (hk : 0 < k) :
    (∫ y : Fin k → ℝ in orderedChamber 1, (∑ i, y i ^ 2) * orderedDifferences y ^ 2) /
      compactNormalizer (0 : Fin k → ℝ) 0 =
        (k : ℝ) * (3 * (k : ℝ) ^ 2 - 1) / (2 * (4 * (k : ℝ) ^ 2 - 1)) := by
  have hpos := compactNormalizer_pos (0 : Fin k → ℝ) 0 (by simp) (by simp)
  have hbase (y : Fin k → ℝ) : compactTilt 0 0 y = 1 := by simp [compactTilt, reciprocalFactor]
  have hmass : compactNormalizer (0 : Fin k → ℝ) 0 =
      ∫ y : Fin k → ℝ in orderedChamber 1, orderedDifferences y ^ 2 := by
    simp [compactNormalizer, hbase]
  have hm := integral_cube_eq_factorial_chamber (fun y : Fin k → ℝ => orderedDifferences y ^ 2)
    (differences_continuous.pow 2).continuousOn sqDifferences_perm
    (fun _ h => by simp [differences_eq_zero h])
  have hmom := integral_cube_eq_factorial_chamber
    (fun y : Fin k → ℝ => (∑ i, y i ^ 2) * orderedDifferences y ^ 2)
    ((continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).mul
      (differences_continuous.pow 2)).continuousOn
    (fun σ y => by
      rw [sqDifferences_perm]
      congr 1
      exact Equiv.sum_comp σ (fun i => y i ^ 2))
    (fun _ h => by simp [differences_eq_zero h])
  have h := integral_sqVandermonde_secondMoment hk
  rw [hmom, hm, ← hmass] at h
  apply (div_eq_iff hpos.ne').mpr
  apply mul_left_cancel₀ (a := (k.factorial : ℝ)) (by positivity)
  linear_combination h

/-- The ordered Vandermonde density, extended continuously across all
ordering walls. -/
private def orderedDensity {k : ℕ} (y : Fin k → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Ioi i, (max 0 (y j - y i)) ^ 2

private theorem orderedDensity_nonneg {k : ℕ} (y : Fin k → ℝ) :
    0 ≤ orderedDensity y :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _

private theorem orderedDensity_continuous {k : ℕ} :
    Continuous (orderedDensity : (Fin k → ℝ) → ℝ) :=
  continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
    (continuous_const.max ((continuous_apply j).sub (continuous_apply i))).pow 2

/-- The crossed gaps gain the product of the differences of the endpoints. -/
private theorem positiveGap_mul_le_of_le {a b c d : ℝ} (hac : a ≤ c) :
    max 0 (b - a) * max 0 (d - c) ≤
      max 0 (min b d - min a c) * max 0 (max b d - max a c) := by
  rcases le_total b d with hbd | hdb
  · simp [min_eq_left hac, max_eq_right hac, min_eq_left hbd, max_eq_right hbd]
  rw [min_eq_left hac, max_eq_right hac, min_eq_right hdb, max_eq_left hdb]
  by_cases hdc : d ≤ c
  · rw [max_eq_left (sub_nonpos.mpr hdc), mul_zero]
    exact mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hcd : c ≤ d := le_of_not_ge hdc
  rw [max_eq_right (sub_nonneg.mpr (hac.trans (hcd.trans hdb))),
    max_eq_right (sub_nonneg.mpr hcd),
    max_eq_right (sub_nonneg.mpr (hac.trans hcd)),
    max_eq_right (sub_nonneg.mpr (hcd.trans hdb))]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hdb)]

private theorem positiveGap_mul_le (a b c d : ℝ) :
    max 0 (b - a) * max 0 (d - c) ≤
      max 0 (min b d - min a c) * max 0 (max b d - max a c) := by
  rcases le_total a c with hac | hca
  · exact positiveGap_mul_le_of_le hac
  · simpa only [mul_comm (max 0 (d - c)), min_comm d b, min_comm c a,
      max_comm d b, max_comm c a] using (positiveGap_mul_le_of_le (b := d) (d := b) hca)

private theorem orderedDensity_lattice {k : ℕ} (x y : Fin k → ℝ) :
    orderedDensity x * orderedDensity y ≤
      orderedDensity (x ⊓ y) * orderedDensity (x ⊔ y) := by
  unfold orderedDensity
  simp_rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun i _ => ?_)
  refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun j _ => ?_)
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (le_max_left _ _) (le_max_left _ _))
    (positiveGap_mul_le (x i) (x j) (y i) (y j)) 2

private theorem orderedDensity_eq {k : ℕ} {y : Fin k → ℝ} (hy : StrictMono y) :
    orderedDensity y = orderedDifferences y ^ 2 := by
  unfold orderedDensity orderedDifferences
  simp only [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => by
    rw [max_eq_right (sub_nonneg.mpr (hy (Finset.mem_Ioi.mp hj)).le)]

private theorem orderedDensity_zero {k : ℕ} {y : Fin k → ℝ} (hy : ¬ StrictMono y) :
    orderedDensity y = 0 := by
  unfold StrictMono at hy
  push Not at hy
  obtain ⟨i, j, hij, hji⟩ := hy
  unfold orderedDensity
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hij)
      (by rw [max_eq_left (sub_nonpos.mpr hji), zero_pow (by decide)]))

private theorem integral_orderedDensity {k : ℕ} (f : (Fin k → ℝ) → ℝ) :
    (∫ y in Set.Icc 0 1, orderedDensity y * f y) =
      ∫ y in orderedChamber 1, orderedDifferences y ^ 2 * f y := by
  rw [← setIntegral_congr_set (open_cube_ae_closed (k := k))]
  have hm : MeasurableSet (orderedChamber (k := k) 1) := (orderedChamber_open 1).measurableSet
  have hbox : MeasurableSet (Set.univ.pi fun _ : Fin k => Ioo (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hsub : orderedChamber (k := k) 1 ⊆ Set.univ.pi (fun _ => Ioo (0 : ℝ) 1) :=
    fun _ hy => Set.mem_univ_pi.mpr hy.2
  rw [← Set.inter_eq_right.mpr hsub, ← setIntegral_indicator hm]
  apply setIntegral_congr_fun hbox
  intro y hy
  dsimp only
  by_cases hmono : StrictMono y
  · have hmem : y ∈ orderedChamber 1 := ⟨hmono, Set.mem_univ_pi.mp hy⟩
    rw [Set.indicator_of_mem hmem, orderedDensity_eq hmono]
  · have hnot : y ∉ orderedChamber 1 := fun h => hmono h.1
    rw [Set.indicator_of_notMem hnot, orderedDensity_zero hmono, zero_mul]

/-- The ordered squared-Vandermonde law satisfies continuous FKG for
nonnegative increasing observables continuous on the closed unit cube. -/
theorem ordered_sqVandermonde_association {k : ℕ} {f g : (Fin k → ℝ) → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1))
    (hf₀ : ∀ y ∈ Set.Icc 0 1, 0 ≤ f y) (hg₀ : ∀ y ∈ Set.Icc 0 1, 0 ≤ g y)
    (hfm : MonotoneOn f (Set.Icc 0 1)) (hgm : MonotoneOn g (Set.Icc 0 1)) :
    (∫ y in orderedChamber 1, orderedDifferences y ^ 2 * f y) *
        (∫ y in orderedChamber 1, orderedDifferences y ^ 2 * g y) ≤
      (∫ y : Fin k → ℝ in orderedChamber 1, orderedDifferences y ^ 2) *
        (∫ y in orderedChamber 1, orderedDifferences y ^ 2 * (f y * g y)) := by
  have h := AiresKahn.integral_unitCube_fkg orderedDensity_continuous.continuousOn hf hg
    (fun y _ => orderedDensity_nonneg y) hf₀ hg₀ hfm hgm
    (fun x _ y _ => orderedDensity_lattice x y)
  have hmass := integral_orderedDensity (k := k) (fun _ => 1)
  simp only [mul_one] at hmass
  rwa [integral_orderedDensity f, integral_orderedDensity g, hmass,
    integral_orderedDensity (fun y => f y * g y)] at h

private theorem pairedReciprocal_monotoneOn {a c : ℝ}
    (ha : a < 1) (hc : c < 1) (hsum : 0 ≤ a + c) :
    MonotoneOn (fun t => reciprocalFactor a t * reciprocalFactor c t) (Set.Icc 0 1) := by
  intro s hs t ht hst
  have hsign : 0 ≤ a + c - a * c * (s + t) := by
    by_cases hprod : a * c ≤ 0
    · exact sub_nonneg.mpr
        ((mul_nonpos_of_nonpos_of_nonneg hprod (add_nonneg hs.1 ht.1)).trans hsum)
    · have hprod' := lt_of_not_ge hprod
      rcases mul_pos_iff.mp hprod' with ⟨ha₀, hc₀⟩ | ⟨ha₀, hc₀⟩
      · have hcap := mul_le_mul_of_nonneg_left (add_le_add hs.2 ht.2) hprod'.le
        have h₁ := mul_le_mul_of_nonneg_left hc.le ha₀.le
        have h₂ := mul_le_mul_of_nonneg_right ha.le hc₀.le
        linarith only [hcap, h₁, h₂]
      · exact ((add_neg ha₀ hc₀).not_ge hsum).elim
  change (1 - a * s)⁻¹ * (1 - c * s)⁻¹ ≤ (1 - a * t)⁻¹ * (1 - c * t)⁻¹
  rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev]
  apply (inv_le_inv₀
    (mul_pos (compactDenominator_pos hc hs) (compactDenominator_pos ha hs))
    (mul_pos (compactDenominator_pos hc ht) (compactDenominator_pos ha ht))).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hst) hsign]

private theorem compactTilt_monotoneOn {k : ℕ} {a c : Fin k → ℝ}
    (ha : ∀ i, a i < 1) (hc : ∀ i, c i < 1) (hsum : ∀ i, 0 ≤ a i + c i) :
    MonotoneOn (compactTilt a c) (Set.Icc 0 1) := by
  intro y hy z hz hyz
  unfold compactTilt
  have hnonneg (i j : Fin k) :
      0 ≤ reciprocalFactor (a i) (y j) * reciprocalFactor (c i) (y j) :=
    mul_nonneg (inv_pos.mpr (compactDenominator_pos (ha i) ⟨hy.1 j, hy.2 j⟩)).le
      (inv_pos.mpr (compactDenominator_pos (hc i) ⟨hy.1 j, hy.2 j⟩)).le
  refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ => hnonneg i j)
    (fun i _ => Finset.prod_le_prod₀ (fun j _ => hnonneg i j) (fun j _ => ?_))
  exact pairedReciprocal_monotoneOn (ha i) (hc i) (hsum i)
    ⟨hy.1 j, hy.2 j⟩ ⟨hz.1 j, hz.2 j⟩ (hyz j)

/-- Every nonnegative integer power sum has at least its untilted mean under
the compact law of the continued Cauchy compound, including at both endpoints. -/
theorem continuedCauchyCompound_powerSum_comparison {k : ℕ}
    (N m b : ℝ) (hN : 0 < N) (hm : 0 < m) (hb : b ∈ Set.Icc (-N) N)
    (U X : Fin k → ℝ) (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m)
    (r : ℕ) :
    let a := fun i => (m + b - U i) / (N + m)
    let c := fun i => (m - b - X i) / (N + m)
    (∫ y : Fin k → ℝ in orderedChamber 1, orderedDifferences y ^ 2 * (∑ j, y j ^ r)) /
        compactNormalizer (0 : Fin k → ℝ) 0 ≤
      (∫ y in orderedChamber 1, orderedDifferences y ^ 2 * (compactTilt a c y * (∑ j, y j ^ r))) /
        compactNormalizer a c := by
  dsimp only
  let a (i : Fin k) := (m + b - U i) / (N + m)
  let c (i : Fin k) := (m - b - X i) / (N + m)
  let powerSum (y : Fin k → ℝ) : ℝ := ∑ j, y j ^ r
  have hM := add_pos hN hm
  have ha (i) : a i < 1 :=
    (div_lt_iff₀ hM).mpr (by linarith [hb.2, (hU.2 i).1])
  have hc (i) : c i < 1 :=
    (div_lt_iff₀ hM).mpr (by linarith [hb.1, (hX.2 i).1])
  have hsum (i) : 0 ≤ a i + c i := by
    dsimp [a, c]
    rw [← add_div]
    exact div_nonneg (by linarith [(hU.2 i).2, (hX.2 i).2]) hM.le
  have hp : Continuous powerSum :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow r
  have hp₀ (y : Fin k → ℝ) (hy : y ∈ Set.Icc 0 1) : 0 ≤ powerSum y :=
    Finset.sum_nonneg fun j _ => pow_nonneg (hy.1 j) _
  have hpm : MonotoneOn powerSum (Set.Icc 0 1) :=
    fun _ hy _ _ hyz => Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hy.1 j) (hyz j) r
  have hassoc := ordered_sqVandermonde_association (compactTilt_continuousOn ha hc)
    hp.continuousOn (fun _ hy => (compactTilt_pos ha hc hy).le) hp₀
    (compactTilt_monotoneOn ha hc hsum) hpm
  apply (div_le_div_iff₀ (compactNormalizer_pos _ _ (by simp) (by simp))
    (compactNormalizer_pos a c ha hc)).mpr
  have hbase : compactNormalizer (0 : Fin k → ℝ) 0 =
      ∫ y : Fin k → ℝ in orderedChamber 1, orderedDifferences y ^ 2 := by
    simp [compactNormalizer, compactTilt, reciprocalFactor]
  rw [hbase]
  simpa only [compactNormalizer, mul_comm] using hassoc

end

end D5.S3.Analytic.Fourier.CauchyCompoundMoment
