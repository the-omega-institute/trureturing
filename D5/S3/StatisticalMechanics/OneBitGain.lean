/- GID: D5/S3/StatisticalMechanics/OneBitGain
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/OneBitGain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A reversible bit stage gives positive drift for matching labels and bounds the loss otherwise. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import D5.S3.StatisticalMechanics.FiniteStateWorkPathBound
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A finite-time gain for a binary observer potential.

The engine is fixed before the incoming cell is chosen. The observer's label
enters the potential alone. This is the first stage of the construction in
trureturing-research #495 for the question in Merhav, arXiv:2611.33984v1,
§7.3. The proof uses a two-term minorant of the matrix exponential and
an explicit bound on its remaining row mass. The series expansion
comes from FiniteStateWorkPathBound.exp_hasSum_entry. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.StatisticalMechanics.OneBitGain

/-- Uniform lower bounds on all four conditional one-step increments
of the potential in the class containing the current segment. -/
private theorem four_cell_drift (h r : ℝ) (hr : 0 < r) (hh : r ≤ h) :
    r / 96 < h * (Real.exp (-2) / 2 - 1 / 32) ∧
    r / 96 < h * (Real.exp (-2) / 2) ∧
    r / 96 < h * (Real.exp (-1) / 32) ∧
    r / 96 < h * (Real.exp (-1) / 2) := by
  have he := Real.exp_one_lt_three
  have h1 : (1 : ℝ) / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _) he
  have h2 : (1 : ℝ) / 9 < Real.exp (-2) := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
    nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h1)]
  have hh0 := hr.trans_le hh
  have l1 := mul_lt_mul_of_pos_left h1 hh0
  have l2 := mul_lt_mul_of_pos_left h2 hh0
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- A Poisson update with tail cost at most three times its tail probability. -/
private theorem conditional_drift (τ r one tail increment gain : ℝ)
    (hτ : 0 < τ) (hr : 0 < r)
    (hp : τ / 2 ≤ one) (ht : tail ≤ τ ^ 2 / 2)
    (hg : r / 96 ≤ increment)
    (hs : one * increment - 3 * tail ≤ gain) :
    τ * r / 192 - 3 * τ ^ 2 / 2 ≤ gain := by
  have hle := mul_le_mul hp hg (by positivity) (by linarith)
  linarith

theorem fixed_parameter_gap
    (r q τ : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1 / 2)
    (hq : 1 ≤ q) (hτ : τ = r / (1000 * q)) :
    0 < τ ∧
    τ ≤ 1 / 2000 ∧
    τ * r / 300 ≤ τ * r / 192 - 3 * τ ^ 2 / 2 ∧
    3 * τ + τ * r / 300 ≤ 1 / (4 * q) := by
  have hqpos : 0 < q := by linarith
  have hτpos : 0 < τ := by
    rw [hτ]
    exact div_pos hr (by positivity)
  have hτq : τ * (1000 * q) = r := by
    rw [hτ]
    exact div_mul_cancel₀ _ (by positivity)
  have hsmall : 1000 * τ ≤ r := by
    nlinarith [mul_nonneg hτpos.le (sub_nonneg.mpr hq)]
  have hτbound : τ ≤ 1 / 2000 := by
    linarith
  refine ⟨hτpos, hτbound, ?_, ?_⟩
  · have hs := mul_le_mul_of_nonneg_left hsmall hτpos.le
    nlinarith [mul_pos hτpos hr]
  · apply (le_div_iff₀ (by positivity : 0 < 4 * q)).2
    have hprod : 0 < τ * q := mul_pos hτpos hqpos
    have hs := mul_le_mul_of_nonneg_left hr' hprod.le
    nlinarith

end D5.S3.StatisticalMechanics.OneBitGain

namespace D5.S3.StatisticalMechanics.OneBitGain

open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation

abbrev Cell := Bool × Bool

def correction : Cell → ℝ
  | (false, _) => 1
  | (true, false) => 0
  | (true, true) => 2

def conductance : Cell → Cell → ℝ
  | (false, _), (true, true) => 1 / 2
  | (true, true), (false, _) => 1 / 2
  | (false, false), (true, false) => 1 / 32
  | (true, false), (false, false) => 1 / 32
  | _, _ => 0

private theorem conductance_symm (x y : Cell) : conductance x y = conductance y x := by
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  cases i <;> cases u <;> cases j <;> cases v <;> rfl

private theorem conductance_bounds (x y : Cell) :
    0 ≤ conductance x y ∧ conductance x y ≤ 1 / 2 := by
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  cases i <;> cases u <;> cases j <;> cases v <;> norm_num [conductance]

private theorem correction_nonneg (x : Cell) : 0 ≤ correction x := by
  rcases x with ⟨i,u⟩
  cases i <;> cases u <;> norm_num [correction]

variable {B : Type*} (π : B → ℝ) (label : B → Bool)

def tag (x : B × Bool) : Cell := (label x.1, x.2)

def energy (x : B × Bool) : ℝ :=
  -Real.log (π x.1) + correction (tag label x)

def weight (x y : B × Bool) : ℝ :=
  conductance (tag label x) (tag label y) * Real.exp (-energy π label y)

private theorem weight_balance (x y : B × Bool) :
    weight π label x y * Real.exp (-energy π label x) =
      weight π label y x * Real.exp (-energy π label y) := by
  unfold weight
  rw [conductance_symm (tag label x) (tag label y)]
  ring

private theorem weight_bounds (hπ : ∀ b, 0 < π b) (x y : B × Bool) :
    0 ≤ weight π label x y ∧ weight π label x y ≤ π y.1 / 2 := by
  have hc := conductance_bounds (tag label x) (tag label y)
  have he : Real.exp (-energy π label y) ≤ π y.1 := by
    calc
      _ ≤ Real.exp (Real.log (π y.1)) := by
          apply Real.exp_le_exp.mpr
          unfold energy
          linarith [correction_nonneg (tag label y)]
      _ = _ := Real.exp_log (hπ _)
  refine ⟨mul_nonneg hc.1 (Real.exp_pos _).le, ?_⟩
  unfold weight
  calc
    _ ≤ (1/2) * π y.1 := mul_le_mul hc.2 he (Real.exp_pos _).le (by norm_num)
    _ = _ := by ring

variable [Fintype B] [DecidableEq B]

private theorem exit_sum_le (hπ : ∀ b, 0 < π b) (hs : ∑ b, π b = 1)
    (x : B × Bool) : ∑ y, weight π label x y ≤ 1 := by
  calc
    _ ≤ ∑ y : B × Bool, π y.1 / 2 :=
      Finset.sum_le_sum fun y _ => (weight_bounds π label hπ x y).2
    _ = ∑ b, π b := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      norm_num
      <;> ring
    _ = 1 := hs

def rates : Matrix (B × Bool) (B × Bool) ℝ :=
  fun x y => weight π label x y - if y = x then ∑ z, weight π label x z else 0

def bitGenerator : Generator (B × Bool) where
  energy := energy π label
  rates := rates π label
  offDiagonal_nonneg := by
    intro x y h
    simp only [rates, if_neg (Ne.symm h), sub_zero]
    exact mul_nonneg (conductance_bounds _ _).1 (Real.exp_pos _).le
  rowSum_zero := by
    intro x
    simp [rates, Finset.sum_sub_distrib]
  balance := by
    intro x y
    by_cases h : x = y
    · subst y
      rfl
    simp only [rates, if_neg h, if_neg (Ne.symm h), sub_zero]
    exact weight_balance π label x y

end D5.S3.StatisticalMechanics.OneBitGain

namespace D5.S3.StatisticalMechanics.OneBitGain

open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation

/-- Only the observer selects the majority label. -/
def potential (i : Bool) (z : Cell) : ℝ :=
  correction z - if i && z.2 then 3 else 0

private theorem potential_lower (i : Bool) (z w : Cell) :
    -3 ≤ potential i w - potential i z := by
  rcases z with ⟨a,b⟩
  rcases w with ⟨c,d⟩
  cases i <;> cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [potential, correction]

def slope : Cell → ℝ
  | (false, false) => Real.exp (-2) / 2 - 1 / 32
  | (false, true) => Real.exp (-2) / 2
  | (true, false) => Real.exp (-1) / 32
  | (true, true) => Real.exp (-1) / 2

private theorem slope_lower (z : Cell) (h r : ℝ) (hr : 0 < r) (hh : r ≤ h) :
    r / 96 < h * slope z := by
  obtain ⟨a,b,c,d⟩ := four_cell_drift h r hr hh
  rcases z with ⟨i,u⟩
  cases i <;> cases u
  · exact a
  · exact b
  · exact c
  · exact d

variable {B : Type*} (π : B → ℝ) (label : B → Bool)

private theorem boltzmann_weight (hπ : ∀ b, 0 < π b) (z w : B × Bool) :
    weight π label z w =
      conductance (tag label z) (tag label w) *
        (π w.1 * Real.exp (-correction (tag label w))) := by
  unfold weight energy
  rw [neg_add, neg_neg, Real.exp_add, Real.exp_log (hπ _)]

private theorem block_increment (hπ : ∀ b, 0 < π b) (z : B × Bool) (c : B) :
    (∑ v : Bool, weight π label z (c,v) *
      (potential (label z.1) (tag label (c,v)) - potential (label z.1) (tag label z))) =
      (if label c = label z.1 then 0 else π c) * slope (tag label z) := by
  rcases z with ⟨b,u⟩
  simp only [Fintype.sum_bool, boltzmann_weight π label hπ, tag]
  cases label b <;> cases u <;> cases label c <;>
    norm_num [conductance, potential, correction, slope] <;> ring

variable [Fintype B]

def oppositeMass (i : Bool) : ℝ := ∑ c, if label c = i then 0 else π c

variable [DecidableEq B]

def update : Matrix (B × Bool) (B × Bool) ℝ :=
  1 + (bitGenerator π label).rates

private theorem update_nonneg (hπ : ∀ b, 0 < π b) (hs : ∑ b, π b = 1)
    (z w : B × Bool) : 0 ≤ update π label z w := by
  change 0 ≤ (1 : Matrix (B × Bool) (B × Bool) ℝ) z w + rates π label z w
  rw [Matrix.one_apply, rates]
  have hw := (weight_bounds π label hπ z w).1
  by_cases h : z = w
  · subst w
    simp only [ite_true]
    linarith [exit_sum_le π label hπ hs z]
  · simpa [h, Ne.symm h] using hw

private theorem update_sum (z : B × Bool) : ∑ w, update π label z w = 1 := by
  simp [update, Matrix.add_apply, Finset.sum_add_distrib,
    (bitGenerator π label).rowSum_zero, Matrix.one_apply]

/-- A diagonal correction does not affect increments. -/
private theorem update_drift (hπ : ∀ b, 0 < π b) (z : B × Bool) :
    (∑ w, update π label z w *
      (potential (label z.1) (tag label w) - potential (label z.1) (tag label z))) =
      oppositeMass π label (label z.1) * slope (tag label z) := by
  calc
    _ = ∑ w, weight π label z w *
        (potential (label z.1) (tag label w) - potential (label z.1) (tag label z)) := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : z = w
      · subst w
        simp
      · simp [update, bitGenerator, rates, Matrix.one_apply, h, Ne.symm h]
    _ = _ := by
      rw [Fintype.sum_prod_type, oppositeMass, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => block_increment π label hπ z c

private theorem majority_update_gain (hπ : ∀ b, 0 < π b) (z : B × Bool)
    (r : ℝ) (hr : 0 < r) (hm : r ≤ oppositeMass π label (label z.1)) :
    r / 96 < ∑ w, update π label z w *
      (potential (label z.1) (tag label w) - potential (label z.1) (tag label z)) := by
  rw [update_drift π label hπ]
  exact slope_lower _ _ _ hr hm

end D5.S3.StatisticalMechanics.OneBitGain

namespace D5.S3.StatisticalMechanics.OneBitGain

open scoped BigOperators Matrix
open scoped Matrix.Norms.Operator

variable {X : Type*} [Fintype X] [DecidableEq X]

open private exp_hasSum_entry from D5.S3.StatisticalMechanics.FiniteStateWorkPathBound

/-- Every natural power of an entrywise nonnegative matrix is entrywise nonnegative. -/
private theorem pow_entry_nonneg (A : Matrix X X ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (n : ℕ) (x y : X) : 0 ≤ (A ^ n) x y := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih x k) (hA k y)

/-- Retaining the constant and linear terms gives an entrywise lower bound. -/
private theorem one_add_le_exp_entry (A : Matrix X X ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (x y : X) :
    (1 + A) x y ≤ NormedSpace.exp A x y := by
  let f : ℕ → ℝ := fun n => (n.factorial : ℝ)⁻¹ * (A ^ n) x y
  have hs : HasSum f (NormedSpace.exp A x y) := exp_hasSum_entry A x y
  have hf (n : ℕ) : 0 ≤ f n := by
    exact mul_nonneg (by positivity) (pow_entry_nonneg A hA n x y)
  calc
    (1 + A) x y = ∑ n ∈ Finset.range 2, f n := by
      simp [f, Finset.sum_range_succ, Matrix.add_apply, Nat.factorial]
    _ ≤ ∑' n : ℕ, f n :=
      hs.summable.sum_le_tsum (Finset.range 2) (fun n _ => hf n)
    _ = NormedSpace.exp A x y := hs.tsum_eq

/-- Adding a scalar multiple of the identity rescales the matrix exponential. -/
private theorem exp_add_scalar_identity (A : Matrix X X ℝ) (c : ℝ) :
    NormedSpace.exp (A + c • (1 : Matrix X X ℝ)) =
      Real.exp c • NormedSpace.exp A := by
  have hmap (r : ℝ) :
      algebraMap ℝ (Matrix X X ℝ) r = Matrix.diagonal (fun _ : X => r) := by
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
  rw [← Algebra.algebraMap_eq_smul_one]
  calc
    _ = NormedSpace.exp A *
        NormedSpace.exp (algebraMap ℝ (Matrix X X ℝ) c) :=
      Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_left c A).symm
    _ = NormedSpace.exp A * algebraMap ℝ (Matrix X X ℝ) (Real.exp c) := by
      rw [hmap c, Matrix.exp_diagonal, hmap (Real.exp c), Real.exp_eq_exp_ℝ]
      congr 2
      funext i
      exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : X => ℝ) i)
        (continuous_apply i) (fun _ : X => c)
    _ = _ := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one]

/-- The exact exponential shift from a generator to its one-step matrix. -/
private theorem exp_smul_generator_shift (Q : Matrix X X ℝ) (t : ℝ) :
    NormedSpace.exp (t • Q) =
      Real.exp (-t) • NormedSpace.exp (t • (1 + Q)) := by
  have hshift :
      t • (1 + Q) + (-t) • (1 : Matrix X X ℝ) = t • Q := by
    rw [smul_add, neg_smul, add_comm (t • (1 : Matrix X X ℝ)) (t • Q),
      add_assoc, add_neg_cancel, add_zero]
  calc
    NormedSpace.exp (t • Q) =
        NormedSpace.exp (t • (1 + Q) + (-t) • (1 : Matrix X X ℝ)) :=
      congrArg (fun A : Matrix X X ℝ => NormedSpace.exp A) hshift.symm
    _ = _ := exp_add_scalar_identity (t • (1 + Q)) (-t)

/-- The zero-update and one-update contributions bound the transition kernel
from below whenever the one-step matrix is entrywise nonnegative. -/
private theorem exp_smul_generator_entry_lower (Q : Matrix X X ℝ)
    (hQ : ∀ i j, 0 ≤ (1 + Q) i j) (t : ℝ) (ht : 0 ≤ t) (x y : X) :
    Real.exp (-t) * (1 + t • (1 + Q)) x y ≤
      NormedSpace.exp (t • Q) x y := by
  have hA (i j : X) : 0 ≤ (t • (1 + Q)) i j := by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg ht (hQ i j)
  rw [exp_smul_generator_shift, Matrix.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (one_add_le_exp_entry (t • (1 + Q)) hA x y)
    (Real.exp_pos (-t)).le

private theorem poisson_tail_le_sq_div_two (t : ℝ) (ht : 0 ≤ t) :
    1 - Real.exp (-t) * (1 + t) ≤ t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x => x ^ 2 / 2 + Real.exp (-x) * (1 + x)
  have hf (x : ℝ) : HasDerivAt f (x * (1 - Real.exp (-x))) x := by
    dsimp [f]
    convert (((hasDerivAt_id' x).pow 2).div_const (2 : ℝ)).add
      ((hasDerivAt_id' x).neg.exp.mul
        ((hasDerivAt_id' x).const_add (1 : ℝ))) using 1 <;>
      ring_nf <;> rfl
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg
    · exact fun x => (hf x).differentiableAt
    · intro x
      rw [(hf x).deriv]
      rcases le_total 0 x with hx | hx
      · exact mul_nonneg hx
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)))
      · exact mul_nonneg_of_nonpos_of_nonpos hx
          (sub_nonpos.mpr (Real.one_le_exp_iff.mpr (neg_nonneg.mpr hx)))
  have h := hmono ht
  have hzero : f 0 = 1 := by simp [f]
  rw [hzero] at h
  dsimp [f] at h
  linarith

private theorem half_le_exp_neg_of_le_one_div_2000 (t : ℝ) (ht : t ≤ 1 / 2000) :
    1 / 2 ≤ Real.exp (-t) := by
  linarith [Real.add_one_le_exp (-t)]

omit [DecidableEq X] in
private theorem increment_of_minorant
    (P Q : Matrix X X ℝ) (F : X → ℝ) (x : X)
    (hP : ∑ y, P x y = 1)
    (hminor : ∀ y, Q x y ≤ P x y)
    (hF : ∀ y, -3 ≤ F y - F x) :
    (∑ y, Q x y * (F y - F x)) - 3 * (1 - ∑ y, Q x y) ≤
      ∑ y, P x y * (F y - F x) := by
  have h :
      ∑ y, (-3 : ℝ) * (P x y - Q x y) ≤
        ∑ y, (P x y * (F y - F x) - Q x y * (F y - F x)) := by
    apply Finset.sum_le_sum
    intro y _
    rw [← sub_mul, mul_comm (-3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hF y) (sub_nonneg.mpr (hminor y))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hP,
    Finset.sum_sub_distrib] at h
  linarith

/-- The identity and one-update terms control the expected increment,
with a loss of at most three times the remaining mass. -/
private theorem increment_ge_one_update
    (P K : Matrix X X ℝ)
    (t : ℝ) (F : X → ℝ) (x : X)
    (hP : ∑ y, P x y = 1)
    (hKsum : ∑ y, K x y = 1)
    (hminor : ∀ y,
      Real.exp (-t) * ((1 : Matrix X X ℝ) x y + t * K x y) ≤
        P x y)
    (hF : ∀ y, -3 ≤ F y - F x) :
    Real.exp (-t) * t * (∑ y, K x y * (F y - F x)) -
        3 * (1 - Real.exp (-t) * (1 + t)) ≤
      ∑ y, P x y * (F y - F x) := by
  let Q : Matrix X X ℝ := Real.exp (-t) • (1 + t • K)
  have hQ (y : X) :
      Q x y = Real.exp (-t) * ((1 : Matrix X X ℝ) x y + t * K x y) := by
    simp only [Q, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hmass : ∑ y, Q x y = Real.exp (-t) * (1 + t) := by
    simp only [hQ, ← Finset.mul_sum, Finset.sum_add_distrib, hKsum]
    simp [Matrix.one_apply]
  have hid : ∑ y, (1 : Matrix X X ℝ) x y * (F y - F x) = 0 := by
    simp [Matrix.one_apply, ite_mul]
  have hinc :
      ∑ y, Q x y * (F y - F x) =
        Real.exp (-t) * t * (∑ y, K x y * (F y - F x)) := by
    calc
      _ = ∑ y, (Real.exp (-t) * ((1 : Matrix X X ℝ) x y * (F y - F x)) +
            Real.exp (-t) * t * (K x y * (F y - F x))) := by
              apply Finset.sum_congr rfl
              intro y _
              rw [hQ]
              ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hid, mul_zero, zero_add]
  have h := increment_of_minorant P Q F x
    hP (fun y => by rw [hQ]; exact hminor y) hF
  rw [hmass, hinc] at h
  exact h

/-- The identity term alone bounds the expected loss by three times
the elapsed time. -/
private theorem increment_ge_neg_three_mul
    (P : Matrix X X ℝ)
    (t : ℝ) (F : X → ℝ) (x : X)
    (hP : ∑ y, P x y = 1)
    (hminor : ∀ y,
      Real.exp (-t) * (1 : Matrix X X ℝ) x y ≤
        P x y)
    (hF : ∀ y, -3 ≤ F y - F x) :
    -3 * t ≤ ∑ y, P x y * (F y - F x) := by
  let Q : Matrix X X ℝ := Real.exp (-t) • (1 : Matrix X X ℝ)
  have hQ (y : X) :
      Q x y = Real.exp (-t) * (1 : Matrix X X ℝ) x y := by
    simp only [Q, Matrix.smul_apply, smul_eq_mul]
  have hmass : ∑ y, Q x y = Real.exp (-t) := by
    simp only [hQ, ← Finset.mul_sum]
    simp [Matrix.one_apply]
  have hinc : ∑ y, Q x y * (F y - F x) = 0 := by
    simp only [hQ, mul_assoc, ← Finset.mul_sum]
    simp [Matrix.one_apply, ite_mul]
  have h := increment_of_minorant P Q F x
    hP (fun y => by rw [hQ]; exact hminor y) hF
  rw [hmass, hinc] at h
  linarith [Real.add_one_le_exp (-t)]


open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation

variable {B : Type*} [Fintype B] [DecidableEq B]
  (π : B → ℝ) (label : B → Bool)

/-- Expected increase over the actual finite-time transition, conditional on
the exact incoming state. The parameter i is used in the analysis only. -/
noncomputable def gain (t : ℝ) (ht : 0 ≤ t) (i : Bool) (z : B × Bool) : ℝ :=
  ∑ w, ((bitGenerator π label).cycle t ht).kernel z w *
    (potential i (tag label w) - potential i (tag label z))

theorem actual_gain_lower (hπ : ∀ b, 0 < π b) (hs : ∑ b, π b = 1)
    (r q t : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 2) (hq : 1 ≤ q)
    (ht : t = r / (1000 * q)) (ht0 : 0 ≤ t)
    (hm : ∀ i, r ≤ oppositeMass π label i) (i : Bool) (z : B × Bool) :
    (if label z.1 = i then t * r / 300 else -(3 * t)) ≤ gain π label t ht0 i z := by
  let G := bitGenerator π label
  let P := (G.cycle t ht0).kernel
  let K := update π label
  let F := fun w : B × Bool => potential i (tag label w)
  have hP : ∑ y, P z y = 1 :=
    (Matrix.mem_rowStochastic_iff_sum.mp (G.cycle t ht0).stochastic).2 z
  have hK : ∀ x y, 0 ≤ K x y := update_nonneg π label hπ hs
  have hmnr (y : B × Bool) :
      Real.exp (-t) * ((1 : Matrix (B × Bool) (B × Bool) ℝ) z y +
        t * K z y) ≤ P z y :=
    exp_smul_generator_entry_lower G.rates hK t ht0 z y
  have hF (y : B × Bool) : -3 ≤ F y - F z := potential_lower i _ _
  split
  · rename_i hi
    obtain ⟨htpos, htmax, hmg, _⟩ := fixed_parameter_gap r q t hr hr' hq ht
    have hk : r / 96 ≤ ∑ w, K z w * (F w - F z) := by
      dsimp only [F]
      rw [← hi]
      exact (majority_update_gain π label hπ z r hr (hm _)).le
    have hone : t / 2 ≤ Real.exp (-t) * t := by
      linarith [mul_le_mul_of_nonneg_right (half_le_exp_neg_of_le_one_div_2000 t htmax) ht0]
    exact hmg.trans (conditional_drift t r _ _ _ _ htpos hr hone
      (poisson_tail_le_sq_div_two t ht0) hk
      (increment_ge_one_update P K t F z hP (update_sum π label z) hmnr hF))
  · have hzero (y : B × Bool) :
        Real.exp (-t) * (1 : Matrix (B × Bool) (B × Bool) ℝ) z y ≤ P z y :=
      le_trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg ht0 (hK z y))) (Real.exp_pos _).le) (hmnr y)
    rw [← neg_mul]
    exact increment_ge_neg_three_mul P t F z hP hzero hF

end D5.S3.StatisticalMechanics.OneBitGain

end
