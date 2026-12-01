/-!
Finite explicit Möbius rational-dilation approximants.

This is a source-only candidate.  The definitions preserve the literal
dictionary `phi (n/k)`, with all parameter arithmetic performed in `ℚ` and
then coerced to `ℝ`.  The canonical Möbius divisor identity is proved from
Mathlib's Dirichlet-convolution inverse.  The real-floor bridge and the
interval-integral statements are recorded as exact propositions below; they
are deliberately not postulated as theorems.
-/

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RHFiniteMobiusRationalDilation

open Set
open MeasureTheory
open scoped BigOperators ArithmeticFunction.Moebius

/-! ## Literal dictionary and finite coefficients -/

def muQ (k : ℕ) : ℚ := (ArithmeticFunction.moebius k : ℚ)

def muR (k : ℕ) : ℝ := (muQ k : ℝ)

/-- The literal atom `({αu} - u) / u`, with `α` a rational parameter. -/
def phi (α : ℚ) (u : ℝ) : ℝ :=
  (Int.fract ((α : ℝ) * u) - u) / u

/-- Rational Möbius coefficient `m_n = ∑_{1≤k≤n} μ(k)/k`, written with a
range so that the successor recurrence is supplied directly by
`Finset.sum_range_succ`. -/
def m (n : ℕ) : ℚ :=
  ∑ j in Finset.range n,
    muQ (j + 1) / ((j + 1 : ℕ) : ℚ)

def M (n : ℕ) : ℚ :=
  ∑ j in Finset.range n, muQ (j + 1)

def A (n : ℕ) : ℚ := (n : ℚ) * m n - M n

/-! ## Pointwise functions -/

def H (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j in Finset.range n,
    muR (j + 1) * phi ((n : ℚ) / ((j + 1 : ℕ) : ℚ)) u

def floorMoebiusSum (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j in Finset.range n,
    muR (j + 1) *
      (Int.floor
        ((((n : ℚ) / ((j + 1 : ℕ) : ℚ) : ℚ) : ℝ) * u) : ℝ)

def indicatorThreshold (n : ℕ) (u : ℝ) : ℝ :=
  if 1 ≤ (n : ℝ) * u then 1 else 0

/-- The half-open block `u⁻¹ 1_[1/(n+1),1/n)`. -/
def e (n : ℕ) (u : ℝ) : ℝ :=
  u⁻¹ * (Ico (1 / ((n + 1 : ℕ) : ℝ)) (1 / ((n : ℕ) : ℝ))).indicator
    (fun _ : ℝ => (1 : ℝ)) u

def S (N : ℕ) : ℚ :=
  ∑ j in Finset.range N, (m (j + 1)) ^ 2

def F (N : ℕ) (u : ℝ) : ℝ :=
  (S N : ℝ)⁻¹ *
    ∑ j in Finset.range N,
      (m (j + 1) : ℝ) * (H (j + 2) u - H (j + 1) u)

/-! ## Proven finite arithmetic and algebraic identities -/

@[simp]
theorem m_zero : m 0 = 0 := by
  simp [m]

@[simp]
theorem M_zero : M 0 = 0 := by
  simp [M]

theorem m_succ (n : ℕ) :
    m (n + 1) = m n + muQ (n + 1) / ((n + 1 : ℕ) : ℚ) := by
  simp [m, Finset.sum_range_succ]

theorem M_succ (n : ℕ) :
    M (n + 1) = M n + muQ (n + 1) := by
  simp [M, Finset.sum_range_succ]

theorem A_succ_sub (n : ℕ) : A (n + 1) - A n = m n := by
  have hq : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  simp only [A, m_succ, M_succ, Nat.cast_add, Nat.cast_one]
  field_simp [hq]
  ring

theorem phi_floor_form (α : ℚ) {u : ℝ} (hu : u ≠ 0) :
    phi α u = (α : ℝ) - 1 -
      (Int.floor ((α : ℝ) * u) : ℝ) / u := by
  rw [phi, Int.fract]
  field_simp [hu]
  ring

theorem rational_parameter_ge_one {n j : ℕ} (hjn : j < n) :
    (1 : ℚ) ≤ (n : ℚ) / ((j + 1 : ℕ) : ℚ) := by
  have hle : j + 1 ≤ n := Nat.succ_le_of_lt hjn
  have hpos : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by positivity
  apply (le_div_iff₀ hpos).2
  exact_mod_cast hle

/- The canonical supplier is evaluated exactly as in the pinned D5 source:
`coe_moebius_mul_coe_zeta` followed by `coe_mul_zeta_apply`. -/
theorem moebius_divisor_sum_eq_indicator (q : ℕ) :
    (∑ d in q.divisors, muQ d) = if q = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℚ => f q)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℚ))
  simpa only [muQ, ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.intCoe_apply, ArithmeticFunction.one_apply] using h

/-! The following identity is an exact source theorem once the real-floor
bridge is supplied.  The finite-sum rearrangement itself is intentionally
kept as a proposition, so this file never treats the bridge as an assumed
theorem. -/

def MobiusFloorBridge : Prop :=
  ∀ {n : ℕ} {u : ℝ}, 0 < n → u ∈ Ioo 0 1 →
    floorMoebiusSum n u = indicatorThreshold n u

def AReal (n : ℕ) : ℝ :=
  ∑ j in Finset.range n,
    muR (j + 1) *
      ((((n : ℚ) / ((j + 1 : ℕ) : ℚ) : ℚ) : ℝ) - 1)

theorem H_eq_AReal_sub_floor (n : ℕ) {u : ℝ} (hu : u ≠ 0) :
    H n u = AReal n - floorMoebiusSum n u / u := by
  classical
  simp only [H, AReal, floorMoebiusSum]
  simp_rw [phi_floor_form _ hu]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-! This is the harmless coercion-normalization boundary between the explicit
real finite sum and the rational definition of `A`.  It has an exact target,
but remains an implementation obligation in the source-only packet. -/
def ARealization : Prop := ∀ n : ℕ, AReal n = (A n : ℝ)

theorem H_eq_A_sub_indicator
    (hA : ARealization) (hbridge : MobiusFloorBridge)
    {n : ℕ} {u : ℝ} (hn : 0 < n) (hu : u ∈ Ioo 0 1) :
    H n u = (A n : ℝ) - u⁻¹ * indicatorThreshold n u := by
  have hu0 : u ≠ 0 := ne_of_gt hu.1
  rw [H_eq_AReal_sub_floor n hu0, hA n, hbridge hn hu]
  field_simp [hu0]
  ring

/-! The exact endpoint step is separated from the algebraic recurrence.  This
keeps `[1/(n+1),1/n)` explicit and makes the n=1 boundary visible. -/
def IndicatorStep : Prop :=
  ∀ {n : ℕ} {u : ℝ}, 1 ≤ n → u ∈ Ioo 0 1 →
    indicatorThreshold (n + 1) u - indicatorThreshold n u =
      (Ico (1 / ((n + 1 : ℕ) : ℝ)) (1 / ((n : ℕ) : ℝ))).indicator
        (fun _ : ℝ => (1 : ℝ)) u

theorem H_step_of_pointwise
    (hA : ARealization) (hbridge : MobiusFloorBridge)
    (hstep : IndicatorStep) {n : ℕ} {u : ℝ}
    (hn : 1 ≤ n) (hu : u ∈ Ioo 0 1) :
    H (n + 1) u - H n u = (m n : ℝ) - e n u := by
  have h1 := H_eq_A_sub_indicator hA hbridge (n := n + 1) (u := u)
    (by omega) hu
  have h0 := H_eq_A_sub_indicator hA hbridge (n := n) (u := u)
    (by omega) hu
  have hA' : ((A (n + 1) : ℚ) : ℝ) - (A n : ℝ) = (m n : ℝ) := by
    exact_mod_cast A_succ_sub n
  rw [h1, h0, hA']
  rw [hstep hn hu]
  field_simp [ne_of_gt hu.1]
  ring

/-! ## Exact remaining finite and L² obligations (unproved propositions) -/

def ARealizationAndBridge : Prop := ARealization ∧ MobiusFloorBridge

def BlockIntegralStatement : Prop :=
  ∀ {n : ℕ}, 1 ≤ n →
    (∫ u in Ioo (0 : ℝ) 1, (e n u) ^ 2) = 1

def BlockOrthogonalityStatement : Prop :=
  ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → m ≠ n →
    (∫ u in Ioo (0 : ℝ) 1, e m u * e n u) = 0

def FiniteErrorStatement : Prop :=
  ∀ {N : ℕ}, 1 ≤ N →
    (∫ u in Ioo (0 : ℝ) 1,
      (1 - F N u) ^ 2) = (1 : ℝ) / (S N : ℝ)

def F3Explicit (u : ℝ) : ℝ :=
  (6 * phi 2 u + 6 * phi 3 u - 6 * phi (3 / 2) u +
      3 * phi 4 u - 3 * phi (4 / 3) u) / 23

def F3ExpansionStatement : Prop := ∀ u : ℝ, F 3 u = F3Explicit u

def F3ErrorStatement : Prop :=
  (∫ u in Ioo (0 : ℝ) 1, (1 - F 3 u) ^ 2) = (18 : ℝ) / 23

theorem m_one : m 1 = 1 := by
  simp [m, muQ, ArithmeticFunction.moebius_apply_one]

theorem m_two : m 2 = 1 / 2 := by
  have hp : Nat.Prime 2 := by norm_num
  simp [m, muQ, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime hp]

theorem m_three : m 3 = 1 / 6 := by
  have hp : Nat.Prime 3 := by norm_num
  simp [m, muQ, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime hp]

theorem S_three : S 3 = 23 / 18 := by
  simp [S, m_one, m_two, m_three]

/-! No theorem below is claimed for `ARealization`, `MobiusFloorBridge`,
`IndicatorStep`, or the interval statements.  The exact propositions are
the implementation checklist for the next native-validation pass. -/

end RHFiniteMobiusRationalDilation
