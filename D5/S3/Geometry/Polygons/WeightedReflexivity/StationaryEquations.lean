/- GID: D5/S3/Geometry/Polygons/WeightedReflexivity/StationaryEquations
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A convergent sequence of regularized solutions satisfies one system of stationary equations. -/

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Sequences
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! A convergent sequence of regularized solutions satisfies one system of stationary equations. -/

section

namespace ReflexivityWalk

open Filter Set
open scoped BigOperators Topology

private def violation (x : ℝ) : ℝ := (min x 0)^2

private theorem violation_nonneg (x : ℝ) : 0 ≤ violation x := sq_nonneg _

private theorem violation_eq_zero {x : ℝ} : violation x = 0 ↔ 0 ≤ x := by
  by_cases h : x < 0
  · simp [violation, min_eq_left h.le, h.ne, not_le_of_gt h]
  · simp [violation, le_of_not_gt h]

private theorem continuous_violation : Continuous violation :=
  (continuous_id.min continuous_const).pow _

private theorem hasDerivAt_violation (x : ℝ) : HasDerivAt violation (2 * min x 0) x := by
  by_cases hn : x < 0
  · rw [min_eq_left hn.le]
    have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2*x) x := by
      simpa using (hasDerivAt_id x).fun_pow 2
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hn] with y hy
    exact congrArg (fun t : ℝ => t^2) (min_eq_left (mem_Iio.mp hy).le)
  by_cases hp : 0 < x
  · rw [min_eq_right hp.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hp] with y hy
    simp [violation, min_eq_right (mem_Ioi.mp hy).le]
  have hx : x = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  subst x
  rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_left_right]
  have hsquare : HasDerivAt (fun y : ℝ => y^2) 0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
  constructor
  · have hle : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono 0 (fun y hy => ne_of_lt (mem_Iio.mp hy))
    apply (hsquare.tendsto_slope.mono_left hle).congr'
    filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with y hy
    simp [slope, violation, min_eq_left (mem_Iio.mp hy).le]
  · have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono 0 (fun y hy => ne_of_gt (mem_Ioi.mp hy))
    apply ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).tendsto_slope.mono_left hle).congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
    simp [slope, violation, min_eq_right (mem_Ioi.mp hy).le]

private def energy {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, (x i)^6

private theorem energy_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ energy x :=
  Finset.sum_nonneg fun i _ => even_two.mul_right 3 |>.pow_nonneg (x i)

private theorem coord_pow_le_energy {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    (x i)^6 ≤ energy x :=
  Finset.single_le_sum (f := fun j => (x j)^6)
    (fun j _ => even_two.mul_right 3 |>.pow_nonneg (x j)) (Finset.mem_univ i)

private theorem continuous_energy {ι : Type*} [Fintype ι] :
    Continuous (energy : (ι → ℝ) → ℝ) := by
  unfold energy
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow _

private theorem compact_energy_sublevel {ι : Type*} [Fintype ι] (x₀ : ι → ℝ) :
    IsCompact {x : ι → ℝ | energy x ≤ energy x₀} := by
  apply (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := -(energy x₀ + 1))
    (b := energy x₀ + 1)).of_isClosed_subset
    (isClosed_le continuous_energy continuous_const)
  intro y hy
  let C := energy x₀ + 1
  have hC : 1 ≤ C := by dsimp [C]; linarith [energy_nonneg x₀]
  have hCpow : energy x₀ < C^6 := by
    have hh : C ≤ C^6 := by
      simpa using pow_le_pow_right₀ hC (show 1 ≤ (6 : ℕ) by decide)
    dsimp [C] at *
    linarith
  rw [mem_univ_pi]
  intro i
  change y i ∈ Icc (-C) C
  rw [mem_Icc, ← abs_le]
  by_contra! hn
  have h := pow_lt_pow_left₀ hn (by linarith : 0 ≤ C) (by decide : (6 : ℕ) ≠ 0)
  have ha : |y i|^6 = (y i)^6 := by
    rw [← abs_pow]
    exact abs_of_nonneg ((show Even (6 : ℕ) by decide).pow_nonneg (y i))
  rw [ha] at h
  exact (not_lt_of_ge ((coord_pow_le_energy y i).trans hy)) (hCpow.trans h)

private def cost {ι α : Type*} [Fintype ι] [Fintype α]
    (p : α → (ι → ℝ) → ℝ) (ε : ℝ) (x : ι → ℝ) : ℝ :=
  (∑ a, violation (p a x)) + ε * energy x

private theorem exists_regularized_minimum {ι α : Type*} [Fintype ι] [Fintype α]
    {p : α → (ι → ℝ) → ℝ} (hc : ∀ a, Continuous (p a))
    {ε : ℝ} (hε : 0 < ε) (x₀ : ι → ℝ) (h₀ : ∀ a, 0 ≤ p a x₀) :
    ∃ x, IsMinOn (cost p ε) univ x ∧ energy x ≤ energy x₀ ∧
      ∀ a, violation (p a x) ≤ ε * energy x₀ := by
  let B : Set (ι → ℝ) := {x | energy x ≤ energy x₀}
  have hcompact : IsCompact B := compact_energy_sublevel x₀
  have hcont : Continuous (cost p ε) :=
    (continuous_finsetSum _ fun a _ => continuous_violation.comp (hc a)).add
      (continuous_const.mul continuous_energy)
  have hx₀ : x₀ ∈ B := show energy x₀ ≤ energy x₀ from le_rfl
  obtain ⟨x,hx,hmin⟩ := hcompact.exists_isMinOn ⟨x₀, hx₀⟩ hcont.continuousOn
  have hbase : cost p ε x₀ = ε * energy x₀ := by
    simp [cost, fun a => violation_eq_zero.mpr (h₀ a)]
  have hx0 : cost p ε x ≤ ε * energy x₀ := (hmin hx₀).trans_eq hbase
  refine ⟨x, ?_, hx, ?_⟩
  · intro y _
    by_cases hy : y ∈ B
    · exact hmin hy
    · have h₁ : ε * energy x₀ ≤ ε * energy y :=
        mul_le_mul_of_nonneg_left (le_of_not_ge (show ¬energy y ≤ energy x₀ from hy)) hε.le
      have h₂ : 0 ≤ ∑ a, violation (p a y) :=
        Finset.sum_nonneg fun a _ => violation_nonneg _
      change cost p ε x ≤ cost p ε y
      unfold cost at hx0 ⊢
      linarith
  · intro a
    have hax : violation (p a x) ≤ ∑ b, violation (p b x) :=
      Finset.single_le_sum (fun b _ => violation_nonneg (p b x)) (Finset.mem_univ a)
    have hxx := mul_nonneg hε.le (energy_nonneg x)
    unfold cost at hx0
    linarith


open MvPolynomial

noncomputable def intPolynomialValue {ι : Type*} (x : ι → ℝ) :
    MvPolynomial ι ℤ →+* ℝ :=
  eval₂Hom (Int.castRingHom ℝ) x

private theorem continuous_intPolynomialValue {ι : Type*} (p : MvPolynomial ι ℤ) :
    Continuous (fun x => intPolynomialValue x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [intPolynomialValue, eval₂Hom_C] using
      (continuous_const : Continuous fun _ : ι → ℝ => Int.castRingHom ℝ a)
  | add p q hp hq =>
    simpa only [map_add, Pi.add_apply] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [map_mul, intPolynomialValue, eval₂Hom_X', Pi.mul_apply] using hp.fun_mul (continuous_apply i)

private theorem hasDerivAt_intPolynomialValue_update {ι : Type*} [DecidableEq ι]
    (p : MvPolynomial ι ℤ) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun y => intPolynomialValue (Function.update x i y) p)
      (intPolynomialValue x (pderiv i p)) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [pderiv_C, map_zero, intPolynomialValue, eval₂Hom_C] using
      hasDerivAt_const (x i) (Int.castRingHom ℝ a)
  | add p q hp hq =>
    simpa only [map_add, Pi.add_apply] using hp.fun_add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun y => intPolynomialValue (Function.update x i y) (X j))
        (intPolynomialValue x (pderiv i (X j))) (x i) := by
      by_cases h : j = i
      · subst j
        simp only [intPolynomialValue, eval₂Hom_X', Function.update_self, pderiv_X_self, map_one]
        exact hasDerivAt_id (x i)
      · simpa only [intPolynomialValue, eval₂Hom_X', Function.update_of_ne h, pderiv_X_of_ne h, map_zero] using
          hasDerivAt_const (x i) (x j)
    simpa only [pderiv_mul, map_add, map_mul, Function.update_eq_self, add_comm, mul_comm, Pi.mul_apply] using
      hp.fun_mul hj

private noncomputable def activeSquare {α ι : Type*}
    (p : α → MvPolynomial ι ℤ) (active : Finset α) : MvPolynomial ι ℤ :=
  ∑ a ∈ active, p a ^ 2

private theorem stationary_of_regularized_min {α ι : Type*} [Fintype α] [Fintype ι]
    (p : α → MvPolynomial ι ℤ) (ε : ℝ) (x : ι → ℝ)
    (hm : IsMinOn (cost (fun a y => intPolynomialValue y (p a)) ε) univ x)
    (i : ι) :
    let active := Finset.univ.filter (fun a => intPolynomialValue x (p a) < 0)
    ε * (6 * (x i)^5) + intPolynomialValue x (pderiv i (activeSquare p active)) = 0 := by
  classical
  let v : ℝ → ι → ℝ := Function.update x i
  have hv : v (x i) = x := Function.update_eq_self i x
  let d := ∑ a, (2 * min (intPolynomialValue x (p a)) 0) * intPolynomialValue x (pderiv i (p a))
  have hpenalty : HasDerivAt (fun y => ∑ a, violation (intPolynomialValue (v y) (p a))) d (x i) := by
    apply HasDerivAt.fun_sum
    intro a _
    have hu := hasDerivAt_intPolynomialValue_update (p a) x i
    change HasDerivAt (fun y => intPolynomialValue (v y) (p a)) _ _ at hu
    have hh := (hasDerivAt_violation (intPolynomialValue (v (x i)) (p a))).comp (x i) hu
    rw [hv] at hh
    exact hh
  have henergy : HasDerivAt (fun y => energy (v y)) (6 * (x i)^5) (x i) := by
    have hsum : HasDerivAt (fun y => ∑ j, (v y j)^6)
        (∑ j, if j = i then 6 * (x i)^5 else 0) (x i) := by
      apply HasDerivAt.fun_sum
      intro j _
      by_cases h : j = i
      · subst j
        simpa [v] using (hasDerivAt_id (x i)).fun_pow 6
      · simpa [v, h, Function.update_of_ne h] using hasDerivAt_const (x i) ((x j)^6)
    simpa only [energy, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hsum
  have hder : HasDerivAt (fun y => cost (fun a y => intPolynomialValue y (p a)) ε (v y))
      (d + ε * (6 * (x i)^5)) (x i) :=
    hpenalty.fun_add (henergy.const_mul ε)
  have hmin : IsMinOn (fun y => cost (fun a y => intPolynomialValue y (p a)) ε (v y)) univ (x i) := by
    intro y _
    change cost (fun a y => intPolynomialValue y (p a)) ε (v (x i)) ≤ _
    rw [hv]
    exact hm (mem_univ (v y))
  have hz := (hmin.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hder
  have hd : intPolynomialValue x (pderiv i (activeSquare p (Finset.univ.filter
      (fun a => intPolynomialValue x (p a) < 0)))) = d := by
    simp only [activeSquare, map_sum, Finset.sum_filter, d]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hn : intPolynomialValue x (p a) < 0
    · simp only [hn, ite_true, min_eq_left hn.le, pderiv_pow, map_mul, Nat.reduceSub,
        pow_one]
      rw [map_natCast]
      rfl
    · simp [hn, min_eq_right (le_of_not_gt hn)]
  dsimp
  rw [hd, add_comm]
  exact hz

/-- Feasible weak polynomial inequalities have a feasible limit of positive
regularizations obeying one fixed system of polynomial stationary equations. -/
theorem stationary_approximation {α ι : Type*} [Fintype α] [Fintype ι]
    (p : α → MvPolynomial ι ℤ) (x₀ : ι → ℝ)
    (h₀ : ∀ a, 0 ≤ intPolynomialValue x₀ (p a)) :
    ∃ (q : ι → ℝ) (x : ℕ → ι → ℝ) (t : ℕ → ℝ) (active : Finset α),
      (∀ a, 0 ≤ intPolynomialValue q (p a)) ∧
      Tendsto x atTop (𝓝 q) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ l, 0 < t l) ∧
      ∀ l i, t l * (x l i)^5 +
        intPolynomialValue (x l) (pderiv i (∑ a ∈ active, p a ^ 2)) = 0 := by
  classical
  let ε : ℕ → ℝ := fun l => 1 / ((l : ℝ) + 1)
  have hε (l : ℕ) : 0 < ε l := by
    dsimp [ε]
    positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose x hmin henergy herr using fun l => exists_regularized_minimum
    (fun a => continuous_intPolynomialValue (p a)) (hε l) x₀ h₀
  obtain ⟨q, _, φ, hφ, hq⟩ := (compact_energy_sublevel x₀).tendsto_subseq
    (x := x) (fun l => henergy l)
  have hfeas (a : α) : 0 ≤ intPolynomialValue q (p a) := by
    apply violation_eq_zero.mp
    apply le_antisymm _ (violation_nonneg _)
    have hleft : Tendsto (fun l => violation (intPolynomialValue (x (φ l)) (p a)))
        atTop (𝓝 (violation (intPolynomialValue q (p a)))) :=
      (continuous_violation.comp (continuous_intPolynomialValue (p a))).continuousAt.tendsto.comp hq
    have hright : Tendsto (fun l => ε (φ l) * energy x₀) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_apply] using (ht.comp hφ.tendsto_atTop).mul_const (energy x₀)
    exact le_of_tendsto_of_tendsto' hleft hright (fun l => herr (φ l) a)
  let active : ℕ → Finset α := fun l =>
    Finset.univ.filter (fun a => intPolynomialValue (x (φ l)) (p a) < 0)
  obtain ⟨A, hA⟩ : ∃ A : Finset α, ∃ᶠ l in atTop, active l = A :=
    frequently_exists.mp (Frequently.of_forall (fun l => ⟨active l, rfl⟩))
  choose θ hθge hθ using frequently_atTop.mp hA
  have hθt : Tendsto θ atTop atTop := tendsto_atTop_mono hθge tendsto_id
  refine ⟨q, x ∘ φ ∘ θ, (fun l => 6 * ε (φ (θ l))), A, hfeas, hq.comp hθt, ?_, ?_, ?_⟩
  · simpa only [mul_zero, Function.comp_apply] using ((ht.comp hφ.tendsto_atTop).comp hθt).const_mul (6 : ℝ)
  · intro l
    exact mul_pos (by norm_num) (hε _)
  · intro l i
    have hs := stationary_of_regularized_min p (ε (φ (θ l))) (x (φ (θ l)))
      (hmin (φ (θ l))) i
    change ε (φ (θ l)) * (6 * x (φ (θ l)) i ^ 5) +
      intPolynomialValue (x (φ (θ l))) (pderiv i (activeSquare p (active (θ l)))) = 0 at hs
    rw [hθ l] at hs
    simpa only [Function.comp_apply, activeSquare, ← mul_assoc, mul_comm (6 : ℝ) (ε _)]
      using hs




end ReflexivityWalk

end

section

namespace ReflexivityWalk

open scoped BigOperators Polynomial
open Polynomial

/-- The sum of a nonnegative weight over the coefficients of a polynomial. -/
def coefficientLength {R : Type*} [Semiring R] (w : R → ℕ) (p : R[X]) : ℕ :=
  p.sum (fun _ a => w a)

theorem coefficientLength_add {R : Type*} [Semiring R] {w : R → ℕ}
    (hzero : w 0 = 0) (hadd : ∀ a b, w (a+b) ≤ w a + w b) (p q : R[X]) :
    coefficientLength w (p+q) ≤ coefficientLength w p + coefficientLength w q := by
  classical
  let s := p.support ∪ q.support
  unfold coefficientLength
  rw [sum_eq_of_subset _ (fun _ => hzero) (show (p+q).support ⊆ s from support_add),
    sum_eq_of_subset _ (fun _ => hzero) (show p.support ⊆ s from Finset.subset_union_left),
    sum_eq_of_subset _ (fun _ => hzero) (show q.support ⊆ s from Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by simpa only [coeff_add] using hadd (p.coeff n) (q.coeff n)

theorem coefficientLength_sum {R J : Type*} [Semiring R] {w : R → ℕ}
    (hzero : w 0 = 0) (hadd : ∀ a b, w (a+b) ≤ w a + w b)
    (s : Finset J) (p : J → R[X]) :
    coefficientLength w (∑ j ∈ s, p j) ≤ ∑ j ∈ s, coefficientLength w (p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficientLength]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (coefficientLength_add hzero hadd _ _).trans (Nat.add_le_add_left ih _)

theorem coefficientLength_coeff {R : Type*} [Semiring R] {w : R → ℕ}
    (hzero : w 0 = 0) (p : R[X]) (n : ℕ) : w (p.coeff n) ≤ coefficientLength w p := by
  classical
  by_cases h : n ∈ p.support
  · exact Finset.single_le_sum (f := fun j => w (p.coeff j))
      (fun _ _ => Nat.zero_le _) h
  · simp [notMem_support_iff.mp h, hzero]

theorem coefficientLength_mul {R : Type*} [Semiring R] {w : R → ℕ}
    (hzero : w 0 = 0) (hadd : ∀ a b, w (a+b) ≤ w a + w b)
    (hmul : ∀ a b, w (a*b) ≤ w a * w b) (p q : R[X]) :
    coefficientLength w (p*q) ≤ coefficientLength w p * coefficientLength w q := by
  classical
  have hterm (i j : ℕ) :
      coefficientLength w (monomial (i+j) (p.coeff i*q.coeff j)) ≤
        w (p.coeff i) * w (q.coeff j) := by
    unfold coefficientLength
    rw [sum_monomial_index _ _ (show (fun (_ : ℕ) a => w a) (i+j) 0 = 0 from hzero)]
    exact hmul (p.coeff i) (q.coeff j)
  calc
    _ = coefficientLength w (∑ i ∈ p.support, ∑ j ∈ q.support,
        monomial (i+j) (p.coeff i * q.coeff j)) := by
      rw [mul_eq_sum_sum]
      rfl
    _ ≤ ∑ i ∈ p.support, coefficientLength w (∑ j ∈ q.support,
        monomial (i+j) (p.coeff i * q.coeff j)) := coefficientLength_sum hzero hadd _ _
    _ ≤ ∑ i ∈ p.support, w (p.coeff i) * coefficientLength w q := by
      apply Finset.sum_le_sum
      intro i _
      change _ ≤ w (p.coeff i) * (∑ j ∈ q.support, w (q.coeff j))
      rw [Finset.mul_sum]
      exact (coefficientLength_sum hzero hadd _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
    _ = _ := (Finset.sum_mul ..).symm

def integerLength (p : ℤ[X]) : ℕ := coefficientLength Int.natAbs p

noncomputable def bivariateLength (p : ℤ[X][X]) : ℕ := coefficientLength integerLength p

@[simp] theorem integerLength_zero : integerLength 0 = 0 := by simp [integerLength, coefficientLength]

theorem integerLength_add (p q : ℤ[X]) :
    integerLength (p+q) ≤ integerLength p + integerLength q :=
  coefficientLength_add rfl Int.natAbs_add_le _ _

theorem integerLength_mul (p q : ℤ[X]) :
    integerLength (p*q) ≤ integerLength p * integerLength q :=
  coefficientLength_mul rfl Int.natAbs_add_le (fun a b => (Int.natAbs_mul a b).le) _ _

theorem integerLength_sum {J : Type*} (s : Finset J) (p : J → ℤ[X]) :
    integerLength (∑ j ∈ s, p j) ≤ ∑ j ∈ s, integerLength (p j) :=
  coefficientLength_sum rfl Int.natAbs_add_le s p

@[simp] theorem integerLength_monomial (n : ℕ) (a : ℤ) :
    integerLength (monomial n a) = a.natAbs := by
  simp [integerLength, coefficientLength]

@[simp] theorem integerLength_one : integerLength 1 = 1 := by
  simpa only [monomial_zero_left, C_1, Int.natAbs_one] using integerLength_monomial 0 1

@[simp] theorem bivariateLength_zero : bivariateLength 0 = 0 := by simp [bivariateLength, coefficientLength]

theorem bivariateLength_add (p q : ℤ[X][X]) :
    bivariateLength (p+q) ≤ bivariateLength p + bivariateLength q :=
  coefficientLength_add integerLength_zero integerLength_add _ _

theorem bivariateLength_mul (p q : ℤ[X][X]) :
    bivariateLength (p*q) ≤ bivariateLength p * bivariateLength q :=
  coefficientLength_mul integerLength_zero integerLength_add integerLength_mul _ _

theorem bivariateLength_sum {J : Type*} (s : Finset J) (p : J → ℤ[X][X]) :
    bivariateLength (∑ j ∈ s, p j) ≤ ∑ j ∈ s, bivariateLength (p j) :=
  coefficientLength_sum integerLength_zero integerLength_add s p

@[simp] theorem bivariateLength_monomial (n : ℕ) (a : ℤ[X]) :
    bivariateLength (monomial n a) = integerLength a := by
  simp [bivariateLength, coefficientLength]

theorem bivariateLength_coeff (p : ℤ[X][X]) (i j : ℕ) :
    ((p.coeff i).coeff j).natAbs ≤ bivariateLength p :=
  (coefficientLength_coeff rfl (p.coeff i) j).trans
    (coefficientLength_coeff integerLength_zero p i)

theorem bivariate_coefficient_swap (P : ℤ[X][X]) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, coeff_add, hP, hQ]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [map_add, coeff_add, ha, hb]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m = i <;> by_cases hj : n = j <;> simp [coeff_monomial, hi, hj]


end ReflexivityWalk

end

section

namespace ReflexivityWalk

open scoped BigOperators Polynomial
open Finset

def exponentWeight {ι : Type*} [Fintype ι] (u : ι → ℕ) : ℕ := ∑ i, u i

def monomialPoint {ι R : Type*} [Fintype ι] [CommMonoid R] (x : ι → R) (u : ι → ℕ) : R :=
  ∏ i, x i ^ u i

abbrev BasisExponents (ι : Type*) := ι → Fin 5

def basisExponent {ι : Type*} (v : BasisExponents ι) : ι → ℕ := fun i => (v i).val

private theorem monomialPoint_add {ι R : Type*} [Fintype ι] [CommMonoid R]
    (x : ι → R) (u v : ι → ℕ) :
    monomialPoint x (fun j => u j + v j) = monomialPoint x u * monomialPoint x v := by
  simp only [monomialPoint, pow_add]
  exact Finset.prod_mul_distrib

private theorem monomialPoint_update {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid R]
    (x : ι → R) (u : ι → ℕ) (i : ι) (h : 5 ≤ u i) :
    monomialPoint x u = monomialPoint x (Function.update u i (u i - 5)) * (x i)^5 := by
  have hfun : (fun j => x j ^ Function.update u i (u i - 5) j) =
      Function.update (fun j => x j ^ u j) i (x i ^ (u i - 5)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  unfold monomialPoint
  rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => x j ^ u j) (Finset.mem_univ i)]
  rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h, Finset.sdiff_singleton_eq_erase]

private theorem exponentWeight_replacement_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℕ) (i : ι) (h : 5 ≤ u i) (hv : exponentWeight v ≤ 3) :
    exponentWeight (fun j => Function.update u i (u i - 5) j + v j) < exponentWeight u := by
  unfold exponentWeight at *
  rw [Finset.sum_add_distrib, Finset.sum_update_of_mem (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ u (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  omega

/-- A monic fifth-power system with cubic tails has a common finite monomial
spanning family at every solution. The coefficients are formed over the given
ring and can therefore be specialized at any real value of a parameter. -/
theorem exists_monomial_reduction {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (tail : ι → α → ι → ℕ) (c : ι → α → ℤ[X])
    (hdegree : ∀ i a, exponentWeight (tail i a) ≤ 3)
    (B : ℕ) (hB : 1 ≤ B) (hc : ∀ i, (∑ a, integerLength (c i a)) ≤ B) (u : ι → ℕ) :
    ∃ b : BasisExponents ι → ℤ[X],
      (∀ v, integerLength (b v) ≤ B ^ exponentWeight u) ∧
      ∀ (R' : Type*) [CommSemiring R'] (f : ℤ[X] →+* R') (x : ι → R'),
        (∀ i, (x i)^5 = ∑ a, f (c i a) * monomialPoint x (tail i a)) →
        monomialPoint x u = ∑ v, f (b v) * monomialPoint x (basisExponent v) := by
  classical
  refine (measure exponentWeight).wf.induction
    (C := fun u => ∃ b : BasisExponents ι → ℤ[X],
      (∀ v, integerLength (b v) ≤ B ^ exponentWeight u) ∧
      ∀ (R' : Type _) [CommSemiring R'] (f : ℤ[X] →+* R') (x : ι → R'),
        (∀ i, (x i)^5 = ∑ a, f (c i a) * monomialPoint x (tail i a)) →
        monomialPoint x u = ∑ v, f (b v) * monomialPoint x (basisExponent v)) u ?_
  intro u ih
  by_cases hu : ∀ i, u i < 5
  · let v : BasisExponents ι := fun i => ⟨u i, hu i⟩
    refine ⟨fun w => if w = v then 1 else 0, ?_, ?_⟩
    · intro w
      change integerLength (if w = v then 1 else 0) ≤ _
      split_ifs
      · simpa only [integerLength_one] using one_le_pow₀ hB
      · simp
    intro R' _ f x _
    simp
    rfl
  · push Not at hu
    obtain ⟨i,hi⟩ := hu
    let w : α → ι → ℕ := fun a j => Function.update u i (u i - 5) j + tail i a j
    have hw (a : α) : exponentWeight (w a) < exponentWeight u :=
      exponentWeight_replacement_lt u (tail i a) i hi (hdegree i a)
    choose b hb_length hb using fun a =>
      ih (w a) (show (measure exponentWeight).rel (w a) u from hw a)
    refine ⟨fun v => ∑ a, c i a * b a v, ?_, ?_⟩
    · intro v
      have hpos : 0 < exponentWeight u := by
        unfold exponentWeight
        have hle := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      calc
        _ ≤ ∑ a, integerLength (c i a * b a v) := integerLength_sum _ _
        _ ≤ ∑ a, integerLength (c i a) * B^(exponentWeight u - 1) := by
          apply Finset.sum_le_sum
          intro a _
          exact (integerLength_mul _ _).trans (Nat.mul_le_mul_left _
            ((hb_length a v).trans (Nat.pow_le_pow_right (by omega) (by have := hw a; omega))))
        _ = (∑ a, integerLength (c i a)) * B^(exponentWeight u - 1) := (Finset.sum_mul ..).symm
        _ ≤ B * B^(exponentWeight u - 1) := Nat.mul_le_mul_right _ (hc i)
        _ = B ^ exponentWeight u := by rw [← pow_succ', Nat.sub_add_cancel hpos]
    intro R' _ f x he
    rw [monomialPoint_update x u i hi, he i, Finset.mul_sum]
    conv_lhs =>
      arg 2
      ext a
      rw [mul_left_comm, ← monomialPoint_add, hb a R' f x he, Finset.mul_sum]
    simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]


end ReflexivityWalk

end

section

namespace ReflexivityWalk

open scoped BigOperators Polynomial
open MvPolynomial

abbrev CubicExponents (ι : Type*) [Fintype ι] :=
  {v : ι → Fin 4 // exponentWeight (fun i => (v i).val) ≤ 3}

def cubicExponent {ι : Type*} [Fintype ι] (v : CubicExponents ι) : ι → ℕ := fun i => (v.1 i).val

noncomputable def asFinsupp {ι : Type*} [Fintype ι] (u : ι → ℕ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm u

@[simp] theorem asFinsupp_apply {ι : Type*} [Fintype ι] (u : ι → ℕ) (i : ι) :
    asFinsupp u i = u i := by
  simp [asFinsupp]

private theorem sum_exponent_eq {ι : Type*} [Fintype ι] (m : ι →₀ ℕ) :
    m.sum (fun _ e => e) = exponentWeight m :=
  m.sum_fintype _ (fun _ => rfl)

private theorem cubicExponent_injective {ι : Type*} [Fintype ι] :
    Function.Injective (cubicExponent : CubicExponents ι → ι → ℕ) := by
  intro a b hab
  apply Subtype.ext
  funext i
  exact Fin.ext (congrFun hab i)

theorem cubic_full_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℤ)
    (hp : p.totalDegree ≤ 3) (x : ι → ℝ) :
    intPolynomialValue x p =
      ∑ v : CubicExponents ι, (p.coeff (asFinsupp (cubicExponent v)) : ℝ) *
        monomialPoint x (cubicExponent v) := by
  classical
  have himage : p.support ⊆ Finset.univ.image
      (fun v : CubicExponents ι => asFinsupp (cubicExponent v)) := by
    intro m hm
    have hdeg := (sum_exponent_eq m).symm ▸ (le_totalDegree hm).trans hp
    have hb (i : ι) : m i < 4 := by
      have hh : m i ≤ exponentWeight m :=
        Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    let v : CubicExponents ι := ⟨fun i => ⟨m i, hb i⟩, hdeg⟩
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, by ext; simp [cubicExponent, v]⟩
  have hinj : Function.Injective (fun v : CubicExponents ι => asFinsupp (cubicExponent v)) :=
    Finsupp.equivFunOnFinite.symm.injective.comp cubicExponent_injective
  change MvPolynomial.eval₂ (Int.castRingHom ℝ) x p = _
  rw [MvPolynomial.eval₂_eq]
  have hprod (m : ι →₀ ℕ) : (∏ i ∈ m.support, x i ^ m i) = monomialPoint x m :=
    m.prod_fintype (fun i e => x i ^ e) (fun _ => pow_zero _)
  simp_rw [hprod]
  simp only [Int.coe_castRingHom]
  let summand (m : ι →₀ ℕ) := (p.coeff m : ℝ) * monomialPoint x m
  change ∑ m ∈ p.support, summand m = _
  rw [Finset.sum_subset himage (f := summand) (by
    intro m _ hm
    simp [summand, MvPolynomial.notMem_support_iff.mp hm])]
  rw [Finset.sum_image (by intro a _ b _ h; exact hinj h)]
  apply Finset.sum_congr rfl
  intro v _
  congr 1

theorem partial_derivative_cubic {ι : Type*} [Fintype ι] (i : ι)
    (p : MvPolynomial ι ℤ) (hd : p.totalDegree ≤ 4) :
    (pderiv i p).totalDegree ≤ 3 := by
  classical
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  have hcoeff : (pderiv i p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_pderiv] at hcoeff
  have hmem : m + Finsupp.single i 1 ∈ p.support :=
    MvPolynomial.mem_support_iff.mpr fun h => hcoeff (by rw [h, zero_mul])
  have hsum := (le_totalDegree hmem).trans hd
  rw [sum_exponent_eq] at hsum ⊢
  have hadd : exponentWeight (⇑(m + Finsupp.single i 1 : ι →₀ ℕ)) = exponentWeight m + 1 := by
    unfold exponentWeight
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
    simp
  omega

noncomputable def scaledTailCoefficient {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℤ) (v : CubicExponents ι) : ℤ[X] :=
  Polynomial.C (-p.coeff (asFinsupp (cubicExponent v))) *
    Polynomial.X ^ (4 - exponentWeight (cubicExponent v))

theorem scaled_stationary_equations {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → MvPolynomial ι ℤ) (hp : ∀ i, (p i).totalDegree ≤ 3)
    (t : ℝ) (x : ι → ℝ) (h : ∀ i, t * (x i)^5 + intPolynomialValue x (p i) = 0) (i : ι) :
    (t * x i)^5 = ∑ v : CubicExponents ι,
      (scaledTailCoefficient (p i) v).eval₂ (Int.castRingHom ℝ) t *
        monomialPoint (fun j => t * x j) (cubicExponent v) := by
  classical
  have hv (v : CubicExponents ι) :
      monomialPoint (fun j => t * x j) (cubicExponent v) =
        t ^ exponentWeight (cubicExponent v) * monomialPoint x (cubicExponent v) := by
    simp only [monomialPoint, mul_pow, Finset.prod_mul_distrib, exponentWeight,
      Finset.prod_pow_eq_pow_sum]
  have hterm (v : CubicExponents ι) :
      (scaledTailCoefficient (p i) v).eval₂ (Int.castRingHom ℝ) t *
          monomialPoint (fun j => t*x j) (cubicExponent v) =
        -(t^4) * ((p i).coeff (asFinsupp (cubicExponent v)) * monomialPoint x (cubicExponent v)) := by
    rw [scaledTailCoefficient, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X, map_neg, Int.coe_castRingHom, hv]
    have hv' : 4 - exponentWeight (cubicExponent v) + exponentWeight (cubicExponent v) = 4 :=
      Nat.sub_add_cancel (v.2.trans (by decide))
    calc
      _ = -(t^(4 - exponentWeight (cubicExponent v)) * t^(exponentWeight (cubicExponent v))) *
          ((p i).coeff (asFinsupp (cubicExponent v)) * monomialPoint x (cubicExponent v)) := by ring
      _ = _ := by rw [← pow_add, hv']
  simp_rw [hterm, ← Finset.mul_sum, ← cubic_full_sum _ (hp i), mul_pow]
  have he := congrArg (fun z : ℝ => t^4 * z) (h i)
  simp only [mul_add, mul_zero] at he
  linear_combination he


end ReflexivityWalk

end
