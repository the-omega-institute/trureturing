/- GID: D5/S3/Geometry/UnitQuaternions/PrimeClockMomentQuotient
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PrimeClockMomentQuotient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two native exposures determine a three-moment quotient with sharp fourth-moment ambiguity. -/

import D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance
import Mathlib.Tactic
import D5.S3.Analytic.Probability.BernoulliTriangularLimits
import Mathlib.Topology.UnitInterval
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.PrimeClockMomentQuotient
open MeasureTheory
open scoped BigOperators

/-- The coefficients of the general one-clock probability generating polynomial. -/
def bitCoefficient (p : ℝ) (b : Bool) : ℝ :=
  (D5.S3.Analytic.Probability.BernoulliTriangularLimits.bernoulliPGF p).coeff b.toNat

private theorem bitCoefficient_eq (p : ℝ) (b : Bool) :
    bitCoefficient p b = if b then p else 1-p := by
  cases b <;> simp [bitCoefficient,
    D5.S3.Analytic.Probability.BernoulliTriangularLimits.bernoulliPGF, Polynomial.coeff_one]

open scoped Quaternion
open D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
open D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance (avg)

namespace NativeTable

def toggle (a d : Address) : Address := (a.1 ^^ d.1, a.2.1 ^^ d.2.1, a.2.2 ^^ d.2.2)
def rel (a d : Address) : ℍ[ℝ] := unit (toggle a d) * star (unit a)

inductive Mark | scalar | i | j | k
  deriving DecidableEq

def component (m : Mark) (q : ℍ[ℝ]) : ℝ :=
  match m with
  | .scalar => q.re
  | .i => q.imI
  | .j => q.imJ
  | .k => q.imK

/-- The selected coordinate angle is a pure signed axis iff its absolute value is one.
The convention includes the two possible signs of the relative quaternion. -/
def hit (m : Mark) (a d : Address) : ℝ :=
  if (component m (rel a d))^2 = 1 then 1 else 0

def expected (m : Mark) (d : Address) : ℝ :=
  match m, d with
  | .scalar, (false,false,false) => 1
  | .i, (true,true,false) => 1/2
  | .i, (true,false,true) => 1/2
  | .j, (true,true,false) => 1/2
  | .j, (false,true,true) => 1/2
  | .k, (true,false,true) => 1/2
  | .k, (false,true,true) => 1/2
  | _, _ => 0

set_option maxHeartbeats 1200000 in
private theorem native_frequencies (m : Mark) (d : Address) :
    avg (fun a => hit m a d) = expected m d := by
  obtain ⟨i,j,k⟩ := d
  simp only [avg, Fintype.sum_bool]
  cases m <;> cases i <;> cases j <;> cases k <;>
    norm_num [hit, expected, component, rel, toggle, unit, sign,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

end NativeTable

namespace RelativeClock

/-- Moment vector in normalized elapsed time. -/
structure Moment where
  m₁ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  deriving DecidableEq

/-- Probabilities of zero, the three doubletons (axes i,j), and no tripleton. -/
def noneCell (a b c : ℝ) (m : Moment) : ℝ :=
  1 - (a+b+c)*m.m₁ + (a*b+a*c+b*c)*m.m₂ - a*b*c*m.m₃

def pairCell (a b c : ℝ) (m : Moment) : ℝ := a*b*m.m₂ - a*b*c*m.m₃

/-- Frequencies of identity and the three half-turns among relative rotations of uniform
initial native addresses. The conditional mass of a doubleton splits equally over its axes. -/
def read (a b c : ℝ) (m : Moment) : ℝ × ℝ × ℝ × ℝ :=
  (noneCell a b c m,
   (pairCell a b c m + pairCell a c b m)/2,
   (pairCell a b c m + pairCell b c a m)/2,
   (pairCell a c b m + pairCell b c a m)/2)

/-- Distinct rates at the first and third axes expose the second moment directly. -/
private theorem second_difference (a b c : ℝ) (m : Moment) :
    (read a b c m).2.2.2 - (read a b c m).2.1 = b*(c-a)*m.m₂/2 := by
  unfold read pairCell
  ring

private theorem sum_halves (a b c : ℝ) (m : Moment) :
    (read a b c m).2.1 + (read a b c m).2.2.1 + (read a b c m).2.2.2 =
    (a*b+a*c+b*c)*m.m₂ - 3*a*b*c*m.m₃ := by
  unfold read pairCell
  ring

private theorem recover {a b c : ℝ} (nonzero : a*b*c ≠ 0) (distinct : c ≠ a) (sum_ne : a+b+c≠0) :
    Function.Injective (read a b c) := by
  intro u v same
  have left := congrArg (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2-z.2.1) same
  change (read a b c u).2.2.2-(read a b c u).2.1 =
    (read a b c v).2.2.2-(read a b c v).2.1 at left
  rw [second_difference,second_difference] at left
  have hb : b ≠ 0 := fun bad => nonzero (by simp [bad])
  have h₂ : u.m₂ = v.m₂ := mul_left_cancel₀ (mul_ne_zero hb (sub_ne_zero.mpr distinct))
    (by linarith)
  have middle := congrArg (fun z : ℝ × ℝ × ℝ × ℝ => z.2.1+z.2.2.1+z.2.2.2) same
  change (read a b c u).2.1 + (read a b c u).2.2.1 + (read a b c u).2.2.2 =
    (read a b c v).2.1 + (read a b c v).2.2.1 + (read a b c v).2.2.2 at middle
  rw [sum_halves,sum_halves,h₂] at middle
  have h₃ : u.m₃ = v.m₃ := mul_left_cancel₀ nonzero (by nlinarith only [middle])
  have first := congrArg Prod.fst same
  change noneCell a b c u=noneCell a b c v at first
  unfold noneCell at first
  rw [h₂,h₃] at first
  have h₁ : u.m₁ = v.m₁ := mul_left_cancel₀ sum_ne (by linarith)
  cases u; cases v; congr

end RelativeClock

namespace RelativeClock

private theorem swap23 (a b c : ℝ) (m : Moment) :
    read a c b m = ((read a b c m).1, (read a b c m).2.1,
      (read a b c m).2.2.2, (read a b c m).2.2.1) := by
  unfold read pairCell noneCell
  congr 2 <;> ring

private theorem same_zero (z : ℝ) (h : Function.Injective (read z z z)) : False := by
  let u : Moment := ⟨2*z^2/3,z,1⟩
  let v : Moment := ⟨0,0,0⟩
  have eqv : read z z z u = read z z z v := by
    simp only [read,noneCell,pairCell,u,v]
    apply Prod.ext
    · ring
    · apply Prod.ext
      · ring
      · apply Prod.ext <;> ring
  have eq := congrArg Moment.m₃ (h eqv)
  change (1:ℝ) = 0 at eq
  norm_num at eq

private theorem injective_iff (a b c : ℝ) : Function.Injective (read a b c) ↔
    a*b*c ≠ 0 ∧ a+b+c ≠ 0 ∧ ¬(a=b ∧ b=c) := by
  constructor
  · intro h
    constructor
    · intro bad
      let u : Moment := ⟨0,0,1⟩
      let v : Moment := ⟨0,0,0⟩
      have eqv : read a b c u = read a b c v := by
        have h' : a*c*b = 0 := by linarith only [show a*c*b=a*b*c by ring,bad]
        have h'' : b*c*a = 0 := by linarith only [show b*c*a=a*b*c by ring,bad]
        simp [read,noneCell,pairCell,u,v,bad,h',h'']
      have eq := congrArg Moment.m₃ (h eqv)
      change (1:ℝ)=0 at eq
      norm_num at eq
    · constructor
      · intro bad
        let u : Moment := ⟨1,0,0⟩
        let v : Moment := ⟨0,0,0⟩
        have eqv : read a b c u = read a b c v := by
          simp [read,noneCell,pairCell,u,v,bad]
        have eq := congrArg Moment.m₁ (h eqv)
        change (1:ℝ)=0 at eq
        norm_num at eq
      · rintro ⟨rfl,rfl⟩
        exact same_zero _ h
  · rintro ⟨hn,hs,hall⟩
    by_cases hca : c=a
    · have hba : b≠a := by
        intro e
        exact hall ⟨e.symm,e.trans hca.symm⟩
      intro u v huv
      apply recover (a:=a) (b:=c) (c:=b) (by rwa [mul_right_comm]) hba
        (by rwa [add_right_comm])
      rw [swap23 a b c u, swap23 a b c v, huv]
    · exact recover hn hca hs

end RelativeClock

namespace Endpoints
open NativeTable
open RelativeClock

/-- Map a law on difference addresses to actual identity/half-turn frequencies. -/
def endpoint (w : Address → ℝ) (m : Mark) :=
  ∑ d, w d * avg (fun a => hit m a d)

def observed (w : Address → ℝ) :=
  (endpoint w .scalar, endpoint w .i, endpoint w .j, endpoint w .k)

private theorem pushforward (w : Address → ℝ) :
    observed w = (w (false,false,false),
      (w (true,true,false) + w (true,false,true))/2,
      (w (true,true,false) + w (false,true,true))/2,
      (w (true,false,true) + w (false,true,true))/2) := by
  simp only [observed, endpoint, native_frequencies, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [expected, mul_zero, mul_one, zero_add, add_zero]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · ring
    · apply Prod.ext <;> ring

private theorem pushforward_at (w : Address → ℝ) (a b c : ℝ) (m : Moment)
    (h₀ : w (false,false,false) = noneCell a b c m)
    (h₁₂ : w (true,true,false) = pairCell a b c m)
    (h₁₃ : w (true,false,true) = pairCell a c b m)
    (h₂₃ : w (false,true,true) = pairCell b c a m) :
    observed w = read a b c m := by
  rw [pushforward,h₀,h₁₂,h₁₃,h₂₃]
  rfl

end Endpoints


namespace ClockMask

/-- The normalized duration interval, including both endpoints. -/
abbrev I := ↥unitInterval

/-- Three flip indicators in a fixed order. -/
abbrev Bits := D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment.Address

/-- The raw normalized duration moment of order `n`. -/
def moment (μ : Measure I) (n : ℕ) : ℝ := ∫ x, (x : ℝ) ^ n ∂μ

/-- The conditional product weight of a mask at dwell time `L * x`. -/
def cellWeight (L r s t : ℝ) (x : I) (b : Bits) : ℝ :=
  bitCoefficient (r * (L * (x : ℝ))) b.1 *
    bitCoefficient (s * (L * (x : ℝ))) b.2.1 *
    bitCoefficient (t * (L * (x : ℝ))) b.2.2

/-- The full eight-cell law obtained by mixing over normalized durations. -/
def cellLaw (μ : Measure I) (L r s t : ℝ) (b : Bits) : ℝ :=
  ∫ x, cellWeight L r s t x b ∂μ

private theorem integrable_continuous (μ : Measure I) [IsFiniteMeasure μ]
    {f : I → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integrable_cellWeight (μ : Measure I) [IsFiniteMeasure μ]
    (L r s t : ℝ) (b : Bits) : Integrable (fun x => cellWeight L r s t x b) μ := by
  apply integrable_continuous
  rcases b with ⟨b₁, b₂, b₃⟩
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp only [cellWeight, bitCoefficient_eq,
    Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private theorem bernoulliMass_affine (g x : ℝ) (b : Bool) :
    bitCoefficient (g * x) b =
      bitCoefficient 0 b + (bitCoefficient g b - bitCoefficient 0 b) * x := by
  cases b
  · simp [bitCoefficient_eq]
    ring
  · simp [bitCoefficient_eq]

/-- Each conditional cell weight is a polynomial of degree at most three. -/
private theorem cellWeight_eq_cubic (L r s t : ℝ) (b : Bits) :
    ∃ c₀ c₁ c₂ c₃ : ℝ, ∀ x : I,
      cellWeight L r s t x b = c₀ + c₁ * (x : ℝ) + c₂ * (x : ℝ)^2 + c₃ * (x : ℝ)^3 := by
  let a₀ := bitCoefficient 0 b.1
  let b₀ := bitCoefficient 0 b.2.1
  let d₀ := bitCoefficient 0 b.2.2
  let a₁ := bitCoefficient (r * L) b.1 - a₀
  let b₁ := bitCoefficient (s * L) b.2.1 - b₀
  let d₁ := bitCoefficient (t * L) b.2.2 - d₀
  refine ⟨a₀ * b₀ * d₀, a₁ * b₀ * d₀ + a₀ * b₁ * d₀ + a₀ * b₀ * d₁,
    a₁ * b₁ * d₀ + a₁ * b₀ * d₁ + a₀ * b₁ * d₁, a₁ * b₁ * d₁, ?_⟩
  intro x
  unfold cellWeight
  rw [← mul_assoc r L, ← mul_assoc s L, ← mul_assoc t L,
    bernoulliMass_affine (r * L), bernoulliMass_affine (s * L),
    bernoulliMass_affine (t * L)]
  change (a₀ + a₁ * (x : ℝ)) * (b₀ + b₁ * (x : ℝ)) * (d₀ + d₁ * (x : ℝ)) = _
  ring

/-- Integration of a cubic against a probability law uses only its first three moments. -/
private theorem integral_cubic (μ : Measure I) [IsProbabilityMeasure μ] (c₀ c₁ c₂ c₃ : ℝ) :
    (∫ x : I, c₀ + c₁ * (x : ℝ) + c₂ * (x : ℝ)^2 + c₃ * (x : ℝ)^3 ∂μ) =
      c₀ + c₁ * moment μ 1 + c₂ * moment μ 2 + c₃ * moment μ 3 := by
  have h₀ : Integrable (fun _ : I => c₀) μ := integrable_const _
  have h₁ : Integrable (fun x : I => c₁ * (x : ℝ)) μ :=
    integrable_continuous μ (by fun_prop)
  have h₂ : Integrable (fun x : I => c₂ * (x : ℝ)^2) μ :=
    integrable_continuous μ (by fun_prop)
  have h₃ : Integrable (fun x : I => c₃ * (x : ℝ)^3) μ :=
    integrable_continuous μ (by fun_prop)
  have h₀₁ : Integrable (fun x : I => c₀ + c₁ * (x : ℝ)) μ := h₀.add h₁
  have h₀₁₂ : Integrable (fun x : I => c₀ + c₁ * (x : ℝ) + c₂ * (x : ℝ)^2) μ := h₀₁.add h₂
  rw [integral_add h₀₁₂ h₃, integral_add h₀₁ h₂, integral_add h₀ h₁,
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp [moment]

/-- The coefficients of the moment formula for a cell are independent of the duration law. -/
private theorem cellLaw_eq_moment_formula (L r s t : ℝ) (b : Bits) :
    ∃ c₀ c₁ c₂ c₃ : ℝ, ∀ (μ : Measure I) [IsProbabilityMeasure μ],
      cellLaw μ L r s t b = c₀ + c₁ * moment μ 1 + c₂ * moment μ 2 + c₃ * moment μ 3 := by
  obtain ⟨c₀, c₁, c₂, c₃, h⟩ := cellWeight_eq_cubic L r s t b
  refine ⟨c₀, c₁, c₂, c₃, ?_⟩
  intro μ _
  unfold cellLaw
  simp_rw [h]
  exact integral_cubic μ c₀ c₁ c₂ c₃

/-- The mass of a Boolean event under an eight-cell law. -/
def eventMass (p : Bits → ℝ) (event : Bits → Bool) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b => event b = true), p b

/-- Marginalizing a mixture is integration of the corresponding conditional event mass. -/
private theorem eventMass_cellLaw (μ : Measure I) [IsFiniteMeasure μ] (L r s t : ℝ)
    (event : Bits → Bool) :
    eventMass (cellLaw μ L r s t) event =
      ∫ x, eventMass (cellWeight L r s t x) event ∂μ := by
  unfold eventMass cellLaw
  rw [← integral_finsetSum _ (f := fun b x => cellWeight L r s t x b)
    (fun b _ => integrable_cellWeight μ L r s t b)]

/-- The first flip marginal recovers the first normalized moment times its gain. -/
private theorem marginal_first (μ : Measure I) [IsFiniteMeasure μ] (L r s t : ℝ) :
    eventMass (cellLaw μ L r s t) (fun b => b.1) = (r * L) * moment μ 1 := by
  rw [eventMass_cellLaw]
  have h (x : I) : eventMass (cellWeight L r s t x) (fun b => b.1) =
      (r * L) * (x : ℝ) := by
    simp [eventMass, Finset.sum_filter, Fintype.sum_prod_type, cellWeight, bitCoefficient_eq]
    ring
  simp_rw [h, integral_const_mul, moment, pow_one]

/-- The joint event that the first two bits flip recovers the second normalized moment. -/
private theorem joint_first_second (μ : Measure I) [IsFiniteMeasure μ] (L r s t : ℝ) :
    eventMass (cellLaw μ L r s t) (fun b => b.1 && b.2.1) =
      (r * L) * (s * L) * moment μ 2 := by
  rw [eventMass_cellLaw]
  have h (x : I) : eventMass (cellWeight L r s t x) (fun b => b.1 && b.2.1) =
      (r * L) * (s * L) * (x : ℝ)^2 := by
    simp [eventMass, Finset.sum_filter, Fintype.sum_prod_type, cellWeight, bitCoefficient_eq]
    ring
  simp_rw [h, integral_const_mul, moment]

/-- The all-three-flip event recovers the third normalized moment. -/
private theorem joint_all (μ : Measure I) [IsFiniteMeasure μ] (L r s t : ℝ) :
    eventMass (cellLaw μ L r s t) (fun b => b.1 && b.2.1 && b.2.2) =
      (r * L) * (s * L) * (t * L) * moment μ 3 := by
  rw [eventMass_cellLaw]
  have h (x : I) : eventMass (cellWeight L r s t x) (fun b => b.1 && b.2.1 && b.2.2) =
      (r * L) * (s * L) * (t * L) * (x : ℝ)^3 := by
    simp [eventMass, Finset.sum_filter, Fintype.sum_prod_type, cellWeight, bitCoefficient_eq]
    ring
  simp_rw [h, integral_const_mul, moment]

/-- Equal normalized moments through order three suffice for identical full mask laws. -/
private theorem cellLaw_eq_of_moments (μ ν : Measure I) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (L r s t : ℝ)
    (h₁ : moment μ 1 = moment ν 1) (h₂ : moment μ 2 = moment ν 2)
    (h₃ : moment μ 3 = moment ν 3) :
    cellLaw μ L r s t = cellLaw ν L r s t := by
  funext b
  obtain ⟨c₀, c₁, c₂, c₃, h⟩ := cellLaw_eq_moment_formula L r s t b
  rw [h μ, h ν, h₁, h₂, h₃]

/-- Three nonzero effective gains make the full eight-cell law equivalent to the first three
normalized duration moments. -/
private theorem cellLaw_eq_iff_moments (μ ν : Measure I) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (L r s t : ℝ)
    (hr : r * L ≠ 0) (hs : s * L ≠ 0) (ht : t * L ≠ 0) :
    cellLaw μ L r s t = cellLaw ν L r s t ↔
      moment μ 1 = moment ν 1 ∧ moment μ 2 = moment ν 2 ∧ moment μ 3 = moment ν 3 := by
  constructor
  · intro h
    have h₁ := congrArg (fun p => eventMass p (fun b => b.1)) h
    have h₂ := congrArg (fun p => eventMass p (fun b => b.1 && b.2.1)) h
    have h₃ := congrArg (fun p => eventMass p (fun b => b.1 && b.2.1 && b.2.2)) h
    simp only [marginal_first] at h₁
    simp only [joint_first_second] at h₂
    simp only [joint_all] at h₃
    exact ⟨mul_left_cancel₀ hr h₁, mul_left_cancel₀ (mul_ne_zero hr hs) h₂,
      mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hr hs) ht) h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact cellLaw_eq_of_moments μ ν L r s t h₁ h₂ h₃

/-- The conditional product weights sum to one. -/
private theorem sum_cellWeight (L r s t : ℝ) (x : I) : ∑ b : Bits, cellWeight L r s t x b = 1 := by
  simp [Fintype.sum_prod_type, cellWeight, bitCoefficient_eq]
  ring

/-- Mixing preserves the total mass of the product weights. -/
private theorem sum_cellLaw (μ : Measure I) [IsProbabilityMeasure μ] (L r s t : ℝ) :
    ∑ b : Bits, cellLaw μ L r s t b = 1 := by
  unfold cellLaw
  rw [← integral_finsetSum Finset.univ (f := fun b x => cellWeight L r s t x b)
    (fun b _ => integrable_cellWeight μ L r s t b)]
  simp [sum_cellWeight]

/-- Admissible effective gains give nonnegative mixed cell probabilities. -/
private theorem cellLaw_nonneg (μ : Measure I) (L r s t : ℝ)
    (hr : 0 ≤ r * L ∧ r * L ≤ 1) (hs : 0 ≤ s * L ∧ s * L ≤ 1)
    (ht : 0 ≤ t * L ∧ t * L ≤ 1) (b : Bits) : 0 ≤ cellLaw μ L r s t b := by
  have h (g : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) (x : I) (bit : Bool) :
      0 ≤ bitCoefficient (g * (x : ℝ)) bit := by
    cases bit
    · simp only [bitCoefficient_eq, Bool.false_eq_true, ↓reduceIte]
      exact sub_nonneg.mpr ((mul_le_of_le_one_right hg.1 x.2.2).trans hg.2)
    · simp [bitCoefficient_eq, mul_nonneg hg.1 x.2.1]
  apply integral_nonneg
  intro x
  change 0 ≤ cellWeight L r s t x b
  unfold cellWeight
  rw [← mul_assoc r L, ← mul_assoc s L, ← mul_assoc t L]
  exact mul_nonneg (mul_nonneg (h _ hr x _) (h _ hs x _)) (h _ ht x _)

/-- A dwell-independent postprocessing kernel weights the observed eight cells. -/
def postprocessedMass {α : Type*} (μ : Measure I) (L r s t : ℝ)
    (K : Bits → α → ℝ) (y : α) : ℝ :=
  ∑ b : Bits, cellLaw μ L r s t b * K b y

/-- Any dwell-independent stochastic postprocessing preserves moment-equivalent laws.
The identity holds even for arbitrary real kernel weights. -/
private theorem postprocessedMass_eq_of_moments {α : Type*} (μ ν : Measure I)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (L r s t : ℝ)
    (K : Bits → α → ℝ) (h₁ : moment μ 1 = moment ν 1) (h₂ : moment μ 2 = moment ν 2)
    (h₃ : moment μ 3 = moment ν 3) :
    postprocessedMass μ L r s t K = postprocessedMass ν L r s t K := by
  unfold postprocessedMass
  rw [cellLaw_eq_of_moments μ ν L r s t h₁ h₂ h₃]

end ClockMask

namespace ClockBounds


/-- The normalized duration interval. -/
abbrev I := Set.Icc (0 : ℝ) 1

/-- The `k`th raw moment of a law on the normalized duration interval. -/
def mk (μ : Measure I) (k : ℕ) : ℝ :=
  ∫ x : I, (x : ℝ) ^ k ∂μ

/-- The monic quartic obtained by shifting and scaling the fourth Chebyshev polynomial. -/
def R (x : ℝ) : ℝ :=
  (128 * x ^ 4 - 256 * x ^ 3 + 160 * x ^ 2 - 32 * x + 1) / 128

private def q (x : ℝ) : ℝ := 8 * x ^ 2 - 8 * x + 1

private theorem R_eq (x : ℝ) : R x = (2 * q x ^ 2 - 1) / 128 := by
  unfold R q
  ring

/-- The quartic residual has uniform norm at most `1 / 128` on the unit interval. -/
private theorem abs_R_le (x : I) : |R (x : ℝ)| ≤ 1 / 128 := by
  have x_nonneg : 0 ≤ (x : ℝ) := x.property.1
  have x_le_one : (x : ℝ) ≤ 1 := x.property.2
  have lower : -1 ≤ q x := by
    unfold q
    nlinarith only [sq_nonneg (2 * (x : ℝ) - 1)]
  have upper : q x ≤ 1 := by
    unfold q
    nlinarith only [mul_nonneg x_nonneg (sub_nonneg.mpr x_le_one)]
  have sq_le : q x ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq' lower upper
  rw [R_eq, abs_le]
  constructor
  · linarith only [sq_nonneg (q x)]
  · linarith only [sq_le]

private theorem integrable_continuous {L : ℝ} {μ : Measure (Set.Icc (0 : ℝ) L)}
    [IsFiniteMeasure μ] {f : Set.Icc (0 : ℝ) L → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integrable_R (μ : Measure I) [IsFiniteMeasure μ] :
    Integrable (fun x : I => R (x : ℝ)) μ := by
  apply integrable_continuous
  unfold R
  fun_prop

private theorem integral_R (μ : Measure I) [IsProbabilityMeasure μ] :
    (∫ x : I, R (x : ℝ) ∂μ) =
      mk μ 4 - 2 * mk μ 3 + (5 / 4) * mk μ 2 - (1 / 4) * mk μ 1 + 1 / 128 := by
  have hR (x : I) : R (x : ℝ) =
      (x : ℝ) ^ 4 - 2 * (x : ℝ) ^ 3 + (5 / 4) * (x : ℝ) ^ 2 -
        (1 / 4) * (x : ℝ) ^ 1 + 1 / 128 := by
    unfold R
    ring
  simp_rw [hR]
  rw [integral_add (integrable_continuous (by fun_prop)) (integrable_const _),
    integral_sub (integrable_continuous (by fun_prop)) (integrable_continuous (by fun_prop)),
    integral_add (integrable_continuous (by fun_prop)) (integrable_continuous (by fun_prop)),
    integral_sub (integrable_continuous (by fun_prop)) (integrable_continuous (by fun_prop))]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, mk]

private theorem integral_R_bounds (μ : Measure I) [IsProbabilityMeasure μ] :
    -(1 / 128) ≤ (∫ x : I, R (x : ℝ) ∂μ) ∧ (∫ x : I, R (x : ℝ) ∂μ) ≤ 1 / 128 := by
  constructor
  · simpa only [integral_const, probReal_univ, one_smul] using
      (integral_mono (integrable_const (-(1 / 128))) (integrable_R μ)
        (fun x => (abs_le.mp (abs_R_le x)).1))
  · simpa only [integral_const, probReal_univ, one_smul] using
      (integral_mono (integrable_R μ) (integrable_const (1 / 128))
        (fun x => (abs_le.mp (abs_R_le x)).2))

private theorem moment_difference_eq (μ ν : Measure I) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h₁ : mk μ 1 = mk ν 1) (h₂ : mk μ 2 = mk ν 2)
    (h₃ : mk μ 3 = mk ν 3) :
    mk μ 4 - mk ν 4 = (∫ x : I, R (x : ℝ) ∂μ) - (∫ x : I, R (x : ℝ) ∂ν) := by
  rw [integral_R μ, integral_R ν, h₁, h₂, h₃]
  ring

/-- Matching moments of orders one through three bound the fourth-moment gap by `1 / 64`. -/
private theorem fourth_moment_bound (μ ν : Measure I) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h₁ : mk μ 1 = mk ν 1) (h₂ : mk μ 2 = mk ν 2) (h₃ : mk μ 3 = mk ν 3) :
    |mk μ 4 - mk ν 4| ≤ 1 / 64 := by
  rw [moment_difference_eq μ ν h₁ h₂ h₃, abs_le]
  obtain ⟨μ_lower, μ_upper⟩ := integral_R_bounds μ
  obtain ⟨ν_lower, ν_upper⟩ := integral_R_bounds ν
  constructor
  · linarith only [μ_lower, ν_upper]
  · linarith only [μ_upper, ν_lower]

/-- The `k`th raw moment of a law on the duration interval `[0, L]`. -/
def mkOn {L : ℝ} (μ : Measure (Set.Icc (0 : ℝ) L)) (k : ℕ) : ℝ :=
  ∫ x : Set.Icc (0 : ℝ) L, (x : ℝ) ^ k ∂μ

private def normalize {L : ℝ} (hL : 0 < L) (x : Set.Icc (0 : ℝ) L) : I :=
  ⟨(x : ℝ) / L, div_nonneg x.property.1 hL.le,
    (div_le_iff₀ hL).mpr (by simpa only [one_mul] using x.property.2)⟩

private theorem scale_moment {L : ℝ} (hL : 0 < L) (μ : Measure (Set.Icc (0 : ℝ) L))
    (k : ℕ) : L ^ k * mk (μ.map (normalize hL)) k = mkOn μ k := by
  have hnorm : Continuous (normalize hL) := (continuous_subtype_val.div_const L).subtype_mk _
  have hpow : Continuous (fun x : I => (x : ℝ) ^ k) := continuous_subtype_val.pow k
  rw [mk, integral_map hnorm.measurable.aemeasurable hpow.aestronglyMeasurable,
    ← integral_const_mul, mkOn]
  apply integral_congr_ae
  exact ae_of_all μ fun x => by
    change L ^ k * ((x : ℝ) / L) ^ k = (x : ℝ) ^ k
    rw [← mul_pow, mul_div_cancel₀ _ hL.ne']

/-- On `[0, L]` the fourth-moment gap is bounded by `L ^ 4 / 64`. -/
private theorem fourth_moment_bound_scaled {L : ℝ} (hL : 0 ≤ L)
    (μ ν : Measure (Set.Icc (0 : ℝ) L)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h₁ : mkOn μ 1 = mkOn ν 1) (h₂ : mkOn μ 2 = mkOn ν 2) (h₃ : mkOn μ 3 = mkOn ν 3) :
    |mkOn μ 4 - mkOn ν 4| ≤ L ^ 4 / 64 := by
  rcases hL.eq_or_lt with hL | hL
  · subst L
    have hx (x : Set.Icc (0 : ℝ) 0) : (x : ℝ) = 0 :=
      le_antisymm x.property.2 x.property.1
    simp [mkOn, hx]
  · have match_moment (k : ℕ) (hk : mkOn μ k = mkOn ν k) :
        mk (μ.map (normalize hL)) k = mk (ν.map (normalize hL)) k :=
      mul_left_cancel₀ (pow_ne_zero k hL.ne')
        (by rw [scale_moment hL μ k, scale_moment hL ν k, hk])
    have hb := fourth_moment_bound (μ.map (normalize hL)) (ν.map (normalize hL))
      (match_moment 1 h₁) (match_moment 2 h₂) (match_moment 3 h₃)
    rw [← scale_moment hL μ 4, ← scale_moment hL ν 4, ← mul_sub, abs_mul,
      abs_of_nonneg (pow_nonneg hL.le 4)]
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hb (pow_nonneg hL.le 4)

/-- The points of the unit interval where the residual takes the value `1 / 128`. -/
def positiveExtrema : Set ℝ := {0, 1 / 2, 1}

/-- The points of the unit interval where the residual takes the value `-(1 / 128)`. -/
def negativeExtrema : Set ℝ := {1 / 2 - Real.sqrt 2 / 4, 1 / 2 + Real.sqrt 2 / 4}

private theorem q_eq_one (x : ℝ) : q x = 1 ↔ x = 0 ∨ x = 1 := by
  have h : q x - 1 = 8 * (x * (x - 1)) := by
    unfold q
    ring
  rw [← sub_eq_zero, h]
  norm_num [mul_eq_zero, sub_eq_zero]

private theorem q_eq_neg_one (x : ℝ) : q x = -1 ↔ x = 1 / 2 := by
  have h : q x - (-1) = 8 * (x - 1 / 2) ^ 2 := by
    unfold q
    ring
  rw [← sub_eq_zero, h]
  norm_num [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]

/-- The positive extremal level set of the residual. -/
private theorem R_eq_max_iff (x : ℝ) : R x = 1 / 128 ↔ x ∈ positiveExtrema := by
  have h : R x = 1 / 128 ↔ q x ^ 2 = (1 : ℝ) ^ 2 := by
    rw [R_eq]
    constructor <;> intro h <;> linarith only [h]
  rw [h, sq_eq_sq_iff_eq_or_eq_neg, q_eq_one, q_eq_neg_one]
  simp only [positiveExtrema, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The negative extremal level set of the residual. -/
private theorem R_eq_min_iff (x : ℝ) : R x = -(1 / 128) ↔ x ∈ negativeExtrema := by
  have h : R x = -(1 / 128) ↔ q x ^ 2 = 0 := by
    rw [R_eq]
    constructor <;> intro h <;> linarith only [h]
  have hfactor :
      q x = 8 * ((x - (1 / 2 - Real.sqrt 2 / 4)) * (x - (1 / 2 + Real.sqrt 2 / 4))) := by
    unfold q
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h, sq_eq_zero_iff, hfactor]
  norm_num [negativeExtrema, mul_eq_zero, sub_eq_zero]

private theorem integral_R_eq_max (μ : Measure I) [IsProbabilityMeasure μ] :
    (∫ x : I, R (x : ℝ) ∂μ) = 1 / 128 ↔ ∀ᵐ (x : I) ∂μ, (x : ℝ) ∈ positiveExtrema := by
  have hle : (fun x : I => R (x : ℝ)) ≤ᵐ[μ] (fun _ => (1 : ℝ) / 128) :=
    ae_of_all μ (fun x => (abs_le.mp (abs_R_le x)).2)
  simpa only [integral_const, probReal_univ, one_smul, Filter.EventuallyEq, R_eq_max_iff] using
    (integral_eq_iff_of_ae_le (integrable_R μ) (integrable_const _) hle)

private theorem integral_R_eq_min (μ : Measure I) [IsProbabilityMeasure μ] :
    -(1 / 128) = (∫ x : I, R (x : ℝ) ∂μ) ↔ ∀ᵐ (x : I) ∂μ, (x : ℝ) ∈ negativeExtrema := by
  have hle : (fun _ => -(1 / 128 : ℝ)) ≤ᵐ[μ] (fun x : I => R (x : ℝ)) :=
    ae_of_all μ (fun x => (abs_le.mp (abs_R_le x)).1)
  simpa only [integral_const, probReal_univ, one_smul, Filter.EventuallyEq,
    eq_comm (a := -(1 / 128 : ℝ)), R_eq_min_iff] using
    (integral_eq_iff_of_ae_le (integrable_const _) (integrable_R μ) hle)

/-- Equality holds precisely when the laws are concentrated on opposite alternating extrema. -/
private theorem fourth_moment_eq_iff (μ ν : Measure I) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h₁ : mk μ 1 = mk ν 1) (h₂ : mk μ 2 = mk ν 2) (h₃ : mk μ 3 = mk ν 3) :
    |mk μ 4 - mk ν 4| = 1 / 64 ↔
      ((∀ᵐ (x : I) ∂μ, (x : ℝ) ∈ positiveExtrema) ∧
        (∀ᵐ (x : I) ∂ν, (x : ℝ) ∈ negativeExtrema)) ∨
      ((∀ᵐ (x : I) ∂μ, (x : ℝ) ∈ negativeExtrema) ∧
        (∀ᵐ (x : I) ∂ν, (x : ℝ) ∈ positiveExtrema)) := by
  have abs_eq_either (a : ℝ) : |a| = 1 / 64 ↔ a = 1 / 64 ∨ a = -(1 / 64) := by
    simpa only [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 64 by norm_num)] using
      (abs_eq_abs (a := a) (b := (1 : ℝ) / 64))
  rw [moment_difference_eq μ ν h₁ h₂ h₃, abs_eq_either, ← integral_R_eq_max μ,
    ← integral_R_eq_min ν, ← integral_R_eq_min μ, ← integral_R_eq_max ν]
  obtain ⟨μ_lower, μ_upper⟩ := integral_R_bounds μ
  obtain ⟨ν_lower, ν_upper⟩ := integral_R_bounds ν
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨by linarith only [h, μ_upper, ν_lower], by linarith only [h, μ_upper, ν_lower]⟩
    · exact Or.inr ⟨by linarith only [h, μ_lower, ν_upper], by linarith only [h, μ_lower, ν_upper]⟩
  · rintro (⟨hμ, hν⟩ | ⟨hμ, hν⟩)
    · exact Or.inl (by linarith only [hμ, hν])
    · exact Or.inr (by linarith only [hμ, hν])

end ClockBounds

open scoped ENNReal

namespace ClockWitness

abbrev I := Set.Icc (0 : ℝ) 1

def left : I := ⟨0, by norm_num⟩
def midpoint : I := ⟨1 / 2, by norm_num⟩
def right : I := ⟨1, by norm_num⟩

private def radius : ℝ := Real.sqrt 2 / 4

private theorem radius_pos : 0 < radius := by
  unfold radius
  positivity

private theorem radius_sq : radius ^ 2 = 1 / 8 := by
  unfold radius
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem radius_le_half : radius ≤ 1 / 2 := by
  nlinarith only [radius_sq, sq_nonneg (radius - 1 / 2)]

def lower : I := ⟨1 / 2 - radius, by
  constructor <;> linarith only [radius_pos, radius_le_half]⟩

def upper : I := ⟨1 / 2 + radius, by
  constructor <;> linarith only [radius_pos, radius_le_half]⟩

private def atom (w : ℝ) (x : I) : Measure I := ENNReal.ofReal w • Measure.dirac x

/-- The law on the endpoints and midpoint. -/
def μ : Measure I := atom (1 / 4) left + atom (1 / 2) midpoint + atom (1 / 4) right

/-- The law on the two intervening extrema. -/
def ν : Measure I := atom (1 / 2) lower + atom (1 / 2) upper

instance : IsProbabilityMeasure μ where
  measure_univ := by
    simp only [μ, atom, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

instance : IsProbabilityMeasure ν where
  measure_univ := by
    simp only [ν, atom, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- The real raw moment of order `k`. -/
def moment (ρ : Measure I) (k : ℕ) : ℝ := ∫ x : I, (x : ℝ) ^ k ∂ρ

private theorem integrable_atom (w : ℝ) (x : I) (f : I → ℝ) :
    Integrable f (atom w x) :=
  (integrable_dirac (by simp : ‖f x‖ₑ < ∞)).smul_measure (by simp)

private theorem integral_atom {w : ℝ} (hw : 0 ≤ w) (x : I) (f : I → ℝ) :
    ∫ y, f y ∂atom w x = w * f x := by
  simp [atom, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw, smul_eq_mul]

private theorem moment_three_atoms {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (k : ℕ) :
    moment (atom a left + atom b midpoint + atom c right) k =
      a * 0 ^ k + b * (1 / 2) ^ k + c * 1 ^ k := by
  unfold moment
  rw [integral_add_measure ((integrable_atom a left _).add_measure (integrable_atom b midpoint _))
    (integrable_atom c right _), integral_add_measure (integrable_atom a left _)
    (integrable_atom b midpoint _), integral_atom ha, integral_atom hb, integral_atom hc]
  rfl

private theorem moment_two_atoms {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (k : ℕ) :
    moment (atom p lower + atom q upper) k =
      p * (1 / 2 - radius) ^ k + q * (1 / 2 + radius) ^ k := by
  unfold moment
  rw [integral_add_measure (integrable_atom p lower _) (integrable_atom q upper _),
    integral_atom hp, integral_atom hq]
  rfl

private theorem moment_mu (k : ℕ) :
    moment μ k = (1 / 4) * 0 ^ k + (1 / 2) * (1 / 2) ^ k + (1 / 4) * 1 ^ k :=
  moment_three_atoms (by norm_num) (by norm_num) (by norm_num) k

private theorem moment_nu (k : ℕ) :
    moment ν k = (1 / 2) * (1 / 2 - radius) ^ k + (1 / 2) * (1 / 2 + radius) ^ k :=
  moment_two_atoms (by norm_num) (by norm_num) k

private theorem first_three_moments (k : ℕ) (hk₁ : 1 ≤ k) (hk₃ : k ≤ 3) :
    moment μ k = moment ν k := by
  rw [moment_mu, moment_nu]
  interval_cases k
  · ring
  · linear_combination -radius_sq
  · linear_combination -(3 / 2) * radius_sq

private theorem fourth_moment_sub : moment μ 4 - moment ν 4 = 1 / 64 := by
  rw [moment_mu, moment_nu]
  linear_combination -(3 / 2 + radius ^ 2 + 1 / 8) * radius_sq

private theorem moment_zero (ρ : Measure I) [IsProbabilityMeasure ρ] : moment ρ 0 = 1 := by
  simp [moment]

private theorem left_ne_midpoint : left ≠ midpoint := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num [left, midpoint] at hv

private theorem left_ne_right : left ≠ right := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num [left, right] at hv

private theorem midpoint_ne_right : midpoint ≠ right := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num [midpoint, right] at hv

private theorem lower_ne_upper : lower ≠ upper := by
  intro h
  have hv : 1 / 2 - radius = 1 / 2 + radius := congrArg Subtype.val h
  linarith only [hv, radius_pos]

private theorem three_atom_decomposition (ρ : Measure I) [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, x = left ∨ x = midpoint ∨ x = right) :
    ρ = atom (ρ.real {left}) left + atom (ρ.real {midpoint}) midpoint +
      atom (ρ.real {right}) right := by
  classical
  have h := (Measure.ae_mem_finset_iff (s := {left, midpoint, right})).mp
    (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hρ)
  simpa [atom, measureReal_def, measure_ne_top, Finset.sum_insert, left_ne_midpoint,
    left_ne_right, midpoint_ne_right, add_assoc] using h

private theorem two_atom_decomposition (ρ : Measure I) [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, x = lower ∨ x = upper) :
    ρ = atom (ρ.real {lower}) lower + atom (ρ.real {upper}) upper := by
  simpa [atom, measureReal_def, measure_ne_top] using
    (Measure.ae_eq_or_eq_iff_eq_dirac_add_dirac lower_ne_upper).mp hρ

private theorem solve_weights {a b c p q : ℝ}
    (h₀ : a + b + c = 1) (h₀' : p + q = 1)
    (h₁ : b / 2 + c = p * (1 / 2 - radius) + q * (1 / 2 + radius))
    (h₂ : b / 4 + c = p * (1 / 2 - radius) ^ 2 + q * (1 / 2 + radius) ^ 2)
    (h₃ : b / 8 + c = p * (1 / 2 - radius) ^ 3 + q * (1 / 2 + radius) ^ 3) :
    a = 1 / 4 ∧ b = 1 / 2 ∧ c = 1 / 4 ∧ p = 1 / 2 ∧ q = 1 / 2 := by
  -- The quadratic x² - x + 1/8 and its product with x vanish at lower and upper.
  have hb : b = 1 / 2 := by
    linear_combination -4 * h₂ + 4 * h₁ + h₀' / 2 - 4 * (p + q) * radius_sq
  have hc : c = 1 / 4 := by
    linear_combination 8 * h₃ - 8 * h₂ + h₁ + hb / 2 +
      8 * (p * (1 / 2 - radius) + q * (1 / 2 + radius)) * radius_sq
  have ha : a = 1 / 4 := by linarith only [h₀, hb, hc]
  have hpq : radius * (p - q) = 0 := by
    linear_combination h₁ - hb / 2 - hc + h₀' / 2
  have hp_eq_q : p = q := sub_eq_zero.mp ((mul_eq_zero.mp hpq).resolve_left radius_pos.ne')
  exact ⟨ha, hb, hc, by linarith only [hp_eq_q, h₀'], by linarith only [hp_eq_q, h₀']⟩

/-- The two laws are uniquely determined by the alternating supports and moment agreement. -/
private theorem unique_of_alternating_support (ρ σ : Measure I) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure σ] (hρ : ∀ᵐ x ∂ρ, x = left ∨ x = midpoint ∨ x = right)
    (hσ : ∀ᵐ x ∂σ, x = lower ∨ x = upper)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → moment ρ k = moment σ k) :
    ρ = μ ∧ σ = ν := by
  let a := ρ.real {left}
  let b := ρ.real {midpoint}
  let c := ρ.real {right}
  let p := σ.real {lower}
  let q := σ.real {upper}
  have hρ_atoms : ρ = atom a left + atom b midpoint + atom c right :=
    three_atom_decomposition ρ hρ
  have hσ_atoms : σ = atom p lower + atom q upper := two_atom_decomposition σ hσ
  have hρ_moment (k : ℕ) : moment ρ k = a * 0 ^ k + b * (1 / 2) ^ k + c * 1 ^ k := by
    rw [hρ_atoms]
    exact moment_three_atoms ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg k
  have hσ_moment (k : ℕ) :
      moment σ k = p * (1 / 2 - radius) ^ k + q * (1 / 2 + radius) ^ k := by
    rw [hσ_atoms]
    exact moment_two_atoms ENNReal.toReal_nonneg ENNReal.toReal_nonneg k
  have h₀ := (hρ_moment 0).symm.trans (moment_zero ρ)
  have h₀' := (hσ_moment 0).symm.trans (moment_zero σ)
  have equations (k : ℕ) (hk₁ : 1 ≤ k) (hk₃ : k ≤ 3) :=
    (hρ_moment k).symm.trans ((h k hk₁ hk₃).trans (hσ_moment k))
  obtain ⟨ha, hb, hc, hp, hq⟩ := solve_weights (by simpa using h₀) (by simpa using h₀')
    (by linear_combination equations 1 (by decide) (by decide))
    (by linear_combination equations 2 (by decide) (by decide))
    (by linear_combination equations 3 (by decide) (by decide))
  exact ⟨hρ_atoms.trans (by rw [ha, hb, hc, μ]), hσ_atoms.trans (by rw [hp, hq, ν])⟩

end ClockWitness

open ClockMask RelativeClock

def moments (μ : Measure ClockMask.I) : Moment := ⟨moment μ 1,moment μ 2,moment μ 3⟩

private theorem endpoint_read (ρ : Measure ClockMask.I) [IsProbabilityMeasure ρ] (a b c : ℝ) :
    Endpoints.observed (cellLaw ρ 1 a b c) = RelativeClock.read a b c (moments ρ) := by
  apply Endpoints.pushforward_at
  all_goals unfold cellLaw cellWeight; simp only [bitCoefficient_eq, Bool.false_eq_true, ↓reduceIte, one_mul]
  · rw [show (fun x : ClockMask.I => (1-a*(x:ℝ))*(1-b*(x:ℝ))*(1-c*(x:ℝ))) =
        (fun x : ClockMask.I => 1 + (-(a+b+c))*(x:ℝ) + (a*b+a*c+b*c)*(x:ℝ)^2 + (-(a*b*c))*(x:ℝ)^3) by
        funext x; ring, integral_cubic]
    unfold noneCell moments; ring
  · rw [show (fun x : ClockMask.I => (a*(x:ℝ))*(b*(x:ℝ))*(1-c*(x:ℝ))) =
        (fun x : ClockMask.I => 0 + 0*(x:ℝ) + (a*b)*(x:ℝ)^2 + (-(a*b*c))*(x:ℝ)^3) by
        funext x; ring, integral_cubic]
    unfold pairCell moments; ring
  · rw [show (fun x : ClockMask.I => (a*(x:ℝ))*(1-b*(x:ℝ))*(c*(x:ℝ))) =
        (fun x : ClockMask.I => 0 + 0*(x:ℝ) + (a*c)*(x:ℝ)^2 + (-(a*c*b))*(x:ℝ)^3) by
        funext x; ring, integral_cubic]
    unfold pairCell moments; ring
  · rw [show (fun x : ClockMask.I => (1-a*(x:ℝ))*(b*(x:ℝ))*(c*(x:ℝ))) =
        (fun x : ClockMask.I => 0 + 0*(x:ℝ) + (b*c)*(x:ℝ)^2 + (-(b*c*a))*(x:ℝ)^3) by
        funext x; ring, integral_cubic]
    unfold pairCell moments; ring

private theorem moments_iff (ρ σ : Measure ClockMask.I) :
    moments ρ = moments σ ↔ moment ρ 1 = moment σ 1 ∧ moment ρ 2 = moment σ 2 ∧
      moment ρ 3 = moment σ 3 := by
  constructor
  · intro h
    exact ⟨congrArg Moment.m₁ h,congrArg Moment.m₂ h,congrArg Moment.m₃ h⟩
  · rintro ⟨a,b,c⟩
    simp only [moments,a,b,c]

private theorem unique_max (ρ σ : Measure ClockMask.I) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure σ] (h : moments ρ = moments σ) :
    |moment ρ 4 - moment σ 4| = 1/64 ↔
      (ρ = ClockWitness.μ ∧ σ = ClockWitness.ν) ∨ (ρ = ClockWitness.ν ∧ σ = ClockWitness.μ) := by
  obtain ⟨a,b,c⟩ := (moments_iff ρ σ).mp h
  have support (τ : Measure ClockMask.I) (ht : ∀ᵐ (x : ClockMask.I) ∂τ, (x:ℝ) ∈ ClockBounds.positiveExtrema) :
      ∀ᵐ (x : ClockMask.I) ∂τ, x=ClockWitness.left ∨ x=ClockWitness.midpoint ∨ x=ClockWitness.right := by
    filter_upwards [ht] with x hx
    rcases hx with hx|hx|hx
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr (Or.inl (Subtype.ext hx))
    · exact Or.inr (Or.inr (Subtype.ext hx))
  have negSupport (τ : Measure ClockMask.I) (ht : ∀ᵐ (x : ClockMask.I) ∂τ, (x:ℝ) ∈ ClockBounds.negativeExtrema) :
      ∀ᵐ (x : ClockMask.I) ∂τ, x=ClockWitness.lower ∨ x=ClockWitness.upper := by
    filter_upwards [ht] with x hx
    rcases hx with hx|hx
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr (Subtype.ext hx)
  have same (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ 3) : ClockWitness.moment ρ k = ClockWitness.moment σ k := by
    interval_cases k <;> assumption
  constructor
  · intro hg
    rcases (ClockBounds.fourth_moment_eq_iff ρ σ a b c).mp hg with ⟨hu,hv⟩|⟨hu,hv⟩
    · exact Or.inl (ClockWitness.unique_of_alternating_support ρ σ (support ρ hu) (negSupport σ hv) same)
    · have hk := ClockWitness.unique_of_alternating_support σ ρ (support σ hv) (negSupport ρ hu)
          (fun k h₁ h₂ => (same k h₁ h₂).symm)
      exact Or.inr ⟨hk.2,hk.1⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · change |ClockWitness.moment ClockWitness.μ 4 - ClockWitness.moment ClockWitness.ν 4| = _
      rw [ClockWitness.fourth_moment_sub]; norm_num
    · rw [abs_sub_comm]
      change |ClockWitness.moment ClockWitness.μ 4 - ClockWitness.moment ClockWitness.ν 4| = _
      rw [ClockWitness.fourth_moment_sub]; norm_num

/-- One input compares two normalized duration laws in the same three-clock instrument. -/
structure Trial where
  first : Measure ClockMask.I
  second : Measure ClockMask.I
  first_probability : IsProbabilityMeasure first
  second_probability : IsProbabilityMeasure second
  a : ℝ
  b : ℝ
  c : ℝ

instance (t : Trial) : IsProbabilityMeasure t.first := t.first_probability
instance (t : Trial) : IsProbabilityMeasure t.second := t.second_probability

def duration (t : Trial) (p : Bool) : Measure ClockMask.I := if p then t.second else t.first
instance (t : Trial) (p : Bool) : IsProbabilityMeasure (duration t p) := by
  cases p <;> simp [duration] <;> infer_instance

abbrev Record := (ClockMask.Bits → ℝ) × (ℝ × ℝ × ℝ × ℝ)

def pageRead (t : Trial) (p : Bool) : Record :=
  let weights := cellLaw (duration t p) 1 t.a t.b t.c
  (weights, Endpoints.observed weights)

def quotientLaw (t : Trial) (read : Bool → Record) : Prop :=
  (∀ p, (read p).1 = cellLaw (duration t p) 1 t.a t.b t.c ∧
    (read p).2 = RelativeClock.read t.a t.b t.c (moments (duration t p))) ∧
  (t.a*t.b*t.c≠0 → ((read false).1 = (read true).1 ↔ moments t.first = moments t.second)) ∧
  ((Function.Injective (RelativeClock.read t.a t.b t.c) ↔
    t.a*t.b*t.c≠0 ∧ t.a+t.b+t.c≠0 ∧ ¬(t.a=t.b ∧ t.b=t.c)) ∧
    (Function.Injective (RelativeClock.read t.a t.b t.c) →
      ((read false).2 = (read true).2 ↔ moments t.first = moments t.second))) ∧
  (moments t.first = moments t.second →
    |moment t.first 4 - moment t.second 4| ≤ 1/64 ∧
    (|moment t.first 4 - moment t.second 4| = 1/64 ↔
      (t.first = ClockWitness.μ ∧ t.second = ClockWitness.ν) ∨
      (t.first = ClockWitness.ν ∧ t.second = ClockWitness.μ))) ∧
  (moments ClockWitness.μ = moments ClockWitness.ν ∧
    moment ClockWitness.μ 4 - moment ClockWitness.ν 4 = 1/64) ∧
  (∀ p, (∑ b, (read p).1 b) = 1 ∧
    (t.a ∈ Set.Icc (0:ℝ) 1 → t.b ∈ Set.Icc (0:ℝ) 1 → t.c ∈ Set.Icc (0:ℝ) 1 →
      ∀ b, 0 ≤ (read p).1 b)) ∧
  (moments t.first = moments t.second → ∀ (K : ClockMask.Bits → ℝ),
    (∑ b, (read false).1 b * K b) = ∑ b, (read true).1 b * K b) ∧
  (∀ (L : ℝ), 0 ≤ L → ∀ (ρ σ : Measure (Set.Icc (0:ℝ) L)),
    IsProbabilityMeasure ρ → IsProbabilityMeasure σ →
    ClockBounds.mkOn ρ 1 = ClockBounds.mkOn σ 1 → ClockBounds.mkOn ρ 2 = ClockBounds.mkOn σ 2 →
    ClockBounds.mkOn ρ 3 = ClockBounds.mkOn σ 3 →
    |ClockBounds.mkOn ρ 4 - ClockBounds.mkOn σ 4| ≤ L^4/64)

/-- When all three gains are nonzero, the combined records determine the first three
moments. Rotation frequencies alone suffice at full rotation rank. Two laws on the normalized
interval with the same first three moments have fourth-moment difference at most one
sixty-fourth, with a unique unordered extremal pair. -/
theorem prime_clock_moment_quotient (t : Trial) : quotientLaw t (pageRead t) := by
  have hdr (p : Bool) : (pageRead t p).2 =
      RelativeClock.read t.a t.b t.c (moments (duration t p)) :=
    endpoint_read (duration t p) t.a t.b t.c
  refine ⟨fun p => ⟨rfl,hdr p⟩, ?_, ⟨injective_iff t.a t.b t.c, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro valid
    have ha : t.a≠0 := fun h => valid (by simp [h])
    have hb : t.b≠0 := fun h => valid (by simp [h])
    have hc : t.c≠0 := fun h => valid (by simp [h])
    change cellLaw t.first 1 t.a t.b t.c = cellLaw t.second 1 t.a t.b t.c ↔ _
    exact (cellLaw_eq_iff_moments _ _ _ _ _ _ (by simpa using ha)
      (by simpa using hb) (by simpa using hc)).trans (moments_iff _ _).symm
  · intro inj
    rw [hdr false,hdr true]
    exact inj.eq_iff
  · intro h
    obtain ⟨a,b,c⟩ := (moments_iff _ _).mp h
    exact ⟨ClockBounds.fourth_moment_bound _ _ a b c,unique_max _ _ h⟩
  · apply And.intro _ ClockWitness.fourth_moment_sub
    apply (moments_iff _ _).mpr
    exact ⟨ClockWitness.first_three_moments 1 (by decide) (by decide),
      ClockWitness.first_three_moments 2 (by decide) (by decide),
      ClockWitness.first_three_moments 3 (by decide) (by decide)⟩
  · intro p
    refine ⟨sum_cellLaw (duration t p) 1 t.a t.b t.c, ?_⟩
    intro ha hb hc bit
    apply cellLaw_nonneg (duration t p) 1 t.a t.b t.c _ _ _ bit <;> simpa
  · intro h K
    obtain ⟨a,b,c⟩ := (moments_iff _ _).mp h
    exact congrFun (postprocessedMass_eq_of_moments t.first t.second 1 t.a t.b t.c
      (fun bit (_ : Unit) => K bit) a b c) ()
  · intro L hL ρ σ hρ hσ h₁ h₂ h₃
    exact ClockBounds.fourth_moment_bound_scaled hL ρ σ h₁ h₂ h₃

end D5.S3.Geometry.UnitQuaternions.PrimeClockMomentQuotient
