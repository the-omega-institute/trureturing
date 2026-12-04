/- GID: D5/S3/Geometry/UnitQuaternions/PrimeFlipMountIdentification
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PrimeFlipMountIdentification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: In the conditional product model, three integrated bit marginals distinguish a specified right half-turn from every clean fit at nonzero mean dwell and prime logarithmic rates with distinct moving primes. -/
import D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance
import D5.S3.TotalVariation.Metric
import D5.S3.Analytic.Probability.BernoulliTriangularLimits
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open MeasureTheory
open scoped Quaternion BigOperators

noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.PrimeFlipMountIdentification

/-- The coefficients of the general one-clock probability generating polynomial. -/
def bitCoefficient (p : ℝ) (b : Bool) : ℝ :=
  (D5.S3.Analytic.Probability.BernoulliTriangularLimits.bernoulliPGF p).coeff b.toNat

private theorem bitCoefficient_eq (p : ℝ) (b : Bool) :
    bitCoefficient p b = if b then p else 1-p := by
  cases b <;> simp [bitCoefficient,
    D5.S3.Analytic.Probability.BernoulliTriangularLimits.bernoulliPGF, Polynomial.coeff_one]

namespace ChartGate
open D5.S3.Geometry.UnitQuaternions
open D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment (sign unit)
open scoped Quaternion

abbrev Address := HurwitzEndpointMoment.Address
abbrev Vector := HurwitzAxisCovariance.Axis

/-- The replay's set bits select negative signs. The native unit uses positive set bits. -/
def toNativeAddress (a : Address) : Address :=
  (!a.1, !a.2.1, !a.2.2)

inductive HalfTurnAxis
  | i | j | k

def xorAddress (a b : Address) : Address :=
  (a.1 ^^ b.1, a.2.1 ^^ b.2.1, a.2.2 ^^ b.2.2)

/-- The linear action on the XOR of two replay addresses. -/
def differenceMap (axis : HalfTurnAxis) (d : Address) : Address :=
  let (i, j, k) := d
  match axis with
  | .i => (i, i ^^ k, i ^^ j)
  | .j => (j ^^ k, j, j ^^ i)
  | .k => (k ^^ j, k ^^ i, k)

/-- The affine address action adds a constant by XOR in the replay convention. -/
def rightAddress (axis : HalfTurnAxis) (a : Address) : Address :=
  xorAddress (differenceMap axis a) (match axis with
    | .i => (true, true, false)
    | .j => (false, true, true)
    | .k => (true, false, true))

private theorem differenceMap_involutive (axis : HalfTurnAxis) :
    Function.Involutive (differenceMap axis) := by
  rintro ⟨i, j, k⟩
  cases axis <;> cases i <;> cases j <;> cases k <;> rfl

def differencePerm (axis : HalfTurnAxis) : Equiv.Perm Address :=
  (differenceMap_involutive axis).toPerm (differenceMap axis)

/-- Taking the XOR of two transformed addresses cancels the translation. -/
private theorem xorAddress_rightAddress (axis : HalfTurnAxis) (a b : Address) :
    xorAddress (rightAddress axis a) (rightAddress axis b) =
      differencePerm axis (xorAddress a b) := by
  obtain ⟨ai, aj, ak⟩ := a
  obtain ⟨bi, bj, bk⟩ := b
  cases axis <;> cases ai <;> cases aj <;> cases ak <;>
    cases bi <;> cases bj <;> cases bk <;> rfl

section

/-- The diagonal half-turn used in the replay, with the selected coordinate fixed. -/
def halfTurn (axis : HalfTurnAxis) (v : Vector) : Vector :=
  match axis with
  | .i => ![v 0, -v 1, -v 2]
  | .j => ![-v 0, v 1, -v 2]
  | .k => ![-v 0, -v 1, v 2]

def halfTurnUnit : HalfTurnAxis → ℍ[ℝ]
  | .i => ⟨0, 1, 0, 0⟩
  | .j => ⟨0, 0, 1, 0⟩
  | .k => ⟨0, 0, 0, 1⟩

/-- The replay bit in the coordinate fixed by the half-turn. -/
def axisBit (axis : HalfTurnAxis) (a : Address) : Bool :=
  match axis with
  | .i => a.1
  | .j => a.2.1
  | .k => a.2.2

/-- Normalize the right product to the native representative with real part 1/2. -/
private theorem unit_rightAddress (axis : HalfTurnAxis) (a : Address) :
    unit (toNativeAddress (rightAddress axis a)) =
      if axisBit axis a then unit (toNativeAddress a) * halfTurnUnit axis
      else -(unit (toNativeAddress a) * halfTurnUnit axis) := by
  obtain ⟨i, j, k⟩ := a
  cases axis <;> cases i <;> cases j <;> cases k <;>
    apply Quaternion.ext <;>
    norm_num [unit, sign, toNativeAddress, rightAddress, differenceMap, xorAddress, axisBit,
      halfTurnUnit, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]

private def imaginary (v : Vector) : ℍ[ℝ] := ⟨0, v 0, v 1, v 2⟩

private theorem halfTurn_conjugation (axis : HalfTurnAxis) (v : Vector) :
    halfTurnUnit axis * imaginary v * star (halfTurnUnit axis) =
      imaginary (halfTurn axis v) := by
  cases axis <;> apply Quaternion.ext <;>
    simp [halfTurnUnit, imaginary, halfTurn]

/-- The imported native rotation after relabeling is the original rotation composed on
the right with the half-turn. In the replay's matrix order this is `compose(R[a], H)`. -/
private theorem rotate_rightAddress (axis : HalfTurnAxis) (a : Address) (v : Vector) :
    HurwitzAxisCovariance.rotate (toNativeAddress (rightAddress axis a)) v =
      HurwitzAxisCovariance.rotate (toNativeAddress a) (halfTurn axis v) := by
  have conjugation :
      unit (toNativeAddress (rightAddress axis a)) * imaginary v *
          star (unit (toNativeAddress (rightAddress axis a))) =
        unit (toNativeAddress a) * imaginary (halfTurn axis v) *
          star (unit (toNativeAddress a)) := by
    rw [unit_rightAddress, ← halfTurn_conjugation]
    split <;> simp only [star_neg, neg_mul, mul_neg, neg_neg, star_mul, mul_assoc]
  exact congrArg (fun q : ℍ[ℝ] => ![q.imI, q.imJ, q.imK]) conjugation

end
end ChartGate

namespace PrimeMixture

/-- Three conditionally independent flip indicators in fixed, first, second order. -/
abbrev Bits := D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment.Address

/-- The conditional product law on the eight outcomes. At duration `x` the
three parameters are `r*x`, `s*x`, and `t*x`. -/
def blockWeight (p q h : ℝ) (b : Bits) : ℝ :=
  bitCoefficient p b.1 * bitCoefficient q b.2.1 * bitCoefficient h b.2.2

/-- The probability of a Boolean event under the conditional product law. -/
def eventMass (p q h : ℝ) (event : Bits → Bool) : ℝ :=
  ∑ b : Bits, if event b then blockWeight p q h b else 0

private theorem marginal_fixed (p q h : ℝ) : eventMass p q h (fun b => b.1) = p := by
  simp [eventMass, blockWeight, bitCoefficient_eq, Fintype.sum_prod_type]
  ring

private theorem marginal_first (p q h : ℝ) : eventMass p q h (fun b => b.2.1) = q := by
  simp [eventMass, blockWeight, bitCoefficient_eq, Fintype.sum_prod_type]
  ring

private theorem marginal_second (p q h : ℝ) : eventMass p q h (fun b => b.2.2) = h := by
  simp [eventMass, blockWeight, bitCoefficient_eq, Fintype.sum_prod_type]
  ring

/-- The probability that two independent Bernoulli indicators disagree. -/
def xorRate (p q : ℝ) : ℝ := p * (1 - q) + (1 - p) * q

private theorem xor_fixed_first (p q h : ℝ) :
    eventMass p q h (fun b => Bool.xor b.1 b.2.1) = xorRate p q := by
  simp [eventMass, blockWeight, bitCoefficient_eq, xorRate, Fintype.sum_prod_type,
    Bool.xor]
  ring

private theorem xor_fixed_second (p q h : ℝ) :
    eventMass p q h (fun b => Bool.xor b.1 b.2.2) = xorRate p h := by
  simp [eventMass, blockWeight, bitCoefficient_eq, xorRate, Fintype.sum_prod_type,
    Bool.xor]
  ring

section Mixing

variable {Ω : Type*} [MeasurableSpace Ω]

/-- First duration moment under the mixing measure. -/
def M1 (μ : Measure Ω) (X : Ω → ℝ) : ℝ := ∫ ω, X ω ∂μ

/-- Second duration moment under the mixing measure. -/
def M2 (μ : Measure Ω) (X : Ω → ℝ) : ℝ := ∫ ω, X ω ^ 2 ∂μ

/-- Integrated conditional flip rate. -/
def u (μ : Measure Ω) (X : Ω → ℝ) (r : ℝ) : ℝ := ∫ ω, r * X ω ∂μ

/-- Integrated conditional XOR rate. -/
def v (μ : Measure Ω) (X : Ω → ℝ) (r s : ℝ) : ℝ :=
  ∫ ω, xorRate (r * X ω) (s * X ω) ∂μ

private theorem u_eq (μ : Measure Ω) (X : Ω → ℝ) (r : ℝ) :
    u μ X r = r * M1 μ X :=
  integral_const_mul r X

private theorem xorRate_duration (r s x : ℝ) :
    xorRate (r * x) (s * x) = (r + s) * x - 2 * r * s * x ^ 2 := by
  unfold xorRate
  ring

private theorem v_eq {μ : Measure Ω} {X : Ω → ℝ}
    (h1 : Integrable X μ) (h2 : Integrable (fun ω => X ω ^ 2) μ) (r s : ℝ) :
    v μ X r s = (r + s) * M1 μ X - 2 * r * s * M2 μ X := by
  unfold v M1 M2
  simp only [xorRate_duration]
  rw [integral_sub (h1.const_mul (r + s)) (h2.const_mul (2 * r * s)),
    integral_const_mul, integral_const_mul]

/-- Mixture of a conditional event probability over arbitrary durations. -/
def mixedEvent (μ : Measure Ω) (X : Ω → ℝ) (r s t : ℝ) (event : Bits → Bool) : ℝ :=
  ∫ ω, eventMass (r * X ω) (s * X ω) (t * X ω) event ∂μ

private theorem mixed_marginal_fixed (μ : Measure Ω) (X : Ω → ℝ) (r s t : ℝ) :
    mixedEvent μ X r s t (fun b => b.1) = r * M1 μ X := by
  simpa only [mixedEvent, marginal_fixed, u] using u_eq μ X r

private theorem mixed_marginal_first (μ : Measure Ω) (X : Ω → ℝ) (r s t : ℝ) :
    mixedEvent μ X r s t (fun b => b.2.1) = s * M1 μ X := by
  simpa only [mixedEvent, marginal_first, u] using u_eq μ X s

private theorem mixed_marginal_second (μ : Measure Ω) (X : Ω → ℝ) (r s t : ℝ) :
    mixedEvent μ X r s t (fun b => b.2.2) = t * M1 μ X := by
  simpa only [mixedEvent, marginal_second, u] using u_eq μ X t

private theorem mixed_xor_fixed_first {μ : Measure Ω} {X : Ω → ℝ}
    (h1 : Integrable X μ) (h2 : Integrable (fun ω => X ω ^ 2) μ) (r s t : ℝ) :
    mixedEvent μ X r s t (fun b => Bool.xor b.1 b.2.1) =
      (r + s) * M1 μ X - 2 * r * s * M2 μ X := by
  simpa only [mixedEvent, xor_fixed_first, v] using v_eq h1 h2 r s

private theorem mixed_xor_fixed_second {μ : Measure Ω} {X : Ω → ℝ}
    (h1 : Integrable X μ) (h2 : Integrable (fun ω => X ω ^ 2) μ) (r s t : ℝ) :
    mixedEvent μ X r s t (fun b => Bool.xor b.1 b.2.2) =
      (r + t) * M1 μ X - 2 * r * t * M2 μ X := by
  simpa only [mixedEvent, xor_fixed_second, v] using v_eq h1 h2 r t

end Mixing
end PrimeMixture

namespace Orientation
/-- Marginal flip probabilities in an axis-adapted order. The statistic is scaled
by the fixed-coordinate rate to avoid division. -/
structure Triple where
  fixed : ℝ
  first : ℝ
  second : ℝ
  deriving DecidableEq

def correct (r : Triple) (m : ℝ) : Triple := ⟨r.fixed*m,r.first*m,r.second*m⟩

def turned (r : Triple) (m s : ℝ) : Triple :=
  ⟨r.fixed*m,(r.fixed+r.second)*m-2*r.fixed*r.second*s,
    (r.fixed+r.first)*m-2*r.fixed*r.first*s⟩

def statistic (r u : Triple) : ℝ :=
  r.fixed*r.first*u.first - r.fixed*r.second*u.second - (r.first^2-r.second^2)*u.fixed

def contrast (r : Triple) := r.fixed*(r.first-r.second)*(r.fixed-r.first-r.second)

private theorem clean_zero (r : Triple) (m : ℝ) : statistic r (correct r m)=0 := by
  unfold correct statistic
  ring

private theorem wrong_value (r : Triple) (m s : ℝ) : statistic r (turned r m s)=contrast r*m := by
  unfold statistic turned contrast
  ring

private theorem distinguish (r : Triple) (m s v : ℝ) (h : contrast r*m≠0) : turned r m s ≠ correct r v := by
  intro eq
  apply h
  rw [←wrong_value r m s,eq,clean_zero]

/-- Exact incompatibility with the entire one-parameter family of clean marginals. -/
private theorem compatible_iff (r : Triple) (m s : ℝ) (hr : r.fixed≠0) :
    (∃ v, turned r m s = correct r v) ↔
    (r.fixed+r.second-r.first)*m=2*r.fixed*r.second*s ∧
    (r.fixed+r.first-r.second)*m=2*r.fixed*r.first*s := by
  constructor
  · rintro ⟨v,eq⟩
    have same := congrArg Triple.fixed eq
    change r.fixed*m=r.fixed*v at same
    have vm : m=v := mul_left_cancel₀ hr same
    have e1 := congrArg Triple.first eq
    have e2 := congrArg Triple.second eq
    subst v
    change (r.fixed+r.second)*m-2*r.fixed*r.second*s=r.first*m at e1
    change (r.fixed+r.first)*m-2*r.fixed*r.first*s=r.second*m at e2
    constructor <;> linarith
  · rintro ⟨a,b⟩
    refine ⟨m,?_⟩
    unfold turned correct
    congr 1 <;> linarith

def primeRates (p q t : ℕ) : Triple :=
  ⟨Real.log (p:ℝ)/Real.pi, Real.log (q:ℝ)/Real.pi, Real.log (t:ℝ)/Real.pi⟩

private theorem prime_contrast {p q t : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (ht : Nat.Prime t)
    (hqt : q≠t) : contrast (primeRates p q t) ≠0 := by
  have lp : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have pos (k : ℕ) (hk : Nat.Prime k) : (0:ℝ)<k := by exact_mod_cast hk.pos
  have logs : Real.log (q:ℝ) ≠ Real.log (t:ℝ) := by
    intro eq
    apply hqt
    exact_mod_cast Real.log_injOn_pos (pos q hq) (pos t ht) eq
  have noProduct : p≠q*t := by
    intro eq
    have impossible := (Nat.prime_mul_iff.mp (eq ▸ hp))
    rcases impossible with u|u
    · exact ht.ne_one u.2
    · exact hq.ne_one u.2
  have sum : Real.log (p:ℝ) ≠ Real.log (q:ℝ)+Real.log (t:ℝ) := by
    intro eq
    rw [←Real.log_mul (ne_of_gt (pos q hq)) (ne_of_gt (pos t ht))] at eq
    have e := Real.log_injOn_pos (pos p hp) (mul_pos (pos q hq) (pos t ht)) eq
    exact noProduct (by exact_mod_cast e)
  unfold contrast primeRates
  apply mul_ne_zero (mul_ne_zero (div_ne_zero (ne_of_gt lp) Real.pi_ne_zero) ?_) ?_
  · rw [←sub_div]
    exact div_ne_zero (sub_ne_zero.mpr logs) Real.pi_ne_zero
  · rw [←sub_div,←sub_div]
    apply div_ne_zero _ Real.pi_ne_zero
    intro h
    exact sum (by linarith)

def span (r : Triple) : ℝ := |r.fixed*r.first|+|r.fixed*r.second|+|r.first^2-r.second^2|

private theorem stable (r : Triple) (m s v d : ℝ)
    (h0 : |(turned r m s).fixed-(correct r v).fixed|≤d)
    (h1 : |(turned r m s).first-(correct r v).first|≤d)
    (h2 : |(turned r m s).second-(correct r v).second|≤d) :
    |contrast r*m| ≤ span r*d := by
  let u:=turned r m s
  let w:=correct r v
  let a:=r.fixed*r.first
  let b:=r.fixed*r.second
  let c:=r.first^2-r.second^2
  have eq : contrast r*m = a*(u.first-w.first)-b*(u.second-w.second)-c*(u.fixed-w.fixed) := by
    have v0 := clean_zero r v
    have v1 := wrong_value r m s
    change statistic r w=0 at v0
    change statistic r u=contrast r*m at v1
    unfold statistic at v0 v1
    dsimp [a,b,c]
    linarith
  rw [eq]
  have tri := abs_sub (a*(u.first-w.first)-b*(u.second-w.second)) (c*(u.fixed-w.fixed))
  have tri2 := abs_sub (a*(u.first-w.first)) (b*(u.second-w.second))
  rw [abs_mul a _,abs_mul b _] at tri2
  rw [abs_mul] at tri
  have e0 := mul_le_mul_of_nonneg_left h0 (abs_nonneg c)
  have e1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
  have e2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg b)
  change |a*(u.first-w.first)-b*(u.second-w.second)-c*(u.fixed-w.fixed)|≤(|a|+|b|+|c|)*d
  change |c| * |u.fixed-w.fixed|≤_ at e0
  change |a| * |u.first-w.first|≤_ at e1
  change |b| * |u.second-w.second|≤_ at e2
  nlinarith only [tri,tri2,e0,e1,e2]
end Orientation

open D5.S3.TotalVariation.Pinsker D5.S3.TotalVariation.Metric
namespace Orientation
/-- Each entry is the mass of a specified event in the same finite mask space. -/
def selected {ι : Type*} [Fintype ι] (p : ι → ℝ) (a b c : Finset ι) : Triple :=
  ⟨∑ z ∈ a, p z, ∑ z ∈ b, p z, ∑ z ∈ c, p z⟩

private theorem variation_bound {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (hmass : ∑ z, p z = ∑ z, q z) (a b c : Finset ι)
    (r : Triple) (m s v : ℝ) (hp : selected p a b c = turned r m s)
    (hq : selected q a b c = correct r v) :
    |contrast r * m| ≤ span r * totalVariation p q := by
  have evt (e : Finset ι) : |(∑ z ∈ e, p z) - ∑ z ∈ e, q z| ≤ totalVariation p q :=
    (total_variation_eq_sup_event_gap p q hmass).2 ⟨e, rfl⟩
  apply stable r m s v
  all_goals rw [← hp, ← hq]
  · exact evt a
  · exact evt b
  · exact evt c
end Orientation

open MeasureTheory
open ChartGate PrimeMixture
open _root_.D5.S3.Geometry.UnitQuaternions.PrimeFlipMountIdentification.Orientation
open D5.S3.TotalVariation.Pinsker

/-- Put the chosen fixed axis first, preserving the cyclic order of the remaining axes. -/
def cyclic (axis : HalfTurnAxis) (a : Address) : Address :=
  match axis with
  | .i => a
  | .j => (a.2.1, a.2.2, a.1)
  | .k => (a.2.2, a.1, a.2.1)

def uncyclic (axis : HalfTurnAxis) (a : Address) : Address :=
  match axis with
  | .i => a
  | .j => (a.2.2, a.1, a.2.1)
  | .k => (a.2.1, a.2.2, a.1)

private theorem cycle_turn (axis : HalfTurnAxis) (a : Address) :
    cyclic axis (differenceMap axis (uncyclic axis a)) =
      (a.1, a.1 ^^ a.2.2, a.1 ^^ a.2.1) := by
  cases axis <;> rfl

/-- A duration measurement and its three clock rates in axis-adapted order. -/
structure Experiment where
  duration : Measure ℝ
  rates : Triple
  axis : HalfTurnAxis

def firstMoment (e : Experiment) := M1 e.duration id
def secondMoment (e : Experiment) := M2 e.duration id

/-- The argument indexes the physical hypothesis, after converting native address differences
back into the selected cyclic coordinate order. -/
def deviceBits (ax : HalfTurnAxis) (wrong : Bool) (b : Bits) : Bits :=
  if wrong then cyclic ax (differenceMap ax (uncyclic ax b)) else b

/-- Integrate the actual eight product weights over the dwell-time law, separately for
the three selected bit events. -/
def mountRead (e : Experiment) (wrong : Bool) : Triple :=
  let r := e.rates
  let event := mixedEvent e.duration id r.fixed r.first r.second
  ⟨event (fun b => (deviceBits e.axis wrong b).1),
   event (fun b => (deviceBits e.axis wrong b).2.1),
   event (fun b => (deviceBits e.axis wrong b).2.2)⟩

private theorem clean_read (e : Experiment) : mountRead e false = correct e.rates (firstMoment e) := by
  simp only [mountRead, deviceBits, Bool.false_eq_true, ite_false, mixed_marginal_fixed,
    mixed_marginal_first, mixed_marginal_second, correct, firstMoment]

private theorem turned_read (e : Experiment) (h₁ : Integrable (id : ℝ → ℝ) e.duration)
    (h₂ : Integrable (fun x : ℝ => x ^ 2) e.duration) :
    mountRead e true = turned e.rates (firstMoment e) (secondMoment e) := by
  simp only [mountRead, deviceBits, ite_true, cycle_turn, mixed_marginal_fixed,
    mixed_xor_fixed_second h₁ h₂, mixed_xor_fixed_first h₁ h₂, turned, firstMoment, secondMoment]

def mountLaw (e : Experiment) (read : Bool → Triple) : Prop :=
  (∀ a v, D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance.rotate
      (toNativeAddress (rightAddress e.axis a)) v =
    D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance.rotate
      (toNativeAddress a) (halfTurn e.axis v)) ∧
  (∀ a b, xorAddress (rightAddress e.axis a) (rightAddress e.axis b) =
    differencePerm e.axis (xorAddress a b)) ∧
  read false = correct e.rates (firstMoment e) ∧
  (Integrable (id : ℝ → ℝ) e.duration → Integrable (fun x : ℝ => x ^ 2) e.duration →
    read true = turned e.rates (firstMoment e) (secondMoment e) ∧
    statistic e.rates (read true) = contrast e.rates * firstMoment e ∧
    (e.rates.fixed ≠ 0 → ((∃ v, read true = correct e.rates v) ↔
      (e.rates.fixed + e.rates.second - e.rates.first) * firstMoment e =
        2 * e.rates.fixed * e.rates.second * secondMoment e ∧
      (e.rates.fixed + e.rates.first - e.rates.second) * firstMoment e =
        2 * e.rates.fixed * e.rates.first * secondMoment e)) ∧
    (∀ {p q t : ℕ}, p.Prime → q.Prime → t.Prime → q ≠ t →
      e.rates = primeRates p q t → firstMoment e ≠ 0 → ∀ v, read true ≠ correct e.rates v) ∧
    (∀ (P Q : Bits → ℝ), (∑ z, P z) = ∑ z, Q z → ∀ a b c v,
      selected P a b c = read true → selected Q a b c = correct e.rates v →
      |contrast e.rates * firstMoment e| ≤ span e.rates * totalVariation P Q))

/-- Right half-turns change the flip masks of a pair of exposures by an XOR permutation.
In the conditional product model this yields an exact orientation statistic independent
of the second moment. When all three rate labels are primes and the two moving labels differ, a specified
wrong half-turn at nonzero mean duration excludes every fitted clean mean. -/
theorem prime_flip_mount_identification (e : Experiment) : mountLaw e (mountRead e) := by
  refine ⟨rotate_rightAddress e.axis, xorAddress_rightAddress e.axis, clean_read e, ?_⟩
  intro h₁ h₂
  rw [turned_read e h₁ h₂]
  refine ⟨rfl, wrong_value .., (fun hr => compatible_iff _ _ _ hr), ?_, ?_⟩
  · intro p q t hp hq ht hqt hr hm v
    exact distinguish _ _ _ _ (mul_ne_zero (hr ▸ prime_contrast hp hq ht hqt) hm)
  · intro P Q hmass a b c v hp hq
    exact variation_bound P Q hmass a b c _ _ _ v hp hq


end D5.S3.Geometry.UnitQuaternions.PrimeFlipMountIdentification
