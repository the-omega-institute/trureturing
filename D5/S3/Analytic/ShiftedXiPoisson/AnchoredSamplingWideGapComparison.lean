/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWideGapComparison
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWideGapComparison
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Order.Monotone.Union]
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWideGapComparison.gap_strictAntiOn_near_one; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWideGapComparison.rows_check
   digest: The attained sharp quadratic gap coefficient strictly decreases on [99/100, 1]. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitComparison
import Mathlib.Order.Monotone.Union

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison

open Set Filter
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate
  (E Er Et Err Ert R Rr Rrr H F_radial F_scale F_radial_radial F_radial_scale normalizedCost_eq_profile box_mul)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitComparison (minimizer_bracket_of_test_derivatives)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (normalizedCost normalizedCost_strictConvex normalize_minimizer)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
  (quadraticGapQuotient scale_gap_quotient_unique scale_gap_quotient_minimizer_left)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths
  (costPair costPair_smooth cost_differentiableAt gapStationaryEquation
    hasDerivAt_gap_of_off_diagonal costRadial_smooth implicit_branch_with_derivative)

structure RationalBox where
  lo : ℚ
  hi : ℚ

namespace RationalBox

def Holds (p : RationalBox) (x : ℝ) : Prop := (p.lo : ℝ) ≤ x ∧ x ≤ (p.hi : ℝ)

def point (q : ℚ) : RationalBox := ⟨q,q⟩
private def add (p q : RationalBox) : RationalBox := ⟨p.lo+q.lo,p.hi+q.hi⟩
private def neg (p : RationalBox) : RationalBox := ⟨-p.hi,-p.lo⟩
private def sub (p q : RationalBox) : RationalBox := add p (neg q)
private def mul (p q : RationalBox) : RationalBox :=
  ⟨min (min (p.lo*q.lo) (p.lo*q.hi)) (min (p.hi*q.lo) (p.hi*q.hi)),
   max (max (p.lo*q.lo) (p.lo*q.hi)) (max (p.hi*q.lo) (p.hi*q.hi))⟩
private def recip (p : RationalBox) : RationalBox := ⟨1/p.hi,1/p.lo⟩
private def div (p q : RationalBox) : RationalBox := mul p (recip q)
private def pow (p : RationalBox) (n : ℕ) : RationalBox := ⟨p.lo^n,p.hi^n⟩

theorem holds_point (q : ℚ) : (point q).Holds q := ⟨le_rfl,le_rfl⟩

private theorem holds_add {p q : RationalBox} {x y : ℝ} (hx : p.Holds x) (hy : q.Holds y) :
    (p.add q).Holds (x+y) := by
  simpa only [Holds,add,Rat.cast_add] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

private theorem holds_neg {p : RationalBox} {x : ℝ} (hx : p.Holds x) : p.neg.Holds (-x) := by
  simpa only [Holds,neg,Rat.cast_neg] using
    And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

private theorem holds_sub {p q : RationalBox} {x y : ℝ} (hx : p.Holds x) (hy : q.Holds y) :
    (p.sub q).Holds (x-y) := by
  simpa only [sub,sub_eq_add_neg] using holds_add hx (holds_neg hy)

private theorem holds_mul {p q : RationalBox} {x y : ℝ} (hx : p.Holds x) (hy : q.Holds y) :
    (p.mul q).Holds (x*y) := by
  unfold Holds mul
  push_cast
  exact box_mul hx hy

private theorem holds_recip {p : RationalBox} {x : ℝ} (hx : p.Holds x) (hp : 0<p.lo) :
    p.recip.Holds (1/x) := by
  have h : (0:ℝ) < p.lo := by exact_mod_cast hp
  simpa only [Holds,recip,Rat.cast_div,Rat.cast_one] using
    And.intro (one_div_le_one_div_of_le (h.trans_le hx.1) hx.2)
      (one_div_le_one_div_of_le h hx.1)

private theorem holds_div {p q : RationalBox} {x y : ℝ} (hx : p.Holds x) (hy : q.Holds y)
    (hq : 0<q.lo) : (p.div q).Holds (x/y) := by
  simpa only [div,div_eq_mul_inv,one_mul] using holds_mul hx (holds_recip hy hq)

private theorem holds_pow {p : RationalBox} {x : ℝ} (hx : p.Holds x) (hp : 0≤p.lo) (n : ℕ) :
    (p.pow n).Holds (x^n) := by
  have h : (0:ℝ) ≤ p.lo := by exact_mod_cast hp
  simpa only [Holds,pow,Rat.cast_pow] using
    And.intro (pow_le_pow_left₀ h hx.1 n) (pow_le_pow_left₀ (h.trans hx.1) hx.2 n)

private theorem holds_sqrt {p q : RationalBox} {x : ℝ} (hx : p.Holds x)
    (hqlo : 0 ≤ q.lo) (hqhi : 0 ≤ q.hi) (hl : q.lo^2 ≤ p.lo) (hh : p.hi ≤ q.hi^2) :
    q.Holds (Real.sqrt x) := by
  have hL : (0:ℝ) ≤ q.lo := by exact_mod_cast hqlo
  have hH : (0:ℝ) ≤ q.hi := by exact_mod_cast hqhi
  have hpl : (q.lo : ℝ)^2 ≤ p.lo := by exact_mod_cast hl
  have hph : (p.hi : ℝ) ≤ (q.hi : ℝ)^2 := by exact_mod_cast hh
  exact ⟨(Real.le_sqrt hL ((sq_nonneg _).trans (hpl.trans hx.1))).2 (hpl.trans hx.1),
    (Real.sqrt_le_left hH).2 (hx.2.trans hph)⟩

end RationalBox

/-- Operations used to evaluate the normalized cost and its derivatives. -/
inductive ProfileExpr where
  | var (index : Nat)
  | rat (q : ℚ)
  | add (a b : ProfileExpr)
  | sub (a b : ProfileExpr)
  | mul (a b : ProfileExpr)
  | div (a b : ProfileExpr)
  | neg (a : ProfileExpr)
  | pow (a : ProfileExpr) (n : Nat)
  | sqrt (a : ProfileExpr)

namespace ProfileExpr
open RationalBox

noncomputable def eval (x : Nat → ℝ) : ProfileExpr → ℝ
  | .var i => x i
  | .rat q => q
  | .add a b => eval x a + eval x b
  | .sub a b => eval x a - eval x b
  | .mul a b => eval x a * eval x b
  | .div a b => eval x a / eval x b
  | .neg a => -eval x a
  | .pow a n => eval x a ^ n
  | .sqrt a => Real.sqrt (eval x a)

/-- Integer square root on a decimal grid. The enclosure is checked against the input. -/
private def sqrtGrid (q : ℚ) : ℕ :=
  Nat.sqrt (Rat.floor (q * 10^18)).toNat

private def sqrtCandidate (p : RationalBox) : RationalBox :=
  ⟨(sqrtGrid p.lo : ℚ) / 10^9, ((sqrtGrid p.hi + 1 : ℕ) : ℚ) / 10^9⟩

private def sqrtEnclosure (p : RationalBox) : Option RationalBox :=
  let q := sqrtCandidate p
  if 0 ≤ q.lo ∧ 0 ≤ q.hi ∧ q.lo^2 ≤ p.lo ∧ p.hi ≤ q.hi^2 then some q else none

private theorem sqrtEnclosure_sound {p q : RationalBox} {x : ℝ} (hx : p.Holds x)
    (h : sqrtEnclosure p = some q) : q.Holds (Real.sqrt x) := by
  dsimp only [sqrtEnclosure] at h
  split at h
  next hc =>
    cases h
    exact holds_sqrt hx hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  next => contradiction

private def enclosure (boxes : Nat → RationalBox) : ProfileExpr → Option RationalBox
  | .var i => some (boxes i)
  | .rat q => some (point q)
  | .add a b => do return (← enclosure boxes a).add (← enclosure boxes b)
  | .sub a b => do return (← enclosure boxes a).sub (← enclosure boxes b)
  | .mul a b => do return (← enclosure boxes a).mul (← enclosure boxes b)
  | .div a b => do
    let A ← enclosure boxes a
    let B ← enclosure boxes b
    if 0 < B.lo then some (A.div B) else none
  | .neg a => do return (← enclosure boxes a).neg
  | .pow a n => do
    let A ← enclosure boxes a
    if 0 ≤ A.lo then some (A.pow n) else none
  | .sqrt a => do sqrtEnclosure (← enclosure boxes a)

private theorem enclosure_binary {u v : Option RationalBox} {b : RationalBox}
    {op : RationalBox → RationalBox → RationalBox}
    (h : (do return op (← u) (← v)) = some b) :
    ∃ U V, u = some U ∧ v = some V ∧ b = op U V := by
  cases u <;> cases v <;> simp_all

private theorem eval_enclosed {boxes : Nat → RationalBox} {x : Nat → ℝ}
    (hx : ∀ i, (boxes i).Holds (x i)) :
    ∀ (e : ProfileExpr) {out : RationalBox}, enclosure boxes e = some out → out.Holds (eval x e) := by
  intro e
  induction e with
  | var i =>
    intro out h
    cases h
    exact hx i
  | rat q =>
    intro out h
    cases h
    exact holds_point q
  | add a b ha hb =>
    intro out h
    obtain ⟨A,B,hA,hB,rfl⟩ := enclosure_binary (op := RationalBox.add) h
    exact holds_add (ha hA) (hb hB)
  | sub a b ha hb =>
    intro out h
    obtain ⟨A,B,hA,hB,rfl⟩ := enclosure_binary (op := RationalBox.sub) h
    exact holds_sub (ha hA) (hb hB)
  | mul a b ha hb =>
    intro out h
    obtain ⟨A,B,hA,hB,rfl⟩ := enclosure_binary (op := RationalBox.mul) h
    exact holds_mul (ha hA) (hb hB)
  | div a b ha hb =>
    intro out h
    cases hA : enclosure boxes a with
    | none => simp [enclosure,hA] at h
    | some A =>
      cases hB : enclosure boxes b with
      | none => simp [enclosure,hA,hB] at h
      | some B =>
        by_cases hpos : 0 < B.lo
        · have he : A.div B = out := by simpa [enclosure,hA,hB,hpos] using h
          rw [← he]
          exact holds_div (ha hA) (hb hB) hpos
        · simp [enclosure,hA,hB,hpos] at h
  | neg a ha =>
    intro out h
    cases hA : enclosure boxes a with
    | none => simp [enclosure,hA] at h
    | some A =>
      have he : A.neg = out := by simpa [enclosure,hA] using h
      rw [← he]
      exact holds_neg (ha hA)
  | pow a n ha =>
    intro out h
    cases hA : enclosure boxes a with
    | none => simp [enclosure,hA] at h
    | some A =>
      by_cases hpos : 0 ≤ A.lo
      · have he : A.pow n = out := by simpa [enclosure,hA,hpos] using h
        rw [← he]
        exact holds_pow (ha hA) hpos n
      · simp [enclosure,hA,hpos] at h
  | sqrt a ha =>
    intro out h
    cases hA : enclosure boxes a with
    | none => simp [enclosure,hA] at h
    | some A =>
      exact sqrtEnclosure_sound (ha hA) (by simpa [enclosure,hA] using h)

end ProfileExpr

open ProfileExpr RationalBox

scoped instance (n : Nat) : OfNat ProfileExpr n := ⟨.rat n⟩
scoped instance : Add ProfileExpr := ⟨.add⟩
scoped instance : Sub ProfileExpr := ⟨.sub⟩
scoped instance : Mul ProfileExpr := ⟨.mul⟩
scoped instance : Div ProfileExpr := ⟨.div⟩
scoped instance : Neg ProfileExpr := ⟨.neg⟩
scoped instance : HPow ProfileExpr Nat ProfileExpr := ⟨.pow⟩

def scale : ProfileExpr := .var 0
def anchor : ProfileExpr := .var 1
def ratio : ProfileExpr := .var 2

def radical (r : ProfileExpr) := ProfileExpr.sqrt (1-scale*r)
def invDen (r : ProfileExpr) := 1/(r^2*(1-r))
def logDerivative (r : ProfileExpr) := 1/(1-r)-2/r
def invDenDerivative (r : ProfileExpr) := invDen r * logDerivative r

private def cost (r : ProfileExpr) :=
  (1+radical r)*invDen r-scale/(4*r)

def radial (r : ProfileExpr) :=
  (1+radical r)*invDenDerivative r-scale*invDen r/(2*radical r)+scale/(4*r^2)

private def scalePartial (r : ProfileExpr) :=
  -r*invDen r/(2*radical r)-1/(4*r)

def curvature (r : ProfileExpr) :=
  (1+radical r)*(invDen r*((logDerivative r)^2+1/(1-r)^2+2/r^2)) -
    scale*invDenDerivative r/(radical r) - scale^2*invDen r/(4*(radical r)^3) - scale/(2*r^3)

def mixed (r : ProfileExpr) :=
  -(invDen r+r*invDenDerivative r)/(2*radical r) -
    scale*r*invDen r/(4*(radical r)^3) + 1/(4*r^2)

private def stationary :=
  radial ratio*(ratio-anchor) - 2*(cost ratio-cost anchor)

private def slope :=
  (scalePartial ratio-scalePartial anchor)/(anchor-ratio)^2 +
    2*(cost ratio-cost anchor)*mixed anchor/((anchor-ratio)^3*curvature anchor)

/-- Scale endpoints are indexed on a common grid. Ratio endpoints are decimal numerators. -/
private structure Row where
  index : Nat
  aLo : Nat
  aHi : Nat
  bLo : Nat
  bHi : Nat

private def endpoint (i : Nat) : ℚ := (12672 + (i : ℚ))/12800

private def Row.scales (c : Row) : RationalBox := ⟨endpoint c.index, endpoint (c.index+1)⟩
private def Row.anchors (c : Row) : RationalBox := ⟨(c.aLo : ℚ)/10^6, (c.aHi : ℚ)/10^6⟩
private def Row.ratios (c : Row) : RationalBox := ⟨(c.bLo : ℚ)/10^4, (c.bHi : ℚ)/10^4⟩

private def boxes (t a b : RationalBox) : Nat → RationalBox
  | 0 => t
  | 1 => a
  | _ => b

noncomputable def values (t a b : ℝ) : Nat → ℝ
  | 0 => t
  | 1 => a
  | _ => b

private theorem values_hold {T A B : RationalBox} {t a b : ℝ}
    (ht : T.Holds t) (ha : A.Holds a) (hb : B.Holds b) :
    ∀ i, (boxes T A B i).Holds (values t a b i)
  | 0 => ht
  | 1 => ha
  | _+2 => hb

def below (T A B : RationalBox) (e : ProfileExpr) (k : ℚ) : Bool :=
  match enclosure (boxes T A B) e with
  | some p => decide (p.hi ≤ k)
  | none => false

def above (T A B : RationalBox) (e : ProfileExpr) (k : ℚ) : Bool :=
  match enclosure (boxes T A B) e with
  | some p => decide (k ≤ p.lo)
  | none => false

theorem below_sound {T A B : RationalBox} {t a b : ℝ} {e : ProfileExpr} {k : ℚ}
    (ht : T.Holds t) (ha : A.Holds a) (hb : B.Holds b) (h : below T A B e k = true) :
    eval (values t a b) e ≤ (k : ℝ) := by
  unfold below at h
  split at h
  next p hp =>
    exact (eval_enclosed (values_hold ht ha hb) e hp).2.trans
      (by exact_mod_cast of_decide_eq_true h)
  next => contradiction

theorem above_sound {T A B : RationalBox} {t a b : ℝ} {e : ProfileExpr} {k : ℚ}
    (ht : T.Holds t) (ha : A.Holds a) (hb : B.Holds b) (h : above T A B e k = true) :
    (k : ℝ) ≤ eval (values t a b) e := by
  unfold above at h
  split at h
  next p hp =>
    exact (show (k : ℝ) ≤ (p.lo : ℝ) by exact_mod_cast of_decide_eq_true h).trans
      (eval_enclosed (values_hold ht ha hb) e hp).1
  next => contradiction

private def minMargin : ℚ := 1/10^9

private def check (c : Row) : Bool :=
  let T := c.scales
  let A := c.anchors
  let B := c.ratios
  decide (0 < T.lo ∧ T.hi ≤ 1 ∧ 0 < B.lo ∧ B.lo ≤ B.hi ∧
    B.hi < A.lo ∧ A.lo ≤ A.hi ∧ A.hi < 1) &&
  below T A (point A.lo) (radial ratio) (-minMargin) &&
  above T A (point A.hi) (radial ratio) minMargin &&
  above T A (point B.lo) stationary minMargin &&
  below T A (point B.hi) stationary (-minMargin) &&
  above T A B (curvature anchor) 1 &&
  below T A B slope (-1)

open ProfileExpr RationalBox

/-- Boxes for the scale, the cost minimizer, and the quotient minimizer. -/
structure Cell where
  scales : RationalBox
  anchors : RationalBox
  ratios : RationalBox

private def Row.cell (c : Row) : Cell := ⟨c.scales, c.anchors, c.ratios⟩

def Cell.Valid (c : Cell) : Prop :=
  let T := c.scales
  let A := c.anchors
  let B := c.ratios
  0 < T.lo ∧ T.hi ≤ 1 ∧ 0 < B.lo ∧ B.lo ≤ B.hi ∧
    B.hi < A.lo ∧ A.lo ≤ A.hi ∧ A.hi < 1

private theorem valid_of_check {c : Row} (h : check c = true) : c.cell.Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1

theorem positiveRad {t r : ℝ} (ht : t ≤ 1) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < 1-t*r := by
  have h := mul_le_mul_of_nonneg_right ht hr.1.le
  linarith [hr.2]

theorem Cell.scale_mem {c : Cell} (hc : c.Valid) {t : ℝ} (ht : c.scales.Holds t) :
    t ∈ Ioc (0:ℝ) 1 :=
  ⟨(show (0:ℝ) < c.scales.lo by exact_mod_cast hc.1).trans_le ht.1,
    ht.2.trans (by exact_mod_cast hc.2.1)⟩

theorem Cell.ratio_mem {c : Cell} (hc : c.Valid) {b : ℝ} (hb : c.ratios.Holds b) :
    b ∈ Ioo (0:ℝ) 1 := by
  have h₁ : (0:ℝ) < c.ratios.lo := by exact_mod_cast hc.2.2.1
  have h₂ : (c.ratios.hi:ℝ) < c.anchors.lo := by exact_mod_cast hc.2.2.2.2.1
  have h₃ : (c.anchors.lo:ℝ) ≤ c.anchors.hi := by exact_mod_cast hc.2.2.2.2.2.1
  have h₄ : (c.anchors.hi:ℝ) < 1 := by exact_mod_cast hc.2.2.2.2.2.2
  exact ⟨h₁.trans_le hb.1, hb.2.trans_lt (h₂.trans (h₃.trans_lt h₄))⟩

theorem Cell.anchor_mem {c : Cell} (hc : c.Valid) {a : ℝ} (ha : c.anchors.Holds a) :
    a ∈ Ioo (0:ℝ) 1 := by
  have h₁ : (0:ℝ) < c.ratios.lo := by exact_mod_cast hc.2.2.1
  have h₂ : (c.ratios.lo:ℝ) ≤ c.ratios.hi := by exact_mod_cast hc.2.2.2.1
  have h₃ : (c.ratios.hi:ℝ) < c.anchors.lo := by exact_mod_cast hc.2.2.2.2.1
  have h₄ : (c.anchors.hi:ℝ) < 1 := by exact_mod_cast hc.2.2.2.2.2.2
  exact ⟨h₁.trans_le (h₂.trans (h₃.le.trans ha.1)), ha.2.trans_lt h₄⟩

theorem Cell.ratio_lt_anchor {c : Cell} (hc : c.Valid) {a b : ℝ}
    (ha : c.anchors.Holds a) (hb : c.ratios.Holds b) : b < a :=
  hb.2.trans_lt ((show (c.ratios.hi:ℝ) < c.anchors.lo by exact_mod_cast hc.2.2.2.2.1).trans_le ha.1)

theorem Cell.anchorLo_holds {c : Cell} (hc : c.Valid) : c.anchors.Holds c.anchors.lo :=
  ⟨le_rfl, by exact_mod_cast hc.2.2.2.2.2.1⟩
theorem Cell.anchorHi_holds {c : Cell} (hc : c.Valid) : c.anchors.Holds c.anchors.hi :=
  ⟨by exact_mod_cast hc.2.2.2.2.2.1, le_rfl⟩
theorem Cell.ratioLo_holds {c : Cell} (hc : c.Valid) : c.ratios.Holds c.ratios.lo :=
  ⟨le_rfl, by exact_mod_cast hc.2.2.2.1⟩
theorem Cell.ratioHi_holds {c : Cell} (hc : c.Valid) : c.ratios.Holds c.ratios.hi :=
  ⟨by exact_mod_cast hc.2.2.2.1, le_rfl⟩

theorem eval_add (v : Nat → ℝ) (a b : ProfileExpr) : eval v (a+b) = eval v a+eval v b := rfl
theorem eval_sub (v : Nat → ℝ) (a b : ProfileExpr) : eval v (a-b) = eval v a-eval v b := rfl
theorem eval_mul (v : Nat → ℝ) (a b : ProfileExpr) : eval v (a*b) = eval v a*eval v b := rfl
theorem eval_div (v : Nat → ℝ) (a b : ProfileExpr) : eval v (a/b) = eval v a/eval v b := rfl
theorem eval_neg (v : Nat → ℝ) (a : ProfileExpr) : eval v (-a) = -eval v a := rfl
theorem eval_pow (v : Nat → ℝ) (a : ProfileExpr) (n : ℕ) : eval v (a^n) = eval v a^n := rfl
theorem eval_nat (v : Nat → ℝ) (n : Nat) :
    eval v (@OfNat.ofNat ProfileExpr n _) = (n:ℝ) := by
  change ((n:ℚ):ℝ) = _
  exact Rat.cast_natCast n

attribute [local simp] eval_add eval_sub eval_mul eval_div eval_neg eval_pow eval_nat

theorem eval_radial {t a b : ℝ} (ht : t ≤ 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    eval (values t a b) (radial ratio) = deriv (normalizedCost t) b := by
  rw [(F_radial hb (positiveRad ht hb)).deriv]
  simp [radial, ratio, scale, radical, invDenDerivative, invDen, logDerivative, values,
    ProfileExpr.eval, Er, Rr, R, H]

private theorem eval_stationary {t a b : ℝ} (ht : t ≤ 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    eval (values t a b) stationary =
      deriv (normalizedCost t) b*(b-a) - 2*(normalizedCost t b-normalizedCost t a) := by
  rw [(F_radial hb (positiveRad ht hb)).deriv, normalizedCost_eq_profile t b,
    normalizedCost_eq_profile t a]
  simp [stationary, cost, radial, ratio, anchor, scale, radical, invDenDerivative, invDen,
    logDerivative, values, ProfileExpr.eval, E, Er, Rr, R, H]

theorem eval_curvature {t a b : ℝ} (ht : t ≤ 1) (ha : a ∈ Ioo (0:ℝ) 1) :
    eval (values t a b) (curvature anchor) = deriv (deriv (normalizedCost t)) a := by
  rw [(F_radial_radial ha (positiveRad ht ha)).deriv]
  simp [curvature, anchor, scale, radical, invDenDerivative, invDen, logDerivative, values,
    ProfileExpr.eval, Err, Rrr, Rr, R, H]

private theorem eval_slope {t a b : ℝ} (ht : t ≤ 1)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    eval (values t a b) slope =
      (deriv (fun u => normalizedCost u b) t - deriv (fun u => normalizedCost u a) t) /
        (a-b)^2 + 2*(normalizedCost t b-normalizedCost t a) *
          deriv (fun u => deriv (normalizedCost u) a) t /
            ((a-b)^3 * deriv (deriv (normalizedCost t)) a) := by
  have hA := positiveRad ht ha
  have hB := positiveRad ht hb
  rw [(F_scale hb hB).deriv, (F_scale ha hA).deriv, (F_radial_scale ha hA).deriv,
    (F_radial_radial ha hA).deriv, normalizedCost_eq_profile t b, normalizedCost_eq_profile t a]
  simp [slope, scalePartial, cost, mixed, curvature, anchor, ratio, scale, radical,
    invDenDerivative, invDen, logDerivative, values, ProfileExpr.eval, E, Et, Err, Ert, Rrr, Rr, R, H]

private theorem margin_pos : (0:ℝ) < (minMargin : ℝ) := by norm_num [minMargin]

private theorem radial_signs {c : Row} (hc : check c = true) {t : ℝ} (ht : c.scales.Holds t) :
    deriv (normalizedCost t) c.anchors.lo < 0 ∧ 0 < deriv (normalizedCost t) c.anchors.hi := by
  have hv := valid_of_check hc
  have hlo := (show c.anchors.Holds (c.anchors.lo : ℝ) from Cell.anchorLo_holds hv)
  have hhi := (show c.anchors.Holds (c.anchors.hi : ℝ) from Cell.anchorHi_holds hv)
  have ht' := (Cell.scale_mem hv ht).2
  simp only [check, Bool.and_eq_true] at hc
  have hL := below_sound ht hlo (holds_point c.anchors.lo) hc.1.1.1.1.1.2
  have hH := above_sound ht hlo (holds_point c.anchors.hi) hc.1.1.1.1.2
  rw [eval_radial ht' (Cell.anchor_mem hv hlo)] at hL
  rw [eval_radial ht' (Cell.anchor_mem hv hhi)] at hH
  exact ⟨hL.trans_lt (by simpa only [Rat.cast_neg] using neg_neg_of_pos margin_pos),
    margin_pos.trans_le hH⟩

private theorem stationary_signs {c : Row} (hc : check c = true) {t a : ℝ} (ht : c.scales.Holds t)
    (ha : c.anchors.Holds a) :
    0 < deriv (normalizedCost t) c.ratios.lo * ((c.ratios.lo:ℝ)-a) -
      2 * (normalizedCost t c.ratios.lo-normalizedCost t a) ∧
    deriv (normalizedCost t) c.ratios.hi * ((c.ratios.hi:ℝ)-a) -
      2 * (normalizedCost t c.ratios.hi-normalizedCost t a) < 0 := by
  have hv := valid_of_check hc
  have ht' := (Cell.scale_mem hv ht).2
  simp only [check, Bool.and_eq_true] at hc
  have hL := above_sound ht ha (holds_point c.ratios.lo) hc.1.1.1.2
  have hH := below_sound ht ha (holds_point c.ratios.hi) hc.1.1.2
  rw [eval_stationary ht' (Cell.ratio_mem hv (show c.ratios.Holds (c.ratios.lo : ℝ) from Cell.ratioLo_holds hv))] at hL
  rw [eval_stationary ht' (Cell.ratio_mem hv (show c.ratios.Holds (c.ratios.hi : ℝ) from Cell.ratioHi_holds hv))] at hH
  exact ⟨margin_pos.trans_le hL,
    hH.trans_lt (by simpa only [Rat.cast_neg] using neg_neg_of_pos margin_pos)⟩

private theorem slope_sign {c : Row} (hc : check c = true) {t a b : ℝ} (ht : c.scales.Holds t)
    (ha : c.anchors.Holds a) (hb : c.ratios.Holds b) :
    0 < deriv (deriv (normalizedCost t)) a ∧
    (deriv (fun u => normalizedCost u b) t - deriv (fun u => normalizedCost u a) t) /
        (a-b)^2 + 2*(normalizedCost t b-normalizedCost t a) *
          deriv (fun u => deriv (normalizedCost u) a) t /
            ((a-b)^3 * deriv (deriv (normalizedCost t)) a) < 0 := by
  have hv := valid_of_check hc
  have ht' := (Cell.scale_mem hv ht).2
  simp only [check, Bool.and_eq_true] at hc
  have hC := above_sound ht ha hb hc.1.2
  have hS := below_sound ht ha hb hc.2
  rw [eval_curvature ht' (Cell.anchor_mem hv ha)] at hC
  rw [eval_slope ht' (Cell.anchor_mem hv ha) (Cell.ratio_mem hv hb)] at hS
  exact ⟨(by norm_num : (0:ℝ) < ((1:ℚ):ℝ)).trans_le hC,
    hS.trans_lt (by norm_num)⟩

noncomputable section

private theorem bound_actual_a {c : Cell} (hv : c.Valid)
    (hradial : ∀ {t : ℝ}, c.scales.Holds t →
      deriv (normalizedCost t) c.anchors.lo < 0 ∧ 0 < deriv (normalizedCost t) c.anchors.hi) {t a : ℝ} (ht : c.scales.Holds t) (ha : a ∈ Ioo (0:ℝ) 1)
    (ham : IsMinOn (normalizedCost t) (Ioo (0:ℝ) 1) a) :
    c.anchors.Holds a := by
  have hs := Cell.scale_mem hv ht
  have hl := Cell.anchor_mem hv (show c.anchors.Holds (c.anchors.lo : ℝ) from Cell.anchorLo_holds hv)
  have hh := Cell.anchor_mem hv (show c.anchors.Holds (c.anchors.hi : ℝ) from Cell.anchorHi_holds hv)
  obtain ⟨hlo,hhi⟩ := hradial ht
  exact Ioo_subset_Icc_self (minimizer_bracket_of_test_derivatives
    (normalizedCost_strictConvex hs) hl hh ha ham
    (cost_differentiableAt ha (positiveRad hs.2 ha))
    (cost_differentiableAt hl (positiveRad hs.2 hl)).hasDerivAt
    (cost_differentiableAt hh (positiveRad hs.2 hh)).hasDerivAt
    hlo hhi)

private theorem bound_actual_b {c : Cell} (hv : c.Valid)
    (hradial : ∀ {t : ℝ}, c.scales.Holds t →
      deriv (normalizedCost t) c.anchors.lo < 0 ∧ 0 < deriv (normalizedCost t) c.anchors.hi)
    (hstationary : ∀ {t a : ℝ}, c.scales.Holds t → c.anchors.Holds a →
      0 < gapStationaryEquation (fun _ => a) (t, c.ratios.lo) ∧
      gapStationaryEquation (fun _ => a) (t, c.ratios.hi) < 0) {t a b : ℝ} (ht : c.scales.Holds t)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (ham : IsMinOn (normalizedCost t) (Ioo (0:ℝ) 1) a)
    (hbm : IsMinOn (quadraticGapQuotient (normalizedCost t) a) (Ioo (0:ℝ) 1) b) :
    c.ratios.Holds b := by
  have ht' := Cell.scale_mem hv ht
  have hs := ht'
  obtain ⟨a₀, ha₀, hu, hcv, _⟩ := scale_gap_quotient_unique ht'
  have ha₀' : a₀ ∈ Ioo (0:ℝ) 1 := ⟨lt_trans (by norm_num) ha₀.1, ha₀.2⟩
  have ha₀m := normalize_minimizer ht' ha₀' ((hu (a₀, 1)).mpr rfl).2
  have hea := (normalizedCost_strictConvex ht').eq_of_isMinOn ham ha₀m ha ha₀'
  have hconv : StrictConvexOn ℝ (Ioo (0:ℝ) 1) (quadraticGapQuotient (normalizedCost t) a) := by
    rwa [hea]
  obtain ⟨a₁, ha₁, hu₁, _, _, hleft⟩ := scale_gap_quotient_minimizer_left ht'
  have ha₁' : a₁ ∈ Ioo (0:ℝ) 1 := ⟨lt_trans (by norm_num) ha₁.1, ha₁.2⟩
  have ha₁m := normalize_minimizer ht' ha₁' ((hu₁ (a₁, 1)).mpr rfl).2
  have hea₁ := (normalizedCost_strictConvex ht').eq_of_isMinOn ham ha₁m ha ha₁'
  have hba : b < a := by
    rw [hea₁]
    exact hleft b hb (hea₁ ▸ hbm)
  have haR := bound_actual_a hv hradial ht ha ham
  have hL := Cell.ratioLo_holds hv
  have hH := Cell.ratioHi_holds hv
  have hl := Cell.ratio_mem hv hL
  have hh := Cell.ratio_mem hv hH
  have hla := Cell.ratio_lt_anchor hv haR hL
  have hha := Cell.ratio_lt_anchor hv haR hH
  obtain ⟨hlo,hhi⟩ := hstationary ht haR
  have hd (r : ℝ) (hr : r ∈ Ioo 0 1) (hra : r < a) :=
    hasDerivAt_gap_of_off_diagonal hra.ne (cost_differentiableAt hr (positiveRad hs.2 hr))
  have hLn : gapStationaryEquation (fun _ => a) (t, (c.ratios.lo:ℝ)) / ((c.ratios.lo:ℝ)-a)^3 < 0 := by
    apply div_neg_of_pos_of_neg
    · unfold gapStationaryEquation
      exact hlo
    · exact Odd.pow_neg (by decide) (sub_neg.mpr hla)
  have hHp : 0 < gapStationaryEquation (fun _ => a) (t, (c.ratios.hi:ℝ)) / ((c.ratios.hi:ℝ)-a)^3 := by
    apply div_pos_of_neg_of_neg
    · unfold gapStationaryEquation
      exact hhi
    · exact Odd.pow_neg (by decide) (sub_neg.mpr hha)
  exact Ioo_subset_Icc_self (minimizer_bracket_of_test_derivatives hconv hl hh hb hbm
    (hd b hb hba).differentiableAt (hd _ hl hla) (hd _ hh hha) hLn hHp)

private theorem actual_a_derivative {c : Cell} (hv : c.Valid)
    (hradial : ∀ {t : ℝ}, c.scales.Holds t →
      deriv (normalizedCost t) c.anchors.lo < 0 ∧ 0 < deriv (normalizedCost t) c.anchors.hi)
    (hcurvature : ∀ {t a : ℝ}, c.scales.Holds t → c.anchors.Holds a →
      IsMinOn (normalizedCost t) (Ioo 0 1) a →
      0 < deriv (deriv (normalizedCost t)) a) {a : ℝ → ℝ}
    (hopt : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    {t : ℝ} (ht : c.scales.Holds t) :
    HasDerivWithinAt a
      (-deriv (fun u => deriv (normalizedCost u) (a t)) t / deriv (deriv (normalizedCost t)) (a t))
      (Icc (c.scales.lo : ℝ) c.scales.hi) t := by
  have hs := Cell.scale_mem hv ht
  obtain ⟨ha,ham⟩ := hopt t hs
  have hp := positiveRad hs.2 ha
  have haR := bound_actual_a hv hradial ht ha ham
  have hstat := (ham.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
  have hdpos := hcurvature ht haR ham
  have hSmooth := costRadial_smooth (p := (t,a t)) ha hp
  have hDiff : DifferentiableAt ℝ (fun r => deriv (normalizedCost t) r) (a t) :=
    (hSmooth.differentiableAt (by norm_num)).comp (a t)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (a t)).differentiableAt
  obtain ⟨A, hAt, hAs, hAz, hAd⟩ := implicit_branch_with_derivative
    (equation := fun q => deriv (normalizedCost q.1) q.2)
    hSmooth hstat hDiff.hasDerivAt hdpos.ne'
  have hAm : ∀ᶠ u in 𝓝 t, A u ∈ Ioo 0 1 := by
    apply hAs.continuousAt
    rw [hAt]
    exact isOpen_Ioo.mem_nhds ha
  have hAe : A =ᶠ[𝓝[Icc (c.scales.lo : ℝ) c.scales.hi] t] a := by
    have hmem : ∀ᶠ u in 𝓝[Icc (c.scales.lo : ℝ) c.scales.hi] t, c.scales.Holds u := self_mem_nhdsWithin
    filter_upwards [hmem,hAm.filter_mono nhdsWithin_le_nhds,hAz.filter_mono nhdsWithin_le_nhds] with u hu hU hZ
    have hU' := Cell.scale_mem hv hu
    obtain ⟨hau, hauM⟩ := hopt u hU'
    have hc := normalizedCost_strictConvex hU'
    have hmin : IsMinOn (normalizedCost u) (Ioo 0 1) (A u) := by
      apply hc.convexOn.isMinOn_of_rightDeriv_eq_zero
      · simpa only [interior_Ioo] using hU
      · have hhd := (cost_differentiableAt hU (positiveRad hU'.2 hU)).hasDerivAt
        rw [hZ] at hhd
        exact hhd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)
    exact hc.eq_of_isMinOn hmin hauM hU hau
  exact hAd.hasDerivWithinAt.congr_of_eventuallyEq hAe.symm hAt.symm

private theorem fixed_b_slope {c : Cell} (hv : c.Valid)
    (hradial : ∀ {t : ℝ}, c.scales.Holds t →
      deriv (normalizedCost t) c.anchors.lo < 0 ∧ 0 < deriv (normalizedCost t) c.anchors.hi)
    (hslope : ∀ {t a b : ℝ}, c.scales.Holds t → c.anchors.Holds a → c.ratios.Holds b →
      IsMinOn (normalizedCost t) (Ioo 0 1) a →
      0 < deriv (deriv (normalizedCost t)) a ∧
      (deriv (fun u => normalizedCost u b) t - deriv (fun u => normalizedCost u a) t) /
        (a-b)^2 + 2*(normalizedCost t b-normalizedCost t a) *
          deriv (fun u => deriv (normalizedCost u) a) t /
            ((a-b)^3 * deriv (deriv (normalizedCost t)) a) < 0) {a : ℝ → ℝ}
    (hopt : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    {t b : ℝ} (ht : c.scales.Holds t) (hb : c.ratios.Holds b) :
    ∃ m < 0, HasDerivWithinAt
      (fun u => quadraticGapQuotient (normalizedCost u) (a u) b) m (Icc (c.scales.lo : ℝ) c.scales.hi) t := by
  have hs := Cell.scale_mem hv ht
  obtain ⟨ha,ham⟩ := hopt t hs
  have haR := bound_actual_a hv hradial ht ha ham
  have hb' := Cell.ratio_mem hv hb
  let ap := -deriv (fun u => deriv (normalizedCost u) (a t)) t /
    deriv (deriv (normalizedCost t)) (a t)
  let ga := deriv (fun u => normalizedCost u (a t)) t
  let gb := deriv (fun u => normalizedCost u b) t
  have hA : HasDerivWithinAt a ap (Icc (c.scales.lo : ℝ) c.scales.hi) t := actual_a_derivative hv hradial (fun hu hz hm => (hslope hu hz (show c.ratios.Holds (c.ratios.lo : ℝ) from Cell.ratioLo_holds hv) hm).1) hopt ht
  have hp := positiveRad hs.2 ha
  have hfd := ((costPair_smooth (p := (t,a t)) ha hp).differentiableAt (by norm_num)).hasFDerivAt
  let L := fderiv ℝ costPair (t,a t)
  have h₁ : L (1,0) = ga := by
    have hc := hfd.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t (a t))
    exact hc.hasDerivAt.deriv.symm
  have h₂ : L (0,1) = 0 := by
    have hc := hfd.comp (a t) (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (a t))
    exact hc.hasDerivAt.deriv.symm.trans ((ham.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero)
  have hDiffPairB : DifferentiableAt ℝ costPair (t,b) :=
    (costPair_smooth hb' (positiveRad hs.2 hb')).differentiableAt (by norm_num)
  have hDiffB : DifferentiableAt ℝ (fun u => normalizedCost u b) t := by
    change DifferentiableAt ℝ (costPair ∘ (fun u : ℝ => (u,b))) t
    exact hDiffPairB.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t b).differentiableAt
  have hbv : HasDerivWithinAt (fun u => normalizedCost u b) gb (Icc (c.scales.lo : ℝ) c.scales.hi) t :=
    hDiffB.hasDerivAt.hasDerivWithinAt
  have hav : HasDerivWithinAt (fun u => normalizedCost u (a u)) ga (Icc (c.scales.lo : ℝ) c.scales.hi) t := by
    have hpair := (hasDerivAt_id t).hasDerivWithinAt.prodMk hA
    have hh := hfd.comp_hasDerivWithinAt t hpair
    have hsplit : ((1,ap) : ℝ × ℝ) = ((1,0) : ℝ × ℝ) + ap • ((0,1) : ℝ × ℝ) := by
      apply Prod.ext
      · change (1:ℝ) = 1+ap*0
        ring
      · change ap = 0+ap*1
        ring
    change HasDerivWithinAt (fun u => normalizedCost u (a u)) (L (1,ap)) _ _ at hh
    rwa [hsplit,map_add,map_smul,h₁,h₂,smul_zero,add_zero] at hh
  have hba (u) (hu : u ∈ Icc (c.scales.lo : ℝ) c.scales.hi) : b < a u := by
    obtain ⟨hau, hamu⟩ := hopt u (Cell.scale_mem hv hu)
    exact Cell.ratio_lt_anchor hv (bound_actual_a hv hradial hu hau hamu) hb
  let d := a t - b
  let m := (gb-ga)/d^2 - 2*(normalizedCost t b-normalizedCost t (a t))*ap/d^3
  have hd : 0 < d := sub_pos.mpr (hba t ht)
  have hexpr : m =
      (gb-ga)/d^2 + 2*(normalizedCost t b-normalizedCost t (a t))*
        deriv (fun u => deriv (normalizedCost u) (a t)) t /
          (d^3 * deriv (deriv (normalizedCost t)) (a t)) := by
    have hcurv := (hslope ht haR hb ham).1
    dsimp only [m,ap]
    field_simp [hcurv.ne',hd.ne']
    ring
  refine ⟨m, ?_, ?_⟩
  · rw [hexpr]
    exact (hslope ht haR hb ham).2
  have hden := (hA.sub_const b).pow 2
  have h := (hbv.fun_sub hav).fun_div hden (pow_ne_zero 2 hd.ne')
  have hf : HasDerivWithinAt
      (fun u => (normalizedCost u b-normalizedCost u (a u))/(a u-b)^2) m
      (Icc (c.scales.lo : ℝ) c.scales.hi) t := by
    convert h using 1
    dsimp only [m,d]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    field_simp [show a t-b ≠ 0 from hd.ne']
  apply hf.congr
  · intro u hu
    rw [quadraticGapQuotient,ite_eq_right (hba u hu).ne,show b-a u = -(a u-b) by ring,neg_sq]
  · rw [quadraticGapQuotient,ite_eq_right (hba t ht).ne,show b-a t = -(a t-b) by ring,neg_sq]

end
/- Each batch bounds eight adjacent cells. Every verification below uses kernel reduction. -/
private def batch0 : List Row := [
  ⟨0, 703659, 703668, 5876, 5907⟩,
  ⟨1, 703667, 703676, 5876, 5907⟩,
  ⟨2, 703675, 703684, 5876, 5907⟩,
  ⟨3, 703683, 703692, 5876, 5907⟩,
  ⟨4, 703691, 703700, 5876, 5907⟩,
  ⟨5, 703699, 703708, 5876, 5907⟩,
  ⟨6, 703707, 703716, 5876, 5907⟩,
  ⟨7, 703715, 703724, 5876, 5907⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch0_checks : batch0.all check = true := by decide +kernel

private def batch1 : List Row := [
  ⟨8, 703723, 703732, 5877, 5908⟩,
  ⟨9, 703731, 703740, 5877, 5908⟩,
  ⟨10, 703739, 703748, 5877, 5908⟩,
  ⟨11, 703747, 703756, 5877, 5908⟩,
  ⟨12, 703755, 703764, 5877, 5908⟩,
  ⟨13, 703763, 703772, 5877, 5908⟩,
  ⟨14, 703771, 703780, 5877, 5908⟩,
  ⟨15, 703779, 703788, 5877, 5908⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch1_checks : batch1.all check = true := by decide +kernel

private def batch2 : List Row := [
  ⟨16, 703787, 703796, 5877, 5908⟩,
  ⟨17, 703795, 703804, 5877, 5908⟩,
  ⟨18, 703803, 703812, 5877, 5908⟩,
  ⟨19, 703811, 703820, 5877, 5908⟩,
  ⟨20, 703819, 703828, 5877, 5908⟩,
  ⟨21, 703827, 703836, 5877, 5908⟩,
  ⟨22, 703835, 703844, 5877, 5908⟩,
  ⟨23, 703843, 703852, 5877, 5908⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch2_checks : batch2.all check = true := by decide +kernel

private def batch3 : List Row := [
  ⟨24, 703851, 703860, 5877, 5908⟩,
  ⟨25, 703859, 703868, 5877, 5908⟩,
  ⟨26, 703867, 703876, 5877, 5908⟩,
  ⟨27, 703875, 703884, 5877, 5908⟩,
  ⟨28, 703883, 703892, 5877, 5908⟩,
  ⟨29, 703891, 703900, 5877, 5908⟩,
  ⟨30, 703899, 703908, 5877, 5908⟩,
  ⟨31, 703907, 703917, 5878, 5909⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch3_checks : batch3.all check = true := by decide +kernel

private def batch4 : List Row := [
  ⟨32, 703915, 703925, 5878, 5909⟩,
  ⟨33, 703923, 703933, 5878, 5909⟩,
  ⟨34, 703931, 703941, 5878, 5909⟩,
  ⟨35, 703939, 703949, 5878, 5909⟩,
  ⟨36, 703947, 703957, 5878, 5909⟩,
  ⟨37, 703955, 703965, 5878, 5909⟩,
  ⟨38, 703963, 703973, 5878, 5909⟩,
  ⟨39, 703971, 703981, 5878, 5909⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch4_checks : batch4.all check = true := by decide +kernel

private def batch5 : List Row := [
  ⟨40, 703979, 703989, 5878, 5909⟩,
  ⟨41, 703988, 703997, 5878, 5909⟩,
  ⟨42, 703996, 704005, 5878, 5909⟩,
  ⟨43, 704004, 704013, 5878, 5909⟩,
  ⟨44, 704012, 704021, 5878, 5909⟩,
  ⟨45, 704020, 704030, 5878, 5909⟩,
  ⟨46, 704028, 704038, 5878, 5909⟩,
  ⟨47, 704036, 704046, 5878, 5909⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch5_checks : batch5.all check = true := by decide +kernel

private def batch6 : List Row := [
  ⟨48, 704044, 704054, 5878, 5909⟩,
  ⟨49, 704052, 704062, 5878, 5909⟩,
  ⟨50, 704060, 704070, 5878, 5909⟩,
  ⟨51, 704068, 704078, 5878, 5909⟩,
  ⟨52, 704077, 704086, 5878, 5909⟩,
  ⟨53, 704085, 704094, 5879, 5910⟩,
  ⟨54, 704093, 704102, 5879, 5910⟩,
  ⟨55, 704101, 704111, 5879, 5910⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch6_checks : batch6.all check = true := by decide +kernel

private def batch7 : List Row := [
  ⟨56, 704109, 704119, 5879, 5910⟩,
  ⟨57, 704117, 704127, 5879, 5910⟩,
  ⟨58, 704125, 704135, 5879, 5910⟩,
  ⟨59, 704133, 704143, 5879, 5910⟩,
  ⟨60, 704141, 704151, 5879, 5910⟩,
  ⟨61, 704150, 704159, 5879, 5910⟩,
  ⟨62, 704158, 704167, 5879, 5910⟩,
  ⟨63, 704166, 704176, 5879, 5910⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch7_checks : batch7.all check = true := by decide +kernel

private def batch8 : List Row := [
  ⟨64, 704174, 704184, 5879, 5910⟩,
  ⟨65, 704182, 704192, 5879, 5910⟩,
  ⟨66, 704190, 704200, 5879, 5910⟩,
  ⟨67, 704198, 704208, 5879, 5910⟩,
  ⟨68, 704207, 704216, 5879, 5910⟩,
  ⟨69, 704215, 704224, 5879, 5910⟩,
  ⟨70, 704223, 704233, 5879, 5910⟩,
  ⟨71, 704231, 704241, 5879, 5910⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch8_checks : batch8.all check = true := by decide +kernel

private def batch9 : List Row := [
  ⟨72, 704239, 704249, 5879, 5910⟩,
  ⟨73, 704247, 704257, 5879, 5910⟩,
  ⟨74, 704256, 704265, 5879, 5910⟩,
  ⟨75, 704264, 704273, 5879, 5910⟩,
  ⟨76, 704272, 704282, 5880, 5911⟩,
  ⟨77, 704280, 704290, 5880, 5911⟩,
  ⟨78, 704288, 704298, 5880, 5911⟩,
  ⟨79, 704296, 704306, 5880, 5911⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch9_checks : batch9.all check = true := by decide +kernel

private def batch10 : List Row := [
  ⟨80, 704305, 704314, 5880, 5911⟩,
  ⟨81, 704313, 704322, 5880, 5911⟩,
  ⟨82, 704321, 704331, 5880, 5911⟩,
  ⟨83, 704329, 704339, 5880, 5911⟩,
  ⟨84, 704337, 704347, 5880, 5911⟩,
  ⟨85, 704346, 704355, 5880, 5911⟩,
  ⟨86, 704354, 704363, 5880, 5911⟩,
  ⟨87, 704362, 704372, 5880, 5911⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch10_checks : batch10.all check = true := by decide +kernel

private def batch11 : List Row := [
  ⟨88, 704370, 704380, 5880, 5911⟩,
  ⟨89, 704378, 704388, 5880, 5911⟩,
  ⟨90, 704387, 704396, 5880, 5911⟩,
  ⟨91, 704395, 704404, 5880, 5911⟩,
  ⟨92, 704403, 704413, 5880, 5911⟩,
  ⟨93, 704411, 704421, 5880, 5911⟩,
  ⟨94, 704419, 704429, 5880, 5911⟩,
  ⟨95, 704428, 704437, 5880, 5911⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch11_checks : batch11.all check = true := by decide +kernel

private def batch12 : List Row := [
  ⟨96, 704436, 704446, 5880, 5911⟩,
  ⟨97, 704444, 704454, 5881, 5912⟩,
  ⟨98, 704452, 704462, 5881, 5912⟩,
  ⟨99, 704461, 704470, 5881, 5912⟩,
  ⟨100, 704469, 704479, 5881, 5912⟩,
  ⟨101, 704477, 704487, 5881, 5912⟩,
  ⟨102, 704485, 704495, 5881, 5912⟩,
  ⟨103, 704493, 704503, 5881, 5912⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch12_checks : batch12.all check = true := by decide +kernel

private def batch13 : List Row := [
  ⟨104, 704502, 704512, 5881, 5912⟩,
  ⟨105, 704510, 704520, 5881, 5912⟩,
  ⟨106, 704518, 704528, 5881, 5912⟩,
  ⟨107, 704527, 704536, 5881, 5912⟩,
  ⟨108, 704535, 704545, 5881, 5912⟩,
  ⟨109, 704543, 704553, 5881, 5912⟩,
  ⟨110, 704551, 704561, 5881, 5912⟩,
  ⟨111, 704560, 704569, 5881, 5912⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch13_checks : batch13.all check = true := by decide +kernel

private def batch14 : List Row := [
  ⟨112, 704568, 704578, 5881, 5912⟩,
  ⟨113, 704576, 704586, 5881, 5912⟩,
  ⟨114, 704584, 704594, 5881, 5912⟩,
  ⟨115, 704593, 704602, 5881, 5912⟩,
  ⟨116, 704601, 704611, 5881, 5912⟩,
  ⟨117, 704609, 704619, 5881, 5912⟩,
  ⟨118, 704618, 704627, 5881, 5912⟩,
  ⟨119, 704626, 704636, 5882, 5913⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch14_checks : batch14.all check = true := by decide +kernel

private def batch15 : List Row := [
  ⟨120, 704634, 704644, 5882, 5913⟩,
  ⟨121, 704642, 704652, 5882, 5913⟩,
  ⟨122, 704651, 704661, 5882, 5913⟩,
  ⟨123, 704659, 704669, 5882, 5913⟩,
  ⟨124, 704667, 704677, 5882, 5913⟩,
  ⟨125, 704676, 704685, 5882, 5913⟩,
  ⟨126, 704684, 704694, 5882, 5913⟩,
  ⟨127, 704692, 704702, 5882, 5913⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem batch15_checks : batch15.all check = true := by decide +kernel

private def rows : List Row := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15
private theorem rows_check : rows.all check = true := by
  simp only [rows, List.all_append, batch0_checks, batch1_checks, batch2_checks, batch3_checks, batch4_checks, batch5_checks, batch6_checks, batch7_checks, batch8_checks, batch9_checks, batch10_checks, batch11_checks, batch12_checks, batch13_checks, batch14_checks, batch15_checks, Bool.and_self]

set_option maxRecDepth 30000 in
private theorem rows_length : rows.length = 128 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem index_matches : (rows.map Row.index) = List.range 128 := by decide +kernel

/-- Optimizer brackets and a signed scale derivative imply strict comparison on a cell. -/
theorem strictAntiOn_of_cell_signs {c : Cell} (hv : c.Valid)
    (hradial : ∀ {t : ℝ}, c.scales.Holds t →
      deriv (normalizedCost t) c.anchors.lo < 0 ∧ 0 < deriv (normalizedCost t) c.anchors.hi)
    (hstationary : ∀ {t a : ℝ}, c.scales.Holds t → c.anchors.Holds a →
      0 < gapStationaryEquation (fun _ => a) (t, c.ratios.lo) ∧
      gapStationaryEquation (fun _ => a) (t, c.ratios.hi) < 0)
    (hslope : ∀ {t a b : ℝ}, c.scales.Holds t → c.anchors.Holds a → c.ratios.Holds b →
      IsMinOn (normalizedCost t) (Ioo 0 1) a →
      0 < deriv (deriv (normalizedCost t)) a ∧
      (deriv (fun u => normalizedCost u b) t - deriv (fun u => normalizedCost u a) t) /
        (a-b)^2 + 2*(normalizedCost t b-normalizedCost t a) *
          deriv (fun u => deriv (normalizedCost u) a) t /
            ((a-b)^3 * deriv (deriv (normalizedCost t)) a) < 0)
    {a b : ℝ → ℝ}
    (ha : ∀ t ∈ Ioc (0:ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    (hb : ∀ t ∈ Ioc (0:ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (b t)) :
    StrictAntiOn (fun t => quadraticGapQuotient (normalizedCost t) (a t) (b t))
      (Icc (c.scales.lo : ℝ) c.scales.hi) := by
  intro x hx y hy hxy
  obtain ⟨hax,ham⟩ := ha x (Cell.scale_mem hv hx)
  obtain ⟨hbx,hbm⟩ := hb x (Cell.scale_mem hv hx)
  have hBox := bound_actual_b hv hradial hstationary hx hax hbx ham hbm
  have hanti : StrictAntiOn (fun u => quadraticGapQuotient (normalizedCost u) (a u) (b x))
      (Icc (c.scales.lo : ℝ) c.scales.hi) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro u hu
      obtain ⟨m,_,hm⟩ := fixed_b_slope hv hradial hslope ha hu hBox
      exact hm.continuousWithinAt
    · rw [interior_Icc]
      intro u hu
      obtain ⟨m,hn,hm⟩ := fixed_b_slope hv hradial hslope ha (Ioo_subset_Icc_self hu) hBox
      rw [(hm.hasDerivAt (Icc_mem_nhds hu.1 hu.2)).deriv]
      exact hn
  exact lt_of_le_of_lt ((hb y (Cell.scale_mem hv hy)).2 hbx) (hanti hx hy hxy)

private theorem local_anti {c : Row} (hc : check c = true) {a b : ℝ → ℝ}
    (ha : ∀ t ∈ Ioc (0:ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    (hb : ∀ t ∈ Ioc (0:ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (b t)) :
    StrictAntiOn (fun t => quadraticGapQuotient (normalizedCost t) (a t) (b t))
      (Icc (c.scales.lo : ℝ) c.scales.hi) := by
  exact strictAntiOn_of_cell_signs (valid_of_check hc)
    (fun ht => radial_signs hc ht)
    (fun ht ha => stationary_signs hc ht ha)
    (fun ht ha hb _ => slope_sign hc ht ha hb) ha hb

private theorem real_endpoint_mono : Monotone (fun i => (endpoint i : ℝ)) := by
  intro i j h
  simp only [endpoint, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast]
  have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith

private theorem get_row_index (i : ℕ) (hi : i < rows.length) : rows[i].index = i := by
  have hir : i < 128 := rows_length ▸ hi
  have hm := congrArg (fun l : List Nat => l[i]?) index_matches
  simpa [List.getElem?_eq_getElem, hi, hir] using hm

private theorem grid_anti {f : ℝ → ℝ}
    (h : ∀ i < 128, StrictAntiOn f (Icc (endpoint i : ℝ) (endpoint (i+1) : ℝ))) :
    StrictAntiOn f (Icc (99/100 : ℝ) 1) := by
  have hprefix : ∀ n ≤ 128, StrictAntiOn f (Icc (endpoint 0 : ℝ) (endpoint n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro _ x hx y hy hxy
      exact False.elim ((not_lt_of_ge (hy.2.trans hx.1)) hxy)
    | succ n ih =>
      intro hn
      have h0 : (endpoint 0 : ℝ) ≤ (endpoint n : ℝ) := real_endpoint_mono (Nat.zero_le n)
      have h1 : (endpoint n : ℝ) ≤ (endpoint (n+1) : ℝ) := real_endpoint_mono (Nat.le_succ n)
      rw [← Icc_union_Icc_eq_Icc h0 h1]
      exact (ih (Nat.le_of_succ_le hn)).union (h n hn)
        ⟨⟨h0, le_rfl⟩, fun _ hx => hx.2⟩ ⟨⟨le_rfl, h1⟩, fun _ hx => hx.1⟩
  have h0 : (endpoint 0 : ℝ) = 99/100 := by norm_num [endpoint]
  have h1 : (endpoint 128 : ℝ) = 1 := by norm_num [endpoint]
  simpa only [h0,h1] using hprefix 128 le_rfl

/-- The attained gap coefficient strictly decreases as scale varies in `[99/100, 1]`. -/
theorem gap_strictAntiOn_near_one :
    let profile := normalizedCost
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      StrictAntiOn (fun t => quadraticGapQuotient (profile t) (a t) (b t))
        (Icc (99/100 : ℝ) 1) := by
  dsimp only
  intro a b ha hb
  apply grid_anti
  intro i hi
  have hi' : i < rows.length := rows_length.symm ▸ hi
  let c := rows[i]
  have hc := (List.all_eq_true.mp rows_check) c (List.getElem_mem hi')
  have hind : c.index = i := get_row_index i hi'
  simpa only [Row.scales, hind] using local_anti hc ha hb

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison
