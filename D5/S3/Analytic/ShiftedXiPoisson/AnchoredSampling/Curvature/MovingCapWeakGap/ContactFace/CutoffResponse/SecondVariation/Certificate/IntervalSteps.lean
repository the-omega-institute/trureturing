/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/IntervalSteps
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Interval Steps for the cancelling-ray coefficient proof. -/

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

set_option autoImplicit false
open Set

structure Bounds where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

def Bounds.Holds (I : Bounds) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def Bounds.refines (I J : Bounds) : Bool := decide (J.lo ≤ I.lo ∧ I.hi ≤ J.hi)

def Bounds.add (I J : Bounds) : Bounds := ⟨I.lo+J.lo,I.hi+J.hi⟩
def Bounds.sub (I J : Bounds) : Bounds := ⟨I.lo-J.hi,I.hi-J.lo⟩
def Bounds.mul (I J : Bounds) : Bounds :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def Bounds.inv (I : Bounds) : Bounds := ⟨I.hi⁻¹,I.lo⁻¹⟩
def Bounds.avoidsZero (I : Bounds) : Bool := decide (0 < I.lo ∨ I.hi < 0)
def Bounds.sqrtCheck (I J : Bounds) : Bool := decide (0 ≤ J.lo ∧ J.lo^2 ≤ I.lo ∧ I.hi ≤ J.hi^2 ∧ 0 ≤ J.hi)

theorem Bounds.of_refines {I J : Bounds} {x : ℝ} (hx : I.Holds x) (h : I.refines J = true) :
    J.Holds x := by
  have h' := of_decide_eq_true h
  exact ⟨(by exact_mod_cast h'.1 : (J.lo : ℝ) ≤ (I.lo : ℝ)).trans hx.1,
    hx.2.trans (by exact_mod_cast h'.2 : (I.hi : ℝ) ≤ (J.hi : ℝ))⟩

theorem Bounds.add_sound {I J : Bounds} {x y : ℝ} (hx : I.Holds x) (hy : J.Holds y) :
    (I.add J).Holds (x+y) := by
  unfold Bounds.Holds Bounds.add
  push_cast
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem Bounds.sub_sound {I J : Bounds} {x y : ℝ} (hx : I.Holds x) (hy : J.Holds y) :
    (I.sub J).Holds (x-y) := by
  unfold Bounds.Holds Bounds.sub
  push_cast
  exact ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

private theorem linear_range {a b l u c x : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (h₁ : l ≤ c*a) (h₂ : l ≤ c*b) (h₃ : c*a ≤ u) (h₄ : c*b ≤ u) :
    l ≤ c*x ∧ c*x ≤ u := by
  rcases le_total 0 c with hc | hc
  · exact ⟨h₁.trans (mul_le_mul_of_nonneg_left ha hc),(mul_le_mul_of_nonneg_left hb hc).trans h₄⟩
  · exact ⟨h₂.trans (mul_le_mul_of_nonpos_left hb hc),(mul_le_mul_of_nonpos_left ha hc).trans h₃⟩

theorem Bounds.mul_sound {I J : Bounds} {x y : ℝ} (hx : I.Holds x) (hy : J.Holds y) :
    (I.mul J).Holds (x*y) := by
  unfold Bounds.Holds Bounds.mul
  push_cast
  let a := (I.lo : ℝ)*(J.lo : ℝ)
  let b := (I.lo : ℝ)*(J.hi : ℝ)
  let c := (I.hi : ℝ)*(J.lo : ℝ)
  let d := (I.hi : ℝ)*(J.hi : ℝ)
  let l := min (min a b) (min c d)
  let u := max (max a b) (max c d)
  have h₁ : l ≤ (I.lo : ℝ)*y ∧ (I.lo : ℝ)*y ≤ u :=
    linear_range hy.1 hy.2 ((min_le_left ..).trans (min_le_left a b))
      ((min_le_left ..).trans (min_le_right a b)) ((le_max_left a b).trans (le_max_left ..))
      ((le_max_right a b).trans (le_max_left ..))
  have h₂ : l ≤ (I.hi : ℝ)*y ∧ (I.hi : ℝ)*y ≤ u :=
    linear_range hy.1 hy.2 ((min_le_right ..).trans (min_le_left c d))
      ((min_le_right ..).trans (min_le_right c d)) ((le_max_left c d).trans (le_max_right ..))
      ((le_max_right c d).trans (le_max_right ..))
  change l ≤ x*y ∧ x*y ≤ u
  rw [mul_comm x y]
  exact linear_range (c := y) hx.1 hx.2 (by simpa only [mul_comm] using h₁.1)
    (by simpa only [mul_comm] using h₂.1) (by simpa only [mul_comm] using h₁.2)
    (by simpa only [mul_comm] using h₂.2)

theorem Bounds.inv_sound {I : Bounds} {x : ℝ} (hx : I.Holds x) (h : I.avoidsZero = true) :
    I.inv.Holds x⁻¹ := by
  have h' : 0 < I.lo ∨ I.hi < 0 := of_decide_eq_true h
  unfold Holds inv
  push_cast
  rcases h' with hp | hn
  · have hl : (0:ℝ) < I.lo := by exact_mod_cast hp
    have hx' := hl.trans_le hx.1
    have hh := hx'.trans_le hx.2
    exact ⟨(inv_le_inv₀ hh hx').2 hx.2,(inv_le_inv₀ hx' hl).2 hx.1⟩
  · have hh : (I.hi:ℝ) < 0 := by exact_mod_cast hn
    have hx' := hx.2.trans_lt hh
    have hl := hx.1.trans_lt hx'
    exact ⟨(inv_le_inv_of_neg hh hx').2 hx.2,(inv_le_inv_of_neg hx' hl).2 hx.1⟩

theorem Bounds.sqrt_sound {I J : Bounds} {x : ℝ} (hx : I.Holds x) (h : I.sqrtCheck J = true) :
    J.Holds √x := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ :
      0 ≤ J.lo ∧ J.lo^2 ≤ I.lo ∧ I.hi ≤ J.hi^2 ∧ 0 ≤ J.hi := of_decide_eq_true h
  have hl : 0 ≤ (J.lo:ℝ) := by exact_mod_cast h₁
  have hu : 0 ≤ (J.hi:ℝ) := by exact_mod_cast h₄
  have hl' : (J.lo:ℝ)^2 ≤ (I.lo:ℝ) := by exact_mod_cast h₂
  have hu' : (I.hi:ℝ) ≤ (J.hi:ℝ)^2 := by exact_mod_cast h₃
  constructor
  · have hc := Real.sqrt_le_sqrt (hl'.trans hx.1)
    simpa [Real.sqrt_sq_eq_abs,abs_of_nonneg hl] using hc
  · have hc := Real.sqrt_le_sqrt (hx.2.trans hu')
    simpa [Real.sqrt_sq_eq_abs,abs_of_nonneg hu] using hc


inductive ArithmeticStep where
  | input (index : ℕ)
  | constant (value : ℚ)
  | add (left right : ℕ)
  | sub (left right : ℕ)
  | mul (left right : ℕ)
  | div (left right : ℕ)
  | sqrt (argument : ℕ)
  deriving Repr

noncomputable def ArithmeticStep.value (inputs prior : Array ℝ) : ArithmeticStep → Option ℝ
  | .input i => inputs[i]?
  | .constant q => some q
  | .add i j => return (← prior[i]?) + (← prior[j]?)
  | .sub i j => return (← prior[i]?) - (← prior[j]?)
  | .mul i j => return (← prior[i]?) * (← prior[j]?)
  | .div i j => return (← prior[i]?) / (← prior[j]?)
  | .sqrt i => return √(← prior[i]?)

def ArithmeticStep.check (inputs prior : Array Bounds) (output : Bounds) : ArithmeticStep → Option Unit
  | .input i => do guard ((← inputs[i]?).refines output)
  | .constant q => do guard ((Bounds.mk q q).refines output)
  | .add i j => do guard (((← prior[i]?).add (← prior[j]?)).refines output)
  | .sub i j => do guard (((← prior[i]?).sub (← prior[j]?)).refines output)
  | .mul i j => do guard (((← prior[i]?).mul (← prior[j]?)).refines output)
  | .div i j => do
      let a ← prior[i]?
      let b ← prior[j]?
      guard (b.avoidsZero && (a.mul b.inv).refines output)
  | .sqrt i => do guard ((← prior[i]?).sqrtCheck output)

def EnclosedBy (reals : Array ℝ) (bounds : Array Bounds) : Prop :=
  ∀ (i : ℕ) (b : Bounds), bounds[i]? = some b → ∃ value, reals[i]? = some value ∧ b.Holds value

theorem ArithmeticStep.sound {inputs prior : Array ℝ} {inputBounds priorBounds : Array Bounds}
    {step : ArithmeticStep} {out : Bounds}
    (hi : EnclosedBy inputs inputBounds) (hp : EnclosedBy prior priorBounds)
    (h : step.check inputBounds priorBounds out = some ()) :
    ∃ value, step.value inputs prior = some value ∧ out.Holds value := by
  cases step with
  | input i =>
      cases hb : inputBounds[i]? with
      | none => simp [ArithmeticStep.check,hb] at h
      | some b =>
          simp [ArithmeticStep.check,hb,guard] at h
          obtain ⟨v,hv,hh⟩ := hi i b hb
          exact ⟨v,hv,Bounds.of_refines hh h⟩
  | constant q =>
      simp [ArithmeticStep.check,guard] at h
      exact ⟨q,rfl,Bounds.of_refines (show (Bounds.mk q q).Holds (q:ℝ) from ⟨le_rfl,le_rfl⟩) h⟩
  | add i j =>
      cases hx : priorBounds[i]? <;> cases hy : priorBounds[j]? <;>
        simp [ArithmeticStep.check,hx,hy,guard] at h
      obtain ⟨x,hx',hxl⟩ := hp _ _ hx
      obtain ⟨y,hy',hyl⟩ := hp _ _ hy
      exact ⟨x+y,by simp [ArithmeticStep.value,hx',hy'],Bounds.of_refines (Bounds.add_sound hxl hyl) h⟩
  | sub i j =>
      cases hx : priorBounds[i]? <;> cases hy : priorBounds[j]? <;>
        simp [ArithmeticStep.check,hx,hy,guard] at h
      obtain ⟨x,hx',hxl⟩ := hp _ _ hx
      obtain ⟨y,hy',hyl⟩ := hp _ _ hy
      exact ⟨x-y,by simp [ArithmeticStep.value,hx',hy'],Bounds.of_refines (Bounds.sub_sound hxl hyl) h⟩
  | mul i j =>
      cases hx : priorBounds[i]? <;> cases hy : priorBounds[j]? <;>
        simp [ArithmeticStep.check,hx,hy,guard] at h
      obtain ⟨x,hx',hxl⟩ := hp _ _ hx
      obtain ⟨y,hy',hyl⟩ := hp _ _ hy
      exact ⟨x*y,by simp [ArithmeticStep.value,hx',hy'],Bounds.of_refines (Bounds.mul_sound hxl hyl) h⟩
  | div i j =>
      cases hx : priorBounds[i]? <;> cases hy : priorBounds[j]? <;>
        simp [ArithmeticStep.check,hx,hy,guard] at h
      obtain ⟨x,hx',hxl⟩ := hp _ _ hx
      obtain ⟨y,hy',hyl⟩ := hp _ _ hy
      refine ⟨x/y,by simp [ArithmeticStep.value,hx',hy'],?_⟩
      rw [div_eq_mul_inv]
      exact Bounds.of_refines (Bounds.mul_sound hxl (Bounds.inv_sound hyl h.1)) h.2
  | sqrt i =>
      cases hx : priorBounds[i]? <;> simp [ArithmeticStep.check,hx,guard] at h
      obtain ⟨x,hx',hxl⟩ := hp _ _ hx
      exact ⟨√x,by simp [ArithmeticStep.value,hx'],Bounds.sqrt_sound hxl h⟩


structure CheckedOperation where
  step : ArithmeticStep
  output : Bounds
  deriving Repr

def checkOperations (inputs : Array Bounds) (remaining : List CheckedOperation)
    (prior : Array Bounds := #[]) : Option (Array Bounds) :=
  match remaining with
  | [] => some prior
  | item :: rest => do
      item.step.check inputs prior item.output
      checkOperations inputs rest (prior.push item.output)

noncomputable def evaluateOperations (inputs : Array ℝ) (remaining : List CheckedOperation)
    (prior : Array ℝ := #[]) : Option (Array ℝ) :=
  match remaining with
  | [] => some prior
  | item :: rest => do
      let value ← item.step.value inputs prior
      evaluateOperations inputs rest (prior.push value)

private theorem enclosed_push
    {values : Array ℝ} {bounds : Array Bounds} {v : ℝ} {b : Bounds}
    (hs : values.size = bounds.size) (h : EnclosedBy values bounds) (hb : b.Holds v) :
    EnclosedBy (values.push v) (bounds.push b) := by
  intro i J hi
  by_cases hI : i < bounds.size
  · have hIV : i < values.size := hs ▸ hI
    rw [Array.getElem?_push] at hi ⊢
    have hn₁ : i ≠ bounds.size := Nat.ne_of_lt hI
    have hn₂ : i ≠ values.size := Nat.ne_of_lt hIV
    simpa [hI,hIV,hn₁,hn₂] using h i J (by simpa [hI,hn₁] using hi)
  · have hsI : i ≥ bounds.size := Nat.le_of_not_gt hI
    rw [Array.getElem?_push] at hi ⊢
    have hEq : i = bounds.size := by
      by_contra hne
      simp [hI,hne] at hi
    have hJ : b = J := by simpa [hI,hEq] using hi
    subst i
    exact ⟨v,by simp [hs],hJ ▸ hb⟩

theorem checkOperations_sound {inputs : Array ℝ} {inputBounds : Array Bounds}
    (hInputs : EnclosedBy inputs inputBounds) (operations : List CheckedOperation)
    {initial final : Array Bounds} {prior : Array ℝ}
    (hSize : prior.size = initial.size) (hPrior : EnclosedBy prior initial)
    (hCheck : checkOperations inputBounds operations initial = some final) :
    ∃ values, evaluateOperations inputs operations prior = some values ∧
      values.size = final.size ∧ EnclosedBy values final := by
  induction operations generalizing initial prior with
  | nil =>
      simp [checkOperations] at hCheck
      subst final
      exact ⟨prior,rfl,hSize,hPrior⟩
  | cons item rest ih =>
      simp only [checkOperations] at hCheck
      cases hStep : item.step.check inputBounds initial item.output with
      | none => simp [hStep] at hCheck
      | some u =>
          have hStep' : item.step.check inputBounds initial item.output = some () := by
            simpa [Subsingleton.elim u ()] using hStep
          obtain ⟨v,hv,hBound⟩ := ArithmeticStep.sound hInputs hPrior hStep'
          have hNext : checkOperations inputBounds rest (initial.push item.output) = some final := by
            simpa [hStep] using hCheck
          have hs : (prior.push v).size = (initial.push item.output).size := by simp [hSize]
          obtain ⟨values,hValues,hCount,hAll⟩ := ih hs (enclosed_push hSize hPrior hBound) hNext
          exact ⟨values,by simpa [evaluateOperations,hv] using hValues,hCount,hAll⟩
