/- GID: D5/S3/Quantum/Analysis/NullConeGravity/IntervalReadoutSign
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/IntervalReadoutSign
   mirror-E: none(waiver:general-analytic-identity)
   anchors: []
   utility: none
   digest: Squared interval readouts determine their signs under a common varying upper-endpoint slope. -/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Omega original.

On an open chart, interval observations with a common varying upper-endpoint
slope can be recovered from their squares even with separate stationary terms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Topology

namespace D5.S3.Quantum.Analysis.NullConeGravity.IntervalReadoutSign

/-- Stationary term plus the difference of a primitive at the interval endpoints. -/
def intervalReadout (input : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ × ℝ)) : ℝ :=
  input.1 input.2.2.2 + input.2.1 (input.2.2.1 + 2 * input.2.2.2) -
    input.2.1 input.2.2.1

/-- The measured square of the interval readout. -/
def squaredReadout (input : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ × ℝ)) : ℝ :=
  intervalReadout input ^ 2

/-- An opposite-sign neighborhood would force the shared late slope to be locally constant. -/
theorem interval_readout_eq_of_squared_eq :
    let observe := squaredReadout
    ∀ (D : Set (ℝ × ℝ)) (late : ℝ) (slope A₁ A₂ P₁ P₂ : ℝ → ℝ),
      IsOpen D →
      (∀ z ∈ D, late < z.1 + 2 * z.2) →
      Continuous A₁ → Continuous A₂ →
      Differentiable ℝ P₁ → Differentiable ℝ P₂ →
      (∀ x, late < x → HasDerivAt P₁ (slope x) x ∧ HasDerivAt P₂ (slope x) x) →
      (∀ x, late < x → ¬ slope =ᶠ[𝓝 x] (fun _ => slope x)) →
      (∀ z ∈ D, observe (A₁, P₁, z) = observe (A₂, P₂, z)) →
      ∀ z ∈ D, intervalReadout (A₁, P₁, z) = intervalReadout (A₂, P₂, z) := by
  intro observe D late slope A₁ A₂ P₁ P₂ hD hLate hA₁ hA₂ hP₁ hP₂ hSlope hVary hSquares
  let R₁ (z : ℝ × ℝ) := intervalReadout (A₁, P₁, z)
  let R₂ (z : ℝ × ℝ) := intervalReadout (A₂, P₂, z)
  have hR₁ : Continuous R₁ := by
    unfold R₁ intervalReadout
    have := hP₁.continuous
    fun_prop
  have hR₂ : Continuous R₂ := by
    unfold R₂ intervalReadout
    have := hP₂.continuous
    fun_prop
  let U := D ∩ {z | R₁ z ≠ R₂ z}
  have hU : IsOpen U := hD.inter (isOpen_ne_fun hR₁ hR₂)
  have cancel_at (z : ℝ × ℝ) (hz : z ∈ U) : R₁ z + R₂ z = 0 := by
    have hs : R₁ z ^ 2 = R₂ z ^ 2 := hSquares z hz.1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
    · exact (hz.2 he).elim
    · rw [he, neg_add_cancel]
  have slope_eq (z : ℝ × ℝ) (hz : z ∈ U) :
      2 * slope (z.1 + 2 * z.2) = deriv P₁ z.1 + deriv P₂ z.1 := by
    have hs : ∀ᶠ q in 𝓝 z.1, (q, z.2) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually_mem (hU.mem_nhds hz)
    have he : (fun q => R₁ (q, z.2) + R₂ (q, z.2)) =ᶠ[𝓝 z.1] (fun _ => 0) :=
      hs.mono fun q hq => cancel_at (q, z.2) hq
    obtain ⟨hd₁, hd₂⟩ := hSlope _ (hLate z hz.1)
    have ha₁ : HasDerivAt (fun q => P₁ (q + 2 * z.2)) (slope (z.1 + 2 * z.2)) z.1 := by
      simpa only [Function.comp_def, id_eq, mul_one] using hd₁.comp z.1 ((hasDerivAt_id z.1).add_const (2 * z.2))
    have ha₂ : HasDerivAt (fun q => P₂ (q + 2 * z.2)) (slope (z.1 + 2 * z.2)) z.1 := by
      simpa only [Function.comp_def, id_eq, mul_one] using hd₂.comp z.1 ((hasDerivAt_id z.1).add_const (2 * z.2))
    have h₁ : HasDerivAt (fun q => R₁ (q, z.2))
        (slope (z.1 + 2 * z.2) - deriv P₁ z.1) z.1 :=
      (ha₁.const_add (A₁ z.2)).sub (hP₁ z.1).hasDerivAt
    have h₂ : HasDerivAt (fun q => R₂ (q, z.2))
        (slope (z.1 + 2 * z.2) - deriv P₂ z.1) z.1 :=
      (ha₂.const_add (A₂ z.2)).sub (hP₂ z.1).hasDerivAt
    have hZero := (h₁.add h₂).unique ((hasDerivAt_const z.1 (0 : ℝ)).congr_of_eventuallyEq he)
    linarith
  intro z hz
  by_contra hne
  have hzU : z ∈ U := ⟨hz, hne⟩
  let upper := z.1 + 2 * z.2
  let move (x : ℝ) : ℝ × ℝ := (z.1, (x - z.1) / 2)
  have hmove : Continuous move := by unfold move; fun_prop
  have hcenter : move upper = z := by
    apply Prod.ext
    · rfl
    · dsimp [move, upper]
      ring
  have hpoints : ∀ᶠ x in 𝓝 upper, move x ∈ U :=
    hmove.continuousAt.eventually_mem (by rw [hcenter]; exact hU.mem_nhds hzU)
  apply hVary upper (hLate z hz)
  filter_upwards [hpoints] with x hx
  have hUpper : (move x).1 + 2 * (move x).2 = x := by
    dsimp [move]
    ring
  have hxSlope := slope_eq (move x) hx
  rw [hUpper] at hxSlope
  change 2 * slope x = deriv P₁ z.1 + deriv P₂ z.1 at hxSlope
  have hzSlope := slope_eq z hzU
  change slope x = slope upper
  linarith

end D5.S3.Quantum.Analysis.NullConeGravity.IntervalReadoutSign
