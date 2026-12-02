/- GID: D5/S3/Weil/ZetaBridge/RhLocatesZeroData
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaBridge/RhLocatesZeroData
   mirror-E: none(waiver:conditional-critical-line-bridge-only)
   anchors: []
   digest: Classical RH implies critical-line location for every supplied ZeroData zero. -/

import D5.S3.Weil.ZetaCore.Statement
import D5.S3.Weil.ZeroSum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Weil.ZetaBridge.RhLocatesZeroData

open D5.S3.Weil.Convention
open D5.S3.Weil.ZeroSum

/-!
This module realizes route R-E by composing the frozen `ZeroData`
nontrivial-zero witness with the frozen `Zeta23.RH_implies_on_line` theorem.
The latter already excludes the trivial zeros and the pole at one.

The bridge takes a proof of Mathlib's `RiemannHypothesis` as an explicit argument.
Applying the bridge to `_root_.riemannHypothesis` from `D5.S3.Zeros.GRH`
locates every zero of the supplied `ZeroData` on the critical line.
The R-F consumer composes the implication with its own hypotheses for the
transcribed Weil positivity statement (O-6).
-/

/-- A proof of classical RH locates each supplied `ZeroData` zero on the critical line. -/
theorem zeroData_zero_on_critical_line_of_rh
    (hRH : RiemannHypothesis)
    (Z : ZeroData)
    (n : ℕ) :
    (Z.zero n).re = criticalAbscissa := by
  have h : Zeta23.IsNontrivialZero (Z.zero n) := Z.zero_isNontrivial n
  unfold criticalAbscissa
  exact Zeta23.RH_implies_on_line hRH h

-- The conditional hypothesis context is jointly witnessable by its binders.
example (hRH : RiemannHypothesis) (Z : ZeroData) (n : ℕ) :
    RiemannHypothesis ∧ Nonempty ZeroData ∧ Nonempty ℕ :=
  ⟨hRH, ⟨Z⟩, ⟨n⟩⟩

-- The quantified index domain has a closed inhabitant.
example : Nonempty ℕ := ⟨0⟩

#print axioms zeroData_zero_on_critical_line_of_rh

end D5.S3.Weil.ZetaBridge.RhLocatesZeroData
