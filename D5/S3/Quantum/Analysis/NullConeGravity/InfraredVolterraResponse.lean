/- GID: D5/S3/Quantum/Analysis/NullConeGravity/InfraredVolterraResponse
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/InfraredVolterraResponse
   mirror-E: none(waiver:exact-integral-and-differential-identities)
   anchors: []
   utility: none
   digest: Exact renewal response and second-derivative coefficient for infrared decay. -/
import D5.S3.Quantum.Analysis.NullConeGravity.ExponentialVolterraRenewal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Batteries.Tactic.OpenPrivate

/-! # Infrared Volterra response -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Topology

namespace D5.S3.Quantum.Analysis.NullConeGravity.InfraredVolterraResponse

open ExponentialVolterraRenewal
open private exponential_response from
  D5.S3.Quantum.Analysis.NullConeGravity.ExponentialVolterraRenewal

/-- The logarithmic-time response at rate `5/4` and its coefficient after differentiating
    the proper-time power `t ^ (-1/4)` twice. -/
theorem five_quarters_response (x : ℝ) :
    let observe := resolventAt x
    (Real.exp (-(5 / 4 : ℝ) * x) +
        (∫ y in 0..x, observe y * Real.exp (-(5 / 4 : ℝ) * y)) =
      3 / 20 - 3 / 4 * Real.exp (-x) + 8 / 5 * Real.exp (-(5 / 4 : ℝ) * x)) ∧
    ∀ t : ℝ, 0 < t →
      HasDerivAt (deriv (fun s : ℝ => s ^ (-(1 / 4) : ℝ)))
        ((5 / 16 : ℝ) * t ^ (-(9 / 4) : ℝ)) t ∧
      (8 / 5 : ℝ) * deriv (deriv (fun s : ℝ => s ^ (-(1 / 4) : ℝ))) t =
        (1 / 2 : ℝ) * t ^ (-(9 / 4) : ℝ) := by
  constructor
  · convert exponential_response x (5 / 4) (by norm_num) (by norm_num) using 1
    ring
  · intro t ht
    have first (s : ℝ) (hs : 0 < s) :
        deriv (fun r : ℝ => r ^ (-(1 / 4) : ℝ)) s =
          -(1 / 4 : ℝ) * s ^ (-(5 / 4) : ℝ) := by
      convert (Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hs.ne')).deriv using 1
      norm_num
    have second : HasDerivAt (deriv (fun s : ℝ => s ^ (-(1 / 4) : ℝ)))
        ((5 / 16 : ℝ) * t ^ (-(9 / 4) : ℝ)) t := by
      have h := (Real.hasDerivAt_rpow_const (p := -(5 / 4 : ℝ)) (Or.inl ht.ne')).const_mul
        (-(1 / 4 : ℝ))
      have h' : HasDerivAt (fun s : ℝ => -(1 / 4 : ℝ) * s ^ (-(5 / 4) : ℝ))
          ((5 / 16 : ℝ) * t ^ (-(9 / 4) : ℝ)) t := by
        convert h using 1
        norm_num
        ring
      exact h'.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun s hs => first s hs)
    refine ⟨second, ?_⟩
    rw [second.deriv]
    ring

end D5.S3.Quantum.Analysis.NullConeGravity.InfraredVolterraResponse
