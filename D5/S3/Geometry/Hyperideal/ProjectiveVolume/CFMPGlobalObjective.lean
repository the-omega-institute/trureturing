/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalObjective
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalObjective
   mirror-E: none(waiver:hyperideal-length-space-localization)
   anchors: []
   utility: none
   digest: A global convex objective residual gap localizes minimizers. -/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPGlobalObjective

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem outside_gap (f : F → F) (r k τ d : F)
    (hd : r ≤ d) (ht : τ ≤ k*r)
    (hlocal : k*r^2/2 ≤ f r) (hgradient : k*r ≤ (f d-f r)/(d-r) ∨ d=r) :
    k*r^2/2-τ*r ≤ f d-τ*d := by
  rcases hgradient with hg | h
  · rcases eq_or_lt_of_le hd with h | h
    · subst d
      linarith
    · have hsl := (le_div_iff₀ (sub_pos.mpr h)).mp hg
      have hmul := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hd)
      nlinarith only [hlocal,hsl,hmul]
  · subst d
    linarith

theorem small_gap_traps (f : F → F) (r k τ d ε : F)
    (ht : τ ≤ k*r)
    (hlocal : k*r^2/2 ≤ f r)
    (hsupport : r ≤ d → k*r ≤ (f d-f r)/(d-r) ∨ d=r)
    (heps : ε < k*r^2/2-τ*r)
    (hobj : f d-τ*d ≤ ε) : d < r := by
  by_contra! hd
  exact (not_le_of_gt heps) ((outside_gap f r k τ d hd ht hlocal (hsupport hd)).trans hobj)

theorem localized_square (k τ d ε : F) (hk : 0 < k)
    (hobj : k*d^2/2-τ*d ≤ ε) : (k*d-τ)^2 ≤ τ^2+2*k*ε := by
  have h := mul_nonneg (show 0 ≤ 2*k by linarith)
    (sub_nonneg.mpr hobj)
  nlinarith only [h]

#print axioms small_gap_traps
#print axioms localized_square
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPGlobalObjective
