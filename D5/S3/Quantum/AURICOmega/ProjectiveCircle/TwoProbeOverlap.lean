/- GID: D5/S3/Quantum/AURICOmega/ProjectiveCircle/TwoProbeOverlap
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/ProjectiveCircle/TwoProbeOverlap
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: When squared overlaps with two rational probes determine every rational ray. -/

module
prelude
public import OmegaMath.Projective.Circle.ProbeOverlap

/-! Squared overlaps of rational rays, given by integer pairs, with two probe rays.

The theorem applies a proof from `Omega.Projective.Circle` of OmegaMath. The squared overlap of
`(p, q)` and `(r, s)` is `(pr + qs)² / ((p² + q²)(r² + s²))`.
-/

namespace D5.S3.Quantum.AURICOmega.ProjectiveCircle.TwoProbeOverlap

open Omega.Projective.Circle
open Omega (IntRatio)

/-- The squared overlaps with two nonzero probes `(p, q)` and `(r, s)` determine every nonzero pair
up to proportionality exactly when `ps - qr` and `pr + qs` are both nonzero. -/
public theorem two_probe_injective_iff (p q r s : Omega.Int)
    (hpq : Nonzero p q) (hrs : Nonzero r s) :
    Omega.Iff
      (∀ a b c d : Omega.Int, Nonzero a b → Nonzero c d →
        IntRatio.Equivalent (squaredOverlap a b p q) (squaredOverlap c d p q) →
        IntRatio.Equivalent (squaredOverlap a b r s) (squaredOverlap c d r s) →
        ProjectivelyEquivalent a b c d)
      (Omega.And (Omega.Not (Omega.Eq ((p.mul s).sub (q.mul r)) Omega.Int.zero))
        (Omega.Not (Omega.Eq ((p.mul r).add (q.mul s)) Omega.Int.zero))) :=
  Omega.Projective.Circle.twoProbeOverlap_injective_iff p q r s hpq hrs

end D5.S3.Quantum.AURICOmega.ProjectiveCircle.TwoProbeOverlap
