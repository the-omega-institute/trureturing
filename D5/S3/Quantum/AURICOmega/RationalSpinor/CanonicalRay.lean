/- GID: D5/S3/Quantum/AURICOmega/RationalSpinor/CanonicalRay
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalSpinor/CanonicalRay
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Every rational ray of integer quaternions contains exactly one primitive quaternion whose first nonzero coordinate is positive, and with these representatives the laws of the ternary product hold as equalities of coordinates. -/

module
prelude
public import OmegaMath.Ternion.Heap.Canonical

/-! Primitive representatives of the rational rays of integer quaternions.

Two nonzero integer quaternions lie on one rational ray, `RayEquiv a b`, when `k a = l b` for some
nonzero integers `k` and `l`. A quaternion is canonical when its four coordinates have greatest
common divisor one and its first nonzero coordinate is positive. The function `canonical` divides
the coordinates by their greatest common divisor and chooses the sign, and `canonicalTriad a b c`
is `canonical (a b̄ c)`.

The theorems apply proofs from `Omega.Ternion` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay

open Omega Omega.Ternion

/-- The rational ray of every nonzero integer quaternion contains a canonical quaternion, and any
canonical quaternion on this ray is equal to it in all coordinates. -/
theorem canonical_representative_unique {q : Quaternion} (nonzero : q.Nonzero) :
    Omega.Exists (fun n : Quaternion =>
      Omega.And (Omega.And (IsCanonical n) (RayEquiv n q))
        (∀ m : Quaternion, IsCanonical m → RayEquiv m q → Omega.Eq m n)) :=
  existsUnique_canonical nonzero

/-- Two nonzero integer quaternions lie on one rational ray exactly when their canonical
representatives have equal coordinates. -/
theorem ray_iff_canonical_eq {a b : Quaternion} (ha : a.Nonzero) (hb : b.Nonzero) :
    Omega.Iff (RayEquiv a b) (Omega.Eq (canonical a) (canonical b)) :=
  rayEquiv_iff_canonical_eq ha hb

/-- Reducing the three arguments to their canonical representatives before the ternary product does
not change the canonical representative of the product. -/
theorem canonical_triad_reduction {a b c : Quaternion} (ha : a.Nonzero) (hb : b.Nonzero)
    (hc : c.Nonzero) :
    Omega.Eq (canonicalTriad (canonical a) (canonical b) (canonical c)) (canonicalTriad a b c) :=
  canonicalTriad_canonical ha hb hc

/-- The ternary product `[x, y, z]` of canonical quaternions, reduced to the canonical
representative, is canonical and satisfies `[x, x, y] = y`, `[x, y, y] = x` and
`[[x, y, z], u, v] = [x, y, [z, u, v]]` as equalities of coordinates. -/
theorem canonical_triad_laws {x y z u v : Quaternion} (hx : IsCanonical x) (hy : IsCanonical y)
    (hz : IsCanonical z) (hu : IsCanonical u) (hv : IsCanonical v) :
    Omega.And (IsCanonical (canonicalTriad x y z))
      (Omega.And (Omega.Eq (canonicalTriad x x y) y)
        (Omega.And (Omega.Eq (canonicalTriad x y y) x)
          (Omega.Eq (canonicalTriad (canonicalTriad x y z) u v)
            (canonicalTriad x y (canonicalTriad z u v))))) :=
  Omega.And.intro (canonicalTriad_isCanonical hx hy hz)
    (Omega.And.intro (canonicalTriad_left_absorption hx hy)
      (Omega.And.intro (canonicalTriad_right_absorption hx hy)
        (canonicalTriad_assoc hx hy hz hu hv)))

end D5.S3.Quantum.AURICOmega.RationalSpinor.CanonicalRay
