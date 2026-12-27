/- GID: D5/S3/LinearAlgebra/Matrix/CauchySchwarzEquality
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/CauchySchwarzEquality
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Equality holds in the Cauchy-Schwarz inequality for finite rational vectors exactly when all two by two minors vanish, equivalently when the vectors are linearly dependent. -/

module
prelude
public import OmegaMath.Matrix.LagrangeSchur.CauchyEquality

/-! The equality case of the Cauchy-Schwarz inequality over the rational numbers.

The theorems apply proofs from `Omega.LagrangeSchur` of OmegaMath. The two vectors `u` and `v` have
the same finite number of coordinates, which may be zero, and are given as one sequence of pairs
`(u i, v i)`. Rational numbers are exact finite ratios compared by value.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.CauchySchwarzEquality

/-- For rational vectors, `⟨u,v⟩² = ⟨u,u⟩⟨v,v⟩` holds exactly when `u i * v j = u j * v i` for all
positions `i < j`. -/
theorem equality_iff_minors_vanish
    (xs : Omega.LagrangeSchur.Sequence (Omega.LagrangeSchur.CoordinatePair Omega.FiniteRatio)) :
    Omega.Iff
      ((Omega.FiniteRatio.square (Omega.LagrangeSchur.sumUV Omega.rationalRing xs)).Equivalent
        ((Omega.LagrangeSchur.sumU2 Omega.rationalRing xs).mul
          (Omega.LagrangeSchur.sumV2 Omega.rationalRing xs)))
      (xs.AllPairs (fun p q => (p.u.mul q.v).Equivalent (q.u.mul p.v))) :=
  Omega.LagrangeSchur.rational_cauchy_schwarz_eq_iff xs

/-- For rational vectors, `⟨u,v⟩² = ⟨u,u⟩⟨v,v⟩` holds exactly when `s u = t v` for some rational
numbers `s` and `t` that are not both zero. -/
theorem equality_iff_dependent
    (xs : Omega.LagrangeSchur.Sequence (Omega.LagrangeSchur.CoordinatePair Omega.FiniteRatio)) :
    Omega.Iff
      ((Omega.FiniteRatio.square (Omega.LagrangeSchur.sumUV Omega.rationalRing xs)).Equivalent
        ((Omega.LagrangeSchur.sumU2 Omega.rationalRing xs).mul
          (Omega.LagrangeSchur.sumV2 Omega.rationalRing xs)))
      (Omega.Exists fun s : Omega.FiniteRatio => Omega.Exists fun t : Omega.FiniteRatio =>
        Omega.And
          (Omega.Not (Omega.And (s.Equivalent Omega.FiniteRatio.zero)
            (t.Equivalent Omega.FiniteRatio.zero)))
          (xs.All (fun p => (s.mul p.u).Equivalent (t.mul p.v)))) :=
  Omega.LagrangeSchur.rational_cauchy_schwarz_eq_iff_dependent xs

end D5.S3.LinearAlgebra.Matrix.CauchySchwarzEquality
