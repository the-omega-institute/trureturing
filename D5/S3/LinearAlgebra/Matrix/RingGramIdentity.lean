/- GID: D5/S3/LinearAlgebra/Matrix/RingGramIdentity
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/RingGramIdentity
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Lagrange's identity over a commutative ring, with and without conjugation, and a rational Cauchy-Schwarz inequality. -/

module
prelude
public import OmegaMath.Matrix.LagrangeSchur.ComplexGram

/-! Lagrange's identity for two finite families of scalars.

The scalars form a commutative ring in the sense of `Omega.CommRingOps`: a type `A`, a relation
`relation` on it that plays the part of equality, operations `r` and a proof `law : r.Laws` that
the relation is a congruence and that the ring laws hold up to it. The integers are the instance
`Omega.intRing`, `Omega.intRingLaws`, and the exact finite ratios are `Omega.rationalRing`,
`Omega.rationalRingLaws`.

The two families are given as one finite sequence of pairs `(u, v)`. The theorems apply proofs from
`Omega.LagrangeSchur` and `Omega.LagrangeSchur.ComplexGram` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.RingGramIdentity

open Omega
open Omega.LagrangeSchur
open Omega.LagrangeSchur.ComplexGram (ComplexPair sumNorm innerSum)

/-- Over every commutative ring, `(∑ uᵢ²)(∑ vᵢ²) - (∑ uᵢvᵢ)²` is the sum over the positions
`i < j` of `(uᵢvⱼ - uⱼvᵢ)²`. No order and no division by two is used. -/
theorem ring_lagrange_gram {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
    (law : r.Laws) (xs : Sequence (CoordinatePair A)) :
    r.eqv (r.sub (r.mul (sumU2 r xs) (sumV2 r xs)) (r.square (sumUV r xs)))
      (xs.sumPairs r.zero r.add (fun p q => r.square (r.sub (r.mul p.u q.v) (r.mul q.u p.v)))) :=
  lagrange_gram r law xs

/-- The same identity with conjugation. The entries are pairs `a + bi` with `i² = -1` over a
commutative ring, `N` is the norm of that quadratic algebra, and
`(∑ N(uᵢ))(∑ N(vᵢ)) - N(∑ conj(uᵢ)vᵢ)` is the sum over the positions `i < j` of
`N(uᵢvⱼ - uⱼvᵢ)`. -/
theorem ring_hermitian_lagrange_gram {A : Type} {relation : A → A → Prop}
    (r : CommRingOps A relation) (law : r.Laws) (xs : Sequence (ComplexPair r)) :
    r.eqv
      (r.sub (r.mul (sumNorm r CoordinatePair.u xs) (sumNorm r CoordinatePair.v xs))
        (QuadPoly.norm r (innerSum r xs)))
      (xs.sumPairs r.zero r.add (fun p q => QuadPoly.norm r
        (QuadPoly.sub r (QuadPoly.mul r p.u q.v) (QuadPoly.mul r q.u p.v)))) :=
  ComplexGram.lagrange_gram_norm r law xs

/-- For finitely many pairs of numbers `a + bi` with exact finite ratios `a` and `b`, the norm of
`∑ conj(uᵢ)vᵢ` is at most `(∑ N(uᵢ))(∑ N(vᵢ))`. -/
theorem rational_hermitian_cauchy_schwarz (xs : Sequence (ComplexPair rationalRing)) :
    (QuadPoly.norm rationalRing (innerSum rationalRing xs)).Le
      ((sumNorm rationalRing CoordinatePair.u xs).mul
        (sumNorm rationalRing CoordinatePair.v xs)) :=
  ComplexGram.rational_cauchy_schwarz_norm xs

end D5.S3.LinearAlgebra.Matrix.RingGramIdentity
