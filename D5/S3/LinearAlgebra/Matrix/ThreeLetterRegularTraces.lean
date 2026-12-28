/- GID: D5/S3/LinearAlgebra/Matrix/ThreeLetterRegularTraces
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/ThreeLetterRegularTraces
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Traces at three permutations of three letters give the moments of each block up to the factors three and six, while the ordinary traces of all powers do not separate the blocks. -/

module
prelude
public import OmegaMath.Matrix.ThreeLetterTranslations
public import OmegaMath.Algebra.ThreeTraces

/-! Traces on the six permutations of three letters.

`translation g` is the integer matrix of size six of the right translation by the permutation with
number `g`. In the numbering used here `2` and `1` are the transpositions of the first two and of
the last two letters, `5` is the third transposition, and `3` and `4` are the two three-cycles.
`projection` is three times the projection to the standard part of the space. `inside` is three
times `X = Q (I + R)`, with this projection `Q` and the right translation `R` by the transposition
of the first two letters, and `outside` is three times `Y = 2 (I - Q)`. So `inside` acts in the
standard part and `outside` in its complement. `twoSwaps` is the translation by the transposition of
the first two letters plus twice that of the last two, and `threeSwaps` is the sum of the
translations by all three transpositions.

For the last two theorems let `a` and `b` be the values of an operator on the two one-dimensional
parts, and `w` a moment of its two-dimensional block. The traces at the identity, at a
transposition and at a three-cycle are `a + b + 2w`, `a - b` and `a + b - w`. These theorems are
identities in any commutative ring. That an operator has these traces is not part of them.

The theorems apply proofs from `Omega.ThreeLetterTranslations` and `Omega.ThreeTraces` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.ThreeLetterRegularTraces

open Omega

/-- The matrices `inside` and `outside` cannot be told apart by ordinary traces. For all integers
`a` and `b` and every exponent `n`, the traces of `(a I + b M) ^ n` for the two matrices `M` are
both `4 a ^ n + 2 (a + 6 b) ^ n`. Both have the characteristic polynomial `x⁴ (x - 6)²`, stated in
homogeneous form. For `X` and `Y` themselves this is `x⁴ (x - 2)²`. The projection to the standard
part tells them apart: it keeps `inside` and annihilates `outside`. -/
theorem equal_traces_of_different_blocks :
    Omega.And
      (∀ (a b : Omega.Int) (n : Omega.Nat),
        Omega.And
          (Omega.Eq
            (ThreeLetterTranslations.trace (ThreeLetterTranslations.power (fun i j =>
              (a.mul (ThreeLetterTranslations.one i j)).add
                (b.mul (ThreeLetterTranslations.inside i j))) n))
            (((Omega.Int.ofNat 4).mul (ThreeLetterTranslations.intPower a n)).add
              ((Omega.Int.ofNat 2).mul
                (ThreeLetterTranslations.intPower (a.add ((Omega.Int.ofNat 6).mul b)) n))))
          (Omega.Eq
            (ThreeLetterTranslations.trace (ThreeLetterTranslations.power (fun i j =>
              (a.mul (ThreeLetterTranslations.one i j)).add
                (b.mul (ThreeLetterTranslations.outside i j))) n))
            (((Omega.Int.ofNat 4).mul (ThreeLetterTranslations.intPower a n)).add
              ((Omega.Int.ofNat 2).mul
                (ThreeLetterTranslations.intPower (a.add ((Omega.Int.ofNat 6).mul b)) n)))))
      (Omega.And
        (∀ s t : Omega.Int,
          Omega.And
            (Omega.Eq
              (Determinant.det intRing 6 (fun i j => (s.mul (ThreeLetterTranslations.one i j)).sub
                (t.mul (ThreeLetterTranslations.inside i j))))
              (((s.mul s).mul (s.mul s)).mul ((s.sub ((Omega.Int.ofNat 6).mul t)).mul
                (s.sub ((Omega.Int.ofNat 6).mul t)))))
            (Omega.Eq
              (Determinant.det intRing 6 (fun i j => (s.mul (ThreeLetterTranslations.one i j)).sub
                (t.mul (ThreeLetterTranslations.outside i j))))
              (((s.mul s).mul (s.mul s)).mul ((s.sub ((Omega.Int.ofNat 6).mul t)).mul
                (s.sub ((Omega.Int.ofNat 6).mul t))))))
        (∀ i j : Omega.Nat, Omega.Nat.lt i 6 → Omega.Nat.lt j 6 →
          Omega.And
            (Omega.Eq
              (ThreeLetterTranslations.times ThreeLetterTranslations.projection
                ThreeLetterTranslations.inside i j)
              ((Omega.Int.ofNat 3).mul (ThreeLetterTranslations.inside i j)))
            (Omega.Eq
              (ThreeLetterTranslations.times ThreeLetterTranslations.projection
                ThreeLetterTranslations.outside i j) Omega.Int.zero))) :=
  Omega.And.intro ThreeLetterTranslations.trace_powers
    (Omega.And.intro ThreeLetterTranslations.det_inside_outside
      ThreeLetterTranslations.projection_times)

/-- The characteristic polynomials of two sums of transpositions, in homogeneous form. For the sum
of one transposition and twice another it is `(x² - 9)(x² - 3)²`, and for the sum of all three it is
`x⁴ (x² - 9)`. -/
theorem transposition_sums_characteristic_polynomials (s t : Omega.Int) :
    Omega.And
      (Omega.Eq
        (Determinant.det intRing 6 (fun i j => (s.mul (ThreeLetterTranslations.one i j)).sub
          (t.mul (ThreeLetterTranslations.twoSwaps i j))))
        (((s.mul s).sub ((Omega.Int.ofNat 9).mul (t.mul t))).mul
          (((s.mul s).sub ((Omega.Int.ofNat 3).mul (t.mul t))).mul
            ((s.mul s).sub ((Omega.Int.ofNat 3).mul (t.mul t))))))
      (Omega.Eq
        (Determinant.det intRing 6 (fun i j => (s.mul (ThreeLetterTranslations.one i j)).sub
          (t.mul (ThreeLetterTranslations.threeSwaps i j))))
        (((s.mul s).mul (s.mul s)).mul ((s.mul s).sub ((Omega.Int.ofNat 9).mul (t.mul t))))) :=
  Omega.And.intro (ThreeLetterTranslations.det_twoSwaps s t)
    (ThreeLetterTranslations.det_threeSwaps s t)

/-- The three traces determine `3w`, `6a` and `6b`, and so the moments themselves in every ring in
which `6` can be cancelled. With `E = a + b + 2w`, `F = a - b` and `C = a + b - w` one has
`E - C = 3w`, `E + 2C + 3F = 6a` and `E + 2C - 3F = 6b`. -/
theorem block_moments_from_three_traces {A : Type} {relation : A → A → Prop}
    (r : CommRingOps A relation) (law : r.Laws) (a b w : A) :
    Omega.And
      (r.eqv (r.sub (ThreeTraces.atOne r a b w) (ThreeTraces.atCycle r a b w))
        (ThreeTraces.thrice r w))
      (Omega.And
        (r.eqv
          (r.add (r.add (ThreeTraces.atOne r a b w)
              (r.add (ThreeTraces.atCycle r a b w) (ThreeTraces.atCycle r a b w)))
            (ThreeTraces.thrice r (ThreeTraces.atSwap r a b)))
          (ThreeTraces.thrice r (r.add a a)))
        (r.eqv
          (r.sub (r.add (ThreeTraces.atOne r a b w)
              (r.add (ThreeTraces.atCycle r a b w) (ThreeTraces.atCycle r a b w)))
            (ThreeTraces.thrice r (ThreeTraces.atSwap r a b)))
          (ThreeTraces.thrice r (r.add b b)))) :=
  ThreeTraces.recover r law a b w

/-- The traces of an operator and of its square at the identity and at a three-cycle give the
squared difference of the two values `s` and `t` of the two-dimensional block. With the traces `E₁`,
`C₁` of the first and `E₂`, `C₂` of the second power, `6(E₂ - C₂) - (E₁ - C₁)² = 9(s - t)²`. The
values `a` and `b` on the one-dimensional parts cancel. -/
theorem block_discriminant_from_traces {A : Type} {relation : A → A → Prop}
    (r : CommRingOps A relation) (law : r.Laws) (a b s t : A) :
    r.eqv
      (r.sub
        (ThreeTraces.thrice r (r.add
          (r.sub (ThreeTraces.atOne r (r.square a) (r.square b) (r.add (r.square s) (r.square t)))
            (ThreeTraces.atCycle r (r.square a) (r.square b) (r.add (r.square s) (r.square t))))
          (r.sub (ThreeTraces.atOne r (r.square a) (r.square b) (r.add (r.square s) (r.square t)))
            (ThreeTraces.atCycle r (r.square a) (r.square b) (r.add (r.square s) (r.square t))))))
        (r.square (r.sub (ThreeTraces.atOne r a b (r.add s t))
          (ThreeTraces.atCycle r a b (r.add s t)))))
      (ThreeTraces.thrice r (ThreeTraces.thrice r (r.square (r.sub s t)))) :=
  ThreeTraces.discriminant r law a b s t

end D5.S3.LinearAlgebra.Matrix.ThreeLetterRegularTraces
