/- GID: D5/S3/Geometry/Distances/LineAnchorDistances
   generality: G
   mirror-B: D5/B/S3/Geometry/Distances/LineAnchorDistances
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Squared distances to two different anchors determine positions on a line up to shift and reflection, while the edges of a tree do not show a repeated position. -/

module
prelude
public import OmegaMath.Geometry.TwoAnchors
public import OmegaMath.Geometry.TreeDistances
public import OmegaMath.Arithmetic.CubicAmbiguity

/-! Squared distances between positions on a line, read on some pairs only.

`TwoAnchors.distance s i j` is `(s i - s j) ^ 2` for integer positions `s`, and
`coordinate s p q i` is `(s p - s i)² + (s p - s q)² - (s q - s i)²`. A rational family of positions
is covered after multiplication by a common denominator.

The last two theorems compare the placement with the coefficients `0, 1, 2, 3, -1` and the one with
the coefficients `0, 1, 2, -3, 1`, both multiplied by a spacing `d`, on the triangles with the
vertices `0, 1, 2` and `0, 3, 4`.

The theorems apply proofs from `Omega.TwoAnchors`, `Omega.TreeDistances` and `Omega.CubicAmbiguity`
of OmegaMath. That the five coefficients of the first placement are different is proved here.
-/

noncomputable section

@[expose] public section

universe u

namespace D5.S3.Geometry.Distances.LineAnchorDistances

open Omega

/-- Two anchors at different positions give all squared distances. The coordinate of `i` is
`2 (s q - s p)(s i - s p)`, and four times the squared distance of the anchors `p` and `q` times the
squared distance of any `i` and `j` is the squared difference of their coordinates. No square root
is used. -/
theorem distances_from_two_anchors {I : Type u} (s : I → Omega.Int) (p q : I) :
    Omega.And
      (∀ i, Omega.Eq (TwoAnchors.coordinate s p q i)
        ((Omega.Int.ofNat 2).mul (((s q).sub (s p)).mul ((s i).sub (s p)))))
      (∀ i j, Omega.Eq
        ((Omega.Int.ofNat 4).mul ((TwoAnchors.distance s p q).mul (TwoAnchors.distance s i j)))
        (((TwoAnchors.coordinate s p q i).sub (TwoAnchors.coordinate s p q j)).mul
          ((TwoAnchors.coordinate s p q i).sub (TwoAnchors.coordinate s p q j)))) :=
  Omega.And.intro (TwoAnchors.coordinate_eq s p q) (TwoAnchors.distance_eq s p q)

/-- Two families of positions with the same squared distances to two anchors at different positions
differ by a shift, or by a shift and a reflection. -/
theorem positions_up_to_shift_and_reflection {I : Type u} (s t : I → Omega.Int) (p q : I)
    (anchors : Omega.Not (Omega.Eq (s p) (s q)))
    (first : ∀ i, Omega.Eq (TwoAnchors.distance s p i) (TwoAnchors.distance t p i))
    (second : ∀ i, Omega.Eq (TwoAnchors.distance s q i) (TwoAnchors.distance t q i)) :
    Omega.Exists (fun c : Omega.Int =>
      Omega.Or (∀ i, Omega.Eq (t i) (c.add (s i))) (∀ i, Omega.Eq (t i) (c.sub (s i)))) :=
  TwoAnchors.shift_or_reflection s t p q anchors (first q) first second

/-- The squared distances along the edges of a tree with at least three vertices do not show a
repeated position. The tree has the vertices `0, …, n+2` and is given by the parent of every vertex
except `0`, which comes earlier in the numbering. Some family `s` with different positions and some
family `t` with a repeated position have the same squared distance along every edge. -/
theorem tree_distances_hide_repetition (n : Omega.Nat) (parent : Omega.Nat → Omega.Nat)
    (earlier : ∀ i : Omega.Nat, Omega.Nat.lt (parent i.succ) i.succ) :
    Omega.Exists (fun s : Omega.Nat → Omega.Int => Omega.Exists (fun t : Omega.Nat → Omega.Int =>
      Omega.And (∀ i j, Omega.Eq (s i) (s j) → Omega.Eq i j)
        (Omega.And
          (Omega.Exists (fun i => Omega.Exists (fun j =>
            Omega.And (Omega.And (Omega.Nat.lt i 3) (Omega.Nat.lt j 3))
              (Omega.And (Omega.Not (Omega.Eq i j)) (Omega.Eq (t i) (t j))))))
          (∀ i, Omega.Nat.lt i n.succ.succ →
            Omega.Eq (TwoAnchors.distance s i.succ (parent i.succ))
              (TwoAnchors.distance t i.succ (parent i.succ)))))) :=
  TreeDistances.edges_do_not_detect_repetition n parent earlier

/-- Reads the number of a point from its coefficient in the first placement. -/
private def pointOf (x : Omega.Int) : Omega.Nat :=
  Omega.Int.rec (motive := fun _ => Omega.Nat) (fun k => k) (fun _ => 4) x

private theorem pointOf_simple (i : Omega.Nat) (h : Omega.Nat.lt i 5) :
    Omega.Eq (pointOf (CubicAmbiguity.simple i)) i :=
  match i with
  | 0 => Omega.Eq.refl _
  | 1 => Omega.Eq.refl _
  | 2 => Omega.Eq.refl _
  | 3 => Omega.Eq.refl _
  | 4 => Omega.Eq.refl _
  | .succ (.succ (.succ (.succ (.succ i)))) => Omega.False.elim (Omega.Nat.not_succ_le_zero i
      (Omega.Nat.le_of_succ_le_succ (Omega.Nat.le_of_succ_le_succ (Omega.Nat.le_of_succ_le_succ
        (Omega.Nat.le_of_succ_le_succ (Omega.Nat.le_of_succ_le_succ h))))))

private theorem simple_injective (i j : Omega.Nat) (hi : Omega.Nat.lt i 5) (hj : Omega.Nat.lt j 5)
    (h : Omega.Eq (CubicAmbiguity.simple i) (CubicAmbiguity.simple j)) : Omega.Eq i j :=
  (pointOf_simple i hi).symm.trans ((Omega.congrArg pointOf h).trans (pointOf_simple j hj))

/-- Two triangles with one common point do not show a repeated position either. For every spacing
`d` the two placements have equal squared distances on the six edges. In the first one the five
coefficients are different, so its positions differ for `d ≠ 0`. The second one has equal
coefficients at the points `1` and `4`. -/
theorem triangle_distances_hide_repetition (d : Omega.Int) :
    Omega.And
      (Omega.And
        (Omega.Eq (CubicAmbiguity.distance CubicAmbiguity.simple d 0 1)
          (CubicAmbiguity.distance CubicAmbiguity.repeated d 0 1))
        (Omega.And
          (Omega.Eq (CubicAmbiguity.distance CubicAmbiguity.simple d 1 2)
            (CubicAmbiguity.distance CubicAmbiguity.repeated d 1 2))
          (Omega.And
            (Omega.Eq (CubicAmbiguity.distance CubicAmbiguity.simple d 0 2)
              (CubicAmbiguity.distance CubicAmbiguity.repeated d 0 2))
            (Omega.And
              (Omega.Eq (CubicAmbiguity.distance CubicAmbiguity.simple d 0 3)
                (CubicAmbiguity.distance CubicAmbiguity.repeated d 0 3))
              (Omega.And
                (Omega.Eq (CubicAmbiguity.distance CubicAmbiguity.simple d 3 4)
                  (CubicAmbiguity.distance CubicAmbiguity.repeated d 3 4))
                (Omega.Eq (CubicAmbiguity.distance CubicAmbiguity.simple d 0 4)
                  (CubicAmbiguity.distance CubicAmbiguity.repeated d 0 4)))))))
      (Omega.And
        (∀ i j : Omega.Nat, Omega.Nat.lt i 5 → Omega.Nat.lt j 5 →
          Omega.Eq (CubicAmbiguity.simple i) (CubicAmbiguity.simple j) → Omega.Eq i j)
        (Omega.Eq (CubicAmbiguity.repeated 1) (CubicAmbiguity.repeated 4))) :=
  Omega.And.intro (CubicAmbiguity.distances_agree d)
    (Omega.And.intro simple_injective CubicAmbiguity.repeated_and_simple.left)

/-- The orientation of the second triangle separates the two placements only in third order. The
imaginary part of `(a + i x)(a + i y)(a + i z)`, with `x`, `y`, `z` the three differences around the
triangle `0, 3, 4`, is `-12 d³` for the first placement and `12 d³` for the second one, and the real
parts agree. For `0 ≤ 4d ≤ a` the product `(a²+9d²)(a²+16d²)(a²+d²)` of the squared moduli lies
between `a⁶` and `425/128` times `a⁶`. -/
theorem triangle_orientation_of_third_order (a d : Omega.Int) :
    Omega.And
      (Omega.And
        (Omega.Eq
          (CubicAmbiguity.imaginaryPart a
            (d.mul ((CubicAmbiguity.simple 0).sub (CubicAmbiguity.simple 3)))
            (d.mul ((CubicAmbiguity.simple 3).sub (CubicAmbiguity.simple 4)))
            (d.mul ((CubicAmbiguity.simple 4).sub (CubicAmbiguity.simple 0))))
          ((Omega.Int.negSucc 11).mul ((d.mul d).mul d)))
        (Omega.And
          (Omega.Eq
            (CubicAmbiguity.imaginaryPart a
              (d.mul ((CubicAmbiguity.repeated 0).sub (CubicAmbiguity.repeated 3)))
              (d.mul ((CubicAmbiguity.repeated 3).sub (CubicAmbiguity.repeated 4)))
              (d.mul ((CubicAmbiguity.repeated 4).sub (CubicAmbiguity.repeated 0))))
            ((Omega.Int.ofNat 12).mul ((d.mul d).mul d)))
          (Omega.Eq
            (CubicAmbiguity.realPart a
              (d.mul ((CubicAmbiguity.simple 0).sub (CubicAmbiguity.simple 3)))
              (d.mul ((CubicAmbiguity.simple 3).sub (CubicAmbiguity.simple 4)))
              (d.mul ((CubicAmbiguity.simple 4).sub (CubicAmbiguity.simple 0))))
            (CubicAmbiguity.realPart a
              (d.mul ((CubicAmbiguity.repeated 0).sub (CubicAmbiguity.repeated 3)))
              (d.mul ((CubicAmbiguity.repeated 3).sub (CubicAmbiguity.repeated 4)))
              (d.mul ((CubicAmbiguity.repeated 4).sub (CubicAmbiguity.repeated 0)))))))
      (Omega.Int.NonNeg d → ((Omega.Int.ofNat 4).mul d).le a →
        Omega.And
          ((((a.mul a).mul a).mul ((a.mul a).mul a)).le (CubicAmbiguity.denominator a d))
          (((Omega.Int.ofNat 128).mul (CubicAmbiguity.denominator a d)).le
            ((Omega.Int.ofNat 425).mul (((a.mul a).mul a).mul ((a.mul a).mul a))))) :=
  Omega.And.intro (CubicAmbiguity.second_triangle a d) (CubicAmbiguity.denominator_bounds a d)

end D5.S3.Geometry.Distances.LineAnchorDistances
