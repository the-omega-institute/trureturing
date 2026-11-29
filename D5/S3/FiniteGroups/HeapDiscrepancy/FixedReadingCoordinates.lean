/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/FixedReadingCoordinates
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/FixedReadingCoordinates
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: A fixed zero-reading representative and a displacement give unique coordinates for the identity translate. -/

/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Algebra.Group.Operations

/-!
An equivariant reading on associative right translations determines coordinates even when the
identity moves some points. The decoded point is the identity translate of the input.
-/

@[expose] public section
namespace D5.S3.FiniteGroups.HeapDiscrepancy.FixedReadingCoordinates
variable {A : Type u} {X : Type v} (G : Omega.AddGroup A) (laws : G.Laws)
variable (move : X → A → X) (f : X → A)
variable (acts : ∀ x a b, move (move x a) b = move x (G.add a b))
variable (reads : ∀ x a, f (move x a) = G.add (f x) a)

/-- The zero-reading point obtained by moving backwards along the measured displacement. -/
def origin (x : X) : X := move x (G.neg (f x))

include laws in
private theorem addZero (a : A) : G.add a G.zero = a :=
  (congrArg (G.add a) (laws.2.2 a).symm).trans
    ((laws.1 a (G.neg a) a).symm.trans
      ((congrArg (fun w => G.add w a) (Omega.AddGroup.addNegCancel laws a)).trans (laws.2.1 a)))

include acts laws in
private theorem moved_fixed (x : X) (a : A) : move (move x a) G.zero = move x a :=
  (acts x a G.zero).trans (congrArg (move x) (addZero G laws a))

include reads laws in
private theorem origin_zero (x : X) : f (origin G move f x) = G.zero :=
  (reads x (G.neg (f x))).trans (Omega.AddGroup.addNegCancel laws (f x))

include acts laws in
private theorem decode_encode (x : X) : move (origin G move f x) (f x) = move x G.zero :=
  (acts x (G.neg (f x)) (f x)).trans (congrArg (move x) (laws.2.2 (f x)))

include acts reads laws in
private theorem encode_decode (z : X) (fixed : move z G.zero = z) (zero : f z = G.zero) (a : A) :
    origin G move f (move z a) = z ∧ f (move z a) = a := by
  have val : f (move z a) = a :=
    (reads z a).trans ((congrArg (fun v => G.add v a) zero).trans (laws.2.1 a))
  exact ⟨(congrArg (fun v => move (move z a) (G.neg v)) val).trans
    ((acts z a (G.neg a)).trans ((congrArg (move z) (Omega.AddGroup.addNegCancel laws a)).trans fixed)),
    val⟩

include acts reads laws in
/-- A point in the fixed zero fiber and a displacement decode to the identity translate
    exactly at the normalized origin and the observed displacement. -/
theorem fixed_coordinates_iff (x z : X) (a : A) :
    (move z G.zero = z ∧ f z = G.zero ∧ move z a = move x G.zero) ↔
      (z = origin G move f x ∧ a = f x) := by
  constructor
  · rintro ⟨fixed, zero, same⟩
    have fromOrigin := encode_decode G laws move f acts reads z fixed zero a
    have normalized := encode_decode G laws move f acts reads (origin G move f x)
      (moved_fixed G laws move acts x (G.neg (f x))) (origin_zero G laws move f reads x) (f x)
    have endpoint := same.trans (decode_encode G laws move f acts x).symm
    exact ⟨fromOrigin.1.symm.trans ((congrArg (origin G move f) endpoint).trans normalized.1),
      fromOrigin.2.symm.trans ((congrArg f endpoint).trans normalized.2)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨moved_fixed G laws move acts x (G.neg (f x)), origin_zero G laws move f reads x,
      decode_encode G laws move f acts x⟩

end D5.S3.FiniteGroups.HeapDiscrepancy.FixedReadingCoordinates
