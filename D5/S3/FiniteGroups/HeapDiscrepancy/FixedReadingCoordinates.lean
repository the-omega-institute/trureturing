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
variable (acts : ∀ x a b, Omega.Eq (move (move x a) b) (move x (G.add a b)))
variable (reads : ∀ x a, Omega.Eq (f (move x a)) (G.add (f x) a))

/-- The zero-reading point obtained by moving backwards along the measured displacement. -/
def origin (x : X) : X := move x (G.neg (f x))

include laws in
private theorem addZero (a : A) : Omega.Eq (G.add a G.zero) a :=
  (Omega.congrArg (G.add a) (laws.2.2 a).symm).trans
    ((laws.1 a (G.neg a) a).symm.trans
      ((Omega.congrArg (fun w => G.add w a) (Omega.AddGroup.addNegCancel laws a)).trans (laws.2.1 a)))

include acts laws in
private theorem moved_fixed (x : X) (a : A) : Omega.Eq (move (move x a) G.zero) (move x a) :=
  (acts x a G.zero).trans (Omega.congrArg (move x) (addZero G laws a))

include reads laws in
private theorem origin_zero (x : X) : Omega.Eq (f (origin G move f x)) G.zero :=
  (reads x (G.neg (f x))).trans (Omega.AddGroup.addNegCancel laws (f x))

include acts laws in
private theorem decode_encode (x : X) : Omega.Eq (move (origin G move f x) (f x)) (move x G.zero) :=
  (acts x (G.neg (f x)) (f x)).trans (Omega.congrArg (move x) (laws.2.2 (f x)))

include acts reads laws in
private theorem encode_decode (z : X) (fixed : Omega.Eq (move z G.zero) z) (zero : Omega.Eq (f z) G.zero) (a : A) :
    Omega.And (Omega.Eq (origin G move f (move z a)) z) (Omega.Eq (f (move z a)) a) :=
  have val : Omega.Eq (f (move z a)) a :=
    (reads z a).trans ((Omega.congrArg (fun v => G.add v a) zero).trans (laws.2.1 a))
  ⟨(Omega.congrArg (fun v => move (move z a) (G.neg v)) val).trans
    ((acts z a (G.neg a)).trans ((Omega.congrArg (move z) (Omega.AddGroup.addNegCancel laws a)).trans fixed)),
    val⟩

include acts reads laws in
/-- A point in the fixed zero fiber and a displacement decode to the identity translate
    exactly at the normalized origin and the observed displacement. -/
theorem fixed_coordinates_iff (x z : X) (a : A) :
    Omega.Iff (Omega.And (Omega.Eq (move z G.zero) z) (Omega.And (Omega.Eq (f z) G.zero) (Omega.Eq (move z a) (move x G.zero))))
      (Omega.And (Omega.Eq z (origin G move f x)) (Omega.Eq a (f x))) :=
  ⟨fun h =>
    have fromOrigin := encode_decode G laws move f acts reads z h.1 h.2.1 a
    have normalized := encode_decode G laws move f acts reads (origin G move f x)
      (moved_fixed G laws move acts x (G.neg (f x))) (origin_zero G laws move f reads x) (f x)
    have endpoint := h.2.2.trans (decode_encode G laws move f acts x).symm
    ⟨fromOrigin.1.symm.trans ((Omega.congrArg (origin G move f) endpoint).trans normalized.1),
      fromOrigin.2.symm.trans ((Omega.congrArg f endpoint).trans normalized.2)⟩,
   fun ⟨hz, ha⟩ => hz.symm ▸ ha.symm ▸
    ⟨moved_fixed G laws move acts x (G.neg (f x)), origin_zero G laws move f reads x,
      decode_encode G laws move f acts x⟩⟩

end D5.S3.FiniteGroups.HeapDiscrepancy.FixedReadingCoordinates
