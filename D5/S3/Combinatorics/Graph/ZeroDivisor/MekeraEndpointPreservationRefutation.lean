/- GID: D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.Matrix.Basis]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.claim; result=D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.result; claim=D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.claim
   digest: A binary matrix submonoid and its opposite refute endpoint preservation. -/

import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.GroupWithZero.Opposite
import D5.S0.Certificates.Algebra.MekeraNilpotentAdjacencyRefutation

/-! Sink and source counterexamples to endpoint preservation in arXiv:2608.09243v2, §7. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroDivisor.MekeraEndpointPreservationRefutation

open D5.S0.Certificates.Algebra.MekeraNilpotentAdjacencyRefutation (vertex arc)
open MulOpposite (op)

universe u

/-- Membership in the paper's set of left or right zero divisors. -/
def zeroDivisor {S : Type u} [Mul S] [Zero S] (x : S) : Prop :=
  ∃ w : S, w ≠ 0 ∧ (x * w = 0 ∨ w * x = 0)

/-- The simple zero-divisor digraph of Definition 2.1. -/
def gammaArc {S : Type u} [Mul S] [Zero S] (x y : S) : Prop :=
  vertex x ∧ vertex y ∧ x ≠ y ∧ x * y = 0

/-- A sink has no outgoing arc and has an incoming arc. -/
def isSink {S : Type u} (edge : S → S → Prop) (x : S) : Prop :=
  (∀ y, ¬ edge x y) ∧ ∃ y, edge y x

/-- A source has no incoming arc and has an outgoing arc. -/
def isSource {S : Type u} (edge : S → S → Prop) (x : S) : Prop :=
  (∀ y, ¬ edge y x) ∧ ∃ y, edge x y

/-- Both kinds of zero-divisor digraph endpoints remain endpoints in the annihilator digraph. -/
def claim : Prop :=
  ∀ (S : Type) [SemigroupWithZero S], (∃ z : S, ¬ zeroDivisor z) →
    ∀ x : S, isSink gammaArc x ∨ isSource gammaArc x → isSink arc x ∨ isSource arc x

private inductive Label
  | zero | identity | x | y | t | a | b | c
  deriving DecidableEq

private abbrev Mat := Matrix (Fin 3) (Fin 3) (ZMod 2)

private def unit (i j : Fin 3) : Mat := Matrix.single i j 1

private def matrix : Label → Mat
  | .zero => 0
  | .identity => 1
  | .x => unit 0 0 + unit 1 1
  | .y => unit 1 2 + unit 2 2
  | .t => unit 0 0 + unit 0 2
  | .a => unit 1 2
  | .b => unit 0 2
  | .c => unit 0 0

private def product : Label → Label → Label
  | .zero, _ | _, .zero => .zero
  | .identity, j => j
  | i, .identity => i
  | .x, .x => .x
  | .x, .y | .x, .a => .a
  | .x, .t | .t, .t | .c, .t => .t
  | .x, .b | .t, .y | .t, .b | .b, .y | .c, .b => .b
  | .x, .c | .t, .x | .t, .c | .c, .x | .c, .c => .c
  | .y, .y => .y
  | .a, .y => .a
  | _, _ => .zero

private theorem matrix_injective : Function.Injective matrix := by
  intro i j h
  cases i <;> cases j <;> first | rfl | (exfalso; revert h; decide)

private theorem matrix_product (i j : Label) : matrix i * matrix j = matrix (product i j) := by
  cases i <;> cases j <;> decide

private def monoid : Submonoid Mat where
  carrier := Set.range matrix
  one_mem' := ⟨.identity, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨product i j, (matrix_product i j).symm⟩

private abbrev Carrier := ↥monoid

private def point (i : Label) : Carrier := ⟨matrix i, ⟨i, rfl⟩⟩

private instance : Zero Carrier := ⟨point .zero⟩

private instance : MonoidWithZero Carrier where
  __ := (inferInstance : Monoid Carrier)
  zero_mul m := Subtype.ext (zero_mul (m : Mat))
  mul_zero m := Subtype.ext (mul_zero (m : Mat))

private theorem point_injective : Function.Injective point :=
  fun _ _ h => matrix_injective (congrArg Subtype.val h)

private theorem point_surjective : Function.Surjective point := by
  rintro ⟨_, i, rfl⟩
  exact ⟨i, rfl⟩

private theorem point_product (i j : Label) : point i * point j = point (product i j) :=
  Subtype.ext (matrix_product i j)

private theorem point_ne {i j : Label} (h : i ≠ j) : point i ≠ point j :=
  fun eq => h (point_injective eq)

private theorem identity_not_zeroDivisor : ¬ zeroDivisor (1 : Carrier) := by
  rintro ⟨w, hw, h | h⟩
  · exact hw (by simpa only [one_mul] using h)
  · exact hw (by simpa only [mul_one] using h)

private theorem zeroDivisor_point (i : Label) :
    zeroDivisor (point i) ↔ i ≠ .identity := by
  constructor
  · rintro h rfl
    exact identity_not_zeroDivisor h
  · intro hi
    cases i
    · exact ⟨point .x, point_ne (by decide), Or.inl (zero_mul _)⟩
    · exact (hi rfl).elim
    · exact ⟨point .y, point_ne (by decide), Or.inr (point_product .y .x)⟩
    · exact ⟨point .x, point_ne (by decide), Or.inl (point_product .y .x)⟩
    · exact ⟨point .y, point_ne (by decide), Or.inr (point_product .y .t)⟩
    · exact ⟨point .x, point_ne (by decide), Or.inl (point_product .a .x)⟩
    · exact ⟨point .x, point_ne (by decide), Or.inl (point_product .b .x)⟩
    · exact ⟨point .y, point_ne (by decide), Or.inl (point_product .c .y)⟩

private theorem vertex_point {i : Label} (hn : i ≠ .zero) (hi : i ≠ .identity) :
    vertex (point i) :=
  ⟨point_ne hn, (zeroDivisor_point i).mpr hi⟩

private theorem sinkFailure :
    isSink gammaArc (point .x) ∧ ¬ (isSink arc (point .x) ∨ isSource arc (point .x)) := by
  have vx : vertex (point .x) := vertex_point (by decide) (by decide)
  have vy : vertex (point .y) := vertex_point (by decide) (by decide)
  have yx : gammaArc (point .y) (point .x) :=
    ⟨vy, vx, point_ne (by decide), point_product .y .x⟩
  have agYX : arc (point .y) (point .x) := by
    refine ⟨vy, vx, yx.2.2.1, Or.inl ⟨1, ?_, ?_, ?_⟩⟩
    · simpa only [one_mul] using yx.2.2.2
    · simpa only [one_mul] using vy.1
    · simpa only [one_mul] using vx.1
  have agXY : arc (point .x) (point .y) := by
    refine ⟨vx, vy, point_ne (by decide), Or.inl ⟨point .t, ?_, ?_, ?_⟩⟩
    · rw [point_product .x .y]
      exact point_product .t .a
    · rw [point_product .t .x]
      exact point_ne (by decide)
    · rw [point_product .t .y]
      exact point_ne (by decide)
  constructor
  · refine ⟨?_, point .y, yx⟩
    intro v hv
    obtain ⟨j, rfl⟩ := point_surjective v
    have hprod := hv.2.2.2
    rw [point_product] at hprod
    have hzero : product .x j = .zero := point_injective hprod
    cases j
    · exact hv.2.1.1 rfl
    all_goals exact (by decide : _ ≠ Label.zero) hzero
  · rintro (h | h)
    · exact h.1 _ agXY
    · exact h.1 _ agYX

private theorem zeroDivisor_op {S : Type u} [Mul S] [Zero S] (x : S) :
    zeroDivisor (op x) ↔ zeroDivisor x := by
  simp only [zeroDivisor, MulOpposite.exists, ne_eq, ← MulOpposite.op_mul,
    ← MulOpposite.op_zero, MulOpposite.op_inj, or_comm]

private theorem vertex_op {S : Type u} [Mul S] [Zero S] (x : S) :
    vertex (op x) ↔ vertex x := by
  change (op x ≠ 0 ∧ zeroDivisor (op x)) ↔ (x ≠ 0 ∧ zeroDivisor x)
  rw [zeroDivisor_op, MulOpposite.op_ne_zero_iff]

private theorem gamma_op {S : Type u} [Mul S] [Zero S] (x y : S) :
    gammaArc (op x) (op y) ↔ gammaArc y x := by
  simp only [gammaArc, vertex_op, ← MulOpposite.op_mul, ← MulOpposite.op_zero,
    ne_comm, ne_eq, MulOpposite.op_inj, eq_comm, and_left_comm]

private theorem arc_op {S : Type u} [Mul S] [Zero S] (x y : S) :
    arc (op x) (op y) ↔ arc y x := by
  simp only [arc, vertex_op, MulOpposite.exists, ← MulOpposite.op_mul, ← MulOpposite.op_zero,
    ne_comm, ne_eq, MulOpposite.op_inj, eq_comm, and_comm, and_left_comm, or_comm]

private theorem sourceFailure :
    isSource gammaArc (op (point .x)) ∧
      ¬ (isSink arc (op (point .x)) ∨ isSource arc (op (point .x))) := by
  have ⟨hSink, hNotEnd⟩ := sinkFailure
  constructor
  · simpa only [isSink, isSource, MulOpposite.forall, MulOpposite.exists, gamma_op] using hSink
  · simpa only [isSink, isSource, MulOpposite.forall, MulOpposite.exists, arc_op, or_comm]
      using hNotEnd

/-- The matrix submonoid and its opposite supply a sink and a source that lose endpoint status. -/
theorem result : ¬ claim := by
  intro preserve
  have hProper : ∃ z : Carrierᵐᵒᵖ, ¬ zeroDivisor z :=
    ⟨op 1, fun hz => identity_not_zeroDivisor ((zeroDivisor_op 1).mp hz)⟩
  exact sourceFailure.2 (preserve Carrierᵐᵒᵖ hProper _ (Or.inr sourceFailure.1))

end D5.S3.Combinatorics.Graph.ZeroDivisor.MekeraEndpointPreservationRefutation
