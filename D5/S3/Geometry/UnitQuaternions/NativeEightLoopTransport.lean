/- GID: D5/S3/Geometry/UnitQuaternions/NativeEightLoopTransport
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/NativeEightLoopTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Geometry/UnitQuaternions/NativeEightLoopTransport.claim; result=D5/S3/Geometry/UnitQuaternions/NativeEightLoopTransport.result; claim=D5/S3/Geometry/UnitQuaternions/NativeEightLoopTransport.claim
   digest: Two native eight-edge loops compose to give distinct cyclic right-turn counts at fixed endpoint, length and signed spin. -/

import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Signed transport and cyclic right turns of native Hurwitz loops

Vertices are integral quaternion numerators in units of one sixth. The native
gate addresses use the positive-real half-integral units of
`HurwitzEndpointMoment.unit`. Each edge has overlap 24/36, so the edge count
determines the length for these geodesic edges and the duration at fixed speed.

For adjacent edges with vertices x, y, z, project the normalized x and z
onto the tangent space at the normalized y. Their tangent dot product is
(dot x z - 16)/36. Thus the right-angle count tests the outer dot against 16,
including the turn formed by the last and first edges.
-/

open scoped Quaternion

namespace D5.S3.Geometry.UnitQuaternions.NativeEightLoopTransport

abbrev Vertex := ℍ[ℤ]
abbrev Address := Bool × Bool × Bool

private def doubledUnit (a : Address) : Vertex :=
  ⟨1, if a.1 then 1 else -1, if a.2.1 then 1 else -1, if a.2.2 then 1 else -1⟩

/-- The endpoints and the two addresses of a native gate step. -/
structure Edge where
  source : Vertex
  target : Vertex
  left : Address
  right : Address

/-- The integral dot product of vertex numerators. -/
def dot (x y : Vertex) : ℤ := (star y * x).re

/-- The equation clears the denominator four of the bilateral gate action. -/
def Edge.Valid (e : Edge) : Prop :=
  doubledUnit e.left * e.source * star (doubledUnit e.right) = (4 : ℤ) • e.target ∧
  Quaternion.normSq e.source = 36 ∧ Quaternion.normSq e.target = 36 ∧
  dot e.source e.target = 24

/-- Every step is native and successive edges agree at their signed vertex. -/
def NativeWalk (start finish : Vertex) : List Edge → Prop
  | [] => start = finish
  | e :: es => e.source = start ∧ e.Valid ∧ NativeWalk e.target finish es

private theorem nativeWalk_append {start mid finish : Vertex} {u v : List Edge}
    (hu : NativeWalk start mid u) (hv : NativeWalk mid finish v) :
    NativeWalk start finish (u ++ v) := by
  induction u generalizing start with
  | nil =>
    change start = mid at hu
    simpa [hu] using hv
  | cons e es ih =>
    exact ⟨hu.1, hu.2.1, ih hu.2.2⟩

/-- The edge numerator for the positive half-angle lift in vertex coordinates. -/
def Edge.spinNumerator (e : Edge) : Vertex :=
  36 + star e.target * e.source

private def numerator (es : List Edge) : Vertex :=
  (es.reverse.map Edge.spinNumerator).prod

private def realQuaternion : Vertex →+* ℍ[ℝ] where
  toFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [sub_eq_add_neg]

/-- Chronological transport multiplies each new signed spin factor on the left.
Every edge has the same positive normalization `√4320`. -/
noncomputable def signedSpin (es : List Edge) : ℍ[ℝ] :=
  ((Real.sqrt 4320) ^ es.length)⁻¹ • realQuaternion (numerator es)

private theorem signedSpin_append (u v : List Edge) :
    signedSpin (u ++ v) = signedSpin v * signedSpin u := by
  simp only [signedSpin, numerator, List.length_append, List.reverse_append, List.map_append,
    List.prod_append, map_mul, pow_add, mul_inv, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul, mul_comm ((Real.sqrt 4320) ^ u.length)⁻¹]

private def rightTurnsFrom (previous : Edge) : List Edge → ℕ
  | [] => 0
  | e :: es => (if dot previous.source e.target = 16 then 1 else 0) + rightTurnsFrom e es

/-- The count starts with the join from the last edge to the first. -/
def cyclicRightTurns (es : List Edge) : ℕ :=
  match es.getLast? with
  | none => 0
  | some last => rightTurnsFrom last es

private theorem rightTurnsFrom_append (previous : Edge) (u v : List Edge) :
    rightTurnsFrom previous (u ++ v) =
      rightTurnsFrom previous u + rightTurnsFrom (u.getLastD previous) v := by
  induction u generalizing previous with
  | nil => simp [rightTurnsFrom]
  | cons e es ih =>
    simp only [List.cons_append, rightTurnsFrom, ih, List.getLastD_cons, Nat.add_assoc]

/-- The signed base vertex of both loops, in units of one sixth. -/
def p : Vertex := ⟨-2, 4, 4, 0⟩

private def ppp : Address := (true, true, true)
private def ppm : Address := (true, true, false)
private def pmp : Address := (true, false, true)
private def pmm : Address := (true, false, false)
private def mpp : Address := (false, true, true)
private def mpm : Address := (false, true, false)
private def mmm : Address := (false, false, false)

private def firstEdge : Edge := ⟨p, ⟨-4, 4, 0, -2⟩, ppp, pmm⟩
private def lastEdge : Edge := ⟨⟨-4, 4, 0, 2⟩, p, pmp, ppm⟩

private def returnEdges : List Edge :=
  [⟨⟨0, 4, 4, -2⟩, ⟨-4, 2, 4, 0⟩, pmp, mmm⟩,
   ⟨⟨-4, 2, 4, 0⟩, lastEdge.source, mmm, mmm⟩, lastEdge]

/-- The two eight-edge loops, with `false` selecting A and `true` selecting B. -/
def block : Bool → List Edge
  | false =>
    firstEdge ::
      [⟨firstEdge.target, ⟨0, 4, 2, -4⟩, ppp, pmm⟩,
       ⟨⟨0, 4, 2, -4⟩, ⟨2, 0, 4, -4⟩, pmp, mpp⟩,
       ⟨⟨2, 0, 4, -4⟩, ⟨4, 2, 4, 0⟩, ppp, mpm⟩,
       ⟨⟨4, 2, 4, 0⟩, ⟨0, 4, 4, -2⟩, ppp, mpm⟩] ++ returnEdges
  | true =>
    firstEdge ::
      [⟨firstEdge.target, ⟨-4, 2, -4, 0⟩, pmm, pmm⟩,
       ⟨⟨-4, 2, -4, 0⟩, ⟨-4, 0, -2, -4⟩, pmm, pmm⟩,
       ⟨⟨-4, 0, -2, -4⟩, ⟨-2, 4, 0, -4⟩, mmm, ppm⟩,
       ⟨⟨-2, 4, 0, -4⟩, ⟨0, 4, 4, -2⟩, ppp, pmm⟩] ++ returnEdges

private instance : DecidableEq Vertex :=
  (QuaternionAlgebra.equivProd (-1 : ℤ) 0 (-1)).injective.decidableEq

private theorem block_native (b : Bool) : NativeWalk p p (block b) := by
  cases b <;> simp only [block, returnEdges, List.cons_append, List.nil_append, NativeWalk,
    Edge.Valid] <;> decide

private theorem block_length (b : Bool) : (block b).length = 8 := by cases b <;> rfl

/-- The common signed quaternion in the order real, i, j, k. -/
noncomputable def H : ℍ[ℝ] := (150 : ℝ)⁻¹ • ⟨137, 51, 13, -31⟩

private theorem block_numerator (b : Bool) :
    numerator (block b) = ⟨318100458700800, 118416959078400, 30184715059200, -71978935910400⟩ := by
  cases b <;> decide

private theorem block_spin (b : Bool) : signedSpin (block b) = H := by
  have rootPower : Real.sqrt 4320 ^ 8 = (4320 : ℝ)^4 := by
    rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [signedSpin, block_length, rootPower, block_numerator]
  ext <;> norm_num [H, realQuaternion, Quaternion.re_smul, Quaternion.imI_smul,
    Quaternion.imJ_smul, Quaternion.imK_smul]

private theorem block_last (b : Bool) (prev : Edge) : (block b).getLastD prev = lastEdge := by
  cases b <;> rfl

private theorem block_last? (b : Bool) : (block b).getLast? = some lastEdge := by
  cases b <;> rfl

private theorem block_turns (b : Bool) :
    rightTurnsFrom lastEdge (block b) = 1 + (if b then 1 else 0) := by
  cases b <;> decide

/-- Concatenate the native edges of a binary word in chronological order. -/
def wordEdges (word : List Bool) : List Edge := word.flatMap block

private theorem word_last (word : List Bool) :
    (wordEdges word).getLast? = if word.isEmpty then none else some lastEdge := by
  induction word with
  | nil => rfl
  | cons b w ih =>
    rw [show wordEdges (b :: w) = block b ++ wordEdges w by rfl, List.getLast?_append, ih]
    cases w <;> simp [block_last?]

private theorem word_turnsFrom (word : List Bool) :
    rightTurnsFrom lastEdge (wordEdges word) = word.length + word.count true := by
  induction word with
  | nil => rfl
  | cons b w ih =>
    rw [show wordEdges (b :: w) = block b ++ wordEdges w by rfl,
      rightTurnsFrom_append, block_last, block_turns, ih]
    cases b <;> simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem word_transport (word : List Bool) :
    NativeWalk p p (wordEdges word) ∧
    (wordEdges word).length = 8 * word.length ∧ signedSpin (wordEdges word) = H ^ word.length := by
  induction word with
  | nil => simp [wordEdges, NativeWalk, signedSpin, numerator]
  | cons b w ih =>
    rw [show wordEdges (b :: w) = block b ++ wordEdges w by rfl]
    refine ⟨nativeWalk_append (block_native b) ih.1, ?_, ?_⟩
    · rw [List.length_append, block_length, ih.2.1, List.length_cons, Nat.mul_succ, Nat.add_comm]
    · rw [signedSpin_append, block_spin, ih.2.2, List.length_cons, pow_succ]

/-- All binary concatenations are closed native walks with the same length and
signed spin at a given word length. Their cyclic counts include every join. -/
theorem word_correctness (word : List Bool) :
    NativeWalk p p (wordEdges word) ∧
    (wordEdges word).length = 8 * word.length ∧
    signedSpin (wordEdges word) = H ^ word.length ∧
    cyclicRightTurns (wordEdges word) = word.length + word.count true := by
  obtain ⟨native, length, transport⟩ := word_transport word
  refine ⟨native, length, transport, ?_⟩
  rw [cyclicRightTurns, word_last]
  cases word with
  | nil => rfl
  | cons b w => exact word_turnsFrom (b :: w)

/-- The determination claim for closed native paths of fixed overlap. -/
def claim : Prop :=
  ∀ (base : Vertex) (u v : List Edge),
    NativeWalk base base u → NativeWalk base base v →
    u.length = v.length → signedSpin u = signedSpin v →
    cyclicRightTurns u = cyclicRightTurns v

/-- The two one-letter words have identical observations and different counts. -/
theorem result : ¬ claim := by
  intro determines
  obtain ⟨nativeA, lengthA, spinA, countA⟩ := word_correctness [false]
  obtain ⟨nativeB, lengthB, spinB, countB⟩ := word_correctness [true]
  have eq := determines p _ _ nativeA nativeB (lengthA.trans lengthB.symm) (spinA.trans spinB.symm)
  rw [countA, countB] at eq
  exact (by decide : (1 : ℕ) ≠ 2) eq

end D5.S3.Geometry.UnitQuaternions.NativeEightLoopTransport
