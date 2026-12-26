/- GID: D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/OctantDegreeCensus
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/OctantDegreeCensus
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At every depth of the integral octant subdivision the radical field of a face has degree one, two or four by the number of corner labels in its address, with counts 1, 3(2^m-1) and (2^m-1)(2^m-2). -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.RadicalDegree
import D5.S3.Geometry.UnitQuaternions.OctantAddressAction
import D5.S3.Geometry.UnitQuaternions.OctantVertexCensus

/-!
# Radical degrees of the octant faces at every depth

The four children of a triangle of nonnegative integer vectors `(a, b, c)` are the three corner
triangles and the central triangle on the sums `a + b`, `b + c`, `c + a`. In the labelled chart the
corner letter `j` keeps the vertex with label `j`, so the labelled octant face at an address has the
same vertices as the face of the standard basis of `ℤ³` in the general subdivision. The ordered
list of the faces at depth `m` stores the central triangle in a rotated order. The radical field
of a triangle does not depend on this order, so counting listed faces and counting addresses agree.
At depth three the counts are `1`, `21` and `42`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.OctantDegreeCensus

open D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame (Vertex Triangle root split)
open D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry (Digit)
open D5.S3.Geometry.UnitQuaternions.OctantAddressAction (Face leaf octantFace asTriangle
  rotateLabels chart_split)
open D5.S3.Geometry.UnitQuaternions.OctantFrameProjectiveFields (faceField)
open D5.S3.Geometry.UnitQuaternions.OctantVertexCensus (faces)
open D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
open D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw
open D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.RadicalDegree

open private face_cons from D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
open private faces_succ_first from D5.S3.Geometry.UnitQuaternions.OctantVertexCensus

/-- The integer vector of a vertex of the octant subdivision. -/
private def toVector (v : Vertex) : Fin 3 → ℤ := ![v.x, v.y, v.z]

private lemma toVector_add (u v : Vertex) : toVector (u.add v) = toVector u + toVector v := by
  funext i; fin_cases i <;> simp [toVector, Vertex.add]

private lemma toVector_child (f : Face) (d : Digit) :
    (fun i => toVector (OctantAddressAction.child f d i)) = child (fun i => toVector (f i)) d := by
  cases d with
  | none =>
    funext i
    simp only [OctantAddressAction.child, child, toVector_add, Fin.sum_univ_three]
    fin_cases i <;> simp <;> abel
  | some j =>
    funext i
    by_cases h : i = j
    · simp [OctantAddressAction.child, child, h]
    · simp [OctantAddressAction.child, child, h, toVector_add, add_comm]

private lemma toVector_leaf (f : Face) {L : ℕ} (w : Fin L → Digit) :
    (fun i => toVector (leaf f w i)) = face (fun i => toVector (f i)) (List.ofFn w) := by
  induction L generalizing f with
  | zero => simp [leaf]
  | succ L ih => rw [leaf, ih, List.ofFn_succ, face_cons, toVector_child]

private lemma octantFace_eq_leaf {L : ℕ} (w : Fin L → Digit) :
    octantFace w = leaf ![root.a, root.b, root.c] w := rfl

/-- The labelled octant face at the address `w` has the vertices `face standardRoot w`. -/
private lemma toVector_octantFace {L : ℕ} (w : Fin L → Digit) (i : Fin 3) :
    toVector (octantFace w i) = face standardRoot (List.ofFn w) i := by
  have h : (fun i => toVector ((![root.a, root.b, root.c] : Face) i)) = standardRoot := by
    decide
  rw [octantFace_eq_leaf, ← h]
  exact congrFun (toVector_leaf _ w) i

private lemma form_toVector (v : Vertex) : form 0 (toVector v) (toVector v) = v.sqNorm := by
  simp [form, toVector, Vertex.sqNorm, Vertex.dot, Fin.sum_univ_three]

private lemma faceField_octantFace {L : ℕ} (w : Fin L → Digit) :
    faceField (asTriangle (octantFace w)) = edgeField 0 (List.ofFn w) := by
  simp only [edgeField, ← toVector_octantFace, form_toVector]
  change IntermediateField.adjoin ℚ {√((_ * _ : ℕ) : ℝ), √((_ * _ : ℕ) : ℝ),
    √((_ * _ : ℕ) : ℝ)} = _
  simp only [asTriangle, Nat.cast_mul, Int.cast_natCast]

private def relabel (L : ℕ) : (Fin L → Digit) ≃ (Fin L → Digit) :=
  Equiv.piCongrRight fun _ => (Equiv.addRight (2 : Fin 3)).optionCongr

private lemma child_rotate (f : Face) (d : Digit) :
    OctantAddressAction.child (rotateLabels f) d =
      rotateLabels (OctantAddressAction.child f (d.map (· + 2))) := by
  cases d with
  | none =>
    funext j
    simp only [OctantAddressAction.child, rotateLabels, Option.map_none]
    rw [add_right_comm j 1 2, add_assoc j 2 2]
  | some i =>
    funext j
    simp only [OctantAddressAction.child, rotateLabels, Option.map_some, add_left_inj]

private lemma leaf_rotate (f : Face) {L : ℕ} (w : Fin L → Digit) :
    leaf (rotateLabels f) w = rotateLabels (leaf f (relabel L w)) := by
  induction L generalizing f with
  | zero => rfl
  | succ L ih => rw [leaf, child_rotate, ih]; rfl

private lemma faceField_rotate (f : Face) :
    faceField (asTriangle (rotateLabels f)) = faceField (asTriangle f) := by
  unfold faceField
  congr 1
  simp only [asTriangle, rotateLabels, Fin.isValue, zero_add, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl]
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma leaf_consEquiv (f : Face) {L : ℕ} (p : Digit × (Fin L → Digit)) :
    leaf f (Fin.consEquiv (fun _ : Fin (L + 1) => Digit) p) =
      leaf (OctantAddressAction.child f p.1) p.2 := rfl

/-- Counting the listed faces by a property of their radical field agrees with counting
addresses. -/
private lemma countP_faces (P : IntermediateField ℚ ℝ → Bool) (n : ℕ) (f : Face) :
    (faces n (asTriangle f)).countP (fun t => P (faceField t)) =
      ∑ w : Fin n → Digit, (P (faceField (asTriangle (leaf f w)))).toNat := by
  induction n generalizing f with
  | zero => cases h : P (faceField (asTriangle f)) <;> simp [faces, leaf, h]
  | succ n ih =>
    rw [faces_succ_first, chart_split,
      ← (Fin.consEquiv fun _ : Fin (n + 1) => Digit).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_option, Fin.sum_univ_three]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.countP_append, ih,
      leaf_consEquiv, leaf_rotate, faceField_rotate]
    rw [(relabel n).sum_comp fun w =>
      (P (faceField (asTriangle (leaf (OctantAddressAction.child f none) w)))).toNat]
    omega

/-- **Radical degrees of the octant faces.** The radical field of the labelled octant face at the
address `w` of length `m` has degree `2 ^ min 2 r`, where `r` is the number of different corner
labels in `w`. Among the `4 ^ m` listed faces at depth `m` there are `1`, `3 (2^m - 1)` and
`(2^m - 1)(2^m - 2)` faces whose radical field has degree `1`, `2` and `4`. -/
theorem octant_radical_degrees (m : ℕ) :
    (∀ w : Fin m → Digit, Module.finrank ℚ (faceField (asTriangle (octantFace w))) =
      2 ^ min 2 (List.ofFn w).reduceOption.toFinset.card) ∧
    ([1, 2, 4].map fun d =>
      ((faces m root).filter fun t => Module.finrank ℚ (faceField t) == d).length) =
        [1, 3 * (2 ^ m - 1), (2 ^ m - 1) * (2 ^ m - 2)] := by
  refine ⟨fun w => by rw [faceField_octantFace, finrank_edgeField], ?_⟩
  have h (d : ℕ) : ((faces m root).filter fun t => Module.finrank ℚ (faceField t) == d).length =
      Nat.card {w : Fin m → Option (Fin 3) //
        Module.finrank ℚ (edgeField 0 (List.ofFn w)) = d} := by
    classical
    rw [← List.countP_eq_length_filter,
      show root = asTriangle ![root.a, root.b, root.c] from rfl,
      countP_faces (fun F => Module.finrank ℚ F == d), Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← octantFace_eq_leaf, faceField_octantFace]
    by_cases hd : Module.finrank ℚ (edgeField 0 (List.ofFn w)) = d <;> simp [hd]
  obtain ⟨h1, h2, h4⟩ := degree_census 0 m
  simp only [List.map_cons, List.map_nil, h, h1, h2, h4]

end D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.OctantDegreeCensus
