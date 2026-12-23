/- GID: D5/S3/Geometry/Polygons/Roldan/TripleIncidenceChecker
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/Roldan/InteriorTriple.classify_of_interiorTriple; instance=D5/S3/Geometry/Polygons/Roldan/TripleIncidenceChecker.triple_incidence_accepted
   digest: Finite classification of the six triangles incident to a lattice vertex. -/

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation

/-! Finite classification of the six triangles incident to a lattice vertex. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.TripleIncidence

/-- The six rays in counterclockwise order, beginning with the positive
    x direction. Ray j is between triangles j-1 and j. -/
def rayAxis : Fin 6 → Fin 3 := ![1, 0, 2, 1, 0, 2]

def previous : Fin 6 → Fin 6 := ![5,0,1,2,3,4]

/-- Side of each of the three lines, indexed by triangle and by coordinate. -/
def triangleSide (j : Fin 6) (a : Fin 3) : Bool :=
  (![![true,true,true], ![false,true,true], ![false,true,false],
     ![false,false,false], ![true,false,false], ![true,false,true]] : Fin 6 → Fin 3 → Bool) j a

/-- A ray with different colors on its two sides supplies a separating half-plane. -/
def supports (f : Fin 6 → Fin 3) (i a : Fin 3) (upper : Bool) : Prop :=
  ∃ j : Fin 6, rayAxis j = a ∧ f j ≠ f (previous j) ∧
    ((f j = i ∧ triangleSide j a = upper) ∨
     (f (previous j) = i ∧ triangleSide (previous j) a = upper))

instance (f : Fin 6 → Fin 3) (i a : Fin 3) (upper : Bool) :
    Decidable (supports f i a upper) := by unfold supports; infer_instance

/-- Every triangle of either color must respect the same separating half-plane. -/
def compatible (f : Fin 6 → Fin 3) : Prop :=
  ∀ j t : Fin 6, f j ≠ f (previous j) →
    (f t = f j → triangleSide t (rayAxis j) = triangleSide j (rayAxis j)) ∧
    (f t = f (previous j) →
      triangleSide t (rayAxis j) = triangleSide (previous j) (rayAxis j))

instance (f : Fin 6 → Fin 3) : Decidable (compatible f) := by
  unfold compatible
  infer_instance

private def occurrences (f : Fin 6 → Fin 3) (i : Fin 3) : ℕ :=
  (Finset.univ.filter fun j : Fin 6 => f j = i).card

/-- A color occupies a cyclic interval of the incident triangles. -/
def consecutive (f : Fin 6 → Fin 3) (i : Fin 3) : Prop :=
  ∃ start : Fin 6, ∀ j : Fin 6, f j = i ↔ (j - start).val < occurrences f i

instance (f : Fin 6 → Fin 3) (i : Fin 3) : Decidable (consecutive f i) := by
  unfold consecutive
  infer_instance

def chord (f : Fin 6 → Fin 3) : Prop :=
  ∃ (i a : Fin 3) (upper : Bool), occurrences f i = 3 ∧ supports f i a upper ∧
    ∀ k : Fin 3, k ≠ i → supports f k a (!upper)

instance (f : Fin 6 → Fin 3) : Decidable (chord f) := by unfold chord; infer_instance

private def yCones (f : Fin 6 → Fin 3) : Prop :=
  ∃ (i j k : Fin 3) (opposite : Bool), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    (supports f i 1 (!opposite) ∧ supports f i 2 (!opposite)) ∧
    (supports f j 0 opposite ∧ supports f j 2 opposite) ∧
    (supports f k 0 (!opposite) ∧ supports f k 1 opposite)

instance (f : Fin 6 → Fin 3) : Decidable (yCones f) := by unfold yCones; infer_instance

private def sizesThreeTwoOne (f : Fin 6 → Fin 3) : Prop :=
  (∃ i, occurrences f i = 3) ∧ (∃ i, occurrences f i = 2) ∧ (∃ i, occurrences f i = 1)

instance (f : Fin 6 → Fin 3) : Decidable (sizesThreeTwoOne f) := by
  unfold sizesThreeTwoOne
  infer_instance

private def sizesTwoTwoTwo (f : Fin 6 → Fin 3) : Prop :=
  ∀ i, occurrences f i = 2

instance (f : Fin 6 → Fin 3) : Decidable (sizesTwoTwoTwo f) := by
  unfold sizesTwoTwoTwo
  infer_instance

/-- Every surjective compatible colouring consists of consecutive colour blocks
with a straight chord or three Y sectors. -/
private def IncidenceClassification : Prop :=
    ∀ f : Fin 6 → Fin 3, (∀ i : Fin 3, ∃ j : Fin 6, f j = i) → compatible f →
      (∀ i : Fin 3, consecutive f i) ∧
        ((sizesThreeTwoOne f ∧ chord f) ∨ (sizesTwoTwoTwo f ∧ yCones f))

private instance : Decidable IncidenceClassification := by
  unfold IncidenceClassification
  infer_instance

/-- The input to this check is the full finite type of 729 colourings. -/
private def checkTripleIncidence : Bool := decide IncidenceClassification

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- Acceptance of the six-triangle incidence classification by kernel reduction. -/
theorem triple_incidence_accepted : checkTripleIncidence = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- Reflect acceptance into the classification consumed by the geometric proof. -/
theorem chord_or_y (h : checkTripleIncidence = true) :
    ∀ f : Fin 6 → Fin 3, (∀ i : Fin 3, ∃ j : Fin 6, f j = i) → compatible f →
      (∀ i : Fin 3, consecutive f i) ∧
        ((sizesThreeTwoOne f ∧ chord f) ∨ (sizesTwoTwoTwo f ∧ yCones f)) := by
  change IncidenceClassification
  unfold checkTripleIncidence at h
  exact of_decide_eq_true h

end D5.S3.Geometry.Polygons.Roldan.TripleIncidence
