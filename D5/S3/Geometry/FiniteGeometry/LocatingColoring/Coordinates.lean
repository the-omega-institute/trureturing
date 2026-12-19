/- GID: D5/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/LocatingColoring/Coordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The coordinate incidence graph and its two locating coloring bounds. -/

module

public import D5.S3.Geometry.FiniteGeometry.LocatingColoring.Incidence
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # The projective-plane graph in the coordinates of Araujo-Pardo et al. -/

public section

set_option autoImplicit false

namespace D5.S3.Geometry.FiniteGeometry.LocatingColoring

open D5.S3.Geometry.FiniteGeometry.ProjectivePlaneIncidence
open Configuration Configuration.ProjectivePlane SimpleGraph Projectivization
open scoped LinearAlgebra.Projectivization

/-- A pair of affine coordinates, an index at infinity, or the infinity symbol itself.
The same label type indexes the lines by slope and intercept, vertical coordinate,
and the line at infinity. The graph takes the disjoint sum of the two copies. -/
abbrev CoordinateLabel (K : Type*) := (K × K) ⊕ Option K

variable {K : Type*} [Field K]

/-- The incidences of the source's affine and infinite point and line labels. -/
def coordinateIncidence : CoordinateLabel K → CoordinateLabel K → Prop
  | .inl (x, y), .inl (m, b) => y = m * x + b
  | .inl (x, _), .inr (some i) => x = i
  | .inl _, .inr none => False
  | .inr (some i), .inl (m, _) => i = m
  | .inr (some _), .inr (some _) => False
  | .inr (some _), .inr none => True
  | .inr none, .inl _ => False
  | .inr none, .inr _ => True

/-- The graph described in §4 of Araujo-Pardo et al. with its literal incidences. -/
def coordinateGraph (K : Type*) [Field K] :
    SimpleGraph (CoordinateLabel K ⊕ CoordinateLabel K) :=
  letI : Membership (CoordinateLabel K) (CoordinateLabel K) := ⟨Function.swap coordinateIncidence⟩
  incidenceGraph _ _

private def pointVector : CoordinateLabel K → Fin 3 → K
  | .inl (x, y) => ![x, y, 1]
  | .inr (some i) => ![1, i, 0]
  | .inr none => ![0, 1, 0]

private def lineVector : CoordinateLabel K → Fin 3 → K
  | .inl (m, b) => ![-m, 1, -b]
  | .inr (some i) => ![1, 0, -i]
  | .inr none => ![0, 0, 1]

private theorem pointVector_ne (x : CoordinateLabel K) : pointVector x ≠ 0 := by
  intro hx
  rcases x with ⟨x, y⟩ | (_ | i)
  · simpa [pointVector] using congrFun hx 2
  · simpa [pointVector] using congrFun hx 1
  · simpa [pointVector] using congrFun hx 0

private theorem lineVector_ne (x : CoordinateLabel K) : lineVector x ≠ 0 := by
  intro hx
  rcases x with ⟨x, y⟩ | (_ | i)
  · simpa [lineVector] using congrFun hx 1
  · simpa [lineVector] using congrFun hx 2
  · simpa [lineVector] using congrFun hx 0

private def pointRay (x : CoordinateLabel K) : ℙ K (Fin 3 → K) :=
  mk K (pointVector x) (pointVector_ne x)

private def lineRay (x : CoordinateLabel K) : ℙ K (Fin 3 → K) :=
  mk K (lineVector x) (lineVector_ne x)

private theorem pointRay_injective : Function.Injective (pointRay (K := K)) := by
  intro x y h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff K _ _ (pointVector_ne x) (pointVector_ne y)).mp h
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  have h2 := congrFun ha 2
  rcases x with ⟨u, v⟩ | (_ | i) <;> rcases y with ⟨s, t⟩ | (_ | j) <;>
    simp_all [pointVector, Units.smul_def, smul_eq_mul, Units.ne_zero]

private theorem lineRay_injective : Function.Injective (lineRay (K := K)) := by
  intro x y h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff K _ _ (lineVector_ne x) (lineVector_ne y)).mp h
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  have h2 := congrFun ha 2
  rcases x with ⟨u, v⟩ | (_ | i) <;> rcases y with ⟨s, t⟩ | (_ | j) <;>
    simp_all [lineVector, Units.smul_def, smul_eq_mul, Units.ne_zero]

private theorem card_rays [Fintype K] [Fintype (ℙ K (Fin 3 → K))] :
    Fintype.card (ℙ K (Fin 3 → K)) = Fintype.card (CoordinateLabel K) := by
  rw [← Nat.card_eq_fintype_card (α := ℙ K (Fin 3 → K)),
    Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp)]
  simp [Finset.sum_range_succ, pow_two]
  omega

private noncomputable def labelEquiv [Fintype K] (f : CoordinateLabel K → ℙ K (Fin 3 → K))
    (hf : Function.Injective f) : CoordinateLabel K ≃ ℙ K (Fin 3 → K) := by
  classical
  let := Fintype.ofFinite (ℙ K (Fin 3 → K))
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, card_rays.symm⟩)

private theorem coordinate_iff_mem (x l : CoordinateLabel K) :
    coordinateIncidence x l ↔ pointRay x ∈ lineRay l := by
  rw [Configuration.ofField.mem_iff, pointRay, lineRay, orthogonal_mk]
  rcases x with ⟨x, y⟩ | (_ | i) <;> rcases l with ⟨m, b⟩ | (_ | j) <;>
    simp [coordinateIncidence, pointVector, lineVector, dotProduct, Fin.sum_univ_three] <;>
    constructor <;> intro h <;> linear_combination h

/-- Homogeneous coordinates preserve and reflect every adjacency of the paper's graph. -/
noncomputable def coordinateGraphIso (K : Type*) [Field K] [Fintype K] :
    coordinateGraph K ≃g incidenceGraph (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) where
  toEquiv := Equiv.sumCongr (labelEquiv pointRay pointRay_injective)
    (labelEquiv lineRay lineRay_injective)
  map_rel_iff' := by
    rintro (x | l) (y | m)
    · rfl
    · exact (coordinate_iff_mem x m).symm
    · exact (coordinate_iff_mem y l).symm
    · rfl

private theorem ofField_order [Fintype K] [DecidableEq K] :
    order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) = Fintype.card K := by
  classical
  let := Fintype.ofFinite (ℙ K (Fin 3 → K))
  have h := (card_points (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))).symm.trans
    (card_rays (K := K))
  have h' : Fintype.card (CoordinateLabel K) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
    simp [pow_two, Nat.add_assoc]
  rw [h'] at h
  let q := order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))
  let n := Fintype.card K
  change q ^ 2 + q + 1 = n ^ 2 + n + 1 at h
  change q = n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hqn | hnq
  · have := Nat.pow_le_pow_left hqn.le 2
    omega
  · have := Nat.pow_le_pow_left hnq.le 2
    omega

/-- Both locating bounds for the graph on the point and line labels of the paper. -/
theorem exists_coordinate_locating_coloring (K : Type*) [Field K] [Fintype K]
    (hq : 33 ≤ Fintype.card K) :
    let q := Fintype.card K
    let h := Nat.clog 2 (q + 1)
    let A := Option (Fin (4 * h + 1) ⊕ Fin h)
    ∃ C : (coordinateGraph K).Coloring (A ⊕ A),
      Locating C ∧ NeighborLocating C ∧
      Nat.card C.colorClasses ≤ 2 * (5 * h + 2) ∧ 2 * (5 * h + 2) < 2 * q ∧
      (256 ≤ q → Nat.card C.colorClasses ≤ 2 * (2 + 16 * h) ∧
        2 * (2 + 16 * h) < 2 * q) := by
  classical
  dsimp only
  let R := ℙ K (Fin 3 → K)
  let := Fintype.ofFinite R
  have hord : order R R = Fintype.card K := ofField_order
  have bounds := exists_locating_coloring (P := R) (L := R) (by rwa [hord])
  dsimp only at bounds
  rw [hord] at bounds
  obtain ⟨C, _, hnl, _, hsmall, hregistered⟩ := bounds
  let e := coordinateGraphIso K
  let color := C.comap e.toHom
  have hprofile (v : CoordinateLabel K ⊕ CoordinateLabel K) :
      neighborColors color v = neighborColors C (e v) := by
    ext a
    change (∃ w, (coordinateGraph K).Adj v w ∧ C (e w) = a) ↔
      (∃ w, (incidenceGraph R R).Adj (e v) w ∧ C w = a)
    constructor
    · rintro ⟨w, hw, ha⟩
      exact ⟨e w, e.map_adj_iff.mpr hw, ha⟩
    · rintro ⟨w, hw, ha⟩
      obtain ⟨w, rfl⟩ := e.surjective w
      exact ⟨w, e.map_adj_iff.mp hw, ha⟩
  have hnl' : NeighborLocating color := by
    intro u v huv hc hprof
    exact hnl (e.injective.ne huv) hc ((hprofile u).symm.trans (hprof.trans (hprofile v)))
  have hconn : (coordinateGraph K).Connected :=
    e.connected_iff.mpr (incidence_connected (P := R) (L := R))
  have := color.colorClasses_finite
  let := Fintype.ofFinite color.colorClasses
  have hcard : Nat.card color.colorClasses ≤ 2 * (5 * Nat.clog 2 (Fintype.card K + 1) + 2) := by
    rw [Nat.card_eq_fintype_card]
    refine color.card_colorClasses_le.trans ?_
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega
  refine ⟨color, locating_of_neighborLocating hconn hnl', hnl', hcard, hsmall, fun hq' => ?_⟩
  refine ⟨hcard.trans (Nat.mul_le_mul_left 2 ?_), (hregistered hq').2⟩
  omega

end D5.S3.Geometry.FiniteGeometry.LocatingColoring
