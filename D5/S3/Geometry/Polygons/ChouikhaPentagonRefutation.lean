/- GID: D5/S3/Geometry/Polygons/ChouikhaPentagonRefutation
   generality: I
   mirror-B: D5/B/S3/Geometry/Polygons/ChouikhaPentagonRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Geometry/Polygons/ChouikhaPentagonRefutation.claim; result=D5/S3/Geometry/Polygons/ChouikhaPentagonRefutation.result; claim=D5/S3/Geometry/Polygons/ChouikhaPentagonRefutation.claim
   digest: A noncyclic strictly convex pentagon exceeds the regular pseudo-area ratio. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
An exact counterexample to the noncyclicity implication in Chouikha,
arXiv:2611.36157v1, §5, p. 16. The ratios use equations (1) and (2) on p. 2.
-/

namespace D5.S3.Geometry.Polygons.ChouikhaPentagonRefutation

open scoped BigOperators

abbrev Point := ℝ × ℝ
abbrev Polygon (n : ℕ) := Fin n → Point

def next {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

noncomputable def distanceSquared (p q : Point) : ℝ :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2

noncomputable def euclideanDistance (p q : Point) : ℝ :=
  Real.sqrt (distanceSquared p q)

noncomputable def determinant (p q : Point) : ℝ :=
  p.1 * q.2 - p.2 * q.1

noncomputable def edgeDet {n : ℕ} (v : Polygon n) (i j : Fin n) : ℝ :=
  determinant ((v (next i)).1 - (v i).1, (v (next i)).2 - (v i).2)
    ((v j).1 - (v i).1, (v j).2 - (v i).2)

/-- Every directed edge strictly supports the remaining vertices on its left. -/
def Counterclockwise {n : ℕ} (v : Polygon n) : Prop :=
  ∀ i j : Fin n, j ≠ i → j ≠ next i → 0 < edgeDet v i j

/-- Strict convexity in boundary order, allowing either orientation. -/
def StrictlyConvexBoundary {n : ℕ} (v : Polygon n) : Prop :=
  Function.Injective v ∧
    (Counterclockwise v ∨ ∀ i j : Fin n, j ≠ i → j ≠ next i → edgeDet v i j < 0)

def Cyclic {n : ℕ} (v : Polygon n) : Prop :=
  ∃ center : Point, ∃ radius : ℝ, ∀ i : Fin n, euclideanDistance (v i) center = radius

noncomputable def side {n : ℕ} (v : Polygon n) (i : Fin n) : ℝ :=
  euclideanDistance (v (next i)) (v i)

noncomputable def perimeter {n : ℕ} (v : Polygon n) : ℝ :=
  ∑ i : Fin n, side v i

noncomputable def area {n : ℕ} (v : Polygon n) : ℝ :=
  |∑ i : Fin n, determinant (v i) (v (next i))| / 2

noncomputable def pseudoAreaProduct {n : ℕ} (v : Polygon n) : ℝ :=
  ∏ i : Fin n, (1 - 2 * side v i / perimeter v)

noncomputable def pseudoArea {n : ℕ} (v : Polygon n) : ℝ :=
  (perimeter v)^2 / 4 * Real.sqrt (pseudoAreaProduct v)

noncomputable def ratio {n : ℕ} (v : Polygon n) : ℝ :=
  area v / pseudoArea v

noncomputable def regularReference (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * Real.tan (Real.pi / (n : ℝ)) *
    (1 - 2 / (n : ℝ)) ^ ((n : ℝ) / 2))

def claim : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ v : Polygon n,
    StrictlyConvexBoundary v → ¬ Cyclic v → ratio v ≤ regularReference n

private noncomputable def witness : Polygon 5 :=
  ![(-1, -1), (1, -1), (1, 1), (0, 17 / 12), (-1, 1)]

private theorem next5 (i : Fin 5) : next i = ![1, 2, 3, 4, 0] i := by
  fin_cases i <;> rfl

private noncomputable def edgeMinimum : Fin 5 → ℝ := ![4, 2, 5 / 6, 5 / 6, 2]

private theorem witness_edge_minima (i : Fin 5) :
    (∀ j : Fin 5, j ≠ i → j ≠ next i → edgeMinimum i ≤ edgeDet witness i j) ∧
    (∃ j : Fin 5, j ≠ i ∧ j ≠ next i ∧ edgeDet witness i j = edgeMinimum i) := by
  constructor
  · intro j hji hjnext
    fin_cases i <;> fin_cases j <;>
      norm_num [next5, edgeMinimum, edgeDet, determinant, witness] at *
  · let minimizingVertex : Fin 5 → Fin 5 := ![2, 3, 4, 2, 3]
    refine ⟨minimizingVertex i, ?_⟩
    fin_cases i <;>
      norm_num [minimizingVertex, next5, edgeMinimum, edgeDet, determinant, witness]

private theorem witness_counterclockwise : Counterclockwise witness := by
  intro i j hji hjnext
  have positive : 0 < edgeMinimum i := by
    fin_cases i <;> norm_num [edgeMinimum]
  exact positive.trans_le ((witness_edge_minima i).1 j hji hjnext)

private theorem witness_convex : StrictlyConvexBoundary witness := by
  refine ⟨?_, Or.inl witness_counterclockwise⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [witness, Prod.mk.injEq] at *

private theorem sq_euclideanDistance (p q : Point) :
    (euclideanDistance p q)^2 = distanceSquared p q := by
  unfold euclideanDistance
  exact Real.sq_sqrt (by unfold distanceSquared; positivity)

private theorem witness_noncyclic : ¬ Cyclic witness := by
  rintro ⟨⟨x, y⟩, r, hr⟩
  have squared (i : Fin 5) : distanceSquared (witness i) (x, y) = r^2 := by
    rw [← sq_euclideanDistance, hr i]
  have h0 := squared 0
  have h1 := squared 1
  have h2 := squared 2
  have h3 := squared 3
  norm_num [distanceSquared, witness] at h0 h1 h2 h3
  have hx : x = 0 := by nlinarith [h0, h1]
  have hy : y = 0 := by nlinarith [h1, h2]
  subst x
  subst y
  norm_num at h0 h3
  linarith

private theorem witness_sides (i : Fin 5) :
    side witness i = ![(2 : ℝ), 2, 13 / 12, 13 / 12, 2] i := by
  have hnonneg : 0 ≤ ![(2 : ℝ), 2, 13 / 12, 13 / 12, 2] i := by
    fin_cases i <;> norm_num
  unfold side euclideanDistance
  apply (Real.sqrt_eq_iff_eq_sq (by unfold distanceSquared; positivity) hnonneg).2
  fin_cases i <;> norm_num [distanceSquared, witness, next5]

private theorem witness_perimeter : perimeter witness = 49 / 6 := by
  rw [perimeter, Fin.sum_univ_five]
  norm_num [witness_sides]

private theorem witness_area : area witness = 53 / 12 := by
  rw [area, Fin.sum_univ_five]
  norm_num [next5, determinant, witness]

private theorem witness_pseudoAreaProduct :
    pseudoAreaProduct witness = (25 / 49)^3 * (36 / 49)^2 := by
  rw [pseudoAreaProduct, Fin.prod_univ_five, witness_perimeter]
  norm_num [witness_sides]

private theorem witness_pseudoArea : pseudoArea witness = 125 / 28 := by
  rw [pseudoArea, witness_perimeter, witness_pseudoAreaProduct]
  have root : Real.sqrt ((25 / 49)^3 * (36 / 49)^2) = 4500 / 16807 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    norm_num
  rw [root]
  norm_num

private theorem witness_ratio : ratio witness = 371 / 375 := by
  rw [ratio, witness_area, witness_pseudoArea]
  norm_num

private theorem tan_sq_pi_div_five : (Real.tan (Real.pi / 5))^2 = 5 - 2 * Real.sqrt 5 := by
  have hc : 0 < Real.cos (Real.pi / 5) := by
    rw [Real.cos_pi_div_five]
    positivity
  have hs : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Real.tan_eq_sin_div_cos, div_pow, div_eq_iff (pow_ne_zero 2 hc.ne')]
  rw [eq_sub_of_add_eq (Real.sin_sq_add_cos_sq (Real.pi / 5)), Real.cos_pi_div_five]
  apply sub_eq_zero.mp
  calc
    _ = (Real.sqrt 5 - 1) / 8 * ((Real.sqrt 5)^2 - 5) := by ring
    _ = 0 := by rw [hs, sub_self, mul_zero]

private theorem regularReference_five_pos : 0 < regularReference 5 := by
  have htan : 0 < Real.tan (Real.pi / 5) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  have hbase : (0 : ℝ) < 3 / 5 := by norm_num
  unfold regularReference
  norm_num only [Nat.cast_ofNat]
  exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num) htan) (Real.rpow_pos_of_pos hbase _))

private theorem regularReference_five_sq :
    (regularReference 5)^2 = 125 / (243 * (5 - 2 * Real.sqrt 5)) := by
  have hbase : (0 : ℝ) < 3 / 5 := by norm_num
  have hpow : (((3 / 5 : ℝ) ^ (5 / 2 : ℝ)) ^ 2) = (3 / 5 : ℝ)^5 := by
    rw [sq, ← Real.rpow_add hbase]
    convert Real.rpow_natCast (3 / 5 : ℝ) 5 using 2
    norm_num
  unfold regularReference
  norm_num only [Nat.cast_ofNat]
  rw [div_pow, one_pow, mul_pow, mul_pow, tan_sq_pi_div_five, hpow]
  rw [show (5 : ℝ)^2 * (5 - 2 * Real.sqrt 5) * (3 / 5)^5 =
    (243 * (5 - 2 * Real.sqrt 5)) / 125 by ring]
  rw [one_div_div]

private theorem sqrt_five_lt : Real.sqrt 5 < 161 / 72 := by
  have hs : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
  rw [hs]
  norm_num

private theorem witness_reference_lt_ratio : regularReference 5 < ratio witness := by
  rw [witness_ratio]
  apply (sq_lt_sq₀ regularReference_five_pos.le (by norm_num)).1
  rw [regularReference_five_sq]
  have hden : 0 < 243 * (5 - 2 * Real.sqrt 5) := by linarith [sqrt_five_lt]
  calc
    125 / (243 * (5 - 2 * Real.sqrt 5)) < 4500 / 4617 := by
      apply (div_lt_iff₀ hden).2
      linarith [sqrt_five_lt]
    _ < (371 / 375 : ℝ)^2 := by norm_num

theorem result : Not claim := by
  intro h
  exact (not_le_of_gt witness_reference_lt_ratio)
    (h 5 (by decide) witness witness_convex witness_noncyclic)

end D5.S3.Geometry.Polygons.ChouikhaPentagonRefutation
