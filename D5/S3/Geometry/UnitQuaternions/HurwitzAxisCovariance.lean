/- GID: D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two independently retained native Hurwitz continuations remove all blind axes of the squared bilinear readout. -/

import D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment

noncomputable section

namespace D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance

open HurwitzEndpointMoment
open scoped Quaternion
open Finset

abbrev Axis := Fin 3 → ℝ

/-- Rotate an imaginary three-vector by conjugation with the actual native address. -/
def rotate (a : Address) (v : Axis) : Axis :=
  let p : ℍ[ℝ] := ⟨0,v 0,v 1,v 2⟩
  let z := unit a * p * star (unit a)
  ![z.imI,z.imJ,z.imK]

/-- The exact uniform average over the three independent sign bits. -/
def avg (f : Address → ℝ) : ℝ :=
  (∑ i : Bool, ∑ j : Bool, ∑ k : Bool, f (i,j,k)) / 8

/-- The covariance transfer of one address on diagonal entries. -/
def transfer (w : Axis) (i : Fin 3) : ℝ := ((∑ j, w j) - w i)/2

/-- Uniform expectation of an observable after n independent addresses. -/
def iterate (n : ℕ) (f : Axis → ℝ) (v : Axis) : ℝ :=
  Nat.rec (motive := fun _ => Axis → ℝ) f (fun _ prev x => avg (fun a => prev (rotate a x))) n v

private theorem avg_sum {ι : Type} [Fintype ι] (f : ι → Address → ℝ) :
    avg (fun a => ∑ i, f i a) = ∑ i, avg (f i) := by
  unfold avg
  simp only [Fintype.sum_bool]
  simp only [← Finset.sum_div, ← Finset.sum_add_distrib]

/-- A scalar coefficient can be taken outside the uniform native address average. -/
theorem avg_scale (r : ℝ) (f : Address → ℝ) :
    avg (fun a => r * f a) = r * avg f := by
  simp [avg]
  ring

/-- A constant address observation equals its uniform native average. -/
theorem avg_const (r : ℝ) : avg (fun _ => r) = r := by
  simp [avg]
  ring

private theorem one (v : Axis) (i j : Fin 3) :
    avg (fun a => rotate a v i * rotate a v j) =
      if i=j then transfer (fun k => v k^2) i else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [avg,rotate,unit,sign,transfer,Fin.sum_univ_three] <;> ring

private theorem square (v : Axis) (i : Fin 3) :
    avg (fun a => (rotate a v i)^2) = transfer (fun k => v k^2) i := by
  simpa [pow_two] using one v i i

private theorem avg_transfer (v : Axis) (i : Fin 3) :
    avg (fun a => transfer (fun k => (rotate a v k)^2) i) =
      ((∑ k, v k^2) + v i^2)/4 := by
  have affine (f g : Address → ℝ) :
      avg (fun a => (f a - g a)/2) = (avg f - avg g)/2 := by
    simp [avg]
    ring
  simp only [transfer, affine, avg_sum, square]
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- One independent address gives the complement average and two give
one quarter of the total square plus the selected coordinate square.
Both expectations cancel every cross-coordinate term. -/
theorem coordinate_moments (v : Axis) (i j : Fin 3) :
    iterate 1 (fun x => x i*x j) v = (if i=j then transfer (fun k => v k^2) i else 0) ∧
    iterate 2 (fun x => x i*x j) v =
      (if i=j then ((∑ k, v k^2)+v i^2)/4 else 0) := by
  refine ⟨one v i j,?_⟩
  change avg (fun a => avg (fun b => rotate b (rotate a v) i * rotate b (rotate a v) j)) = _
  simp only [one]
  by_cases h : i=j
  · simpa [h] using avg_transfer v j
  · simp [h,avg_const]

/-- The squared-coordinate expectation after two addresses. -/
def weight (v : Axis) (i : Fin 3) : ℝ := ((∑ k, v k ^ 2) + v i ^ 2)/4

private theorem iter_sum {ι : Type} [Fintype ι] (n : ℕ) (f : ι → Axis → ℝ) (v : Axis) :
    iterate n (fun x => ∑ i, f i x) v = ∑ i, iterate n (f i) v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    change avg (fun a => iterate n (fun x => ∑ i, f i x) (rotate a v)) = _
    simp only [ih, avg_sum]
    rfl

private theorem iter_scale (n : ℕ) (r : ℝ) (f : Axis → ℝ) (v : Axis) :
    iterate n (fun x => r * f x) v = r * iterate n f v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    change avg (fun a => iterate n (fun x => r * f x) (rotate a v)) = _
    simp only [ih, avg_scale]
    rfl

private theorem dot_square (c v : Axis) :
    iterate 2 (fun x => (∑ i, c i*x i)^2) v = ∑ i, weight v i * (c i)^2 := by
  have expand (x : Axis) : (∑ i, c i*x i)^2 = ∑ i, ∑ j, (c i*c j)*(x i*x j) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [expand, iter_sum, iter_scale, (coordinate_moments _ _ _).2]
  simp [mul_ite, weight, sq, mul_comm]

/-- A real three-by-three matrix read on the left and right axes. -/
def reading (D : Fin 3 → Fin 3 → ℝ) (x y : Axis) : ℝ :=
  ∑ j, (∑ i, D i j * x i)*y j

/-- Mean squared readout with two independent trigrams on each side. -/
def observed (D : Fin 3 → Fin 3 → ℝ) (v w : Axis) : ℝ :=
  iterate 2 (fun x => iterate 2 (fun y => (reading D x y)^2) w) v

private theorem observed_eq (D : Fin 3 → Fin 3 → ℝ) (v w : Axis) :
    observed D v w = ∑ j, ∑ i, (weight v i*weight w j)*(D i j)^2 := by
  unfold observed reading
  simp only [dot_square, iter_sum, iter_scale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Two steps give an exact diagonal quadratic readout. The uniform constant 1/16
for unit axes is attained by a rank-one matrix supported off both initial axes. -/
theorem two_step_readout (D : Fin 3 → Fin 3 → ℝ) (v w : Axis) :
    observed D v w = ∑ j, ∑ i, (weight v i*weight w j)*(D i j)^2 ∧
    ((∑ k, v k^2)*(∑ k, w k^2)/16)*(∑ j, ∑ i, (D i j)^2) ≤ observed D v w ∧
    (∃ (B : Fin 3 → Fin 3 → ℝ) (x y : Axis), (∑ k, x k^2)=1 ∧ (∑ k, y k^2)=1 ∧
      (∑ j, ∑ i, (B i j)^2)=1 ∧ observed B x y=1/16) := by
  refine ⟨observed_eq _ _ _,?_,?_⟩
  · rw [observed_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hv : 0 ≤ ∑ k, v k^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hw : 0 ≤ ∑ k, w k^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    unfold weight
    nlinarith only [mul_nonneg hv (sq_nonneg (w j)),mul_nonneg (sq_nonneg (v i)) hw,
      mul_nonneg (sq_nonneg (v i)) (sq_nonneg (w j))]
  · refine ⟨fun i j => if i=1 ∧ j=1 then 1 else 0, ![1,0,0], ![1,0,0], ?_⟩
    norm_num [observed_eq, weight, Fin.sum_univ_three]
    decide

end D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance
