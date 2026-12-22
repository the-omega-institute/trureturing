/- GID: D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation
   generality: I
   mirror-B: D5/B/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation.claim; result=D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation.result; claim=D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation.claim
   digest: Refute quadratic containment for a strict mixed midpoint locus in real three-space. -/

import D5.S3.Geometry.Metric.SmarandacheSphereInclusionRefutation

/-! The fixed-anchor mixed midpoint case of Smarandache Open Problem 9.3,
arXiv:1003.2153v4, PDF page 11. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Geometry.SmarandacheMixedMidpointRefutation

open SmarandacheSphereInclusionRefutation (Point3 distSq linePoint divisionPoint)

/-- Midpoints from one line through the common anchor `(0, 0, 0)`, using a
second point on the unit sphere centered at `(1, 0, 0)` and one on the ellipsoid. -/
def InLocus (p : Point3) : Prop :=
  ∃ (u a b : Point3) (s t : ℝ),
    a = linePoint (0, 0, 0) u s ∧ b = linePoint (0, 0, 0) u t ∧
    distSq a (1, 0, 0) = 1 ∧
    2 * b.1 ^ 2 + (b.2.1 - 3 / 2) ^ 2 + b.2.2 ^ 2 = 9 / 4 ∧
    a ≠ (0, 0, 0) ∧ b ≠ (0, 0, 0) ∧ a ≠ b ∧ p = divisionPoint a b 1

/-- Evaluation in the basis `1, x, y, z, x², y², z², xy, xz, yz`. -/
def evalQuadratic (c₀ cₓ cᵧ c_z cₓₓ cᵧᵧ c_zz cₓᵧ c_xz c_yz : ℝ) (p : Point3) : ℝ :=
  let (x, y, z) := p
  c₀ + cₓ * x + cᵧ * y + c_z * z + cₓₓ * x ^ 2 + cᵧᵧ * y ^ 2 + c_zz * z ^ 2 +
    cₓᵧ * (x * y) + c_xz * (x * z) + c_yz * (y * z)

/-- A nonzero real polynomial of degree at most two contains this locus in its zero set. -/
def claim : Prop :=
  ∃ c₀ cₓ cᵧ c_z cₓₓ cᵧᵧ c_zz cₓᵧ c_xz c_yz : ℝ,
    (∀ p : Point3, InLocus p → evalQuadratic c₀ cₓ cᵧ c_z cₓₓ cᵧᵧ c_zz cₓᵧ c_xz c_yz p = 0) ∧
    ¬ (c₀ = 0 ∧ cₓ = 0 ∧ cᵧ = 0 ∧ c_z = 0 ∧ cₓₓ = 0 ∧ cᵧᵧ = 0 ∧ c_zz = 0 ∧
      cₓᵧ = 0 ∧ c_xz = 0 ∧ c_yz = 0)

private def sphereParameter (x y z : ℝ) : ℝ := 2 * x / (x ^ 2 + y ^ 2 + z ^ 2)

private def ellipsoidParameter (x y z : ℝ) : ℝ := 3 * y / (2 * x ^ 2 + y ^ 2 + z ^ 2)

private def midpoint (x y z : ℝ) : Point3 :=
  divisionPoint (linePoint (0, 0, 0) (x, y, z) (sphereParameter x y z))
    (linePoint (0, 0, 0) (x, y, z) (ellipsoidParameter x y z)) 1

private theorem midpoint_mem (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : sphereParameter x y z ≠ ellipsoidParameter x y z) : InLocus (midpoint x y z) := by
  let s := sphereParameter x y z
  let t := ellipsoidParameter x y z
  have hx2 := sq_pos_of_ne_zero hx
  have hsDen : x ^ 2 + y ^ 2 + z ^ 2 ≠ 0 := by
    nlinarith only [hx2, sq_nonneg y, sq_nonneg z]
  have htDen : 2 * x ^ 2 + y ^ 2 + z ^ 2 ≠ 0 := by
    nlinarith only [hx2, sq_nonneg y, sq_nonneg z]
  have hsRoot : s * (x ^ 2 + y ^ 2 + z ^ 2) = 2 * x :=
    div_mul_cancel₀ _ hsDen
  have htRoot : t * (2 * x ^ 2 + y ^ 2 + z ^ 2) = 3 * y :=
    div_mul_cancel₀ _ htDen
  have hs : s ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hx) hsDen
  have ht : t ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hy) htDen
  refine ⟨(x, y, z), _, _, s, t, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [distSq, linePoint, sub_zero, zero_add]
    nlinarith only [congrArg (s * ·) hsRoot]
  · simp only [linePoint, sub_zero, zero_add]
    nlinarith only [congrArg (t * ·) htRoot]
  · intro h
    exact mul_ne_zero hs hx (by simpa [linePoint] using congrArg Prod.fst h)
  · intro h
    exact mul_ne_zero ht hx (by simpa [linePoint] using congrArg Prod.fst h)
  · intro h
    apply hne
    apply mul_right_cancel₀ hx
    simpa [linePoint] using congrArg Prod.fst h

/-- Ten strict secants force all ten coefficients of any vanishing quadratic to be zero. -/
theorem result : ¬ claim := by
  rintro ⟨c₀, cₓ, cᵧ, c_z, cₓₓ, cᵧᵧ, c_zz, cₓᵧ, c_xz, c_yz, h, hnonzero⟩
  have row (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
      (hne : sphereParameter x y z ≠ ellipsoidParameter x y z) :=
    h _ (midpoint_mem x y z hx hy hne)
  have h₀ := row 1 (-1) 0 (by norm_num) (by norm_num)
    (by norm_num [sphereParameter, ellipsoidParameter])
  have h₁ := row 1 (-2) 0 (by norm_num) (by norm_num)
    (by norm_num [sphereParameter, ellipsoidParameter])
  have h₂ := row 1 (-1) (-1) (by norm_num) (by norm_num)
    (by norm_num [sphereParameter, ellipsoidParameter])
  have h₃ := row 1 (-1) 1 (by norm_num) (by norm_num)
    (by norm_num [sphereParameter, ellipsoidParameter])
  have h₄ := row 1 1 (-1) (by norm_num) (by norm_num)
    (by norm_num [sphereParameter, ellipsoidParameter])
  have h₅ := row 1 1 1 (by norm_num) (by norm_num)
    (by norm_num [sphereParameter, ellipsoidParameter])
  have h₆ := row 1 2 0 (by norm_num) (by norm_num)
    (by norm_num [sphereParameter, ellipsoidParameter])
  have h₇ := row 2 (-1) 0 (by norm_num) (by norm_num)
    (by norm_num [sphereParameter, ellipsoidParameter])
  have h₈ := row 2 1 0 (by norm_num) (by norm_num)
    (by norm_num [sphereParameter, ellipsoidParameter])
  have h₉ := row 1 (-2) (-1) (by norm_num) (by norm_num)
    (by norm_num [sphereParameter, ellipsoidParameter])
  norm_num [evalQuadratic, midpoint, linePoint, divisionPoint, sphereParameter, ellipsoidParameter]
    at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  apply hnonzero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]

end D5.S3.Geometry.SmarandacheMixedMidpointRefutation
