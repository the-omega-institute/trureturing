/- GID: D5/S3/Geometry/UnitQuaternions/OctantRestart/Coordinates
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The marked edge-sum corner gives projective coordinates and maps caps to caps. -/

import D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The marked edge-sum corner gives projective coordinates and maps caps to caps.

The author derives the area and restart laws in the research comment associated with
formalization request #1598.
-/

open Set

namespace D5.S3.Geometry.UnitQuaternions.OctantRestart

noncomputable def cornerCoordinates (n : ℕ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / (1 + n*(z.1 + z.2)), z.2 / (1 + n*(z.1 + z.2)))

def planarCap (a : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ a}

theorem cornerCoordinates_image_cap (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    cornerCoordinates n '' planarCap a = planarCap (a / (1 + n*a)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have haDenom : 0 < 1 + (n : ℝ)*a := by positivity
  ext z
  constructor
  · rintro ⟨q, ⟨h₁, h₂, hs⟩, rfl⟩
    have hqDenom : 0 < 1 + (n : ℝ)*(q.1+q.2) := by positivity
    refine ⟨div_nonneg h₁ hqDenom.le, div_nonneg h₂ hqDenom.le, ?_⟩
    change q.1/(1+n*(q.1+q.2)) + q.2/(1+n*(q.1+q.2)) ≤ a/(1+n*a)
    rw [← add_div, div_le_div_iff₀ hqDenom haDenom]
    nlinarith only [hs]
  · rintro ⟨h₁, h₂, hs⟩
    have hsum : (z.1+z.2)*(1+(n : ℝ)*a) ≤ a := (le_div_iff₀ haDenom).mp hs
    let d : ℝ := 1 - (n : ℝ)*(z.1+z.2)
    have hdBound : 1 / (1+(n : ℝ)*a) ≤ d := by
      apply (div_le_iff₀ haDenom).mpr
      dsimp [d]
      nlinarith only [mul_nonneg hn (sub_nonneg.mpr hsum)]
    have hd : 0 < d := (one_div_pos.mpr haDenom).trans_le hdBound
    let q : ℝ × ℝ := (z.1/d, z.2/d)
    have hq : q ∈ planarCap a := by
      refine ⟨div_nonneg h₁ hd.le, div_nonneg h₂ hd.le, ?_⟩
      change z.1/d + z.2/d ≤ a
      rw [← add_div, div_le_iff₀ hd]
      dsimp [d]
      nlinarith only [hsum]
    refine ⟨q, hq, ?_⟩
    have hdenom : 1+(n : ℝ)*(q.1+q.2) = d⁻¹ := by
      change 1+(n : ℝ)*(z.1/d+z.2/d) = d⁻¹
      field_simp [hd.ne']
      simp [d]
    unfold cornerCoordinates
    rw [hdenom]
    apply Prod.ext
    · change z.1/d/d⁻¹ = z.1
      field_simp
    · change z.2/d/d⁻¹ = z.2
      field_simp

open D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame

private def markedChild (t : Triangle) : Triangle := (split t).headD root

private def markedTriangle (n : ℕ) : Triangle := markedChild^[n] root

private theorem markedTriangle_columns (n : ℕ) :
    markedTriangle n = ⟨⟨1, 0, 0⟩, ⟨n, 1, 0⟩, ⟨n, 0, 1⟩⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change markedChild^[n+1] root = _
    rw [Function.iterate_succ_apply']
    change markedChild (markedTriangle n) = _
    rw [ih]
    simp [markedChild, split, centralChild, Vertex.add, Nat.add_comm]

private noncomputable def projectToRoot (t : Triangle) (z : ℝ × ℝ) : ℝ × ℝ :=
  let a : ℝ := 1 - z.1 - z.2
  let b : ℝ := z.1
  let c : ℝ := z.2
  let x := a * (t.a.x : ℝ) + b * (t.b.x : ℝ) + c * (t.c.x : ℝ)
  let y := a * (t.a.y : ℝ) + b * (t.b.y : ℝ) + c * (t.c.y : ℝ)
  let u := a * (t.a.z : ℝ) + b * (t.b.z : ℝ) + c * (t.c.z : ℝ)
  (y / (x+y+u), u / (x+y+u))

theorem marked_corner_projective_map (n : ℕ) (z : ℝ × ℝ) :
    projectToRoot (markedTriangle n) z = cornerCoordinates n z := by
  rw [markedTriangle_columns]
  have hD : 1 - z.1 - z.2 + z.1 * (n : ℝ) + z.2 * (n : ℝ) + z.1 + z.2 =
       1 + n * (z.1 + z.2) := by ring
  simp only [projectToRoot, cornerCoordinates, Nat.cast_zero, Nat.cast_one, mul_one, mul_zero,
    zero_add, add_zero, hD]

def centeredScale (a : ℝ) (c z : ℝ × ℝ) : ℝ × ℝ :=
  c + a • (z - c)

noncomputable abbrev restartBarycenter : ℝ × ℝ := (1/3, 1/3)

private def oppositeEdgeChild (t : Triangle) : Triangle :=
  let child := centralChild t
  ⟨child.b, child.c, child.a⟩

private theorem project_oppositeEdgeChild (t : Triangle) (z : ℝ × ℝ) :
    projectToRoot (oppositeEdgeChild t) z =
      projectToRoot t (centeredScale (-1/2) restartBarycenter z) := by
  let a : ℝ := 1 - z.1 - z.2
  let b := z.1
  let c := z.2
  have hs : a + b + c = 1 := by dsimp [a, b, c]; ring
  have h₂ : (centeredScale (-1/2) restartBarycenter z).1 = (a + c) / 2 := by
    change 1/3 + (-1/2) * (z.1 - 1/3) = (a + c) / 2
    dsimp [a, c]
    ring
  have h₃ : (centeredScale (-1/2) restartBarycenter z).2 = (a + b) / 2 := by
    change 1/3 + (-1/2) * (z.2 - 1/3) = (a + b) / 2
    dsimp [a, b]
    ring
  have h₁ : 1 - (a + c) / 2 - (a + b) / 2 = (b + c) / 2 := by linarith
  let mix (f : Vertex → ℕ) : ℝ :=
    a * (f t.b + f t.c : ℕ) + b * (f t.c + f t.a : ℕ) + c * (f t.a + f t.b : ℕ)
  have hmix (f : Vertex → ℕ) :
      (b + c) / 2 * (f t.a : ℝ) + (a + c) / 2 * (f t.b : ℝ) +
        (a + b) / 2 * (f t.c : ℝ) = (1/2) * mix f := by
    simp only [mix, Nat.cast_add]
    ring
  simp only [projectToRoot, h₂, h₃, h₁, oppositeEdgeChild, centralChild, Vertex.add]
  change (mix Vertex.y / (mix Vertex.x + mix Vertex.y + mix Vertex.z),
      mix Vertex.z / (mix Vertex.x + mix Vertex.y + mix Vertex.z)) = _
  rw [hmix Vertex.x, hmix Vertex.y, hmix Vertex.z]
  rw [← mul_add, ← mul_add]
  rw [mul_div_mul_left _ _ (by norm_num : (1/2 : ℝ) ≠ 0),
    mul_div_mul_left _ _ (by norm_num : (1/2 : ℝ) ≠ 0)]

-- The source labels each child column by the vertex opposite its edge.
noncomputable def oppositeEdgeCentralProjective (n : ℕ) : ℝ × ℝ → ℝ × ℝ :=
  projectToRoot (oppositeEdgeChild^[n] root)

theorem central_projective_map (n : ℕ) :
    oppositeEdgeCentralProjective n = centeredScale ((-1/2)^n) restartBarycenter := by
  funext z
  unfold oppositeEdgeCentralProjective
  induction n generalizing z with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, centeredScale, one_smul, add_sub_cancel]
    have hD : 1 - z.1 - z.2 + z.1 + z.2 = 1 := by ring
    simp [projectToRoot, root, hD]
  | succ n ih =>
    rw [Function.iterate_succ_apply', project_oppositeEdgeChild, ih, pow_succ']
    simp [centeredScale, smul_smul, mul_comm]

end D5.S3.Geometry.UnitQuaternions.OctantRestart
