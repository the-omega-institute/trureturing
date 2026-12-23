/- GID: D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation
   generality: I
   mirror-B: D5/B/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.claim; result=D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.result; claim=D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation.claim
   digest: Refute the literal distinct-other-intersections reading of Smarandache Open Problem 9.2. -/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The sphere-surface inclusion of arXiv:1003.2153v4, PDF page 11,
Open Problem 9.2, with distinct other intersections. -/

noncomputable section

namespace D5.S3.Geometry.SmarandacheSphereInclusionRefutation

/-- Cartesian coordinates in Euclidean three-space. -/
abbrev Point3 := ℝ × ℝ × ℝ

/-- Squared Euclidean distance. -/
def distSq (p q : Point3) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2

/-- Parametrize the line through distinct points a and x. -/
def linePoint (a x : Point3) (t : ℝ) : Point3 :=
  (a.1 + t * (x.1 - a.1), a.2.1 + t * (x.2.1 - a.2.1),
    a.2.2 + t * (x.2.2 - a.2.2))

/-- Internal division in the length ratio k > 0. -/
def divisionPoint (p q : Point3) (k : ℝ) : Point3 :=
  ((p.1 + k * q.1) / (1 + k), (p.2.1 + k * q.2.1) / (1 + k),
    (p.2.2 + k * q.2.2) / (1 + k))

/-- Membership in both sphere surfaces, with squared radii R₁ and R₂. -/
def onCommon (o₁ o₂ : Point3) (R₁ R₂ : ℝ) (a : Point3) : Prop :=
  distSq a o₁ = R₁ ∧ distSq a o₂ = R₂

/-- The inclusion of the proposed sphere surface outside the common circle.
Two distinct common points, distinct centers and positive squared radii
specify a nondegenerate intersection circle. -/
def claim : Prop :=
  ∀ (o₁ o₂ : Point3) (R₁ R₂ k : ℝ),
    o₁ ≠ o₂ → 0 < R₁ → 0 < R₂ → 0 < k →
    (∃ a b : Point3, onCommon o₁ o₂ R₁ R₂ a ∧ onCommon o₁ o₂ R₁ R₂ b ∧ a ≠ b) →
    ∀ a₀ : Point3, onCommon o₁ o₂ R₁ R₂ a₀ →
    ∀ x : Point3,
      distSq x (divisionPoint o₁ o₂ k) = distSq a₀ (divisionPoint o₁ o₂ k) →
      ¬ onCommon o₁ o₂ R₁ R₂ x →
      ∃ (a m₁ m₂ : Point3) (t₁ t₂ : ℝ),
        onCommon o₁ o₂ R₁ R₂ a ∧
        m₁ = linePoint a x t₁ ∧ m₂ = linePoint a x t₂ ∧
        distSq m₁ o₁ = R₁ ∧ distSq m₂ o₂ = R₂ ∧
        m₁ ≠ a ∧ m₂ ≠ a ∧ m₁ ≠ m₂ ∧
        x = divisionPoint m₁ m₂ k

/-- Equal squared radii 2 give a candidate point at which every line from
the common circle touches the first sphere solely at its common point. -/
theorem result : ¬ claim := by
  intro h
  let o₁ : Point3 := (0, 0, 0)
  let o₂ : Point3 := (2, 0, 0)
  let a₀ : Point3 := (1, 1, 0)
  let b : Point3 := (1, 0, 1)
  let x : Point3 := (2, 0, 0)
  have ho : o₁ ≠ o₂ := by
    norm_num [o₁, o₂]
  have ha₀ : onCommon o₁ o₂ 2 2 a₀ := by
    norm_num [onCommon, distSq, o₁, o₂, a₀]
  have hb : onCommon o₁ o₂ 2 2 b := by
    norm_num [onCommon, distSq, o₁, o₂, b]
  have hab : a₀ ≠ b := by
    norm_num [a₀, b]
  have hxSphere : distSq x (divisionPoint o₁ o₂ 1)
      = distSq a₀ (divisionPoint o₁ o₂ 1) := by
    norm_num [distSq, divisionPoint, x, a₀, o₁, o₂]
  have hxOutside : ¬ onCommon o₁ o₂ 2 2 x := by
    norm_num [onCommon, distSq, o₁, o₂, x]
  obtain ⟨a, m₁, m₂, t₁, t₂, hca, hm₁, hm₂, hmSphere₁, hmSphere₂,
      hne₁, hne₂, hne₁₂, hdiv⟩ :=
    h o₁ o₂ 2 2 1 ho (by norm_num) (by norm_num) (by norm_num)
      ⟨a₀, b, ha₀, hb, hab⟩ a₀ ha₀ x hxSphere hxOutside
  have ha₁ : distSq a o₁ = 2 := hca.1
  have ha₂ : distSq a o₂ = 2 := hca.2
  simp [distSq, o₁, o₂] at ha₁ ha₂
  have hax : a.1 = 1 := by nlinarith
  have hayz : a.2.1 ^ 2 + a.2.2 ^ 2 = 1 := by nlinarith
  have hdist : distSq (linePoint a x t₁) o₁ = 2 + 2 * t₁ ^ 2 := by
    calc
      _ = (1 + t₁) ^ 2 + (1 - t₁) ^ 2 * (a.2.1 ^ 2 + a.2.2 ^ 2) := by
        simp [distSq, linePoint, o₁, x, hax]
        ring
      _ = _ := by rw [hayz]; ring
  rw [hm₁, hdist] at hmSphere₁
  have ht₁ : t₁ = 0 := by nlinarith [sq_nonneg t₁]
  apply hne₁
  simpa [linePoint, ht₁] using hm₁

end D5.S3.Geometry.SmarandacheSphereInclusionRefutation
