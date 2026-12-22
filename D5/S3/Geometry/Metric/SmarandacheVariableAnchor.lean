/- GID: D5/S3/Geometry/Metric/SmarandacheVariableAnchor
   generality: G
   mirror-B: D5/B/S3/Geometry/Metric/SmarandacheVariableAnchor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict ellipsoid secant ratios and the tangent variation of their residual. -/

import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Strict secant division for affine quadratics. The fixed-anchor radial test
extends the planar test of the pinned two-ellipse solution to Smarandache 9.1:
https://github.com/Okidoki9903/unsolved-science/blob/b268ea8baa86d7f66a303208ee5396058ace6b5d/submissions/solutions/ARXM-30156/artifacts/noeloo6-ellipse-division-locus/README.md#L3-L53
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Geometry.SmarandacheVariableAnchor

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The constant term and linear term are arbitrary. The symmetric bilinear form
represents the homogeneous quadratic term by diagonal evaluation. -/
structure AffineQuadric (V : Type*) [AddCommGroup V] [Module ℝ V] where
  bilin : LinearMap.BilinForm ℝ V
  symmetric : bilin.IsSymm
  linear : V →ₗ[ℝ] ℝ
  constant : ℝ

/-- Homogeneous quadratic part. -/
def AffineQuadric.quad (f : AffineQuadric V) (u : V) : ℝ := f.bilin u u

/-- Value of the affine quadratic equation. -/
def AffineQuadric.eval (f : AffineQuadric V) (x : V) : ℝ :=
  f.quad x + f.linear x + f.constant

/-- Linear term in coordinates based at the anchor. -/
def AffineQuadric.normal (f : AffineQuadric V) (a : V) : V →ₗ[ℝ] ℝ :=
  (2 : ℝ) • f.bilin a + f.linear

private theorem eval_on_line (f : AffineQuadric V) (a u : V) (t : ℝ) :
    f.eval (a + t • u) = f.eval a + t * (t * f.quad u + f.normal a u) := by
  simp only [AffineQuadric.eval, AffineQuadric.quad, AffineQuadric.normal,
    LinearMap.map_add₂, LinearMap.map_smul₂, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, f.symmetric.eq u a]
  ring

private theorem secondRoot_iff (f : AffineQuadric V) {a u : V} (ha : f.eval a = 0)
    (hq : f.quad u ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    f.eval (a + t • u) = 0 ↔ t = -(f.normal a u) / f.quad u := by
  rw [eval_on_line, ha, zero_add, mul_eq_zero, or_iff_right ht, eq_div_iff hq]
  constructor <;> intro h <;> linarith only [h]

/-- Strictness in direction coordinates excludes both zero roots and equal roots. -/
def StrictDirection (f g : AffineQuadric V) (a u : V) : Prop :=
  f.normal a u ≠ 0 ∧ g.normal a u ≠ 0 ∧
    f.normal a u * g.quad u ≠ g.normal a u * f.quad u

/-- The anchor residual obtained by clearing the second-root denominators. -/
def residual (f g : AffineQuadric V) (k : ℝ) (a d : V) : ℝ :=
  (1 + k) * f.quad d * g.quad d +
    f.normal a d * g.quad d + k * g.normal a d * f.quad d

/-- Attainment using one common anchor and actual distinct endpoints on one line. -/
def AttainsAt (f g : AffineQuadric V) (k : ℝ) (a x : V) : Prop :=
  f.eval a = 0 ∧ g.eval a = 0 ∧
    ∃ (u : V) (s t : ℝ),
      f.eval (a + s • u) = 0 ∧ g.eval (a + t • u) = 0 ∧
      a + s • u ≠ a ∧ a + t • u ≠ a ∧ a + s • u ≠ a + t • u ∧
      x = AffineMap.lineMap (a + s • u) (a + t • u) (k / (1 + k))

private theorem ratio_on_line (k : ℝ) (hk : 0 < k) (a u : V) (s t : ℝ) :
    AffineMap.lineMap (a + s • u) (a + t • u) (k / (1 + k)) =
      a + ((s + k * t) / (1 + k)) • u := by
  rw [AffineMap.lineMap_apply_module',
    show (a + t • u) - (a + s • u) = (t - s) • u by module,
    smul_smul, ← add_assoc, add_comm _ a, add_assoc, ← add_smul]
  congr 2
  field_simp [show 1 + k ≠ 0 by linarith]
  ring

private theorem point_eq_iff {a u : V} (hu : u ≠ 0) (s t : ℝ) :
    a + s • u = a + t • u ↔ s = t :=
  (add_right_inj a).trans (smul_left_injective ℝ hu).eq_iff

private theorem attainsAt_iff_secondRoots (f g : AffineQuadric V) {k : ℝ} (hk : 0 < k)
    {a x : V} (hfa : f.eval a = 0) (hga : g.eval a = 0) (hxa : x ≠ a)
    (hf : f.quad (x - a) ≠ 0) (hg : g.quad (x - a) ≠ 0) :
    AttainsAt f g k a x ↔
      let s := -(f.normal a (x - a)) / f.quad (x - a)
      let t := -(g.normal a (x - a)) / g.quad (x - a)
      s ≠ 0 ∧ t ≠ 0 ∧ s ≠ t ∧ s + k * t = 1 + k := by
  let d := x - a
  have hd : d ≠ 0 := sub_ne_zero.mpr hxa
  have hadd : a + d = x := by dsimp [d]; abel
  have hk₀ : 1 + k ≠ 0 := by linarith
  constructor
  · rintro ⟨_, _, u, s, t, hfs, hgt, hs, ht, hst, hx⟩
    rw [ratio_on_line k hk] at hx
    let w := (s + k * t) / (1 + k)
    have hdw : d = w • u := by rw [show d = x - a by rfl, hx, add_comm a, add_sub_cancel_right]
    have hw : w ≠ 0 := by intro hw; exact hd (by simp [hdw, hw])
    have he (r : ℝ) : a + (r / w) • d = a + r • u := by
      rw [hdw, smul_smul, div_mul_cancel₀ _ hw]
    have hs' : s / w ≠ 0 := by
      intro h
      exact hs (by rw [← he, h, zero_smul, add_zero])
    have ht' : t / w ≠ 0 := by
      intro h
      exact ht (by rw [← he, h, zero_smul, add_zero])
    have hst' : s / w ≠ t / w := by
      intro h
      exact hst (by rw [← he s, ← he t, h])
    have hrs := (secondRoot_iff f hfa hf hs').mp (by rw [he]; exact hfs)
    have hrt := (secondRoot_iff g hga hg ht').mp (by rw [he]; exact hgt)
    rw [← hrs, ← hrt]
    refine ⟨hs', ht', hst', ?_⟩
    calc
      s / w + k * (t / w) = (s + k * t) / w := by rw [add_div, mul_div_assoc]
      _ = 1 + k := (div_eq_iff hw).mpr
        (by rw [mul_comm, show w = (s + k * t) / (1 + k) by rfl, div_mul_cancel₀ _ hk₀])
  · dsimp only
    rintro ⟨hs, ht, hst, hw⟩
    refine ⟨hfa, hga, d, _, _, (secondRoot_iff f hfa hf hs).mpr rfl,
      (secondRoot_iff g hga hg ht).mpr rfl, ?_, ?_, ?_, ?_⟩
    · exact fun h => hs ((point_eq_iff hd _ 0).mp (h.trans (by simp)))
    · exact fun h => ht ((point_eq_iff hd _ 0).mp (h.trans (by simp)))
    · exact fun h => hst ((point_eq_iff hd _ _).mp h)
    · rw [ratio_on_line k hk, hw, div_self hk₀, one_smul, hadd]

/-- A target away from a common anchor is attained precisely when its displacement
passes the three strict exclusions and the quartic residual vanishes. -/
theorem attainsAt_iff (f g : AffineQuadric V) {k : ℝ} (hk : 0 < k) {a x : V}
    (hfa : f.eval a = 0) (hga : g.eval a = 0) (hxa : x ≠ a)
    (hf : ∀ u ≠ 0, 0 < f.quad u) (hg : ∀ u ≠ 0, 0 < g.quad u) :
    AttainsAt f g k a x ↔
      StrictDirection f g a (x - a) ∧ residual f g k a (x - a) = 0 := by
  have hq := (hf (x - a) (sub_ne_zero.mpr hxa)).ne'
  have hr := (hg (x - a) (sub_ne_zero.mpr hxa)).ne'
  rw [attainsAt_iff_secondRoots f g hk hfa hga hxa hq hr]
  dsimp only
  have hcross : -(f.normal a (x - a)) / f.quad (x - a) ≠
        -(g.normal a (x - a)) / g.quad (x - a) ↔
      f.normal a (x - a) * g.quad (x - a) ≠ g.normal a (x - a) * f.quad (x - a) := by
    simp [ne_eq, div_eq_div_iff hq hr]
  have hweight : -(f.normal a (x - a)) / f.quad (x - a) +
        k * (-(g.normal a (x - a)) / g.quad (x - a)) = 1 + k ↔
      residual f g k a (x - a) = 0 := by
    unfold residual
    field_simp [hq, hr]
    constructor <;> intro h <;> linarith only [h]
  simp only [div_ne_zero_iff, neg_ne_zero, hq, hr, and_true, hcross, hweight,
    StrictDirection, and_assoc]

/-- Alternating combination of the two bilinear terms in a tangent direction. -/
def tangentFactor (f g : AffineQuadric V) (h u : V) : ℝ :=
  f.bilin h u * g.quad u - g.bilin h u * f.quad u

private theorem tangentFactor_diff (f g : AffineQuadric V) (h u : V) :
    tangentFactor f g h (u + h) - tangentFactor f g h (u - h) =
      2 * (f.quad h * g.quad u - g.quad h * f.quad u) := by
  simp only [tangentFactor, AffineQuadric.quad, LinearMap.map_add₂, LinearMap.map_sub₂,
    map_add, map_sub, f.symmetric.eq u h, g.symmetric.eq u h]
  ring

/-- For nonproportional positive definite quadratic parts, no nonzero tangent
vector makes the alternating factor vanish in every direction. -/
private theorem exists_tangentFactor_ne_zero (f g : AffineQuadric V) {h : V} (hh : h ≠ 0)
    (hf : ∀ u ≠ 0, 0 < f.quad u) (hg : ∀ u ≠ 0, 0 < g.quad u)
    (hn : ¬ ∃ c > 0, ∀ u, g.quad u = c * f.quad u) :
    ∃ u, tangentFactor f g h u ≠ 0 := by
  by_contra! hzero
  have hfh := hf h hh
  have hgh := hg h hh
  refine hn ⟨g.quad h / f.quad h, div_pos hgh hfh, fun u => ?_⟩
  have hdiff := tangentFactor_diff f g h u
  rw [hzero, hzero, sub_self] at hdiff
  rw [div_mul_eq_mul_div, eq_div_iff hfh.ne']
  linarith only [hdiff]

end D5.S3.Geometry.SmarandacheVariableAnchor
