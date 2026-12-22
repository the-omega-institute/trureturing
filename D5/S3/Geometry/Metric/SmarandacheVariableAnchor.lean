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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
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

theorem eval_on_line (f : AffineQuadric V) (a u : V) (t : ℝ) :
    f.eval (a + t • u) = f.eval a + t * (t * f.quad u + f.normal a u) := by
  simp only [AffineQuadric.eval, AffineQuadric.quad, AffineQuadric.normal,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [show f.bilin u a = f.bilin a u from f.symmetric.eq _ _]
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

theorem ratio_eq_weighted (k : ℝ) (hk : 0 < k) (p q : V) :
    AffineMap.lineMap p q (k / (1 + k)) = (1 + k)⁻¹ • (p + k • q) := by
  have hk₀ : 1 + k ≠ 0 := by linarith
  have hweight : 1 - k / (1 + k) = (1 + k)⁻¹ := by
    field_simp [hk₀]
    ring
  rw [AffineMap.lineMap_apply_module, hweight, smul_add, smul_smul, div_eq_inv_mul]

theorem ratio_on_line (k : ℝ) (hk : 0 < k) (a u : V) (s t : ℝ) :
    AffineMap.lineMap (a + s • u) (a + t • u) (k / (1 + k)) =
      a + ((s + k * t) / (1 + k)) • u := by
  have hk₀ : 1 + k ≠ 0 := by linarith
  have h : (a + s • u) + k • (a + t • u) = (1 + k) • a + (s + k * t) • u := by
    module
  rw [ratio_eq_weighted k hk, h, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ hk₀, one_smul, ← div_eq_inv_mul]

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
        (by rw [show w = (s + k * t) / (1 + k) by rfl, mul_div_cancel₀ _ hk₀])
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
    simp only [ne_eq, div_eq_div_iff hq hr, neg_mul, neg_inj]
  have hweight : -(f.normal a (x - a)) / f.quad (x - a) +
        k * (-(g.normal a (x - a)) / g.quad (x - a)) = 1 + k ↔
      residual f g k a (x - a) = 0 := by
    unfold residual
    field_simp [hq, hr]
    constructor <;> intro h <;> linarith only [h]
  rw [hcross, hweight]
  have hleft : -(f.normal a (x - a)) / f.quad (x - a) ≠ 0 ↔ f.normal a (x - a) ≠ 0 := by
    exact div_ne_zero_iff.trans ⟨fun h => neg_ne_zero.mp h.1, fun h => ⟨neg_ne_zero.mpr h, hq⟩⟩
  have hright : -(g.normal a (x - a)) / g.quad (x - a) ≠ 0 ↔ g.normal a (x - a) ≠ 0 := by
    exact div_ne_zero_iff.trans ⟨fun h => neg_ne_zero.mp h.1, fun h => ⟨neg_ne_zero.mpr h, hr⟩⟩
  simp only [hleft, hright, StrictDirection, and_assoc]

/-- Alternating combination of the two bilinear terms in a tangent direction. -/
def tangentFactor (f g : AffineQuadric V) (h u : V) : ℝ :=
  f.bilin h u * g.quad u - g.bilin h u * f.quad u

private theorem tangentFactor_diff (f g : AffineQuadric V) (h u : V) :
    tangentFactor f g h (u + h) - tangentFactor f g h (u - h) =
      2 * (f.quad h * g.quad u - g.quad h * f.quad u) := by
  simp only [tangentFactor, AffineQuadric.quad, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply]
  rw [show f.bilin u h = f.bilin h u from f.symmetric.eq _ _,
    show g.bilin u h = g.bilin h u from g.symmetric.eq _ _]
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

private def LinePolynomial (F : V → ℝ) : Prop :=
  ∀ x y : V, ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = F (x + t • y)

private theorem LinePolynomial.mul {F G : V → ℝ} (hF : LinePolynomial F)
    (hG : LinePolynomial G) : LinePolynomial (fun u => F u * G u) := by
  intro x y
  obtain ⟨p, hp⟩ := hF x y
  obtain ⟨q, hq⟩ := hG x y
  exact ⟨p * q, by simp [hp, hq]⟩

private theorem LinePolynomial.sub {F G : V → ℝ} (hF : LinePolynomial F)
    (hG : LinePolynomial G) : LinePolynomial (fun u => F u - G u) := by
  intro x y
  obtain ⟨p, hp⟩ := hF x y
  obtain ⟨q, hq⟩ := hG x y
  exact ⟨p - q, by simp [hp, hq]⟩

private theorem LinePolynomial.add {F G : V → ℝ} (hF : LinePolynomial F)
    (hG : LinePolynomial G) : LinePolynomial (fun u => F u + G u) := by
  intro x y
  obtain ⟨p, hp⟩ := hF x y
  obtain ⟨q, hq⟩ := hG x y
  exact ⟨p + q, by simp [hp, hq]⟩

private theorem LinePolynomial.const (c : ℝ) : LinePolynomial (fun _ : V => c) :=
  fun _ _ => ⟨Polynomial.C c, by simp⟩

private theorem LinePolynomial.linear (L : V →ₗ[ℝ] ℝ) : LinePolynomial (fun u => L u) := by
  intro x y
  refine ⟨Polynomial.C (L x) + Polynomial.X * Polynomial.C (L y), fun t => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X, map_add, map_smul, smul_eq_mul]

private theorem LinePolynomial.quad (f : AffineQuadric V) : LinePolynomial f.quad := by
  intro x y
  refine ⟨Polynomial.C (f.quad x) + (Polynomial.X * Polynomial.C (2 * f.bilin x y)) +
    Polynomial.X ^ 2 * Polynomial.C (f.quad y), fun t => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_pow, AffineQuadric.quad, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [show f.bilin y x = f.bilin x y from f.symmetric.eq _ _]
  ring

private theorem LinePolynomial.exists_mul_ne_zero {F G : V → ℝ}
    (hF : LinePolynomial F) (hG : LinePolynomial G) (hFn : ∃ x, F x ≠ 0)
    (hGn : ∃ y, G y ≠ 0) : ∃ u, F u * G u ≠ 0 := by
  obtain ⟨x, hx⟩ := hFn
  obtain ⟨y, hy⟩ := hGn
  obtain ⟨p, hp⟩ := hF x (y - x)
  obtain ⟨q, hq⟩ := hG x (y - x)
  have hp₀ : p ≠ 0 := by
    intro he
    exact hx (by simpa [he] using (hp 0).symm)
  have hxy : x + (y - x) = y := by abel
  have hq₀ : q ≠ 0 := by
    intro he
    exact hy (by simpa [he, hxy] using (hq 1).symm)
  by_contra! hz
  apply mul_ne_zero hp₀ hq₀
  apply Polynomial.funext
  intro t
  simpa [hp, hq] using hz (x + t • (y - x))

private def cubic (f g : AffineQuadric V) (k : ℝ) (a u : V) : ℝ :=
  f.normal a u * g.quad u + k * (g.normal a u * f.quad u)

private def rootDifference (f g : AffineQuadric V) (a u : V) : ℝ :=
  g.normal a u * f.quad u - f.normal a u * g.quad u

private theorem exists_strict_direction (f g : AffineQuadric V) (k : ℝ) (L : V →ₗ[ℝ] ℝ)
    {a h : V} (hh : h ≠ 0)
    (hf : ∀ u ≠ 0, 0 < f.quad u) (hg : ∀ u ≠ 0, 0 < g.quad u)
    (hn : ¬ ∃ c > 0, ∀ u, g.quad u = c * f.quad u)
    (htrans : Function.Surjective (fun u => (f.normal a u, g.normal a u))) :
    ∃ u, StrictDirection f g a u ∧ cubic f g k a u ≠ 0 ∧ tangentFactor f g h u ≠ 0 ∧
      (L ≠ 0 → L u ≠ 0) := by
  obtain ⟨x, hx⟩ := htrans (1, 0)
  obtain ⟨y, hy⟩ := htrans (0, 1)
  have hx₁ : f.normal a x = 1 := congrArg Prod.fst hx
  have hx₂ : g.normal a x = 0 := congrArg Prod.snd hx
  have hy₂ : g.normal a y = 1 := congrArg Prod.snd hy
  have hx₀ : x ≠ 0 := by
    intro he
    simp [he] at hx₁
  have hgl := (hg x hx₀).ne'
  have hflp := LinePolynomial.linear (f.normal a)
  have hglp := LinePolynomial.linear (g.normal a)
  have hfqp := LinePolynomial.quad f
  have hgqp := LinePolynomial.quad g
  have hdp : LinePolynomial (rootDifference f g a) := (hglp.mul hfqp).sub (hflp.mul hgqp)
  have hcp : LinePolynomial (cubic f g k a) :=
    (hflp.mul hgqp).add ((LinePolynomial.const k).mul (hglp.mul hfqp))
  have hrp : LinePolynomial (tangentFactor f g h) :=
    ((LinePolynomial.linear (f.bilin h)).mul hgqp).sub
      ((LinePolynomial.linear (g.bilin h)).mul hfqp)
  have hfc : ∃ u, f.normal a u ≠ 0 := ⟨x, by simp [hx₁]⟩
  have hgc : ∃ u, g.normal a u ≠ 0 := ⟨y, by simp [hy₂]⟩
  have hdc : ∃ u, rootDifference f g a u ≠ 0 := ⟨x, by simp [rootDifference, hx₁, hx₂, hgl]⟩
  have hcc : ∃ u, cubic f g k a u ≠ 0 := ⟨x, by simp [cubic, hx₁, hx₂, hgl]⟩
  have hrc := exists_tangentFactor_ne_zero f g hh hf hg hn
  have hNormals := hflp.mul hglp
  have hDistinct := hNormals.mul hdp
  have hNonAnchor := hDistinct.mul hcp
  have hNormals_ne := hflp.exists_mul_ne_zero hglp hfc hgc
  have hDistinct_ne := hNormals.exists_mul_ne_zero hdp hNormals_ne hdc
  have hNonAnchor_ne := hDistinct.exists_mul_ne_zero hcp hDistinct_ne hcc
  have hStrict_ne := hNonAnchor.exists_mul_ne_zero hrp hNonAnchor_ne hrc
  classical
  let c : ℝ := if L = 0 then 1 else 0
  have hLp : LinePolynomial (fun u => L u + c) :=
    (LinePolynomial.linear L).add (LinePolynomial.const c)
  have hLc : ∃ u, L u + c ≠ 0 := by
    by_cases hL : L = 0
    · exact ⟨0, by simp [c, hL]⟩
    · suffices ∃ u, L u ≠ 0 by simpa [c, hL] using this
      by_contra! hzero
      exact hL (LinearMap.ext fun u => by simpa using hzero u)
  obtain ⟨u, hprod⟩ := (hNonAnchor.mul hrp).exists_mul_ne_zero hLp hStrict_ne hLc
  simp only [mul_ne_zero_iff] at hprod
  rcases hprod with ⟨⟨⟨⟨⟨hnf, hng⟩, hdiff⟩, hratio⟩, htangent⟩, hguard⟩
  exact ⟨u, ⟨hnf, hng, (sub_ne_zero.mp hdiff).symm⟩, hratio, htangent,
    fun hL => by simpa [c, hL] using hguard⟩

private theorem tangentFactor_smul (f g : AffineQuadric V) (h u : V) (s : ℝ) :
    tangentFactor f g h (s • u) = s ^ 3 * tangentFactor f g h u := by
  simp only [tangentFactor, AffineQuadric.quad, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- A transverse anchor admits a strict realization whose displacement has
nonzero tangent factor and avoids the kernel of any designated nonzero linear form.
The zero form imposes no constraint. -/
theorem exists_attainsAt_with_linear_guard (f g : AffineQuadric V) {k : ℝ} (hk : 0 < k)
    (L : V →ₗ[ℝ] ℝ)
    {a h : V} (hh : h ≠ 0) (hfa : f.eval a = 0) (hga : g.eval a = 0)
    (hf : ∀ u ≠ 0, 0 < f.quad u) (hg : ∀ u ≠ 0, 0 < g.quad u)
    (hn : ¬ ∃ c > 0, ∀ u, g.quad u = c * f.quad u)
    (htrans : Function.Surjective (fun u => (f.normal a u, g.normal a u))) :
    ∃ x, x ≠ a ∧ AttainsAt f g k a x ∧ tangentFactor f g h (x - a) ≠ 0 ∧
      (L ≠ 0 → L (x - a) ≠ 0) := by
  obtain ⟨u, ⟨h₁, h₂, h₁₂⟩, hc, ht, hLu⟩ := exists_strict_direction f g k L hh hf hg hn htrans
  have hu : u ≠ 0 := by
    intro h
    exact h₁ (by simp [h])
  have hq := (hf u hu).ne'
  have hr := (hg u hu).ne'
  let b₁ := -(f.normal a u) / f.quad u
  let b₂ := -(g.normal a u) / g.quad u
  let s := (b₁ + k * b₂) / (1 + k)
  have hb₁ : b₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr h₁) hq
  have hb₂ : b₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr h₂) hr
  have hbb : b₁ ≠ b₂ := by
    simpa only [b₁, b₂, ne_eq, div_eq_div_iff hq hr, neg_mul, neg_inj] using h₁₂
  have hk₀ : 1 + k ≠ 0 := by linarith
  have hs : s ≠ 0 := by
    apply div_ne_zero _ hk₀
    intro h
    apply hc
    dsimp [b₁, b₂] at h
    field_simp [hq, hr] at h
    unfold cubic
    linarith only [h]
  have hdisplacement : a + s • u - a = s • u := by abel
  refine ⟨a + s • u, ?_, ⟨hfa, hga, u, b₁, b₂, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun he => hs ((point_eq_iff hu _ 0).mp (he.trans (by simp)))
  · exact (secondRoot_iff f hfa hq hb₁).mpr rfl
  · exact (secondRoot_iff g hga hr hb₂).mpr rfl
  · exact fun he => hb₁ ((point_eq_iff hu _ 0).mp (he.trans (by simp)))
  · exact fun he => hb₂ ((point_eq_iff hu _ 0).mp (he.trans (by simp)))
  · exact fun he => hbb ((point_eq_iff hu _ _).mp he)
  · exact (ratio_on_line k hk a u b₁ b₂).symm
  · rw [hdisplacement, tangentFactor_smul]
    exact mul_ne_zero (pow_ne_zero 3 hs) ht
  · intro hL
    rw [hdisplacement, map_smul, smul_eq_mul]
    exact mul_ne_zero hs (hLu hL)

/-- A transverse anchor admits a strict realization away from itself where
the tangent factor is nonzero in the actual displacement to the ratio point. -/
theorem exists_attainsAt_tangentFactor_ne_zero (f g : AffineQuadric V) {k : ℝ} (hk : 0 < k)
    {a h : V} (hh : h ≠ 0) (hfa : f.eval a = 0) (hga : g.eval a = 0)
    (hf : ∀ u ≠ 0, 0 < f.quad u) (hg : ∀ u ≠ 0, 0 < g.quad u)
    (hn : ¬ ∃ c > 0, ∀ u, g.quad u = c * f.quad u)
    (htrans : Function.Surjective (fun u => (f.normal a u, g.normal a u))) :
    ∃ x, x ≠ a ∧ AttainsAt f g k a x ∧ tangentFactor f g h (x - a) ≠ 0 := by
  obtain ⟨x, hx, hatt, ht, _⟩ :=
    exists_attainsAt_with_linear_guard f g hk 0 hh hfa hga hf hg hn htrans
  exact ⟨x, hx, hatt, ht⟩

section Analysis

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem hasStrictFDerivAt_quad (f : AffineQuadric E) (a : E) :
    HasStrictFDerivAt f.quad ((2 : ℝ) • (f.bilin a).toContinuousLinearMap) a := by
  let B := f.bilin.toContinuousBilinearMap
  have hd := B.hasStrictFDerivAt_of_bilinear
    (hasStrictFDerivAt_id (𝕜 := ℝ) a) (hasStrictFDerivAt_id (𝕜 := ℝ) a)
  convert hd using 1
  · rfl
  ext u
  change 2 * f.bilin a u = f.bilin a u + f.bilin u a
  rw [show f.bilin u a = f.bilin a u from f.symmetric.eq _ _]
  ring

/-- The translated linear term is the actual Fréchet derivative of the equation. -/
private theorem AffineQuadric.hasStrictFDerivAt_eval (f : AffineQuadric E) (a : E) :
    HasStrictFDerivAt f.eval (f.normal a).toContinuousLinearMap a := by
  exact ((hasStrictFDerivAt_quad f a).add
    f.linear.toContinuousLinearMap.hasStrictFDerivAt).add_const f.constant

private theorem hasStrictDerivAt_normal_displacement (f : AffineQuadric E)
    {A : ℝ → E} {h : E} (hA : HasStrictDerivAt A h 0) (x : E)
    (htan : f.normal (A 0) h = 0) :
    HasStrictDerivAt (fun t => f.normal (A t) (x - A t)) (2 * f.bilin h (x - A 0)) 0 := by
  let B := f.bilin.toContinuousBilinearMap
  have hu := HasStrictDerivAt.const_sub x hA
  have hb := (B.hasStrictFDerivAt.comp_hasStrictDerivAt 0 hA).clm_apply hu
  have hlin := f.linear.toContinuousLinearMap.hasStrictFDerivAt.comp_hasStrictDerivAt 0 hu
  apply (HasStrictDerivAt.add (hb.const_mul 2) hlin).congr_deriv
  change 2 * (f.bilin h (x - A 0) + f.bilin (A 0) (-h)) + f.linear (-h) =
    2 * f.bilin h (x - A 0)
  simp only [map_neg]
  change 2 * f.bilin (A 0) h + f.linear h = 0 at htan
  linarith only [htan]

private theorem hasStrictDerivAt_residual_unfactored (f g : AffineQuadric E) (k : ℝ)
    {A : ℝ → E} {h : E} (hA : HasStrictDerivAt A h 0) (x : E)
    (hf : f.normal (A 0) h = 0) (hg : g.normal (A 0) h = 0) :
    let d := x - A 0
    HasStrictDerivAt (fun t => residual f g k (A t) (x - A t))
      (-2 * (k * f.bilin h d * (g.quad d + g.normal (A 0) d) +
        g.bilin h d * (f.quad d + f.normal (A 0) d))) 0 := by
  dsimp only
  let d := x - A 0
  have hF : HasStrictDerivAt (fun t => f.quad (x - A t)) (-2 * f.bilin h d) 0 := by
    apply ((hasStrictFDerivAt_quad f d).comp_hasStrictDerivAt 0
      (HasStrictDerivAt.const_sub x hA)).congr_deriv
    change 2 * f.bilin d (-h) = -2 * f.bilin h d
    rw [map_neg, show f.bilin d h = f.bilin h d from f.symmetric.eq _ _]
    ring
  have hG : HasStrictDerivAt (fun t => g.quad (x - A t)) (-2 * g.bilin h d) 0 := by
    apply ((hasStrictFDerivAt_quad g d).comp_hasStrictDerivAt 0
      (HasStrictDerivAt.const_sub x hA)).congr_deriv
    change 2 * g.bilin d (-h) = -2 * g.bilin h d
    rw [map_neg, show g.bilin d h = g.bilin h d from g.symmetric.eq _ _]
    ring
  have hFL := hasStrictDerivAt_normal_displacement f hA x hf
  have hGL := hasStrictDerivAt_normal_displacement g hA x hg
  apply (HasStrictDerivAt.add (HasStrictDerivAt.add ((hF.const_mul (1 + k)).mul hG)
    (hFL.mul hG)) ((hGL.const_mul k).mul hF)).congr_deriv
  dsimp [d]
  ring

/-- At a zero of the residual, motion of the anchor in a common tangent direction
differentiates the residual into the root-difference and tangent factors. -/
theorem hasStrictDerivAt_residual (f g : AffineQuadric E) {k : ℝ} (hk : 0 < k)
    {A : ℝ → E} {h : E} (hA : HasStrictDerivAt A h 0) (x : E)
    (hf : f.normal (A 0) h = 0) (hg : g.normal (A 0) h = 0)
    (hq : f.quad (x - A 0) ≠ 0) (hr : g.quad (x - A 0) ≠ 0)
    (hzero : residual f g k (A 0) (x - A 0) = 0) :
    let d := x - A 0
    HasStrictDerivAt (fun t => residual f g k (A t) (x - A t))
      (-2 * k * (g.normal (A 0) d * f.quad d - f.normal (A 0) d * g.quad d) *
        tangentFactor f g h d / ((1 + k) * f.quad d * g.quad d)) 0 := by
  dsimp only
  let d := x - A 0
  have hk₀ : 1 + k ≠ 0 := by linarith
  have e₁ : (1 + k) * f.quad d * (g.quad d + g.normal (A 0) d) =
      rootDifference f g (A 0) d := by
    unfold rootDifference
    change residual f g k (A 0) d = 0 at hzero
    unfold residual at hzero
    linear_combination hzero
  have e₂ : (1 + k) * g.quad d * (f.quad d + f.normal (A 0) d) =
      -k * rootDifference f g (A 0) d := by
    unfold rootDifference
    change residual f g k (A 0) d = 0 at hzero
    unfold residual at hzero
    linear_combination hzero
  convert hasStrictDerivAt_residual_unfactored f g k hA x hf hg using 1
  change -2 * k * rootDifference f g (A 0) d * tangentFactor f g h d /
      ((1 + k) * f.quad d * g.quad d) =
    -2 * (k * f.bilin h d * (g.quad d + g.normal (A 0) d) +
      g.bilin h d * (f.quad d + f.normal (A 0) d))
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero hk₀ hq) hr)]
  unfold tangentFactor
  linear_combination (2 * k * f.bilin h d * g.quad d) * e₁ +
    (2 * g.bilin h d * f.quad d) * e₂

theorem exists_commonArc (f g : AffineQuadric E) {a : E}
    (hdim : Module.finrank ℝ E = 3) (hfa : f.eval a = 0) (hga : g.eval a = 0)
    (htrans : Function.Surjective (fun u => (f.normal a u, g.normal a u))) :
    ∃ (A : ℝ → E) (h : E), A 0 = a ∧ h ≠ 0 ∧ HasStrictDerivAt A h 0 ∧
      f.normal a h = 0 ∧ g.normal a h = 0 ∧
      (∀ᶠ t in 𝓝 0, f.eval (A t) = 0 ∧ g.eval (A t) = 0) := by
  let _ := FiniteDimensional.complete ℝ E
  let F : E → ℝ × ℝ := fun b => (f.eval b, g.eval b)
  let D := (f.normal a).toContinuousLinearMap.prod (g.normal a).toContinuousLinearMap
  have dF : HasStrictFDerivAt F D a :=
    (f.hasStrictFDerivAt_eval a).prodMk (g.hasStrictFDerivAt_eval a)
  have hrange : D.range = ⊤ := LinearMap.range_eq_top.mpr htrans
  have hker : D.ker ≠ ⊥ := by
    intro hz
    have hinj : Function.Injective D := LinearMap.ker_eq_bot.mp hz
    have hdim' := (LinearEquiv.ofBijective D.toLinearMap ⟨hinj, htrans⟩).finrank_eq
    simpa [Module.finrank_prod, hdim] using hdim'
  obtain ⟨h, hmem, hh⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hDh : D h = 0 := hmem
  let v : D.ker := ⟨h, hmem⟩
  let A : ℝ → E := fun t => dF.implicitFunction F D hrange (F a) (t • v)
  have hsmul : HasStrictDerivAt (fun t : ℝ => t • v) v 0 :=
    (hasStrictDerivAt_id (0 : ℝ)).smul_const v |>.congr_deriv (one_smul ℝ v)
  have hA : HasStrictDerivAt A h 0 := by
    have hd := dF.to_implicitFunction hrange
    exact hd.comp_hasStrictDerivAt_of_eq 0 hsmul (zero_smul ℝ v).symm
  refine ⟨A, h, ?_, hh, hA, congrArg Prod.fst hDh, congrArg Prod.snd hDh, ?_⟩
  · simp [A]
  · have hT : Tendsto (fun t : ℝ => (F a, t • v)) (𝓝 0) (𝓝 (F a, 0)) := by
      exact tendsto_const_nhds.prodMk_nhds (by simpa using hsmul.hasDerivAt.continuousAt.tendsto)
    filter_upwards [hT.eventually (dF.map_implicitFunction_eq hrange)] with t ht
    exact ⟨(congrArg Prod.fst ht).trans hfa, (congrArg Prod.snd ht).trans hga⟩

private theorem contDiff_quad_pair (f : AffineQuadric E) :
    ContDiff ℝ 1 (fun p : E × E => f.quad p.2) := by
  change ContDiff ℝ 1 (fun p : E × E => f.bilin.toContinuousBilinearMap p.2 p.2)
  exact f.bilin.toContinuousBilinearMap.isBoundedBilinearMap.contDiff.comp
    (contDiff_snd.prodMk contDiff_snd)

private theorem contDiff_normal_pair (f : AffineQuadric E) :
    ContDiff ℝ 1 (fun p : E × E => f.normal p.1 p.2) := by
  change ContDiff ℝ 1 (fun p : E × E =>
    2 * f.bilin.toContinuousBilinearMap p.1 p.2 + f.linear.toContinuousLinearMap p.2)
  have hb := f.bilin.toContinuousBilinearMap.isBoundedBilinearMap.contDiff (n := 1)
  exact (ContDiff.mul contDiff_const hb).add
    (f.linear.toContinuousLinearMap.contDiff.comp contDiff_snd)

private theorem contDiff_residual_pair (f g : AffineQuadric E) (k : ℝ) :
    ContDiff ℝ 1 (fun p : E × E => residual f g k p.1 p.2) := by
  unfold residual
  exact (((ContDiff.mul contDiff_const (contDiff_quad_pair f)).mul (contDiff_quad_pair g)).add
    ((contDiff_normal_pair f).mul (contDiff_quad_pair g))).add
    ((ContDiff.mul contDiff_const (contDiff_normal_pair g)).mul (contDiff_quad_pair f))

private theorem eventually_strict (f g : AffineQuadric E) {a x : E} (hx : x ≠ a)
    (hs : StrictDirection f g a (x - a)) :
    ∀ᶠ p : E × E in 𝓝 (a, x), p.2 ≠ p.1 ∧ StrictDirection f g p.1 (p.2 - p.1) := by
  let J : E × E → E × E := fun p => (p.1, p.2 - p.1)
  have hJ : Continuous J := continuous_fst.prodMk (continuous_snd.sub continuous_fst)
  have hf := (contDiff_normal_pair f).continuous
  have hg := (contDiff_normal_pair g).continuous
  have hF := (contDiff_quad_pair f).continuous
  have hG := (contDiff_quad_pair g).continuous
  have hs₁ := ((hf.comp hJ).continuousAt (x := (a, x))).eventually_ne (y := 0) hs.1
  have hs₂ := ((hg.comp hJ).continuousAt (x := (a, x))).eventually_ne (y := 0) hs.2.1
  have hcross := ((((hf.mul hG).sub (hg.mul hF)).comp hJ).continuousAt
    (x := (a, x))).eventually_ne (y := 0) (sub_ne_zero.mpr hs.2.2)
  have hdist := (isOpen_ne_fun (f := Prod.snd) (g := Prod.fst) continuous_snd continuous_fst).mem_nhds
    (show (a, x) ∈ {p : E × E | p.2 ≠ p.1} from hx)
  filter_upwards [hdist, hs₁, hs₂, hcross] with p hp h₁ h₂ h₃
  exact ⟨hp, h₁, h₂, sub_ne_zero.mp h₃⟩

private theorem real_clm_isInvertible (D : ℝ →L[ℝ] ℝ) (hn : D 1 ≠ 0) :
    D.IsInvertible := by
  let c := D 1
  rw [← ContinuousLinearMap.toSpanSingleton_apply_map_one ℝ D]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ c⁻¹)
  · apply ContinuousLinearMap.ext
    intro t
    change (t * c⁻¹) * c = t
    field_simp [show c ≠ 0 from hn]
  · apply ContinuousLinearMap.ext
    intro t
    change (t * c) * c⁻¹ = t
    field_simp [show c ≠ 0 from hn]

/-- All nearby targets are attained by strict secants based on the common arc.
The same anchor and target satisfy any condition holding in a neighborhood
of the original pair. -/
theorem eventually_attains_near_arc_with_condition (f g : AffineQuadric E) {k : ℝ} (hk : 0 < k)
    {A : ℝ → E} {h : E} (hA : HasStrictDerivAt A h 0) (x : E)
    (hcommon : ∀ᶠ t in 𝓝 0, f.eval (A t) = 0 ∧ g.eval (A t) = 0)
    (hft : f.normal (A 0) h = 0) (hgt : g.normal (A 0) h = 0)
    (hf : ∀ u ≠ 0, 0 < f.quad u) (hg : ∀ u ≠ 0, 0 < g.quad u)
    (hx : x ≠ A 0) (hxmem : AttainsAt f g k (A 0) x)
    (ht : tangentFactor f g h (x - A 0) ≠ 0)
    {P : E × E → Prop} (hP : ∀ᶠ p in 𝓝 (A 0, x), P p) :
    ∀ᶠ y in 𝓝 x, ∃ a, y ≠ a ∧ AttainsAt f g k a y ∧ P (a, y) := by
  let _ := FiniteDimensional.complete ℝ E
  obtain ⟨hs, hz⟩ := (attainsAt_iff f g hk hcommon.self_of_nhds.1
    hcommon.self_of_nhds.2 hx hf hg).mp hxmem
  let d := x - A 0
  have hq := (hf d (sub_ne_zero.mpr hx)).ne'
  have hr := (hg d (sub_ne_zero.mpr hx)).ne'
  have hsd := hasStrictDerivAt_residual f g hk hA x hft hgt hq hr hz
  let G : E × ℝ → ℝ := fun p => residual f g k (A p.2) (p.1 - A p.2)
  have hfst : HasStrictFDerivAt (Prod.fst : E × ℝ → E)
      (ContinuousLinearMap.fst ℝ E ℝ) (x, 0) := hasStrictFDerivAt_fst
  have hsnd : HasStrictFDerivAt (Prod.snd : E × ℝ → ℝ)
      (ContinuousLinearMap.snd ℝ E ℝ) (x, 0) := hasStrictFDerivAt_snd
  have hA₂ := hA.hasStrictFDerivAt.comp (x, (0 : ℝ)) hsnd
  have hJ := hA₂.prodMk (HasStrictFDerivAt.sub hfst hA₂)
  have hR := (contDiff_residual_pair f g k).hasStrictFDerivAt (x := (A 0, x - A 0)) (by norm_num)
  have hed := hR.comp (x, (0 : ℝ)) hJ
  obtain ⟨D, hD⟩ : ∃ D, HasStrictFDerivAt G D (x, 0) := ⟨_, hed⟩
  let N := D ∘L ContinuousLinearMap.inr ℝ E ℝ
  have hins : HasStrictDerivAt (fun t : ℝ => (x, t)) (0, 1) 0 := by
    have h := (hasStrictFDerivAt_const (𝕜 := ℝ) x (0 : ℝ)).prodMk
      (hasStrictFDerivAt_id (𝕜 := ℝ) (0 : ℝ))
    simpa using h.hasStrictDerivAt
  have hcomp : HasStrictDerivAt (fun t => G (x, t)) (N 1) 0 :=
    hD.comp_hasStrictDerivAt 0 hins
  have hn : N 1 ≠ 0 := by
    rw [hcomp.hasDerivAt.unique hsd.hasDerivAt]
    have hcross := sub_ne_zero.mpr (Ne.symm hs.2.2)
    have hk₀ : 1 + k ≠ 0 := by linarith
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk.ne') hcross) ht)
      (mul_ne_zero (mul_ne_zero hk₀ hq) hr)
  have hinv : (D ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := real_clm_isInvertible N hn
  let ψ := hD.implicitFunctionOfProdDomain hinv
  have hψ : Tendsto ψ (𝓝 x) (𝓝 0) := hD.tendsto_implicitFunctionOfProdDomain hinv
  have hpair : Tendsto (fun y => (A (ψ y), y)) (𝓝 x) (𝓝 (A 0, x)) :=
    (hA.hasDerivAt.continuousAt.tendsto.comp hψ).prodMk_nhds tendsto_id
  filter_upwards [hD.eventually_apply_implicitFunctionOfProdDomain hinv, hψ.eventually hcommon,
    hpair.eventually (eventually_strict f g hx hs), hpair.eventually hP] with y hy hc hys hp
  exact ⟨A (ψ y), hys.1, (attainsAt_iff f g hk hc.1 hc.2 hys.1 hf hg).mpr
    ⟨hys.2, hy.trans hz⟩, hp⟩

/-- The unrestricted variable-anchor strict secant-ratio locus has nonempty interior
for positive definite nonproportional quadratics with a transverse common zero. -/
private theorem interior_nonempty (f g : AffineQuadric E) {k : ℝ} (hk : 0 < k)
    (hdim : Module.finrank ℝ E = 3)
    (hf : ∀ u ≠ 0, 0 < f.quad u) (hg : ∀ u ≠ 0, 0 < g.quad u)
    (hn : ¬ ∃ c > 0, ∀ u, g.quad u = c * f.quad u)
    {a : E} (hfa : f.eval a = 0) (hga : g.eval a = 0)
    (htrans : Function.Surjective (fun u => (f.normal a u, g.normal a u))) :
    (interior {x | ∃ b, AttainsAt f g k b x}).Nonempty := by
  obtain ⟨A, h, hA₀, hh, hA, hft, hgt, hcommon⟩ := exists_commonArc f g hdim hfa hga htrans
  obtain ⟨x, hx, hmem, ht⟩ :=
    exists_attainsAt_tangentFactor_ne_zero f g hk hh hfa hga hf hg hn htrans
  subst a
  refine ⟨x, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact (eventually_attains_near_arc_with_condition f g hk hA x hcommon hft hgt hf hg hx hmem ht
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)).mono
    (fun _ ⟨b, _, hb, _⟩ => ⟨b, hb⟩)

omit [FiniteDimensional ℝ E] in
theorem normalPair_surjective {L M : E →ₗ[ℝ] ℝ}
    (h : LinearIndependent ℝ ![L, M]) :
    Function.Surjective (fun u => (L u, M u)) := by
  let P := L.prod M
  apply (LinearMap.dualMap_injective_iff (f := P)).mp
  apply (injective_iff_map_eq_zero _).mpr
  intro T hT
  have hdecomp (z : ℝ × ℝ) : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
    apply Prod.ext <;> simp
  have hc : T (1, 0) • L + T (0, 1) • M = 0 := by
    apply LinearMap.ext
    intro u
    have hu : T (L u, M u) = 0 := LinearMap.congr_fun hT u
    rw [hdecomp (L u, M u), map_add, map_smul, map_smul] at hu
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
    rw [mul_comm (T (1, 0)), mul_comm (T (0, 1))]
    exact hu
  have hz := Fintype.linearIndependent_iff.mp h ![T (1, 0), T (0, 1)] (by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hc)
  apply LinearMap.ext
  intro z
  have h0 : T (1, 0) = 0 := hz 0
  have h1 : T (0, 1) = 0 := hz 1
  change T z = 0
  calc
    T z = T (z.1 • (1, 0) + z.2 • (0, 1)) := congrArg T (hdecomp z)
    _ = 0 := by simp only [map_add, map_smul, h0, h1, smul_zero, add_zero]

/-- The three-dimensional interior theorem with the two normals expressed as a
linearly independent pair of real linear forms. -/
theorem interior_nonempty_euclidean
    (f g : AffineQuadric (EuclideanSpace ℝ (Fin 3))) {k : ℝ} (hk : 0 < k)
    (hf : ∀ u ≠ 0, 0 < f.quad u) (hg : ∀ u ≠ 0, 0 < g.quad u)
    (hn : ¬ ∃ c > 0, ∀ u, g.quad u = c * f.quad u)
    {a : EuclideanSpace ℝ (Fin 3)} (hfa : f.eval a = 0) (hga : g.eval a = 0)
    (htrans : LinearIndependent ℝ ![f.normal a, g.normal a]) :
    (interior {x | ∃ b, AttainsAt f g k b x}).Nonempty :=
  interior_nonempty f g hk finrank_euclideanSpace_fin hf hg hn hfa hga
    (normalPair_surjective htrans)

omit [FiniteDimensional ℝ E] in
private theorem eval_combination_eq_zero (f g : AffineQuadric E)
    {k c : ℝ} (hk : 0 < k) (hc : 0 < c) (hp : ∀ u, g.quad u = c * f.quad u)
    {a x : E} (h : AttainsAt f g k a x) :
    f.eval x + (k / c) * g.eval x = 0 := by
  obtain ⟨hfa, hga, u, s, t, hfs, hgt, hs, ht, _, hx⟩ := h
  have hs₀ : s ≠ 0 := by intro he; apply hs; simp [he]
  have ht₀ : t ≠ 0 := by intro he; apply ht; simp [he]
  have e₁ : s * f.quad u + f.normal a u = 0 := by
    rw [eval_on_line, hfa, zero_add, mul_eq_zero, or_iff_right hs₀] at hfs
    exact hfs
  have e₂ : t * (c * f.quad u) + g.normal a u = 0 := by
    rw [eval_on_line, hga, zero_add, mul_eq_zero, or_iff_right ht₀, hp u] at hgt
    exact hgt
  have hk₀ : 1 + k ≠ 0 := by linarith
  let w := (s + k * t) / (1 + k)
  rw [ratio_on_line k hk] at hx
  rw [hx, eval_on_line, eval_on_line, hfa, hga, hp u, zero_add, zero_add]
  change w * (w * f.quad u + f.normal a u) +
    (k / c) * (w * (w * (c * f.quad u) + g.normal a u)) = 0
  have hw : (1 + k) * w = s + k * t := mul_div_cancel₀ _ hk₀
  field_simp [hc.ne']
  linear_combination (c * w) * e₁ + (k * w) * e₂ + (c * f.quad u * w) * hw

/-- Proportional quadratic parts give a single ellipsoid containing the entire
strict variable-anchor locus. The transverse common zero gives positive radius. -/
theorem proportional_locus_contained_in_ellipsoid (f g : AffineQuadric E)
    {k c : ℝ} (hk : 0 < k) (hc : 0 < c) (hf : ∀ u ≠ 0, 0 < f.quad u)
    (hp : ∀ u, g.quad u = c * f.quad u) {a : E} (hfa : f.eval a = 0)
    (hga : g.eval a = 0) (htrans : LinearIndependent ℝ ![f.normal a, g.normal a]) :
    ∃ (o : E) (r : ℝ), 0 < r ∧ ∀ x, (∃ b, AttainsAt f g k b x) → f.quad (x - o) = r := by
  let L := (1 + k)⁻¹ • (f.linear + (k / c) • g.linear)
  let C : AffineQuadric E :=
    ⟨f.bilin, f.symmetric, L, (f.constant + (k / c) * g.constant) / (1 + k)⟩
  have hk₀ : 1 + k ≠ 0 := by linarith
  have hcomb (x : E) : C.eval x = (f.eval x + (k / c) * g.eval x) / (1 + k) := by
    change f.quad x + L x + (f.constant + (k / c) * g.constant) / (1 + k) = _
    unfold AffineQuadric.eval
    rw [hp x]
    simp only [L, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    field_simp [hc.ne', hk₀]
    ring
  have hB : Function.Injective f.bilin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    by_contra hne
    exact (hf u hne).ne' (LinearMap.congr_fun hu u)
  have hd : Module.finrank ℝ E = Module.finrank ℝ (Module.Dual ℝ E) :=
    (Subspace.dual_finrank_eq).symm
  have hBs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.bilin) hd).mp hB
  obtain ⟨o, ho⟩ := hBs (-(1 / 2 : ℝ) • L)
  have hNo : C.normal o = 0 := by
    change (2 : ℝ) • f.bilin o + L = 0
    rw [ho, smul_smul]
    norm_num
  have hcenter (x : E) : C.eval x = C.eval o + f.quad (x - o) := by
    have h := eval_on_line C o (x - o) 1
    rwa [hNo, LinearMap.zero_apply, one_smul, one_mul, add_zero, one_mul,
      show o + (x - o) = x by abel] at h
  have hCa : C.eval a = 0 := by rw [hcomb, hfa, hga]; simp
  have hCb (x y : E) : g.bilin x y = c * f.bilin x y := by
    have he := hp (x + y)
    change g.bilin (x + y) (x + y) = c * f.bilin (x + y) (x + y) at he
    simp only [map_add, LinearMap.add_apply, show g.bilin y x = g.bilin x y from g.symmetric.eq _ _,
      show f.bilin y x = f.bilin x y from f.symmetric.eq _ _] at he
    have hx : g.bilin x x = c * f.bilin x x := hp x
    have hy : g.bilin y y = c * f.bilin y y := hp y
    linarith only [he, hx, hy]
  have hneq : a ≠ o := by
    obtain ⟨u, h₁₂⟩ := normalPair_surjective htrans (1, 0)
    have h₁ : f.normal a u = 1 := congrArg Prod.fst h₁₂
    have h₂ : g.normal a u = 0 := congrArg Prod.snd h₁₂
    have hCN : C.normal a u = (1 + k)⁻¹ := by
      change 2 * f.bilin a u + L u = _
      change 2 * f.bilin a u + f.linear u = 1 at h₁
      change 2 * g.bilin a u + g.linear u = 0 at h₂
      rw [hCb] at h₂
      simp only [L, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
      field_simp [hc.ne', hk₀]
      linear_combination c * h₁ + k * h₂
    intro he
    rw [he, hNo, LinearMap.zero_apply] at hCN
    exact (inv_ne_zero hk₀) hCN.symm
  refine ⟨o, f.quad (a - o), hf _ (sub_ne_zero.mpr hneq), fun x ⟨b, hb⟩ => ?_⟩
  have hCx : C.eval x = 0 := by rw [hcomb, eval_combination_eq_zero f g hk hc hp hb, zero_div]
  linarith only [hcenter x, hcenter a, hCa, hCx]

end Analysis

end D5.S3.Geometry.SmarandacheVariableAnchor
