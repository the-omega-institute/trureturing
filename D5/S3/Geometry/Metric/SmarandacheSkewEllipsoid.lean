/- GID: D5/S3/Geometry/Metric/SmarandacheSkewEllipsoid
   generality: G
   mirror-B: D5/B/S3/Geometry/Metric/SmarandacheSkewEllipsoid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict ellipsoid secant ratios for secants skew to the center axis. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.Metric.SmarandacheSkewSphereLocus
import D5.S3.Geometry.Metric.SmarandacheVariableAnchor

/-! A transverse common anchor off the center axis admits a skew strict
secant whose ratio point has nonzero tangent factor. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Geometry.SmarandacheSkewEllipsoid

open SmarandacheSkewSphereLocus (Skew)
open SmarandacheVariableAnchor
open private LinePolynomial LinePolynomial.linear LinePolynomial.quad LinePolynomial.mul
  LinePolynomial.sub LinePolynomial.add LinePolynomial.const LinePolynomial.exists_mul_ne_zero
  cubic rootDifference exists_strict_direction secondRoot_iff point_eq_iff ratio_on_line
  tangentFactor_smul normalPair_surjective from D5.S3.Geometry.Metric.SmarandacheVariableAnchor

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- A nonzero linear form vanishing on the plane of the axis and the anchor. -/
private theorem exists_axis_annihilator (e b : E) :
    ∃ L : E →ₗ[ℝ] ℝ, L ≠ 0 ∧ L e = 0 ∧ L b = 0 := by
  let P := Submodule.span ℝ ({e, b} : Set E)
  have hcard : ({e, b} : Set E).ncard ≤ 2 := by
    simpa using Set.ncard_insert_le e ({b} : Set E)
  have hP : P < ⊤ := by
    apply span_lt_top_of_ncard_lt_finrank (Set.Finite.insert _ (Set.finite_singleton _))
    rw [finrank_euclideanSpace_fin]
    exact hcard.trans_lt (by decide)
  obtain ⟨L, hL, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hP inferInstance
  have vanish {v : E} (hv : v ∈ ({e, b} : Set E)) : L v = 0 := by
    have hmem : L v ∈ P.map L := Submodule.mem_map_of_mem (Submodule.subset_span hv)
    simpa [hmap] using hmem
  exact ⟨L, hL, vanish (by simp), vanish (by simp)⟩

private theorem skew_of_axis_annihilator {e b u : E} (he : e ≠ 0)
    (hb : ∀ t : ℝ, b ≠ t • e) {L : E →ₗ[ℝ] ℝ}
    (hLe : L e = 0) (hLb : L b = 0) (hLu : L u ≠ 0) : Skew e b u := by
  intro x y z h
  have hz : z = 0 := by
    have hL := congrArg L h
    simp only [map_add, map_smul, hLe, hLb, map_zero, smul_eq_mul, mul_zero, zero_add] at hL
    exact (mul_eq_zero.mp hL).resolve_right hLu
  have hxy : x • e + y • b = 0 := by simpa [hz] using h
  have hy : y = 0 := by
    by_contra hy
    apply hb (-x / y)
    have hyb : y • b = (-x) • e := by rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm, hxy]
    apply (smul_right_injective E hy)
    change y • b = y • ((-x / y) • e)
    rwa [smul_smul, mul_div_cancel₀ _ hy]
  have hx : x = 0 :=
    (smul_eq_zero.mp (show x • e = 0 by simpa [hy] using hxy)).resolve_right he
  exact ⟨hx, hy, hz⟩

private theorem exists_direction_with_nonzero_form (f g : AffineQuadric E) (k : ℝ)
    {a h : E} (hh : h ≠ 0) (hf : ∀ u ≠ 0, 0 < f.quad u) (hg : ∀ u ≠ 0, 0 < g.quad u)
    (hn : ¬ ∃ c > 0, ∀ u, g.quad u = c * f.quad u)
    (htrans : Function.Surjective (fun u => (f.normal a u, g.normal a u)))
    {L : E →ₗ[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ u, StrictDirection f g a u ∧ cubic f g k a u ≠ 0 ∧
      tangentFactor f g h u ≠ 0 ∧ L u ≠ 0 := by
  let F := fun u => ((f.normal a u * g.normal a u) * rootDifference f g a u) *
    cubic f g k a u * tangentFactor f g h u
  have hfnp := LinePolynomial.linear (f.normal a)
  have hgnp := LinePolynomial.linear (g.normal a)
  have hfqp := LinePolynomial.quad f
  have hgqp := LinePolynomial.quad g
  have hrd : LinePolynomial (rootDifference f g a) :=
    LinePolynomial.sub (LinePolynomial.mul hgnp hfqp) (LinePolynomial.mul hfnp hgqp)
  have hcu : LinePolynomial (cubic f g k a) :=
    LinePolynomial.add (LinePolynomial.mul hfnp hgqp)
      (LinePolynomial.mul (LinePolynomial.const k) (LinePolynomial.mul hgnp hfqp))
  have htf : LinePolynomial (tangentFactor f g h) :=
    LinePolynomial.sub (LinePolynomial.mul (LinePolynomial.linear (f.bilin h)) hgqp)
      (LinePolynomial.mul (LinePolynomial.linear (g.bilin h)) hfqp)
  have hF : LinePolynomial F :=
    LinePolynomial.mul
      (LinePolynomial.mul (LinePolynomial.mul (LinePolynomial.mul hfnp hgnp) hrd) hcu) htf
  have hFn : ∃ u, F u ≠ 0 := by
    obtain ⟨u, ⟨h₁, h₂, h₁₂⟩, hc, ht⟩ := exists_strict_direction f g k hh hf hg hn htrans
    exact ⟨u, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂)
      (sub_ne_zero.mpr h₁₂.symm)) hc) ht⟩
  have hLn : ∃ u, L u ≠ 0 := by
    by_contra! hzero
    exact hL (LinearMap.ext fun u => hzero u)
  obtain ⟨u, hu⟩ := LinePolynomial.exists_mul_ne_zero hF (LinePolynomial.linear L) hFn hLn
  simp only [F, mul_ne_zero_iff] at hu
  exact ⟨u, ⟨hu.1.1.1.1.1, hu.1.1.1.1.2, (sub_ne_zero.mp hu.1.1.1.2).symm⟩,
    hu.1.1.2, hu.1.2, hu.2⟩

/-- The second intersections and the ratio point on one secant skew to the line
through the two designated centers. The ratio point is away from the anchor
and its actual displacement has nonzero tangent factor. -/
theorem exists_skew_secant (f g : AffineQuadric E) {k : ℝ} (hk : 0 < k)
    {a c₁ c₂ h : E} (hc : c₁ ≠ c₂)
    (hoff : ∀ r : ℝ, a - c₁ ≠ r • (c₂ - c₁))
    (hfa : f.eval a = 0) (hga : g.eval a = 0)
    (htangent : h ≠ 0 ∧ f.normal a h = 0 ∧ g.normal a h = 0)
    (hf : ∀ u ≠ 0, 0 < f.quad u) (hg : ∀ u ≠ 0, 0 < g.quad u)
    (hn : ¬ ∃ c > 0, ∀ u, g.quad u = c * f.quad u)
    (htrans : LinearIndependent ℝ ![f.normal a, g.normal a]) :
    ∃ (u : E) (s t : ℝ) (x : E),
      Skew (c₂ - c₁) (a - c₁) u ∧
      s ≠ 0 ∧ t ≠ 0 ∧ s ≠ t ∧ s + k * t ≠ 0 ∧ tangentFactor f g h u ≠ 0 ∧
      f.eval (a + s • u) = 0 ∧ g.eval (a + t • u) = 0 ∧
      a + s • u ≠ a ∧ a + t • u ≠ a ∧ a + s • u ≠ a + t • u ∧
      x = AffineMap.lineMap (a + s • u) (a + t • u) (k / (1 + k)) ∧
      x ≠ a ∧ tangentFactor f g h (x - a) ≠ 0 := by
  obtain ⟨L, hL, hLe, hLb⟩ := exists_axis_annihilator (c₂ - c₁) (a - c₁)
  obtain ⟨u, ⟨h₁, h₂, h₁₂⟩, hcu, htu, hLu⟩ :=
    exists_direction_with_nonzero_form f g k htangent.1 hf hg hn (normalPair_surjective htrans) hL
  have hsk := skew_of_axis_annihilator (sub_ne_zero.mpr hc.symm) hoff hLe hLb hLu
  have hu : u ≠ 0 := fun he => hLu (by simp [he])
  have hq := (hf u hu).ne'
  have hr := (hg u hu).ne'
  let s := -(f.normal a u) / f.quad u
  let t := -(g.normal a u) / g.quad u
  have hs : s ≠ 0 := div_ne_zero (neg_ne_zero.mpr h₁) hq
  have ht : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr h₂) hr
  have hst : s ≠ t := by
    simpa only [s, t, ne_eq, div_eq_div_iff hq hr, neg_mul, neg_inj] using h₁₂
  have hw : s + k * t ≠ 0 := by
    intro hz
    apply hcu
    dsimp [s, t] at hz
    field_simp [hq, hr] at hz
    unfold cubic
    linarith only [hz]
  let w := (s + k * t) / (1 + k)
  have hw' : w ≠ 0 := div_ne_zero hw (by linarith)
  refine ⟨u, s, t, a + w • u, hsk, hs, ht, hst, hw, htu,
    (secondRoot_iff f hfa hq hs).mpr rfl, (secondRoot_iff g hga hr ht).mpr rfl,
    ?_, ?_, ?_, (ratio_on_line k hk a u s t).symm, ?_, ?_⟩
  · exact fun he => hs ((point_eq_iff hu _ 0).mp (he.trans (by simp)))
  · exact fun he => ht ((point_eq_iff hu _ 0).mp (he.trans (by simp)))
  · exact fun he => hst ((point_eq_iff hu _ _).mp he)
  · exact fun he => hw' ((point_eq_iff hu _ 0).mp (he.trans (by simp)))
  · rw [show a + w • u - a = w • u by abel, tangentFactor_smul]
    exact mul_ne_zero (pow_ne_zero 3 hw') htu

end D5.S3.Geometry.SmarandacheSkewEllipsoid
