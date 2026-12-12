/- GID: D5/S3/Analytic/Convexity/PointwiseDerivativeLimit
   generality: G
   mirror-B: D5/B/S3/Analytic/Convexity/PointwiseDerivativeLimit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pointwise convergence of eventually convex functions implies convergence of their derivatives at a fixed interior point. -/

import Mathlib.Analysis.Convex.Deriv

open Filter Set
open scoped Topology

namespace D5.S3.Analytic.Convexity.PointwiseDerivativeLimit

/-- The ordinary derivatives of an eventually convex family converge at an interior point
where the family is eventually differentiable and the pointwise limit is differentiable. -/
theorem tendsto_deriv_of_convexOn {ι : Type*} {l : Filter ι} {S : Set ℝ} {x : ℝ}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (hx : x ∈ interior S)
    (hF : ∀ᶠ i in l, ConvexOn ℝ S (F i) ∧ DifferentiableAt ℝ (F i) x)
    (hlim : ∀ y ∈ S, Tendsto (fun i => F i y) l (𝓝 (f y)))
    (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun i => deriv (F i) x) l (𝓝 (deriv f x)) := by
  have hxS := interior_subset hx
  have hS : S ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  obtain ⟨hleft, hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hf.hasDerivAt
  have secantLimit (u v : ℝ) (hu : u ∈ S) (hv : v ∈ S) :
      Tendsto (fun i => slope (F i) u v) l (𝓝 (slope f u v)) := by
    simpa only [slope_def_field] using ((hlim v hv).sub (hlim u hu)).div_const (v - u)
  refine (nhds_basis_Ioo (deriv f x)).tendsto_right_iff.2 ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  have hs : ∀ᶠ y in 𝓝 x, y ∈ S := hS
  have hchooseLeft : ∀ᶠ y in 𝓝[<] x, (y ∈ S ∧ a < slope f x y) ∧ y < x :=
    ((hs.filter_mono nhdsWithin_le_nhds).and ((tendsto_order.1 hleft).1 a ha)).and
      eventually_mem_nhdsWithin
  have hchooseRight : ∀ᶠ y in 𝓝[>] x, (y ∈ S ∧ slope f x y < b) ∧ x < y :=
    ((hs.filter_mono nhdsWithin_le_nhds).and ((tendsto_order.1 hright).2 b hb)).and
      eventually_mem_nhdsWithin
  obtain ⟨u, ⟨hu, hau⟩, hux⟩ := hchooseLeft.exists
  obtain ⟨v, ⟨hv, hvb⟩, hxv⟩ := hchooseRight.exists
  rw [slope_comm f x u] at hau
  have hl := (tendsto_order.1 (secantLimit u x hu hxS)).1 a hau
  have hr := (tendsto_order.1 (secantLimit x v hxS hv)).2 b hvb
  filter_upwards [hF, hl, hr] with i hi hai hib
  exact ⟨hai.trans_le (hi.1.slope_le_deriv hu hxS hux hi.2),
    (hi.1.deriv_le_slope hxS hv hxv hi.2).trans_lt hib⟩

end D5.S3.Analytic.Convexity.PointwiseDerivativeLimit
