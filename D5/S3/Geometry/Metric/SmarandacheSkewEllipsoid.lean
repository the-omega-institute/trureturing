/- GID: D5/S3/Geometry/Metric/SmarandacheSkewEllipsoid
   generality: G
   mirror-B: D5/B/S3/Geometry/Metric/SmarandacheSkewEllipsoid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict ellipsoid secant ratios for secants skew to the center axis. -/

import D5.S3.Geometry.Metric.SmarandacheSkewSphereLocus
import D5.S3.Geometry.Metric.SmarandacheVariableAnchor

/-! A transverse common anchor off the center axis admits a skew strict
secant whose ratio point has nonzero tangent factor. A regular common arc
supplies such an anchor, and skewness persists along the implicit selector for
nearby ratio points. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Geometry.SmarandacheSkewEllipsoid

open SmarandacheSkewSphereLocus (Skew)
open SmarandacheVariableAnchor
open Filter Set
open scoped Topology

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

private theorem eventually_independent_normals (f g : AffineQuadric E) {a : E}
    (htrans : LinearIndependent ℝ ![f.normal a, g.normal a]) :
    ∀ᶠ b in 𝓝 a, LinearIndependent ℝ ![f.normal b, g.normal b] := by
  let T : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  have hnormal (F : AffineQuadric E) : Continuous (fun b => T (F.normal b)) := by
    change Continuous (fun b => (2 : ℝ) • F.bilin.toContinuousBilinearMap b + T F.linear)
    exact (F.bilin.toContinuousBilinearMap.continuous.const_smul (2 : ℝ)).add continuous_const
  let N : E → Fin 2 → E →L[ℝ] ℝ := fun b => ![T (f.normal b), T (g.normal b)]
  have hN : Continuous N := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hnormal f
    · exact hnormal g
  have hli (b : E) : LinearIndependent ℝ (N b) ↔
      LinearIndependent ℝ ![f.normal b, g.normal b] := by
    have he : N b = T ∘ ![f.normal b, g.normal b] := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact T.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr T.injective)
  exact (hN.continuousAt.eventually ((hli a).mpr htrans).eventually).mono
    (fun b hb => (hli b).mp hb)

private theorem finite_axis_zeros (f : AffineQuadric E) {c e : E} (hq : f.quad e ≠ 0) :
    {b : E | f.eval b = 0 ∧ ∃ r : ℝ, b - c = r • e}.Finite := by
  let p : Polynomial ℝ :=
    Polynomial.C (f.eval c) +
      Polynomial.X * (Polynomial.X * Polynomial.C (f.quad e) + Polynomial.C (f.normal c e))
  have hp : p ≠ 0 := by
    intro hp
    have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff 2) hp
    exact hq (by simpa [p, Polynomial.coeff_X_mul] using hcoeff)
  apply ((Polynomial.finite_setOfPred_isRoot hp).image (fun r => c + r • e)).subset
  rintro b ⟨hb, r, hr⟩
  have hbr : c + r • e = b := by rw [← hr]; abel
  refine ⟨r, ?_, hbr⟩
  change p.eval r = 0
  have hz : f.eval (c + r • e) = 0 := by rwa [hbr]
  rw [eval_on_line] at hz
  simpa [p, mul_comm r (f.quad e)] using hz

private theorem exists_off_axis_transverse (f g : AffineQuadric E) {c₁ c₂ a : E}
    (hc : c₁ ≠ c₂) (hf : ∀ u ≠ 0, 0 < f.quad u)
    (hfa : f.eval a = 0) (hga : g.eval a = 0)
    (htrans : LinearIndependent ℝ ![f.normal a, g.normal a]) :
    ∃ b, f.eval b = 0 ∧ g.eval b = 0 ∧ LinearIndependent ℝ ![f.normal b, g.normal b] ∧
      (∀ r : ℝ, b - c₁ ≠ r • (c₂ - c₁)) := by
  obtain ⟨A, h, hA₀, hh, hA, _, _, hcommon⟩ :=
    exists_commonArc f g finrank_euclideanSpace_fin hfa hga (normalPair_surjective htrans)
  let S := {b : E | f.eval b = 0 ∧ ∃ r : ℝ, b - c₁ = r • (c₂ - c₁)}
  have hfinite : S.Finite := finite_axis_zeros f (hf _ (sub_ne_zero.mpr hc.symm)).ne'
  have hclosed : IsClosed (S \ {a}) :=
    (hfinite.subset Set.sdiff_subset).isClosed
  have havoid : ∀ᶠ t in 𝓝 0, A t ∉ S \ {a} :=
    hA.hasDerivAt.continuousAt.tendsto.eventually
      (hclosed.isOpen_compl.mem_nhds (by simp [hA₀]))
  let L : E →L[ℝ] ℝ := (innerₗ E h).toContinuousLinearMap
  have hLa : L h ≠ 0 := (real_inner_self_pos.mpr hh).ne'
  have hderiv : HasDerivAt (fun t => L (A t)) (L h) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hA.hasDerivAt
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), A t ≠ a := by
    filter_upwards [hderiv.eventually_ne (c := L a) hLa] with t ht
    exact fun he => ht (congrArg L he)
  have htrans_near : ∀ᶠ t in 𝓝 0, LinearIndependent ℝ ![f.normal (A t), g.normal (A t)] := by
    have ht : Tendsto A (𝓝 0) (𝓝 a) := hA₀ ▸ hA.hasDerivAt.continuousAt.tendsto
    exact ht.eventually (eventually_independent_normals f g htrans)
  have hex : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      (f.eval (A t) = 0 ∧ g.eval (A t) = 0) ∧
      LinearIndependent ℝ ![f.normal (A t), g.normal (A t)] ∧ A t ∉ S := by
    filter_upwards [hcommon.filter_mono nhdsWithin_le_nhds,
      htrans_near.filter_mono nhdsWithin_le_nhds,
      havoid.filter_mono nhdsWithin_le_nhds, hne] with t htc htt hta htn
    exact ⟨htc, htt, fun htS => hta ⟨htS, htn⟩⟩
  obtain ⟨t, ⟨htf, htg⟩, htt, hto⟩ := hex.exists
  exact ⟨A t, htf, htg, htt, fun r hr => hto ⟨htf, r, hr⟩⟩

/-- Attainment by one line through the actual anchor and the two distinct
endpoints, with that same line skew to the axis through the centers. -/
def SkewAttainsAt (f g : AffineQuadric E) (c₁ c₂ : E) (k : ℝ) (a x : E) : Prop :=
  f.eval a = 0 ∧ g.eval a = 0 ∧
    ∃ (u : E) (s t : ℝ),
      Skew (c₂ - c₁) (a - c₁) u ∧
      f.eval (a + s • u) = 0 ∧ g.eval (a + t • u) = 0 ∧
      a + s • u ≠ a ∧ a + t • u ≠ a ∧ a + s • u ≠ a + t • u ∧
      x = (1 + k)⁻¹ • ((a + s • u) + k • (a + t • u))

private theorem skew_smul {e b u : E} (hs : Skew e b u) {r : ℝ} (hr : r ≠ 0) :
    Skew e b (r • u) := by
  intro x y z hz
  rw [smul_smul] at hz
  obtain ⟨hx, hy, hz⟩ := hs _ _ _ hz
  exact ⟨hx, hy, (mul_eq_zero.mp hz).resolve_right hr⟩

private theorem skew_iff_linearIndependent {e b u : E} :
    Skew e b u ↔ LinearIndependent ℝ ![e, b, u] := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hs a ha i
    obtain ⟨h₀, h₁, h₂⟩ := hs (a 0) (a 1) (a 2)
      (by simpa [Fin.sum_univ_three, add_assoc] using ha)
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · intro hs x y z h
    have hz := hs ![x, y, z] (by simpa [Fin.sum_univ_three, add_assoc] using h)
    exact ⟨hz 0, hz 1, hz 2⟩

private theorem eventually_skew_displacement {a x c₁ c₂ : E}
    (hs : Skew (c₂ - c₁) (a - c₁) (x - a)) :
    ∀ᶠ p : E × E in 𝓝 (a, x), Skew (c₂ - c₁) (p.1 - c₁) (p.2 - p.1) := by
  let N : E × E → Fin 3 → E := fun p => ![c₂ - c₁, p.1 - c₁, p.2 - p.1]
  have hN : Continuous N := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_fst.sub continuous_const
    · exact continuous_snd.sub continuous_fst
  exact (hN.continuousAt.eventually (skew_iff_linearIndependent.mp hs).eventually).mono
    (fun _ hb => skew_iff_linearIndependent.mpr hb)

private theorem skewAttainsAt_of_displacement (f g : AffineQuadric E) {c₁ c₂ a x : E}
    {k : ℝ} (hk : 0 < k) (hx : x ≠ a) (hatt : AttainsAt f g k a x)
    (hsk : Skew (c₂ - c₁) (a - c₁) (x - a)) : SkewAttainsAt f g c₁ c₂ k a x := by
  obtain ⟨hfa, hga, u, s, t, hfs, hgt, hs, ht, hst, hxratio⟩ := hatt
  let w := (s + k * t) / (1 + k)
  have hd : x - a = w • u := by rw [hxratio, ratio_on_line k hk]; abel
  have hw : w ≠ 0 := by
    intro hw
    exact hx (sub_eq_zero.mp (by rw [hd, hw, zero_smul]))
  have hs' := skew_smul hsk (inv_ne_zero hw)
  rw [hd, smul_smul, inv_mul_cancel₀ hw, one_smul] at hs'
  exact ⟨hfa, hga, u, s, t, hs', hfs, hgt, hs, ht, hst,
    hxratio.trans (ratio_eq_weighted k hk _ _)⟩

/-- Two ellipsoids with distinct centers, nonproportional positive definite
quadratic parts and a transverse common point have an open set of strict
secant ratio points on lines skew to their center axis. A center is specified
by the vanishing of the translated linear term. -/
theorem interior_nonempty_euclidean (f g : AffineQuadric E) {k : ℝ} (hk : 0 < k)
    {c₁ c₂ : E} (hcenters : f.normal c₁ = 0 ∧ g.normal c₂ = 0 ∧ c₁ ≠ c₂)
    (hf : ∀ u ≠ 0, 0 < f.quad u) (hg : ∀ u ≠ 0, 0 < g.quad u)
    (hn : ¬ ∃ c > 0, ∀ u, g.quad u = c * f.quad u)
    {a : E} (hfa : f.eval a = 0) (hga : g.eval a = 0)
    (htrans : LinearIndependent ℝ ![f.normal a, g.normal a]) :
    (interior {x | ∃ b, SkewAttainsAt f g c₁ c₂ k b x}).Nonempty := by
  obtain ⟨b, hfb, hgb, hbtrans, hboff⟩ :=
    exists_off_axis_transverse f g hcenters.2.2 hf hfa hga htrans
  obtain ⟨A, h, hA₀, hh, hA, hft, hgt, hcommon⟩ :=
    exists_commonArc f g finrank_euclideanSpace_fin hfb hgb (normalPair_surjective hbtrans)
  obtain ⟨L, hL, hLe, hLb⟩ := exists_axis_annihilator (c₂ - c₁) (b - c₁)
  obtain ⟨x, hx, hmem, htf, hLx⟩ :=
    exists_attainsAt_with_linear_guard f g hk L hh hfb hgb hf hg hn (normalPair_surjective hbtrans)
  have hsk : Skew (c₂ - c₁) (b - c₁) (x - b) :=
    skew_of_axis_annihilator (sub_ne_zero.mpr hcenters.2.2.symm) hboff hLe hLb (hLx hL)
  subst b
  refine ⟨x, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact (eventually_attains_near_arc_with_condition f g hk hA x hcommon hft hgt hf hg hx hmem htf
    (eventually_skew_displacement hsk)).mono
    (fun _ ⟨b, hy, hb, hskew⟩ => ⟨b, skewAttainsAt_of_displacement f g hk hy hb hskew⟩)

end D5.S3.Geometry.SmarandacheSkewEllipsoid
