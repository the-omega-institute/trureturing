/- GID: D5/S3/Geometry/Convex/MonochromaticEmptyTriangles/ConvexHullFan
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Hull]
   utility: none
   digest: An extreme anchor yields a covering triangulation with pairwise separated input interiors. -/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Extreme
import all D5.S3.Geometry.Convex.MonochromaticEmptyTriangles.SlopeGeometry
import all D5.S3.Geometry.Convex.MonochromaticEmptyTriangles.AnchoredFans

/-! An extreme anchor yields a covering triangulation with pairwise separated input interiors. -/

namespace SlopeFan

private def cross (o u v : Pt) : ℝ :=
  (u.1 - o.1) * (v.2 - o.2) - (u.2 - o.2) * (v.1 - o.1)

private noncomputable def leftWeight (o u v p : Pt) : ℝ := cross o p v / cross o u v

private noncomputable def rightWeight (o u v p : Pt) : ℝ := cross o u p / cross o u v

private theorem oriented_cross_pos {o u v : Pt}
    (hu : o.1 < u.1) (hv : o.1 < v.1) (hs : slope o u < slope o v) :
    0 < cross o u v := by
  have h := (div_lt_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hv)).mp hs
  exact sub_pos.mpr (by simpa only [mul_comm (u.1 - o.1)] using h)

private theorem weight_formula {o u v p : Pt} (hd : cross o u v ≠ 0) :
    p = (1 - leftWeight o u v p - rightWeight o u v p) • o +
      leftWeight o u v p • u + rightWeight o u v p • v := by
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, leftWeight, rightWeight]
    field_simp
    unfold cross
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, leftWeight, rightWeight]
    field_simp
    unfold cross
    ring

private theorem nonneg_leftWeight_iff {o u v p : Pt} (hd : 0 < cross o u v)
    (hv : o.1 < v.1) (hp : o.1 < p.1) :
    0 ≤ leftWeight o u v p ↔ slope o p ≤ slope o v := by
  rw [leftWeight, le_div_iff₀ hd, zero_mul, slope, slope,
    div_le_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr hv)]
  unfold cross
  constructor <;> intro h <;> nlinarith

private theorem nonneg_rightWeight_iff {o u v p : Pt} (hd : 0 < cross o u v)
    (hu : o.1 < u.1) (hp : o.1 < p.1) :
    0 ≤ rightWeight o u v p ↔ slope o u ≤ slope o p := by
  rw [rightWeight, le_div_iff₀ hd, zero_mul, slope, slope,
    div_le_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hp)]
  unfold cross
  constructor <;> intro h <;> nlinarith

private theorem triangle_of_weights {o u v p : Pt} (hd : cross o u v ≠ 0)
    (hu : 0 ≤ leftWeight o u v p) (hv : 0 ≤ rightWeight o u v p)
    (hs : leftWeight o u v p + rightWeight o u v p ≤ 1) :
    p ∈ convexHull ℝ ({o, u, v} : Set Pt) := by
  let a := leftWeight o u v p
  let b := rightWeight o u v p
  let w : Fin 3 → ℝ := ![1 - a - b, a, b]
  let z : Fin 3 → Pt := ![o, u, v]
  apply mem_convexHull_of_exists_fintype w z
  · intro i
    fin_cases i
    · change 0 ≤ 1 - a - b
      linarith
    · exact hu
    · exact hv
  · rw [Fin.sum_univ_three]
    change (1 - a - b) + a + b = 1
    ring
  · intro i
    fin_cases i <;> simp [z]
  · rw [Fin.sum_univ_three]
    exact (weight_formula hd).symm

private theorem convex_weight_sublevel (o u v : Pt) :
    Convex ℝ {p | leftWeight o u v p + rightWeight o u v p ≤ 1} := by
  intro x hx y hy a b ha hb hab
  have hfst : (a • x + b • y).1 - o.1 = a * (x.1 - o.1) + b * (y.1 - o.1) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination o.1 * hab
  have hsnd : (a • x + b • y).2 - o.2 = a * (x.2 - o.2) + b * (y.2 - o.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination o.2 * hab
  have hA : leftWeight o u v (a • x + b • y) =
      a * leftWeight o u v x + b * leftWeight o u v y := by
    unfold leftWeight cross
    rw [hfst, hsnd]
    ring
  have hB : rightWeight o u v (a • x + b • y) =
      a * rightWeight o u v x + b * rightWeight o u v y := by
    unfold rightWeight cross
    rw [hfst, hsnd]
    ring
  change leftWeight o u v (a • x + b • y) + rightWeight o u v (a • x + b • y) ≤ 1
  rw [hA, hB]
  exact
    calc
      _ = a * (leftWeight o u v x + rightWeight o u v x) +
          b * (leftWeight o u v y + rightWeight o u v y) := by ring
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by simpa using hab

private theorem extreme_lower_weight_sum_le {K : Set Pt} (hK : Convex ℝ K)
    {o u v p : Pt} (ho : o ∈ K) (hu : u ∈ K.extremePoints ℝ)
    (hv : v ∈ K) (hp : p ∈ K) (hne : p ≠ u) {a b : ℝ}
    (hformula : p = (1 - a - b) • o + a • u + b • v) (hb : b < 0) :
    a + b ≤ 1 := by
  by_contra! hs
  have ha : 1 < a := by linarith
  have ha₀ : 0 < a := by linarith
  let t : ℝ := 1 / a
  let c : ℝ := -b / a
  let d : ℝ := (a + b - 1) / a
  have ht : 0 < t := one_div_pos.mpr ha₀
  have ht₁ : t < 1 := (div_lt_one ha₀).mpr ha
  have hpos : 0 < 1 - t := sub_pos.mpr ht₁
  have hc : 0 ≤ c := div_nonneg (neg_nonneg.mpr hb.le) ha₀.le
  have hd : 0 ≤ d := div_nonneg (by linarith) ha₀.le
  have hsum : c + d = 1 - t := by
    dsimp [c, d, t]
    field_simp
    ring
  let z : Pt := (c / (1 - t)) • v + (d / (1 - t)) • o
  have hz : z ∈ K :=
    hK hv ho (div_nonneg hc hpos.le) (div_nonneg hd hpos.le)
      (by rw [← add_div, hsum, div_self hpos.ne'])
  have hcomb : t • p + (1 - t) • z = u := by
    have hz' : (1 - t) • z = c • v + d • o := by
      dsimp [z]
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
    rw [hz', hformula]
    apply Prod.ext
    · simp only [Prod.fst_add]
      dsimp [t, c, d]
      field_simp
      ring
    · simp only [Prod.snd_add]
      dsimp [t, c, d]
      field_simp
      ring
  have hseg : u ∈ openSegment ℝ p z := ⟨t, 1 - t, ht, hpos, by ring, hcomb⟩
  exact hne ((mem_extremePoints_iff_left.mp hu).2 p hp z hz hseg)

private theorem extreme_support_of_slope_gap {K : Set Pt} (hK : Convex ℝ K)
    {o u v p : Pt} (ho : o ∈ K) (hu : u ∈ K.extremePoints ℝ)
    (hv : v ∈ K.extremePoints ℝ) (hp : p ∈ K)
    (hu₁ : o.1 < u.1) (hv₁ : o.1 < v.1) (horder : slope o u < slope o v)
    (hgap : p = o ∨ o.1 < p.1 ∧
      (slope o p < slope o u ∨ p = u ∨ p = v ∨ slope o v < slope o p)) :
    leftWeight o u v p + rightWeight o u v p ≤ 1 := by
  have hd := oriented_cross_pos hu₁ hv₁ horder
  rcases hgap with rfl | ⟨hpos, hgap⟩
  · simp [leftWeight, rightWeight, cross]
  rcases hgap with hbelow | rfl | rfl | habove
  · have hb : rightWeight o u v p < 0 := lt_of_not_ge
      (fun h => hbelow.not_ge ((nonneg_rightWeight_iff hd hu₁ hpos).mp h))
    have hne : p ≠ u := fun he => (lt_irrefl _) (he ▸ hbelow)
    exact extreme_lower_weight_sum_le hK ho hu hv.1 hp hne (weight_formula hd.ne') hb
  · unfold leftWeight rightWeight
    rw [div_self hd.ne', show cross o p p = 0 by unfold cross; ring, zero_div, add_zero]
  · unfold leftWeight rightWeight
    rw [div_self hd.ne', show cross o p p = 0 by unfold cross; ring, zero_div, zero_add]
  · have ha : leftWeight o u v p < 0 := lt_of_not_ge
      (fun h => habove.not_ge ((nonneg_leftWeight_iff hd hv₁ hpos).mp h))
    have hne : p ≠ v := fun he => (lt_irrefl _) (he ▸ habove)
    have hformula : p = (1 - rightWeight o u v p - leftWeight o u v p) • o +
        rightWeight o u v p • v + leftWeight o u v p • u := by
      have h₁ := weight_formula (u := u) (v := v) (p := p) hd.ne'
      simpa only [sub_sub, add_comm (leftWeight o u v p) (rightWeight o u v p), add_assoc,
        add_comm (leftWeight o u v p • u) (rightWeight o u v p • v)] using h₁
    have hs := extreme_lower_weight_sum_le hK ho hv hu.1 hp hne hformula ha
    linarith

end SlopeFan

namespace SlopeFan

namespace OrderedSide

variable {H : Finset Pt} {o : Pt} (S : OrderedSide H o true)

private theorem bracket (hm : 2 ≤ S.length) {x : ℝ}
    (hlo : slope o (S.point (S.first (by omega))) ≤ x)
    (hhi : x ≤ slope o (S.point (S.last (by omega)))) :
    ∃ i : Fin (S.length - 1),
      slope o (S.point (before i)) ≤ x ∧ x ≤ slope o (S.point (after i)) := by
  classical
  let good := (Finset.univ : Finset (Fin S.length)).filter (fun j => slope o (S.point j) ≤ x)
  have hg₀ : good.Nonempty :=
    ⟨S.first (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩⟩
  let j := good.max' hg₀
  have hj : slope o (S.point j) ≤ x := (Finset.mem_filter.mp (Finset.max'_mem good hg₀)).2
  by_cases hed : (j : ℕ) < S.length - 1
  · let i : Fin (S.length - 1) := ⟨j, hed⟩
    have hi : before i = j := rfl
    have hnext : ¬ slope o (S.point (after i)) ≤ x := by
      intro hn
      have hj' : after i ≤ j := Finset.le_max' good _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      change (j : ℕ) + 1 ≤ (j : ℕ) at hj'
      omega
    exact ⟨i, hi.symm ▸ hj, (lt_of_not_ge hnext).le⟩
  · let i : Fin (S.length - 1) := ⟨S.length - 2, by omega⟩
    have hjLast : j = S.last (by omega) := by
      apply Fin.ext
      change (j : ℕ) = S.length - 1
      omega
    have hiR : after i = S.last (by omega) := by
      apply Fin.ext
      change S.length - 2 + 1 = S.length - 1
      omega
    refine ⟨i, ?_, hiR.symm ▸ hhi⟩
    have hidx : before i ≤ j := by
      rw [hjLast]
      change S.length - 2 ≤ S.length - 1
      omega
    exact (S.order.monotone hidx).trans hj

private theorem hull_in_slope_band (hm : 0 < S.length)
    (_ho : o ∈ H) (hside : ∀ p ∈ H, p ≠ o → o.1 < p.1) :
    convexHull ℝ (H : Set Pt) ⊆
      wedge o (slope o (S.point (S.first hm))) (slope o (S.point (S.last hm))) := by
  apply convexHull_min _ (convex_wedge _ _ _)
  intro p hp
  by_cases hpo : p = o
  · subst p
    simp [wedge]
  obtain ⟨j, rfl⟩ := S.covers p hp (hside p hp hpo)
  have hs : 0 < (S.point j).1 - o.1 := sub_pos.mpr (S.side j)
  refine ⟨hs.le, ?_, ?_⟩
  · exact (le_div_iff₀ hs).mp (S.first_le hm j)
  · exact (div_le_iff₀ hs).mp (S.le_last hm j)

private theorem support_between_neighbors
    (ho : o ∈ H) (hside : ∀ p ∈ H, p ≠ o → o.1 < p.1)
    (hext : ∀ p ∈ H, p ∈ (convexHull ℝ (H : Set Pt)).extremePoints ℝ)
    (i : Fin (S.length - 1)) :
    convexHull ℝ (H : Set Pt) ⊆
      {p | leftWeight o (S.point (before i)) (S.point (after i)) p +
        rightWeight o (S.point (before i)) (S.point (after i)) p ≤ 1} := by
  apply convexHull_min _ (convex_weight_sublevel _ _ _)
  intro p hp
  refine extreme_support_of_slope_gap (convex_convexHull ℝ _) (subset_convexHull ℝ _ ho)
    (hext _ (S.member _)) (hext _ (S.member _)) (subset_convexHull ℝ _ hp)
    (S.side _) (S.side _) (S.endpoints_order i) ?_
  by_cases he : p = o
  · exact Or.inl he
  have hs := hside p hp he
  refine Or.inr ⟨hs, ?_⟩
  by_cases hbelow : slope o p < slope o (S.point (before i))
  · exact Or.inl hbelow
  by_cases habove : slope o (S.point (after i)) < slope o p
  · exact Or.inr (Or.inr (Or.inr habove))
  rcases S.no_gap i hp hs (le_of_not_gt hbelow) (le_of_not_gt habove) with hu | hv
  · exact Or.inr (Or.inl hu)
  · exact Or.inr (Or.inr (Or.inl hv))

private theorem triangles_cover_hull (hlen : 2 ≤ S.length)
    (ho : o ∈ H) (hside : ∀ p ∈ H, p ≠ o → o.1 < p.1)
    (hext : ∀ p ∈ H, p ∈ (convexHull ℝ (H : Set Pt)).extremePoints ℝ)
    {p : Pt} (hp : p ∈ convexHull ℝ (H : Set Pt)) :
    ∃ T ∈ S.triangles, p ∈ convexHull ℝ (T : Set Pt) := by
  classical
  by_cases hpo : p = o
  · subst p
    let i : Fin (S.length - 1) := ⟨0, by omega⟩
    exact ⟨S.triangle i, S.mem_triangles.mpr ⟨i, rfl⟩,
      subset_convexHull ℝ _ (S.triangle_valid ho i).1⟩
  · obtain ⟨hpos, hmin, hmax⟩ :=
      slope_in_wedge (S.hull_in_slope_band (by omega) ho hside hp) hpo
    obtain ⟨i, hleft, hright⟩ := S.bracket hlen hmin hmax
    have hd := oriented_cross_pos (S.side (before i)) (S.side (after i)) (S.endpoints_order i)
    refine ⟨S.triangle i, S.mem_triangles.mpr ⟨i, rfl⟩, ?_⟩
    rw [triangle, coe_tri]
    exact triangle_of_weights hd.ne'
      ((nonneg_leftWeight_iff hd (S.side _) hpos).mpr hright)
      ((nonneg_rightWeight_iff hd (S.side _) hpos).mpr hleft)
      (S.support_between_neighbors ho hside hext i hp)

private theorem common_vertex_of_le {X : Finset Pt} (hX : GeneralCloud X) (hHX : H ⊆ X)
    (ho : o ∈ H) {i j : Fin (S.length - 1)} (hij : i < j) {p : Pt} (hpX : p ∈ X)
    (hpi : p ∈ convexHull ℝ (S.triangle i : Set Pt))
    (hpj : p ∈ convexHull ℝ (S.triangle j : Set Pt)) :
    p ∈ S.triangle i ∧ p ∈ S.triangle j := by
  classical
  by_cases hpo : p = o
  · subst p
    exact ⟨(S.triangle_valid ho i).1, (S.triangle_valid ho j).1⟩
  simp only [triangle, coe_tri] at hpi hpj
  have hseq : after i ≤ before j := Nat.succ_le_of_lt hij
  obtain ⟨hpos, hsi, hsj⟩ :=
    intersection_slopes (S.side (before i)) (S.side (after i)) (S.side (before j)) (S.side (after j))
      (S.endpoints_order i).le (S.endpoints_order j).le (S.order.monotone hseq) hpi hpj hpo
  have eq_of_shared_slope (k : Fin S.length) (hk : slope o p = slope o (S.point k)) :
      p = S.point k := by
    by_contra hpne
    exact hX (hHX ho) (hHX (S.member k)) hpX (onSide_ne (S.side k)).symm (fun he => hpo he.symm) (fun he => hpne he.symm)
      (shared_slope_collinear hpos (S.side k) hk)
  exact ⟨by simp [triangle, tri, eq_of_shared_slope _ hsi],
    by simp [triangle, tri, eq_of_shared_slope _ hsj]⟩

private theorem triangles_separate {X : Finset Pt} (hX : GeneralCloud X) (hHX : H ⊆ X)
    (ho : o ∈ H) {C D : Finset Pt} (hC : C ∈ S.triangles) (hD : D ∈ S.triangles)
    (hne : C ≠ D) {p : Pt} (hpX : p ∈ X)
    (hpC : p ∈ convexHull ℝ (C : Set Pt)) (hpD : p ∈ convexHull ℝ (D : Set Pt)) :
    p ∈ C ∧ p ∈ D := by
  obtain ⟨i, rfl⟩ := S.mem_triangles.mp hC
  obtain ⟨j, rfl⟩ := S.mem_triangles.mp hD
  rcases lt_trichotomy i j with hi | rfl | hj
  · exact S.common_vertex_of_le hX hHX ho hi hpX hpC hpD
  · exact False.elim (hne rfl)
  · exact (S.common_vertex_of_le hX hHX ho hj hpX hpD hpC).symm

end OrderedSide

private theorem normalized_hull_fan {X R H : Finset Pt} {o : Pt}
    (hX : GeneralCloud X) (hRX : R ⊆ X) (hHR : H ⊆ R) (ho : o ∈ H) (hH : 3 ≤ H.card)
    (hside : ∀ p ∈ H, p ≠ o → o.1 < p.1)
    (hHull : (R : Set Pt) ⊆ convexHull ℝ (H : Set Pt))
    (hext : ∀ p ∈ H, p ∈ (convexHull ℝ (H : Set Pt)).extremePoints ℝ) :
    ∃ D : CellCover X R H (H : Set Pt), D.cells.card = H.card - 2 := by
  classical
  let S := orderedHalf hX (hHR.trans hRX) ho true
  have hh : half H o true = H.erase o := by
    ext p
    rw [mem_half, Finset.mem_erase]
    exact ⟨fun h => ⟨onSide_ne h.2, h.1⟩, fun h => ⟨h.2, hside p h.2 h.1⟩⟩
  have hlen : S.length = H.card - 1 := by
    change (orderedHalf hX (hHR.trans hRX) ho true).length = _
    rw [orderedHalf_length, hh, Finset.card_erase_of_mem ho]
  have hlen' : 2 ≤ S.length := by omega
  have hv (T : Finset Pt) (hT : T ∈ S.triangles) : TriValid H o T := by
    obtain ⟨i, rfl⟩ := S.mem_triangles.mp hT
    exact S.triangle_valid ho i
  refine ⟨⟨S.triangles, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro T hT p hp
    have hp' : p ∈ (T : Set Pt) := hp
    rw [← (hv T hT).2.2] at hp'
    exact hp'.1
  · intro T hT
    exact (hv T hT).2.1
  · intro T hT
    exact ⟨o, (hv T hT).1, ho⟩
  · intro p hp _
    exact S.triangles_cover_hull hlen' ho hside hext (hHull hp)
  · intro C hC E hE hne p hp hpC hpE
    exact S.triangles_separate hX (hHR.trans hRX) ho hC hE hne hp hpC hpE
  · rw [S.triangles_card, hlen]
    omega

end SlopeFan

namespace SlopeFan

private theorem exists_injective_shear_projection (X : Finset Pt) :
    ∃ a : ℝ, Set.InjOn (fun p => (shear a p).1) (X : Set Pt) := by
  classical
  let Y := (X.product X).image (fun t : Pt × Pt => t.1 - t.2)
  obtain ⟨a, ha⟩ := exists_generic_axis Y (0 : Pt)
  refine ⟨a, ?_⟩
  intro p hp q hq hpq
  by_contra hne
  have hm : p - q ∈ Y :=
    Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
  have he := ha (p - q) hm (sub_ne_zero.mpr hne)
  apply he
  change p.1 + a * p.2 = q.1 + a * q.2 at hpq
  change p.1 - q.1 - 0 + a * (p.2 - q.2 - 0) = 0
  linarith

private theorem extreme_image {K : Set Pt} {p : Pt} (hp : p ∈ K.extremePoints ℝ)
    (f : Pt →ₗ[ℝ] Pt) (hf : Function.Injective f) :
    f p ∈ (f '' K).extremePoints ℝ := by
  apply mem_extremePoints_iff_left.mpr
  refine ⟨⟨p, hp.1, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hseg
  rw [openSegment_eq_image] at hseg
  obtain ⟨t, ht, he⟩ := hseg
  have he' : (1 - t) • a + t • b = p :=
    hf (by simpa only [map_add, map_smul] using he)
  have hseg' : p ∈ openSegment ℝ a b :=
    (openSegment_eq_image ℝ a b).symm ▸ (show p ∈ _ from ⟨t, ht, he'⟩)
  exact congrArg f ((mem_extremePoints_iff_left.mp hp).2 a ha b hb hseg')

private theorem image_finset_injective (f : Pt →ₗ[ℝ] Pt) (hf : Function.Injective f) :
    Function.Injective (fun T : Finset Pt => T.image f) := by
  classical
  intro C D he
  have hs (U V : Finset Pt) (hUV : U.image f = V.image f) : U ⊆ V := by
    intro x hx
    have hx' : f x ∈ U.image f := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [hUV] at hx'
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx'
    exact hf hxy ▸ hy
  exact Finset.Subset.antisymm (hs C D he) (hs D C he.symm)

private theorem mem_image_hull {T : Finset Pt} {p : Pt}
    (f : Pt →ₗ[ℝ] Pt) (hf : Function.Injective f) :
    f p ∈ convexHull ℝ (T.image f : Set Pt) ↔ p ∈ convexHull ℝ (T : Set Pt) := by
  classical
  rw [Finset.coe_image, ← f.image_convexHull]
  constructor
  · rintro ⟨q, hq, hpq⟩
    exact hf hpq ▸ hq
  · intro h
    exact ⟨p, h, rfl⟩

private noncomputable def CellCover.map {X R B : Finset Pt} {A : Set Pt}
    (D : CellCover X R B A) (f : Pt →ₗ[ℝ] Pt) (hf : Function.Injective f) :
    CellCover (X.image f) (R.image f) (B.image f) (f '' A) := by
  classical
  let transform (C : Finset Pt) := C.image f
  refine ⟨D.cells.image transform, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.image_mono f (D.vertices E hE)
  · intro C hC
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC
    exact (Finset.card_image_of_injective E hf).trans (D.card_three E hE)
  · intro C hC
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨a, ha, haA⟩ := D.incident E hE
    exact ⟨f a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ⟨a, haA, rfl⟩⟩
  · intro p hp hB
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨C, hC, hpC⟩ := D.covers x hx (fun h => hB (Finset.mem_image.mpr ⟨x, h, rfl⟩))
    exact ⟨transform C, Finset.mem_image.mpr ⟨C, hC, rfl⟩, (mem_image_hull f hf).mpr hpC⟩
  · intro C hC E hE hne p hp hpC hpE
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hxT, hxU⟩ := D.separate T hT U hU (fun he => hne (congrArg transform he))
      x hx ((mem_image_hull f hf).mp hpC) ((mem_image_hull f hf).mp hpE)
    exact ⟨Finset.mem_image.mpr ⟨x, hxT, rfl⟩, Finset.mem_image.mpr ⟨x, hxU, rfl⟩⟩

private theorem CellCover.card_map {X R B : Finset Pt} {A : Set Pt}
    (D : CellCover X R B A) (f : Pt →ₗ[ℝ] Pt) (hf : Function.Injective f) :
    (D.map f hf).cells.card = D.cells.card := by
  classical
  exact Finset.card_image_of_injective D.cells (image_finset_injective f hf)

private theorem outer_cells_exist {X R H : Finset Pt}
    (hX : GeneralCloud X) (hRX : R ⊆ X) (hHR : H ⊆ R) (hH : 3 ≤ H.card)
    (hHull : (R : Set Pt) ⊆ convexHull ℝ (H : Set Pt))
    (hext : ∀ p ∈ H, p ∈ (convexHull ℝ (H : Set Pt)).extremePoints ℝ) :
    ∃ D : CellCover X R H (H : Set Pt), D.cells.card = H.card - 2 := by
  classical
  obtain ⟨a, ha⟩ := exists_injective_shear_projection X
  let f := shear a
  let g := shear (-a)
  have hf : Function.Injective f := shear_injective a
  have hg : Function.Injective g := shear_injective (-a)
  have hgf : Function.LeftInverse g f := shear_undo a
  let X' := X.image f
  let R' := R.image f
  let H' := H.image f
  have hcard : H'.card = H.card := Finset.card_image_of_injective H hf
  have hn : H'.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  obtain ⟨o, ho, hmin⟩ := Finset.exists_min_image H' Prod.fst hn
  have hside : ∀ p ∈ H', p ≠ o → o.1 < p.1 := by
    intro p hp hne
    apply lt_of_le_of_ne (hmin p hp)
    intro he
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨o₀, ho₀, rfl⟩ := Finset.mem_image.mp ho
    exact hne (congrArg f (ha (hRX (hHR hp₀)) (hRX (hHR ho₀)) he.symm))
  have hHull' : (R' : Set Pt) ⊆ convexHull ℝ (H' : Set Pt) := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact (mem_image_hull f hf).mpr (hHull hr)
  have hext' : ∀ p ∈ H', p ∈ (convexHull ℝ (H' : Set Pt)).extremePoints ℝ := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have hex := extreme_image (hext z hz) f hf
    rwa [f.image_convexHull, ← Finset.coe_image] at hex
  obtain ⟨D, hD⟩ := normalized_hull_fan (general_image hX f g hgf) (Finset.image_mono f hRX)
    (Finset.image_mono f hHR) ho (hcard.symm ▸ hH) hside hHull' hext'
  have hmap (S : Finset Pt) : (S.image f).image g = S := by
    rw [Finset.image_image, show g ∘ f = id from funext hgf, Finset.image_id]
  have hA : g '' (H' : Set Pt) = (H : Set Pt) := by
    rw [← Finset.coe_image]
    exact congrArg (fun C : Finset Pt => (C : Set Pt)) (hmap H)
  have hfam : ∃ E : CellCover (X'.image g) (R'.image g) (H'.image g) (g '' (H' : Set Pt)),
      E.cells.card = H.card - 2 := ⟨D.map g hg, (D.card_map g hg).trans (hcard ▸ hD)⟩
  rwa [hmap X, hmap R, hmap H, hA] at hfam

end SlopeFan
