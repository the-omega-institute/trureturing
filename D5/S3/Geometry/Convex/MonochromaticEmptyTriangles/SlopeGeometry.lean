/- GID: D5/S3/Geometry/Convex/MonochromaticEmptyTriangles/SlopeGeometry
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Hull]
   utility: none
   digest: Ordered rays determine empty fan triangles and control their intersections. -/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import Mathlib.Data.List.Sort

/-! Ordered rays determine empty fan triangles and control their intersections. -/

namespace SlopeFan

private abbrev Pt := ℝ × ℝ

private noncomputable def slope (o p : Pt) : ℝ := (p.2 - o.2) / (p.1 - o.1)

private def wedge (o : Pt) (lo hi : ℝ) : Set Pt :=
  {p | 0 ≤ p.1 - o.1 ∧ lo * (p.1 - o.1) ≤ p.2 - o.2 ∧ p.2 - o.2 ≤ hi * (p.1 - o.1)}

private theorem convex_wedge (o : Pt) (lo hi : ℝ) : Convex ℝ (wedge o lo hi) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₀, hx₁, hx₂⟩ := hx
  obtain ⟨hy₀, hy₁, hy₂⟩ := hy
  have h₁ : (a • x + b • y).1 - o.1 = a * (x.1 - o.1) + b * (y.1 - o.1) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination o.1 * hab
  have h₂ : (a • x + b • y).2 - o.2 = a * (x.2 - o.2) + b * (y.2 - o.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination o.2 * hab
  change 0 ≤ (a • x + b • y).1 - o.1 ∧
    lo * ((a • x + b • y).1 - o.1) ≤ (a • x + b • y).2 - o.2 ∧
    (a • x + b • y).2 - o.2 ≤ hi * ((a • x + b • y).1 - o.1)
  rw [h₁, h₂]
  refine ⟨add_nonneg (mul_nonneg ha hx₀) (mul_nonneg hb hy₀), ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hy₁ hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx₂ ha, mul_le_mul_of_nonneg_left hy₂ hb]

private theorem triangle_in_wedge {o u v : Pt}
    (hu : o.1 < u.1) (hv : o.1 < v.1) (horder : slope o u ≤ slope o v) :
    convexHull ℝ ({o, u, v} : Set Pt) ⊆ wedge o (slope o u) (slope o v) := by
  apply convexHull_min _ (convex_wedge o _ _)
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with h | h | h
  · subst p
    change 0 ≤ o.1 - o.1 ∧ slope o u * (o.1 - o.1) ≤ o.2 - o.2 ∧
      o.2 - o.2 ≤ slope o v * (o.1 - o.1)
    simp
  · subst p
    have hu' := sub_pos.mpr hu
    have hslide : slope o u * (u.1 - o.1) = u.2 - o.2 :=
      div_mul_cancel₀ _ hu'.ne'
    exact ⟨hu'.le, hslide.le, hslide ▸ mul_le_mul_of_nonneg_right horder hu'.le⟩
  · subst p
    have hv' := sub_pos.mpr hv
    have hslide : slope o v * (v.1 - o.1) = v.2 - o.2 :=
      div_mul_cancel₀ _ hv'.ne'
    exact ⟨hv'.le, hslide ▸ mul_le_mul_of_nonneg_right horder hv'.le, hslide.ge⟩

private theorem slope_in_wedge {o p : Pt} {lo hi : ℝ} (hp : p ∈ wedge o lo hi) (hp₀ : p ≠ o) :
    o.1 < p.1 ∧ lo ≤ slope o p ∧ slope o p ≤ hi := by
  obtain ⟨h₀, h₁, h₂⟩ := hp
  have hp₁ : 0 < p.1 - o.1 := by
    by_contra! h
    have hz : p.1 - o.1 = 0 := le_antisymm h h₀
    rw [hz, mul_zero] at h₁ h₂
    exact hp₀ (Prod.ext (sub_eq_zero.mp hz) (sub_eq_zero.mp (le_antisymm h₂ h₁)))
  exact ⟨sub_pos.mp hp₁, (le_div_iff₀ hp₁).mpr h₁, (div_le_iff₀ hp₁).mpr h₂⟩

private theorem consecutive_triangle_empty {X : Set Pt} {o u v : Pt}
    (hoX : o ∈ X) (huX : u ∈ X) (hvX : v ∈ X)
    (hu : o.1 < u.1) (hv : o.1 < v.1) (horder : slope o u ≤ slope o v)
    (hgap : ∀ p ∈ X, o.1 < p.1 → slope o u ≤ slope o p → slope o p ≤ slope o v →
      p = u ∨ p = v) :
    X ∩ convexHull ℝ ({o, u, v} : Set Pt) = ({o, u, v} : Set Pt) := by
  apply le_antisymm
  · intro p hp
    by_cases hpo : p = o
    · simp [hpo]
    · obtain ⟨hra, hlow, hhigh⟩ := slope_in_wedge (triangle_in_wedge hu hv horder hp.2) hpo
      rcases hgap p hp.1 hra hlow hhigh with rfl | rfl <;> simp
  · apply Set.subset_inter _ (subset_convexHull ℝ _)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption

private theorem intersection_slopes {o u v w z p : Pt}
    (hu : o.1 < u.1) (hv : o.1 < v.1) (hw : o.1 < w.1) (hz : o.1 < z.1)
    (huv : slope o u ≤ slope o v) (hwz : slope o w ≤ slope o z)
    (hsep : slope o v ≤ slope o w)
    (hp₁ : p ∈ convexHull ℝ ({o, u, v} : Set Pt))
    (hp₂ : p ∈ convexHull ℝ ({o, w, z} : Set Pt)) (hp₀ : p ≠ o) :
    o.1 < p.1 ∧ slope o p = slope o v ∧ slope o p = slope o w := by
  obtain ⟨hpos, _, hhigh⟩ := slope_in_wedge (triangle_in_wedge hu hv huv hp₁) hp₀
  obtain ⟨_, hlow, _⟩ := slope_in_wedge (triangle_in_wedge hw hz hwz hp₂) hp₀
  exact ⟨hpos, le_antisymm hhigh (hsep.trans hlow), le_antisymm (hhigh.trans hsep) hlow⟩

private theorem point_on_ray_of_slope_eq {o p v : Pt} (hp : o.1 < p.1) (hv : o.1 < v.1)
    (hs : slope o p = slope o v) :
    p = o + ((p.1 - o.1) / (v.1 - o.1)) • (v - o) := by
  have hp' : 0 < p.1 - o.1 := sub_pos.mpr hp
  have hv' : 0 < v.1 - o.1 := sub_pos.mpr hv
  have hcross := (div_eq_div_iff hp'.ne' hv'.ne').mp hs
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    rw [div_mul_cancel₀ _ hv'.ne']
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    field_simp
    nlinarith


private theorem shared_slope_collinear {o p v : Pt} (hp : o.1 < p.1) (hv : o.1 < v.1)
    (hs : slope o p = slope o v) : Collinear ℝ ({o, v, p} : Set Pt) := by
  apply (collinear_iff_of_mem (p₀ := o) (by simp : o ∈ ({o, v, p} : Set Pt))).2
  refine ⟨v - o, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with h | h | h
  · subst x
    exact ⟨0, by simp⟩
  · subst x
    refine ⟨1, ?_⟩
    change v = (1 : ℝ) • (v - o) + o
    simp
  · subst x
    refine ⟨(p.1 - o.1) / (v.1 - o.1), ?_⟩
    change p = ((p.1 - o.1) / (v.1 - o.1)) • (v - o) + o
    rw [add_comm]
    exact point_on_ray_of_slope_eq hp hv hs

private theorem intersection_collinear {o u v w z p : Pt}
    (hu : o.1 < u.1) (hv : o.1 < v.1) (hw : o.1 < w.1) (hz : o.1 < z.1)
    (huv : slope o u ≤ slope o v) (hwz : slope o w ≤ slope o z)
    (hsep : slope o v ≤ slope o w)
    (hp₁ : p ∈ convexHull ℝ ({o, u, v} : Set Pt))
    (hp₂ : p ∈ convexHull ℝ ({o, w, z} : Set Pt)) (hp₀ : p ≠ o) :
    Collinear ℝ ({o, v, p} : Set Pt) := by
  obtain ⟨hp, hs, _⟩ := intersection_slopes hu hv hw hz huv hwz hsep hp₁ hp₂ hp₀
  exact shared_slope_collinear hp hv hs

private theorem exists_generic_axis (X : Finset Pt) (o : Pt) :
    ∃ a : ℝ, ∀ p ∈ X, p ≠ o → (p.1 - o.1) + a * (p.2 - o.2) ≠ 0 := by
  let bound (p : Pt) : ℝ := |(p.1 - o.1) / (p.2 - o.2)|
  let a := 1 + ∑ p ∈ X, bound p
  refine ⟨a, ?_⟩
  intro p hp hne he
  by_cases hv : p.2 - o.2 = 0
  · rw [hv, mul_zero, add_zero] at he
    exact hne (Prod.ext (sub_eq_zero.mp he) (sub_eq_zero.mp hv))
  · have ha : bound p < a := by
      have hb : bound p ≤ ∑ x ∈ X, bound x :=
        Finset.single_le_sum (fun x _ => abs_nonneg _) hp
      dsimp [a]
      linarith
    have hroot : a = -(p.1 - o.1) / (p.2 - o.2) := by
      apply (eq_div_iff hv).2
      linarith
    have ha₀ : 0 < a := (abs_nonneg _).trans_lt ha
    have hcontra := congrArg abs hroot
    rw [abs_of_pos ha₀, neg_div, abs_neg] at hcontra
    exact ha.ne hcontra.symm

end SlopeFan

namespace SlopeFan

private theorem one_cross_side {lMin lMax rMin rMax : ℝ}
    (hl : lMin ≤ lMax) (hr : rMin ≤ rMax) (hne : lMin ≠ rMax) :
    lMin < rMax ∨ rMin < lMax := by
  by_contra! h
  exact hne (le_antisymm (hl.trans (h.2.trans hr)) h.1)

private def upperWedge (o : Pt) (lo hi : ℝ) : Set Pt :=
  {p | lo * (p.1 - o.1) ≤ p.2 - o.2 ∧ hi * (p.1 - o.1) ≤ p.2 - o.2}

private theorem convex_upperWedge (o : Pt) (lo hi : ℝ) : Convex ℝ (upperWedge o lo hi) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hy₀, hy₁⟩ := hy
  have h₁ : (a • x + b • y).1 - o.1 = a * (x.1 - o.1) + b * (y.1 - o.1) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination o.1 * hab
  have h₂ : (a • x + b • y).2 - o.2 = a * (x.2 - o.2) + b * (y.2 - o.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination o.2 * hab
  change lo * ((a • x + b • y).1 - o.1) ≤ (a • x + b • y).2 - o.2 ∧
    hi * ((a • x + b • y).1 - o.1) ≤ (a • x + b • y).2 - o.2
  rw [h₁, h₂]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx₀ ha, mul_le_mul_of_nonneg_left hy₀ hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hy₁ hb]

private theorem cross_triangle_in_wedge {o u v : Pt}
    (hu : o.1 < u.1) (hv : v.1 < o.1) (horder : slope o v ≤ slope o u) :
    convexHull ℝ ({o, u, v} : Set Pt) ⊆ upperWedge o (slope o v) (slope o u) := by
  apply convexHull_min _ (convex_upperWedge o _ _)
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with h | h | h
  · subst p
    change slope o v * (o.1 - o.1) ≤ o.2 - o.2 ∧ slope o u * (o.1 - o.1) ≤ o.2 - o.2
    simp
  · subst p
    have hu' := sub_pos.mpr hu
    have hline : slope o u * (u.1 - o.1) = u.2 - o.2 := div_mul_cancel₀ _ hu'.ne'
    exact ⟨hline ▸ mul_le_mul_of_nonneg_right horder hu'.le, hline.le⟩
  · subst p
    have hv' := sub_neg.mpr hv
    have hline : slope o v * (v.1 - o.1) = v.2 - o.2 := div_mul_cancel₀ _ hv'.ne
    exact ⟨hline.le, hline ▸ mul_le_mul_of_nonpos_right horder hv'.le⟩

private theorem cross_triangle_empty {X : Set Pt} {o u v : Pt}
    (hoX : o ∈ X) (huX : u ∈ X) (hvX : v ∈ X)
    (hu : o.1 < u.1) (hv : v.1 < o.1) (horder : slope o v ≤ slope o u)
    (haxis : ∀ p ∈ X, p ≠ o → p.1 ≠ o.1)
    (hmax : ∀ p ∈ X, o.1 < p.1 → slope o u ≤ slope o p → p = u)
    (hmin : ∀ p ∈ X, p.1 < o.1 → slope o p ≤ slope o v → p = v) :
    X ∩ convexHull ℝ ({o, u, v} : Set Pt) = ({o, u, v} : Set Pt) := by
  apply le_antisymm
  · intro p hp
    by_cases hpo : p = o
    · simp [hpo]
    have hwed := cross_triangle_in_wedge hu hv horder hp.2
    obtain ⟨hle, hge⟩ := hwed
    by_cases hright : o.1 < p.1
    · have h := hmax p hp.1 hright ((le_div_iff₀ (sub_pos.mpr hright)).mpr hge)
      simp [h]
    · have hleft := lt_of_le_of_ne (le_of_not_gt hright) (haxis p hp.1 hpo)
      have h := hmin p hp.1 hleft ((div_le_iff_of_neg (sub_neg.mpr hleft)).mpr hle)
      simp [h]
  · apply Set.subset_inter _ (subset_convexHull ℝ _)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption

private theorem cross_right_intersection {o u v a b p : Pt}
    (hu : o.1 < u.1) (hv : v.1 < o.1) (horder : slope o v ≤ slope o u)
    (ha : o.1 < a.1) (hb : o.1 < b.1) (hab : slope o a ≤ slope o b)
    (hmax : slope o b ≤ slope o u)
    (hp₁ : p ∈ convexHull ℝ ({o, u, v} : Set Pt))
    (hp₂ : p ∈ convexHull ℝ ({o, a, b} : Set Pt)) (hp₀ : p ≠ o) :
    Collinear ℝ ({o, u, p} : Set Pt) := by
  obtain ⟨hpos, _, hhi⟩ := slope_in_wedge (triangle_in_wedge ha hb hab hp₂) hp₀
  have hwed := cross_triangle_in_wedge hu hv horder hp₁
  have hlo := (le_div_iff₀ (sub_pos.mpr hpos)).mpr hwed.2
  exact shared_slope_collinear hpos hu (le_antisymm (hhi.trans hmax) hlo)

end SlopeFan

namespace SlopeFan

private def flipX : Pt →ₗ[ℝ] Pt where
  toFun p := (-p.1, p.2)
  map_add' p q := by
    ext <;> simp [add_comm]
  map_smul' c p := by
    ext <;> simp [mul_neg]

private def flipY : Pt →ₗ[ℝ] Pt where
  toFun p := (p.1, -p.2)
  map_add' p q := by
    ext <;> simp [add_comm]
  map_smul' c p := by
    ext <;> simp [mul_neg]

private def shear (a : ℝ) : Pt →ₗ[ℝ] Pt where
  toFun p := (p.1 + a * p.2, p.2)
  map_add' p q := by
    ext
    · simp [mul_add]
      ring
    · rfl
  map_smul' c p := by
    ext
    · simp
      ring
    · rfl

@[simp] private theorem flipX_apply (p : Pt) : flipX p = (-p.1, p.2) := rfl
@[simp] private theorem flipY_apply (p : Pt) : flipY p = (p.1, -p.2) := rfl
@[simp] private theorem shear_apply (a : ℝ) (p : Pt) : shear a p = (p.1 + a * p.2, p.2) := rfl

@[simp] private theorem flipX_twice (p : Pt) : flipX (flipX p) = p := by simp
@[simp] private theorem flipY_twice (p : Pt) : flipY (flipY p) = p := by simp

@[simp] private theorem shear_undo (a : ℝ) (p : Pt) : shear (-a) (shear a p) = p := by
  ext <;> simp

private theorem flipX_injective : Function.Injective flipX :=
  Function.LeftInverse.injective flipX_twice

private theorem flipY_injective : Function.Injective flipY :=
  Function.LeftInverse.injective flipY_twice

private theorem shear_injective (a : ℝ) : Function.Injective (shear a) :=
  Function.LeftInverse.injective (shear_undo a)

@[simp] private theorem slope_flipX (o p : Pt) : slope (flipX o) (flipX p) = -slope o p := by
  change (p.2 - o.2) / (-p.1 - -o.1) = -((p.2 - o.2) / (p.1 - o.1))
  rw [show -p.1 - -o.1 = -(p.1 - o.1) by ring, div_neg]

@[simp] private theorem slope_flipY (o p : Pt) : slope (flipY o) (flipY p) = -slope o p := by
  change (-p.2 - -o.2) / (p.1 - o.1) = -((p.2 - o.2) / (p.1 - o.1))
  rw [show -p.2 - -o.2 = -(p.2 - o.2) by ring, neg_div]

private theorem triangle_mem_map (f : Pt →ₗ[ℝ] Pt) {o u v p : Pt}
    (hp : p ∈ convexHull ℝ ({o, u, v} : Set Pt)) :
    f p ∈ convexHull ℝ ({f o, f u, f v} : Set Pt) := by
  have hm : f p ∈ f '' convexHull ℝ ({o, u, v} : Set Pt) := ⟨p, hp, rfl⟩
  simpa [f.image_convexHull, Set.image_insert_eq] using hm

private theorem collinear_triple_map (f : Pt →ₗ[ℝ] Pt) {o v p : Pt}
    (h : Collinear ℝ ({o, v, p} : Set Pt)) :
    Collinear ℝ ({f o, f v, f p} : Set Pt) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  obtain ⟨base, direction, h⟩ := h
  refine ⟨f base, f direction, ?_⟩
  intro x hx
  have him : f '' ({o, v, p} : Set Pt) = ({f o, f v, f p} : Set Pt) := by
    simp [Set.image_insert_eq]
  rw [← him] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨t, ht⟩ := h y hy
  change y = t • direction + base at ht
  refine ⟨t, ?_⟩
  change f y = t • f direction + f base
  rw [ht, map_add, map_smul]


private theorem shared_slope_collinear_of_ne {o p v : Pt} (hp : p.1 ≠ o.1) (hv : v.1 ≠ o.1)
    (hs : slope o p = slope o v) : Collinear ℝ ({o, v, p} : Set Pt) := by
  have hp' := sub_ne_zero.mpr hp
  have hv' := sub_ne_zero.mpr hv
  have hcross := (div_eq_div_iff hp' hv').mp hs
  apply (collinear_iff_of_mem (p₀ := o) (by simp : o ∈ ({o, v, p} : Set Pt))).2
  refine ⟨v - o, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with h | h | h
  · subst x
    exact ⟨0, by simp⟩
  · subst x
    refine ⟨1, ?_⟩
    change v = (1 : ℝ) • (v - o) + o
    simp
  · subst x
    refine ⟨(p.1 - o.1) / (v.1 - o.1), ?_⟩
    change p = ((p.1 - o.1) / (v.1 - o.1)) • (v - o) + o
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      rw [div_mul_cancel₀ _ hv']
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp
      nlinarith

private theorem left_triangle_slopes {o u v p : Pt}
    (hu : u.1 < o.1) (hv : v.1 < o.1) (horder : slope o u ≤ slope o v)
    (hp : p ∈ convexHull ℝ ({o, u, v} : Set Pt)) (hne : p ≠ o) :
    p.1 < o.1 ∧ slope o u ≤ slope o p ∧ slope o p ≤ slope o v := by
  have hp' := triangle_mem_map flipX hp
  rw [Set.pair_comm (flipX u) (flipX v)] at hp'
  have hvr : (flipX o).1 < (flipX v).1 := by simpa using neg_lt_neg hv
  have hur : (flipX o).1 < (flipX u).1 := by simpa using neg_lt_neg hu
  have hs : slope (flipX o) (flipX v) ≤ slope (flipX o) (flipX u) := by
    simpa only [slope_flipX, neg_le_neg_iff] using horder
  obtain ⟨hx, hlo, hhi⟩ := slope_in_wedge (triangle_in_wedge hvr hur hs hp')
    (fun he => hne (flipX_injective he))
  refine ⟨?_, ?_, ?_⟩
  · simpa using hx
  · simpa only [slope_flipX, neg_le_neg_iff] using hhi
  · simpa only [slope_flipX, neg_le_neg_iff] using hlo

private theorem left_consecutive_empty {X : Set Pt} {o u v : Pt}
    (hoX : o ∈ X) (huX : u ∈ X) (hvX : v ∈ X)
    (hu : u.1 < o.1) (hv : v.1 < o.1) (horder : slope o u ≤ slope o v)
    (hgap : ∀ p ∈ X, p.1 < o.1 → slope o u ≤ slope o p → slope o p ≤ slope o v →
      p = u ∨ p = v) :
    X ∩ convexHull ℝ ({o, u, v} : Set Pt) = ({o, u, v} : Set Pt) := by
  apply le_antisymm
  · intro p hp
    by_cases hpo : p = o
    · simp [hpo]
    · obtain ⟨hleft, hlow, hhigh⟩ := left_triangle_slopes hu hv horder hp.2 hpo
      rcases hgap p hp.1 hleft hlow hhigh with rfl | rfl <;> simp
  · apply Set.subset_inter _ (subset_convexHull ℝ _)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption

private theorem cross_left_intersection {o u v a b p : Pt}
    (hu : o.1 < u.1) (hv : v.1 < o.1) (horder : slope o v ≤ slope o u)
    (ha : a.1 < o.1) (hb : b.1 < o.1) (hab : slope o a ≤ slope o b)
    (hmin : slope o v ≤ slope o a)
    (hp₁ : p ∈ convexHull ℝ ({o, u, v} : Set Pt))
    (hp₂ : p ∈ convexHull ℝ ({o, a, b} : Set Pt)) (hp₀ : p ≠ o) :
    Collinear ℝ ({o, v, p} : Set Pt) := by
  obtain ⟨hpos, hlo, _⟩ := left_triangle_slopes ha hb hab hp₂ hp₀
  have hwed := cross_triangle_in_wedge hu hv horder hp₁
  have hhi := (div_le_iff_of_neg (sub_neg.mpr hpos)).mpr hwed.1
  exact shared_slope_collinear_of_ne hpos.ne hv.ne (le_antisymm hhi (hmin.trans hlo))

end SlopeFan

namespace SlopeFan

private def GeneralCloud (X : Finset Pt) : Prop :=
  ∀ ⦃o v p : Pt⦄, o ∈ X → v ∈ X → p ∈ X →
    o ≠ v → o ≠ p → v ≠ p → ¬ Collinear ℝ ({o, v, p} : Set Pt)

private def onSide (right : Bool) (o p : Pt) : Prop := if right then o.1 < p.1 else p.1 < o.1

private theorem onSide_ne {right : Bool} {o p : Pt} (h : onSide right o p) : p ≠ o := by
  rintro rfl
  cases right <;> simp [onSide] at h

private theorem onSide_x_ne {right : Bool} {o p : Pt} (h : onSide right o p) : p.1 ≠ o.1 := by
  cases right
  · exact (show p.1 < o.1 from h).ne
  · exact (show o.1 < p.1 from h).ne'

private theorem side_triangle_slopes {right : Bool} {o u v p : Pt}
    (hu : onSide right o u) (hv : onSide right o v) (horder : slope o u ≤ slope o v)
    (hp : p ∈ convexHull ℝ ({o, u, v} : Set Pt)) (hne : p ≠ o) :
    onSide right o p ∧ slope o u ≤ slope o p ∧ slope o p ≤ slope o v := by
  cases right
  · exact left_triangle_slopes hu hv horder hp hne
  · exact slope_in_wedge (triangle_in_wedge hu hv horder hp) hne

private theorem side_consecutive_empty {right : Bool} {X : Set Pt} {o u v : Pt}
    (hoX : o ∈ X) (huX : u ∈ X) (hvX : v ∈ X)
    (hu : onSide right o u) (hv : onSide right o v) (horder : slope o u ≤ slope o v)
    (hgap : ∀ p ∈ X, onSide right o p → slope o u ≤ slope o p → slope o p ≤ slope o v →
      p = u ∨ p = v) :
    X ∩ convexHull ℝ ({o, u, v} : Set Pt) = ({o, u, v} : Set Pt) := by
  cases right
  · exact left_consecutive_empty hoX huX hvX hu hv horder hgap
  · exact consecutive_triangle_empty hoX huX hvX hu hv horder hgap

private theorem opposite_sides {o p : Pt} (hr : onSide true o p) (hl : onSide false o p) : False :=
  lt_asymm (show o.1 < p.1 from hr) hl

private noncomputable def tri (o u v : Pt) : Finset Pt := by
  classical
  exact {o, u, v}

@[simp] private theorem coe_tri (o u v : Pt) : (tri o u v : Set Pt) = {o, u, v} := by
  classical
  simp [tri]

private theorem tri_card {o u v : Pt} (hou : o ≠ u) (hov : o ≠ v) (huv : u ≠ v) :
    (tri o u v).card = 3 := by
  classical
  simp [tri, Finset.card_insert_of_notMem, hou, hov, huv]

private def before {m : ℕ} (i : Fin (m - 1)) : Fin m := ⟨i, by omega⟩
private def after {m : ℕ} (i : Fin (m - 1)) : Fin m := ⟨(i : ℕ) + 1, by omega⟩

@[simp] private theorem before_val {m : ℕ} (i : Fin (m - 1)) : (before i : ℕ) = i := rfl
@[simp] private theorem after_val {m : ℕ} (i : Fin (m - 1)) : (after i : ℕ) = (i : ℕ) + 1 := rfl

private def TriValid (R : Finset Pt) (o : Pt) (T : Finset Pt) : Prop :=
  o ∈ T ∧ T.card = 3 ∧ (R : Set Pt) ∩ convexHull ℝ (T : Set Pt) = (T : Set Pt)

private structure OrderedSide (R : Finset Pt) (o : Pt) (right : Bool) where
  length : ℕ
  point : Fin length → Pt
  member : ∀ j, point j ∈ R
  side : ∀ j, onSide right o (point j)
  order : StrictMono fun j => slope o (point j)
  covers : ∀ p ∈ R, onSide right o p → ∃ j, point j = p

namespace OrderedSide

variable {R : Finset Pt} {o : Pt} {right : Bool} (S : OrderedSide R o right)

private theorem point_injective : Function.Injective S.point := by
  intro i j hij
  exact S.order.injective (congrArg (slope o) hij)

private theorem endpoints_order (i : Fin (S.length - 1)) :
    slope o (S.point (before i)) < slope o (S.point (after i)) :=
  S.order (by change (i : ℕ) < (i : ℕ) + 1; omega)

private theorem no_gap (i : Fin (S.length - 1)) {p : Pt} (hp : p ∈ R) (hs : onSide right o p)
    (hl : slope o (S.point (before i)) ≤ slope o p)
    (hh : slope o p ≤ slope o (S.point (after i))) :
    p = S.point (before i) ∨ p = S.point (after i) := by
  obtain ⟨j, rfl⟩ := S.covers p hp hs
  have hj₀ := S.order.le_iff_le.mp hl
  have hj₁ := S.order.le_iff_le.mp hh
  have hj : (j : ℕ) = (i : ℕ) ∨ (j : ℕ) = (i : ℕ) + 1 := by
    change (i : ℕ) ≤ (j : ℕ) at hj₀
    change (j : ℕ) ≤ (i : ℕ) + 1 at hj₁
    omega
  rcases hj with h | h
  · exact Or.inl (congrArg S.point (Fin.ext h))
  · exact Or.inr (congrArg S.point (Fin.ext h))

private noncomputable def triangle (i : Fin (S.length - 1)) : Finset Pt :=
  tri o (S.point (before i)) (S.point (after i))

private theorem triangle_valid (ho : o ∈ R) (i : Fin (S.length - 1)) : TriValid R o (S.triangle i) := by
  classical
  refine ⟨by simp [triangle, tri], ?_, ?_⟩
  · exact tri_card (onSide_ne (S.side _)).symm (onSide_ne (S.side _)).symm
      (fun he => (S.endpoints_order i).ne (congrArg (slope o) he))
  · simp only [triangle, coe_tri]
    exact side_consecutive_empty ho (S.member _) (S.member _) (S.side _) (S.side _)
      (S.endpoints_order i).le (fun p hp hs hl hh => S.no_gap i hp hs hl hh)

private theorem triangle_ne_of_lt {i j : Fin (S.length - 1)} (hij : i < j) :
    S.triangle i ≠ S.triangle j := by
  classical
  intro he
  have hp : S.point (before i) ∈ S.triangle i := by simp [triangle, tri]
  rw [he] at hp
  simp only [triangle, tri, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · exact onSide_ne (S.side _) hp
  · have hlt : before i < before j := hij
    exact (S.order hlt).ne (congrArg (slope o) hp)
  · have hlt : before i < after j := by
      change (i : ℕ) < (j : ℕ) + 1
      exact Nat.lt_succ_of_lt hij
    exact (S.order hlt).ne (congrArg (slope o) hp)

private theorem triangle_injective : Function.Injective S.triangle := by
  intro i j h
  rcases lt_trichotomy i j with h₀ | h₁ | h₂
  · exact False.elim (S.triangle_ne_of_lt h₀ h)
  · exact h₁
  · exact False.elim (S.triangle_ne_of_lt h₂ h.symm)

private noncomputable def triangles : Finset (Finset Pt) :=
  Finset.univ.map ⟨S.triangle, S.triangle_injective⟩

private theorem mem_triangles {T : Finset Pt} : T ∈ S.triangles ↔ ∃ i, S.triangle i = T := by
  classical
  simp [triangles]

@[simp] private theorem triangles_card : S.triangles.card = S.length - 1 := by
  simp [triangles]

private theorem triangle_side {i : Fin (S.length - 1)} {p : Pt}
    (hp : p ∈ convexHull ℝ (S.triangle i : Set Pt)) (hne : p ≠ o) :
    onSide right o p := by
  simp only [triangle, coe_tri] at hp
  exact (side_triangle_slopes (S.side _) (S.side _) (S.endpoints_order i).le hp hne).1

private theorem no_overlap_of_lt {X : Finset Pt} (hX : GeneralCloud X) (hR : R ⊆ X)
    (ho : o ∈ R) {p : Pt} (hp : p ∈ X) (hpR : p ∉ R) {i j : Fin (S.length - 1)}
    (hij : i < j) (hpi : p ∈ convexHull ℝ (S.triangle i : Set Pt))
    (hpj : p ∈ convexHull ℝ (S.triangle j : Set Pt)) : False := by
  simp only [triangle, coe_tri] at hpi hpj
  have hpo : p ≠ o := fun h => hpR (h.symm ▸ ho)
  obtain ⟨hs, _, hhi⟩ :=
    side_triangle_slopes (S.side _) (S.side _) (S.endpoints_order i).le hpi hpo
  obtain ⟨_, hlo, _⟩ :=
    side_triangle_slopes (S.side _) (S.side _) (S.endpoints_order j).le hpj hpo
  have hseq : after i ≤ before j := Nat.succ_le_of_lt hij
  have hcol := shared_slope_collinear_of_ne (onSide_x_ne hs) (onSide_x_ne (S.side (after i)))
    (le_antisymm hhi ((S.order.monotone hseq).trans hlo))
  exact hX (hR ho) (hR (S.member _)) hp (onSide_ne (S.side _)).symm hpo.symm
    (fun h => hpR (h ▸ S.member _)) hcol

private theorem triangles_exclusive {X : Finset Pt} (hX : GeneralCloud X) (hR : R ⊆ X)
    (ho : o ∈ R) {p : Pt} (hp : p ∈ X) (hpR : p ∉ R) {T U : Finset Pt}
    (hT : T ∈ S.triangles) (hU : U ∈ S.triangles)
    (hpT : p ∈ convexHull ℝ (T : Set Pt)) (hpU : p ∈ convexHull ℝ (U : Set Pt)) :
    T = U := by
  obtain ⟨i, rfl⟩ := S.mem_triangles.mp hT
  obtain ⟨j, rfl⟩ := S.mem_triangles.mp hU
  rcases lt_trichotomy i j with hl | rfl | hr
  · exact False.elim (S.no_overlap_of_lt hX hR ho hp hpR hl hpT hpU)
  · rfl
  · exact False.elim (S.no_overlap_of_lt hX hR ho hp hpR hr hpU hpT)

end OrderedSide

end SlopeFan
