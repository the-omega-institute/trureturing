/- GID: D5/S3/Geometry/Polygons/WeightedReflexivity/Polygonalization
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Sorting by slopes from a leftmost vertex produces a polygonalization. -/

import D5.S3.Geometry.Polygons.WeightedReflexivity.SimpleCycles
import Mathlib.Data.Finset.Sort
import D5.S3.Geometry.Polygons.WeightedReflexivity.FiniteGrid

/-! Sorting by slopes from a leftmost vertex produces a polygonalization. -/

section

namespace ReflexivityWalk

noncomputable def raySlope (o p : Pt66) : ℝ := (p.2 - o.2) / (p.1 - o.1)

theorem turn_slope (o a b : Pt66) (ha : o.1 < a.1) (hb : o.1 < b.1) :
    turn66 o a b = (a.1-o.1)*(b.1-o.1)*(raySlope o b - raySlope o a) := by
  have da := sub_pos.mpr ha
  have db := sub_pos.mpr hb
  unfold turn66 raySlope
  field_simp

theorem strict_x_between (o a b : Pt66) (ha : o.1 < a.1) (hb : o.1 < b.1)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) : o.1 < (betweenPoint a b t).1 := by
  change o.1 < (1-t)*a.1 + t*b.1
  nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr ha), mul_pos ht (sub_pos.mpr hb)]

theorem slope_between (o a b : Pt66) (ha : o.1 < a.1) (hb : o.1 < b.1)
    (hs : raySlope o a < raySlope o b) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    raySlope o a < raySlope o (betweenPoint a b t) ∧
      raySlope o (betweenPoint a b t) < raySlope o b := by
  have hc := strict_x_between o a b ha hb ht ht'
  have hpos : 0 < turn66 o a b := by
    rw [turn_slope o a b ha hb]
    positivity
  have zero_a : turn66 o a a = 0 := by unfold turn66; ring
  have zero_b : turn66 o b b = 0 := by unfold turn66; ring
  have neg : turn66 o b a = -turn66 o a b := by unfold turn66; ring
  have one : 0 < turn66 o a (betweenPoint a b t) := by
    rw [turn_between, zero_a, mul_zero, zero_add]
    positivity
  have two : turn66 o b (betweenPoint a b t) < 0 := by
    rw [turn_between, zero_b, neg, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr ht') (neg_lt_zero.mpr hpos)
  rw [turn_slope o a _ ha hc] at one
  rw [turn_slope o b _ hb hc] at two
  have hpa : 0 < (a.1 - o.1) * ((betweenPoint a b t).1 - o.1) := by positivity
  have hpb : 0 < (b.1 - o.1) * ((betweenPoint a b t).1 - o.1) := by positivity
  exact ⟨sub_pos.mp ((mul_pos_iff_of_pos_left hpa).mp one),
    sub_neg.mp ((mul_neg_iff.mp two).elim (fun h => h.2) (fun h => (h.1.not_gt hpb).elim))⟩

theorem slope_radial (o a : Pt66) (ha : o.1 < a.1)
    {t : ℝ} (ht : 0 < t) (_ht' : t < 1) :
    raySlope o (betweenPoint o a t) = raySlope o a := by
  have hc : o.1 < (betweenPoint o a t).1 := by
    change o.1 < (1-t)*o.1 + t*a.1
    nlinarith [mul_pos ht (sub_pos.mpr ha)]
  have h := turn_slope o a _ ha hc
  have z : turn66 o a (betweenPoint o a t) = 0 := turn_between_self o a t
  rw [z] at h
  have hh := (mul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero (sub_pos.mpr ha).ne' (sub_pos.mpr hc).ne')
  exact sub_eq_zero.mp hh

theorem slope_segments_disjoint (o a b c d : Pt66)
    (ha : o.1 < a.1) (hb : o.1 < b.1) (hc : o.1 < c.1) (hd : o.1 < d.1)
    (h1 : raySlope o a < raySlope o b) (h2 : raySlope o c < raySlope o d)
    (h3 : raySlope o b ≤ raySlope o c) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  apply Set.disjoint_left.mpr
  intro z hz1 hz2
  obtain ⟨t,ht,ht',rfl⟩ := (mem_segment_iff_between a b z).mp hz1
  obtain ⟨u,hu,hu',hu_eq⟩ := (mem_segment_iff_between c d _).mp hz2
  have hfirst := (slope_between o a b ha hb h1 ht ht').2
  have hsecond := (slope_between o c d hc hd h2 hu hu').1
  rw [hu_eq] at hsecond
  exact (not_lt_of_ge h3) (hfirst.trans' hsecond)

theorem radial_disjoint_segment (o a b c : Pt66)
    (ha : o.1 < a.1) (hb : o.1 < b.1) (hc : o.1 < c.1)
    (h : raySlope o b < raySlope o c)
    (houter : raySlope o a ≤ raySlope o b ∨ raySlope o c ≤ raySlope o a) :
    Disjoint (openSegment ℝ o a) (openSegment ℝ b c) := by
  apply Set.disjoint_left.mpr
  intro z hz1 hz2
  obtain ⟨t,ht,ht',hzt⟩ := (mem_segment_iff_between o a z).mp hz1
  obtain ⟨u,hu,hu',hzu⟩ := (mem_segment_iff_between b c z).mp hz2
  have hrad := slope_radial o a ha ht ht'
  have hloc := slope_between o b c hb hc h hu hu'
  rw [hzt] at hrad
  rw [hzu, hrad] at hloc
  exact houter.elim (not_le_of_gt hloc.1) (not_le_of_gt hloc.2)


end ReflexivityWalk

end

section

namespace ReflexivityWalk

open Finset

private theorem exists_slope_order {m : ℕ} (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hleft : ∀ j : Fin m, (p 0).1 < (p j.succ).1) :
    ∃ σ : Equiv.Perm (Fin m),
      StrictMono fun j => raySlope (p 0) (p (σ j).succ) := by
  classical
  let f : Fin m → ℝ := fun j => raySlope (p 0) (p j.succ)
  have hf : Function.Injective f := by
    intro i j h
    by_contra hne
    have ht := hp.2 0 i.succ j.succ
      (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm
      (fun e => hne (Fin.succ_injective _ e))
    apply ht
    rw [turn_slope _ _ _ (hleft i) (hleft j)]
    change _ * (f j - f i) = 0
    rw [h, sub_self, mul_zero]
  let slopes := univ.image f
  have hc : slopes.card = m := by
    simp [slopes, card_image_of_injective _ hf]
  have hmem (i : Fin m) : f i ∈ slopes := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  let toSlopes : Fin m ≃ slopes := Equiv.ofBijective (fun i => ⟨f i,hmem i⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h),
      fun ⟨x,hx⟩ => by
        obtain ⟨i,_,he⟩ := mem_image.mp hx
        exact ⟨i,Subtype.ext he⟩⟩
  let e := slopes.orderIsoOfFin hc
  refine ⟨e.toEquiv.trans toSlopes.symm, ?_⟩
  intro i j hij
  have he (i : Fin m) : f (toSlopes.symm (e i)) = (e i).val :=
    congrArg Subtype.val (toSlopes.apply_symm_apply (e i))
  change f (toSlopes.symm (e i)) < f (toSlopes.symm (e j))
  rw [he,he]
  exact e.strictMono hij

private def prependZero {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m+1)) :=
  (finSuccEquiv m).trans ((Equiv.optionCongr σ).trans (finSuccEquiv m).symm)

@[simp] private theorem prependZero_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    prependZero σ 0 = 0 := by simp [prependZero]

@[simp] private theorem prependZero_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    prependZero σ i.succ = (σ i).succ := by simp [prependZero]

theorem simple_of_slopes {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hleft : ∀ j : Fin m, (p 0).1 < (p j.succ).1)
    (hslope : StrictMono fun j : Fin m => raySlope (p 0) (p j.succ)) : simple66 p := by
  let o := p 0
  let a (i : Fin m) := p i.succ
  have ha (i : Fin m) : o.1 < (a i).1 := hleft i
  have hs (i j : Fin m) (h : i < j) : raySlope o (a i) < raySlope o (a j) := hslope h
  let : NeZero m := ⟨by omega⟩
  let m0 : Fin m := 0
  let ml : Fin m := ⟨m-1,by omega⟩
  let edge (i : Fin (m+1)) := openSegment ℝ (p i) (p (next66 i))
  have edge0 : edge 0 = openSegment ℝ o (a m0) := by
    have hz : next66 (0 : Fin (m+1)) = m0.succ := by
      apply Fin.ext
      change (0+1)%(m+1) = 0+1
      exact Nat.mod_eq_of_lt (by omega)
    simp only [edge, hz, o, a]
  have edgeLast : edge ml.succ = openSegment ℝ (a ml) o := by
    have he : next66 ml.succ = 0 := by
      apply Fin.ext
      change ((m-1)+1+1)%(m+1) = 0
      rw [show m-1+1+1=m+1 by omega, Nat.mod_self]
    simp only [edge, he, a, o]
  have edgeInner (i : Fin m) (hi : i ≠ ml) :
      edge i.succ = openSegment ℝ (a i) (a (next66 i)) := by
    have hil : i.val + 1 < m := by
      have iv := i.isLt
      by_contra h
      exact hi (Fin.ext (by dsimp [ml]; omega))
    have he : next66 i.succ = (next66 i).succ := by
      apply Fin.ext
      change (i.val+1+1)%(m+1) = (i.val+1)%m+1
      rw [Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt (by omega)]
    simp only [edge, he, a]
  have step (i : Fin m) (hi : i ≠ ml) : (next66 i).val = i.val + 1 := by
    apply Nat.mod_eq_of_lt
    have iv := i.isLt
    by_contra h
    exact hi (Fin.ext (by dsimp [ml]; omega))
  have radial0 (j : Fin m) (hj : j ≠ ml) : Disjoint (edge 0) (edge j.succ) := by
    rw [edge0, edgeInner j hj]
    exact radial_disjoint_segment _ _ _ _ (ha m0) (ha j) (ha (next66 j))
      (hs _ _ (by change j.val < (next66 j).val; rw [step j hj]; omega))
      (Or.inl (hslope.monotone (Fin.zero_le j)))
  have radialLast (j : Fin m) (hj : j ≠ ml) : Disjoint (edge ml.succ) (edge j.succ) := by
    rw [edgeLast, openSegment_symm ℝ (a ml), edgeInner j hj]
    exact radial_disjoint_segment _ _ _ _ (ha ml) (ha j) (ha (next66 j))
      (hs _ _ (by change j.val < (next66 j).val; rw [step j hj]; omega))
      (Or.inr (hslope.monotone (by
        change (next66 j).val ≤ m-1
        have := (next66 j).isLt
        omega)))
  have radialBoth : Disjoint (edge 0) (edge ml.succ) := by
    rw [edge0, edgeLast, openSegment_symm ℝ (a ml)]
    apply shared_endpoint_disjoint
    rw [turn_slope _ _ _ (ha m0) (ha ml)]
    have h : raySlope o (a m0) < raySlope o (a ml) := hs _ _ (by change 0 < m-1; omega)
    exact mul_ne_zero (mul_ne_zero (sub_pos.mpr (ha m0)).ne' (sub_pos.mpr (ha ml)).ne')
      (sub_pos.mpr h).ne'
  have inner (i j : Fin m) (hi : i ≠ ml) (hj : j ≠ ml) (hij : i < j) :
      Disjoint (edge i.succ) (edge j.succ) := by
    rw [edgeInner i hi, edgeInner j hj]
    exact slope_segments_disjoint _ _ _ _ _ (ha i) (ha (next66 i)) (ha j) (ha (next66 j))
      (hs _ _ (by change i.val < (next66 i).val; rw [step i hi]; omega))
      (hs _ _ (by change j.val < (next66 j).val; rw [step j hj]; omega))
      (hslope.monotone (by
        change (next66 i).val ≤ j.val
        rw [step i hi]
        exact hij))
  intro i j hij
  change Disjoint (edge i) (edge j)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim (hij rfl)
    | succ j =>
      by_cases hj : j = ml
      · subst j; exact radialBoth
      · exact radial0 _ hj
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      by_cases hi : i = ml
      · subst i; exact radialBoth.symm
      · exact (radial0 _ hi).symm
    | succ j =>
      by_cases hi : i = ml
      · subst i
        exact radialLast _ (fun h => hij (congrArg Fin.succ h).symm)
      by_cases hj : j = ml
      · subst j
        exact (radialLast _ hi).symm
      rcases lt_or_gt_of_ne (fun h => hij (congrArg Fin.succ h)) with h | h
      · exact inner _ _ hi hj h
      · exact (inner _ _ hj hi h).symm

theorem polygonalize_leftmost {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hleft : ∀ j : Fin m, (p 0).1 < (p j.succ).1) :
    ∃ σ : Equiv.Perm (Fin (m+1)), simple66 (p ∘ σ) := by
  obtain ⟨σ,hs⟩ := exists_slope_order p hp hleft
  refine ⟨prependZero σ, simple_of_slopes hm _ ?_ ?_⟩
  · intro j
    simpa only [Function.comp_apply, prependZero_zero, prependZero_succ] using hleft (σ j)
  · simpa only [Function.comp_apply, prependZero_zero, prependZero_succ] using hs


end ReflexivityWalk

end

section

namespace ReflexivityWalk

open Finset

def shear (t : ℝ) (x : Pt66) : Pt66 := (x.1 + t*x.2, x.2)

theorem shear_injective (t : ℝ) : Function.Injective (shear t) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change x.2 = y.2 at h2
  change x.1 + t*x.2 = y.1 + t*y.2 at h1
  exact Prod.ext (by rw [h2] at h1; linarith) h2

theorem turn_shear (t : ℝ) (a b c : Pt66) :
    turn66 (shear t a) (shear t b) (shear t c) = turn66 a b c := by
  unfold shear turn66
  ring

theorem general_shear {n : ℕ} (p : Fin n → Pt66) (hp : general66 p) (t : ℝ) :
    general66 (shear t ∘ p) := by
  refine ⟨(shear_injective t).comp hp.1, ?_⟩
  intro i j k hij hik hjk
  change turn66 (shear t (p i)) (shear t (p j)) (shear t (p k)) ≠ 0
  rw [turn_shear]
  exact hp.2 i j k hij hik hjk

theorem exists_distinct_horizontal {n : ℕ} (p : Fin n → Pt66)
    (hp : Function.Injective p) :
    ∃ t : ℝ, Function.Injective fun i => (shear t (p i)).1 := by
  classical
  let bad : Fin n × Fin n → ℝ := fun ij =>
    ((p ij.2).1 - (p ij.1).1) / ((p ij.1).2 - (p ij.2).2)
  obtain ⟨t, ht⟩ := (univ.image bad).exists_notMem
  refine ⟨t, fun i j h => ?_⟩
  by_cases hy : (p i).2 = (p j).2
  · have hx : (p i).1 = (p j).1 := by
      change (p i).1 + t*(p i).2 = (p j).1 + t*(p j).2 at h
      rw [hy] at h
      linarith
    exact hp (Prod.ext hx hy)
  · exfalso
    apply ht
    refine mem_image.mpr ⟨(i,j),mem_univ _,?_⟩
    change ((p j).1 - (p i).1) / ((p i).2 - (p j).2) = t
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    change (p i).1 + t*(p i).2 = (p j).1 + t*(p j).2 at h
    linarith [show t*((p i).2-(p j).2) = t*(p i).2-t*(p j).2 by ring]

theorem simple_reindex_input {n : ℕ} (p : Fin n → Pt66) (ρ : Equiv.Perm (Fin n)) :
    (∃ σ : Equiv.Perm (Fin n), simple66 ((p ∘ ρ) ∘ σ)) ↔
      ∃ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ) := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨σ.trans ρ,h⟩
  · rintro ⟨σ,h⟩
    refine ⟨σ.trans ρ.symm, ?_⟩
    have he : (p ∘ ρ) ∘ (σ.trans ρ.symm) = p ∘ σ := by funext i; simp
    exact he.symm ▸ h

theorem simple_shear {n : ℕ} (p : Fin n → Pt66) (t : ℝ) :
    simple66 (shear t ∘ p) ↔ simple66 p := by
  have mem_iff (a b z : Pt66) :
      shear t z ∈ openSegment ℝ (shear t a) (shear t b) ↔ z ∈ openSegment ℝ a b := by
    rw [mem_segment_iff_between, mem_segment_iff_between]
    have hform (u : ℝ) : betweenPoint (shear t a) (shear t b) u =
        shear t (betweenPoint a b u) := by
      ext <;> unfold betweenPoint shear <;> ring
    simp only [hform, (shear_injective t).eq_iff]
  constructor
  · intro h i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    exact Set.disjoint_left.mp (h i j hij)
      ((mem_iff _ _ z).mpr hzi) ((mem_iff _ _ z).mpr hzj)
  · intro h i j hij
    apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ hzi hzj
    let z : Pt66 := (x-t*y,y)
    have hz : shear t z = (x,y) := Prod.ext (by dsimp [shear,z]; ring) rfl
    rw [← hz] at hzi hzj
    exact Set.disjoint_left.mp (h i j hij)
      ((mem_iff _ _ z).mp hzi) ((mem_iff _ _ z).mp hzj)

theorem reindex_leftmost {m : ℕ} (p : Fin (m+1) → Pt66)
    (hx : Function.Injective fun i => (p i).1) :
    ∃ ρ : Equiv.Perm (Fin (m+1)), ∀ j : Fin (m+1),
      j.val ≠ 0 → (p (ρ 0)).1 < (p (ρ j)).1 := by
  obtain ⟨i,_,hmin⟩ := exists_min_image (univ : Finset (Fin (m+1)))
    (fun i => (p i).1) univ_nonempty
  let ρ := Equiv.swap 0 i
  refine ⟨ρ, fun j hj => ?_⟩
  have h0 : ρ 0 = i := Equiv.swap_apply_left _ _
  rw [h0]
  apply lt_of_le_of_ne (hmin (ρ j) (mem_univ _))
  intro he
  have h : 0 = j := ρ.injective (h0.trans (hx he))
  exact hj (congrArg Fin.val h.symm)

theorem polygonalize_general {m : ℕ} (hm : 2 ≤ m)
    (p : Fin (m+1) → Pt66) (hp : general66 p) :
    ∃ σ : Equiv.Perm (Fin (m+1)), simple66 (p ∘ σ) := by
  obtain ⟨t,ht⟩ := exists_distinct_horizontal p hp.1
  let p' := shear t ∘ p
  have hp' : general66 p' := general_shear p hp t
  obtain ⟨ρ,hρ⟩ := reindex_leftmost p' ht
  have hq : general66 (p' ∘ ρ) := by
    refine ⟨hp'.1.comp ρ.injective, ?_⟩
    intro i j k hij hik hjk
    exact hp'.2 _ _ _ (ρ.injective.ne hij) (ρ.injective.ne hik) (ρ.injective.ne hjk)
  have hh := polygonalize_leftmost hm (p' ∘ ρ) hq
    (fun j => hρ j.succ (by simp))
  obtain ⟨σ,hσ⟩ := (simple_reindex_input p' ρ).mp hh
  exact ⟨σ, (simple_shear (p ∘ σ) t).mp hσ⟩


end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

open Finset

theorem area_shear {n : ℕ} (p : Fin n → Pt66) (t : ℝ) :
    twiceArea66 (shear t ∘ p) = twiceArea66 p := by
  unfold twiceArea66
  apply Finset.sum_congr rfl
  intro i _
  have hzero : shear t (0,0) = (0,0) := by simp [shear]
  simpa only [hzero, Function.comp_apply] using turn_shear t (0,0) (p i) (p (next66 i))

theorem reflex_shear {n : ℕ} (p : Fin n → Pt66) (t : ℝ) :
    reflex66 (shear t ∘ p) = reflex66 p := by
  unfold reflex66
  simp only [area_shear, Function.comp_apply, turn_shear]

theorem minimum_shear {n k : ℕ} (p : Fin n → Pt66) (t : ℝ) :
    isMinimum (shear t ∘ p) k ↔ isMinimum p k := by
  unfold isMinimum
  simp only [Function.comp_assoc, simple_shear, reflex_shear]

theorem finite_positive_lower {α : Type*} [Fintype α]
    (P : α → Prop) (f : α → ℝ) (hp : ∀ a, P a → 0 < f a) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ a, P a → ε ≤ f a := by
  classical
  let values : Finset ℝ := insert 1 ((univ.filter P).image f)
  have hne : values.Nonempty := ⟨1,mem_insert_self _ _⟩
  refine ⟨values.min' hne, ?_, values.min'_le _ (mem_insert_self _ _), ?_⟩
  · have hmem := values.min'_mem hne
    rcases mem_insert.mp hmem with h | h
    · rw [h]
      norm_num
    · obtain ⟨a,ha,he⟩ := mem_image.mp h
      rw [← he]
      exact hp a (mem_filter.mp ha).2
  · intro a ha
    exact min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩))

theorem unit_margin_scale {m : ℕ} (p : Fin (m+1) → Pt66)
    (hp : general66 p)
    (hleft : ∀ i : Fin (m+1), i.val ≠ 0 → (p 0).1 < (p i).1) :
    ∃ scale : ℝ, 1 ≤ scale ∧
      (∀ i j : Fin (m+1), i.val = 0 → j.val ≠ 0 →
        (scale • p i).1 + 1 ≤ (scale • p j).1) ∧
      (∀ i j k : Fin (m+1), i ≠ j → i ≠ k → j ≠ k →
        1 ≤ |turn66 (scale • p i) (scale • p j) (scale • p k)|) ∧
      realSigns (fun i => scale • p i) = realSigns p := by
  obtain ⟨a,ha,ha1,ha_min⟩ := finite_positive_lower
    (fun i : Fin (m+1) => i.val ≠ 0) (fun i => (p i).1 - (p 0).1)
    (fun i hi => sub_pos.mpr (hleft i hi))
  obtain ⟨b,hb,hb1,hb_min⟩ := finite_positive_lower
    (fun ijk : Fin (m+1) × Fin (m+1) × Fin (m+1) =>
      ijk.1 ≠ ijk.2.1 ∧ ijk.1 ≠ ijk.2.2 ∧ ijk.2.1 ≠ ijk.2.2)
    (fun ijk => |turn66 (p ijk.1) (p ijk.2.1) (p ijk.2.2)|)
    (fun ijk h => abs_pos.mpr (hp.2 _ _ _ h.1 h.2.1 h.2.2))
  let ε := min a b
  have he : 0 < ε := lt_min ha hb
  have he1 : ε ≤ 1 := (min_le_left _ _).trans ha1
  let l : ℝ := 1 / ε
  have hl : 1 ≤ l := (le_div_iff₀ he).mpr (by simpa using he1)
  have hlp : 0 < l := lt_of_lt_of_le zero_lt_one hl
  have hprod : l * ε = 1 := by dsimp [l]; field_simp
  have turn_scale (x y z : Pt66) : turn66 (l • x) (l • y) (l • z) =
      l^2 * turn66 x y z := by
    change (l*y.1-l*x.1)*(l*z.2-l*x.2) - (l*y.2-l*x.2)*(l*z.1-l*x.1) =
      l^2 * turn66 x y z
    unfold turn66
    ring
  refine ⟨l,hl,?_,?_,?_⟩
  · intro i j hi hj
    have hi' : i = 0 := Fin.ext hi
    subst i
    have hmin := (min_le_left a b).trans (ha_min j hj)
    have hh := mul_le_mul_of_nonneg_left hmin hlp.le
    change l*(p 0).1 + 1 ≤ l*(p j).1
    linarith
  · intro i j k hij hik hjk
    rw [turn_scale, abs_mul, abs_of_nonneg (sq_nonneg l)]
    have hmin := (min_le_right a b).trans (hb_min (i,j,k) ⟨hij,hik,hjk⟩)
    have hh := mul_le_mul_of_nonneg_left hmin hlp.le
    have hx : 1 ≤ l * |turn66 (p i) (p j) (p k)| := hprod ▸ hh
    have hy := mul_le_mul_of_nonneg_left hx hlp.le
    calc
      1 ≤ l := hl
      _ ≤ l^2 * |turn66 (p i) (p j) (p k)| := by nlinarith only [hy]
  · funext i j k
    apply Bool.eq_iff_iff.mpr
    simp only [realSigns, decide_eq_true_eq, turn_scale, mul_pos_iff_of_pos_left (sq_pos_of_pos hlp)]


end ReflexivityWalk

end
