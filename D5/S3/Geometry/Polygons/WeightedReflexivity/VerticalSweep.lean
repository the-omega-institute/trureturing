/- GID: D5/S3/Geometry/Polygons/WeightedReflexivity/VerticalSweep
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Section ranks and oriented trapezoid sums describe the vertical sweep of a polygon. -/

import D5.S3.Geometry.Polygons.WeightedReflexivity.MarginInequalities
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Fin
import D5.S3.Geometry.Polygons.WeightedReflexivity.Polygonalization

/-! Section ranks and oriented trapezoid sums describe the vertical sweep of a polygon. -/

section

open scoped BigOperators

namespace ReflexivityWalk

noncomputable def edgeHeight (a b : Pt66) (x : ℝ) : ℝ :=
  a.2 + (x - a.1) * ((b.2 - a.2) / (b.1 - a.1))

theorem edgeHeight_symm (a b : Pt66) (h : a.1 ≠ b.1) (x : ℝ) :
    edgeHeight a b x = edgeHeight b a x := by
  have h₁ := sub_ne_zero.mpr h
  have h₂ := sub_ne_zero.mpr h.symm
  unfold edgeHeight
  field_simp
  ring

@[simp] theorem edgeHeight_first (a b : Pt66) : edgeHeight a b a.1 = a.2 := by
  simp [edgeHeight]

theorem edgeHeight_last (a b : Pt66) (h : a.1 ≠ b.1) :
    edgeHeight a b b.1 = b.2 := by
  have h' := sub_ne_zero.mpr h.symm
  unfold edgeHeight
  field_simp
  ring

theorem section_point (a b : Pt66) (h : a.1 < b.1) (x : ℝ)
    (h₁ : a.1 < x) (h₂ : x < b.1) :
    (x, edgeHeight a b x) ∈ openSegment ℝ a b := by
  let t := (x-a.1)/(b.1-a.1)
  have d := sub_pos.mpr h
  refine (mem_segment_iff_between _ _ _).mpr ⟨t, div_pos (sub_pos.mpr h₁) d,
    (div_lt_one d).mpr (by linarith), ?_⟩
  apply Prod.ext
  · change (1-t)*a.1+t*b.1 = x
    dsimp [t]
    field_simp
    ring
  · change (1-t)*a.2+t*b.2 = edgeHeight a b x
    dsimp [t, edgeHeight]
    field_simp
    ring

theorem section_heights_ne (a b c d : Pt66) (x : ℝ)
    (ha : a.1 < x) (hb : x < b.1) (hc : c.1 < x) (hd : x < d.1)
    (hdis : Disjoint (openSegment ℝ a b) (openSegment ℝ c d)) :
    edgeHeight a b x ≠ edgeHeight c d x := by
  intro h
  have h1 := section_point a b (ha.trans hb) x ha hb
  have h2 := section_point c d (hc.trans hd) x hc hd
  exact Set.disjoint_left.mp hdis h1 (h.symm ▸ h2)

theorem height_interpolate (a b : Pt66) (x y t : ℝ) :
    edgeHeight a b ((1-t)*x+t*y) = (1-t)*edgeHeight a b x+t*edgeHeight a b y := by
  unfold edgeHeight
  ring

theorem section_order_constant (a b c d : Pt66) (x y : ℝ)
    (xa : a.1 < x) (xb : x < b.1) (xc : c.1 < x) (xd : x < d.1)
    (ya : a.1 < y) (yb : y < b.1) (yc : c.1 < y) (yd : y < d.1)
    (hdis : Disjoint (openSegment ℝ a b) (openSegment ℝ c d)) :
    edgeHeight a b x < edgeHeight c d x ↔ edgeHeight a b y < edgeHeight c d y := by
  have no_switch (x y : ℝ) (xa : a.1 < x) (xb : x < b.1) (xc : c.1 < x) (xd : x < d.1)
      (ya : a.1 < y) (yb : y < b.1) (yc : c.1 < y) (yd : y < d.1)
      (hx : edgeHeight a b x < edgeHeight c d x) :
      edgeHeight a b y < edgeHeight c d y := by
    by_contra! hy
    let u := edgeHeight a b x - edgeHeight c d x
    let v := edgeHeight a b y - edgeHeight c d y
    have hu : u < 0 := sub_neg.mpr hx
    have hv : 0 < v := sub_pos.mpr
      (lt_of_le_of_ne hy (section_heights_ne a b c d y ya yb yc yd hdis).symm)
    let t := u/(u-v)
    have hden : u-v ≠ 0 := by linarith
    obtain ⟨ht,ht'⟩ := ratio_between (mul_neg_of_neg_of_pos hu hv)
    have hz : (1-t)*u+t*v = 0 := by
      dsimp [t]
      field_simp
      ring
    let z := (1-t)*x+t*y
    have lower {w : ℝ} (hw₁ : w < x) (hw₂ : w < y) : w < z := by
      dsimp [z]
      nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr hw₁),
        mul_pos ht (sub_pos.mpr hw₂)]
    have upper {w : ℝ} (hw₁ : x < w) (hw₂ : y < w) : z < w := by
      dsimp [z]
      nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr hw₁),
        mul_pos ht (sub_pos.mpr hw₂)]
    apply section_heights_ne a b c d z (lower xa ya) (upper xb yb)
      (lower xc yc) (upper xd yd) hdis
    dsimp [z]
    rw [height_interpolate, height_interpolate]
    dsimp [u,v] at hz
    linarith only [hz]
  exact ⟨no_switch x y xa xb xc xd ya yb yc yd, no_switch y x ya yb yc yd xa xb xc xd⟩


end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

open Finset

abbrev rises {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ) : Prop :=
  (p i).1 < x ∧ x < (p (next66 i)).1

abbrev falls {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ) : Prop :=
  (p (next66 i)).1 < x ∧ x < (p i).1

theorem section_count_balanced {n : ℕ} (p : Fin n → Pt66) (x : ℝ)
    (h : ∀ i, (p i).1 ≠ x) :
    (Finset.univ.filter fun i => rises p i x).card =
      (Finset.univ.filter fun i => falls p i x).card := by
  classical
  let a (i : Fin n) : ℤ := if (p i).1 < x then 1 else 0
  have balance : (∑ i, (a i - a (next66 i))) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (finRotate n).symm _ _ (fun i => by
      rw [next_eq_rotate, Equiv.apply_symm_apply])
  have delta (i : Fin n) : a i - a (next66 i) =
      (if rises p i x then 1 else 0) - (if falls p i x then 1 else 0) := by
    have hn := h (next66 i)
    rcases lt_or_gt_of_ne (h i) with h₁ | h₁ <;>
      rcases lt_or_gt_of_ne hn with h₂ | h₂ <;>
      simp [a,rises,falls,h₁,h₂,h₁.not_gt,h₂.not_gt]
  simp_rw [delta] at balance
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const] at balance
  simp only [nsmul_eq_mul, mul_one, sub_eq_zero] at balance
  exact_mod_cast balance

abbrev crossesLine {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ) : Prop :=
  rises p i x ∨ falls p i x

theorem section_intersects_even {n : ℕ} (p : Fin n → Pt66) (x : ℝ)
    (h : ∀ i, (p i).1 ≠ x) :
    Even (Finset.univ.filter fun i => crossesLine p i x).card := by
  classical
  have he : (univ.filter fun i => crossesLine p i x) =
      (univ.filter fun i => rises p i x) ∪ (univ.filter fun i => falls p i x) := by
    ext i
    simp [crossesLine]
  rw [he, Finset.card_union_of_disjoint]
  · rw [section_count_balanced p x h]
    exact ⟨_,rfl⟩
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_filter.mp hi).2.1.not_gt (Finset.mem_filter.mp hj).2.2


end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

noncomputable def trap (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (y-x)*(f x+f y)

theorem edge_trap_add (a b : Pt66) (x y z : ℝ) :
    trap (edgeHeight a b) x y + trap (edgeHeight a b) y z =
      trap (edgeHeight a b) x z := by
  unfold trap edgeHeight
  ring

theorem trap_telescope {α : Type*} (T : α → α → ℝ)
    (hT : ∀ x y z, T x y + T y z = T x z)
    (m : ℕ) (x : Fin (m+1) → α) :
    (∑ j : Fin m, T (x j.castSucc) (x j.succ)) = T (x 0) (x (Fin.last m)) := by
  induction m with
  | zero =>
    have h := hT (x 0) (x 0) (x 0)
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    simp [h0]
    linarith
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    let xs : Fin (m+1) → α := fun j => x j.castSucc
    have hx := ih xs
    simp only [xs, Fin.castSucc_zero] at hx
    have he (i : Fin m) : i.castSucc.succ = i.succ.castSucc := by
      apply Fin.ext
      rfl
    have hsum : (∑ i : Fin m, T (x i.castSucc.castSucc) (x i.castSucc.succ)) =
        T (x 0) (x (Fin.last m).castSucc) := by
      calc
        _ = ∑ i : Fin m, T (x i.castSucc.castSucc) (x i.succ.castSucc) :=
          Finset.sum_congr rfl fun i _ => congrArg (T (x i.castSucc.castSucc) ∘ x) (he i)
        _ = _ := hx
    rw [hsum]
    exact hT _ _ _

theorem edge_trapezoid_rewrite (a b : Pt66) (h : a.1 ≠ b.1) :
    trap (edgeHeight a b) a.1 b.1 =
      b.1*b.2-a.1*a.2-turn66 (0,0) a b := by
  unfold trap
  rw [edgeHeight_first, edgeHeight_last a b h]
  unfold turn66
  ring

theorem area_sum_trap {n : ℕ} (p : Fin n → Pt66) (h : ∀ i, (p i).1 ≠ (p (next66 i)).1) :
    twiceArea66 p =
      -(∑ i, trap (edgeHeight (p i) (p (next66 i))) (p i).1 (p (next66 i)).1) := by
  have hcancel : (∑ i, (p (next66 i)).1*(p (next66 i)).2) =
      ∑ i, (p i).1*(p i).2 := by
    apply Fintype.sum_equiv (finRotate n)
    intro i
    rw [next_eq_rotate]
  rw [twiceArea66]
  simp_rw [edge_trapezoid_rewrite _ _ (h _)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hcancel, sub_self, zero_sub, neg_neg]


end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

theorem alternating_pairs (m : ℕ) (f : Fin (2*m) → ℝ) :
    (∑ i, if i.val % 2 = 0 then -(f i) else f i) =
       ∑ j : Fin m, (f ⟨2*j.val+1, by omega⟩ - f ⟨2*j.val, by omega⟩) := by
  classical
  let e : (Fin m × Fin 2) ≃ Fin (2*m) := Equiv.ofBijective
    (fun (j,i) => ⟨2*j.val+i.val, by have := j.isLt; have := i.isLt; omega⟩) (by
      constructor
      · rintro ⟨j,i⟩ ⟨k,l⟩ he
        have h := congrArg Fin.val he
        change 2*j.val+i.val = 2*k.val+l.val at h
        have hi := i.isLt
        have hl := l.isLt
        exact Prod.ext (Fin.ext (by change j.val = k.val; omega))
          (Fin.ext (by change i.val = l.val; omega))
      · intro i
        have hi := i.isLt
        exact ⟨(⟨i.val/2,by omega⟩,⟨i.val%2,by omega⟩),Fin.ext (by
          change 2*(i.val/2)+i.val%2=i.val
          omega)⟩)
  symm
  calc
    _ = ∑ p : Fin m × Fin 2,
        if (e p).val % 2 = 0 then -(f (e p)) else f (e p) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.sum_univ_two]
      have h0 : (e (j,0)).val % 2 = 0 := by change (2*j.val+0)%2=0; omega
      have h1 : (e (j,1)).val % 2 ≠ 0 := by change (2*j.val+1)%2≠0; omega
      rw [ite_eq_left h0, ite_eq_right h1]
      have h2 : e (j,0) = ⟨2*j.val, by omega⟩ := Fin.ext (by rfl)
      have h3 : e (j,1) = ⟨2*j.val+1, by omega⟩ := Fin.ext (by rfl)
      rw [h2,h3]
      ring
    _ = _ := Fintype.sum_equiv e _ _ fun _ => rfl

theorem alternating_heights_nonneg (m : ℕ) (f : Fin (2*m) → ℝ) (hf : Monotone f) :
    0 ≤ ∑ i, if i.val % 2 = 0 then -(f i) else f i := by
  classical
  rw [alternating_pairs]
  refine Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hf ?_)
  change 2*j.val ≤ 2*j.val+1
  omega

theorem alternating_heights_pos (m : ℕ) (hm : 0 < m) (f : Fin (2*m) → ℝ)
    (hf : StrictMono f) :
    0 < ∑ i, if i.val % 2 = 0 then -(f i) else f i := by
  classical
  rw [alternating_pairs]
  let j0 : Fin m := ⟨0,hm⟩
  have hp : 0 < f ⟨2*j0.val+1, by omega⟩ - f ⟨2*j0.val, by omega⟩ :=
    sub_pos.mpr (hf (by change 2*j0.val < 2*j0.val+1; omega))
  refine hp.trans_le (Finset.single_le_sum
    (f := fun j : Fin m => f ⟨2*j.val+1, by omega⟩ - f ⟨2*j.val, by omega⟩)
    ?_ (Finset.mem_univ j0))
  intro j _
  apply sub_nonneg.mpr
  apply hf.monotone
  change 2*j.val ≤ 2*j.val+1
  omega


end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

noncomputable def clip (l u x : ℝ) : ℝ := max l (min u x)

theorem clip_of_le_left {l u x : ℝ} (hx : x ≤ l) : clip l u x = l :=
  max_eq_left ((min_le_right _ _).trans hx)

theorem clip_of_le_right {l u x : ℝ} (hlu : l ≤ u) (hx : u ≤ x) : clip l u x = u := by
  unfold clip
  rw [min_eq_left hx, max_eq_right hlu]

theorem clip_of_between {l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u) : clip l u x = x := by
  unfold clip
  rw [min_eq_right hu, max_eq_right hl]

theorem trap_clip {a b : Pt66} (hab : a.1 < b.1) (x y : ℝ)
    (hxy : x < y)
    (noA : ¬ (x < a.1 ∧ a.1 < y))
    (noB : ¬ (x < b.1 ∧ b.1 < y)) :
    trap (edgeHeight a b) (clip a.1 b.1 x) (clip a.1 b.1 y) =
      if a.1 ≤ x ∧ y ≤ b.1 then trap (edgeHeight a b) x y else 0 := by
  by_cases hx' : x < a.1
  · have hy' : y ≤ a.1 := le_of_not_gt (fun hh => noA ⟨hx',hh⟩)
    simp [clip_of_le_left hx'.le, clip_of_le_left hy', hx'.not_ge, trap]
  by_cases hy' : b.1 < y
  · have hx'' : b.1 ≤ x := le_of_not_gt (fun hh => noB ⟨hh,hy'⟩)
    simp [clip_of_le_right hab.le hx'', clip_of_le_right hab.le hy'.le, hy'.not_ge, trap]
  have hxge := le_of_not_gt hx'
  have hyle := le_of_not_gt hy'
  rw [clip_of_between hxge (hxy.le.trans hyle), clip_of_between (hxge.trans hxy.le) hyle,
    ite_eq_left ⟨hxge,hyle⟩]

theorem no_gridpoint_between {m : ℕ} {X : Fin (m+1) → ℝ} (hX : StrictMono X)
    (i : Fin m) (j : Fin (m+1)) : ¬ (X i.castSucc < X j ∧ X j < X i.succ) := by
  rintro ⟨hx,hy⟩
  have h1 := hX.lt_iff_lt.mp hx
  have h2 := hX.lt_iff_lt.mp hy
  change i.val < j.val at h1
  change j.val < i.val + 1 at h2
  omega

theorem slab_trap_sum {m : ℕ} (X : Fin (m+1) → ℝ) (hX : StrictMono X)
    (a b : Pt66) (ha : ∃ j, X j = a.1) (hb : ∃ j, X j = b.1)
    (h : a.1 < b.1) :
    (∑ j : Fin m, if a.1 ≤ X j.castSucc ∧ X j.succ ≤ b.1
      then trap (edgeHeight a b) (X j.castSucc) (X j.succ) else 0) =
      trap (edgeHeight a b) a.1 b.1 := by
  classical
  obtain ⟨ja,ha⟩ := ha
  obtain ⟨jb,hb⟩ := hb
  let x := fun j => clip a.1 b.1 (X j)
  have h0 : x 0 = a.1 := by
    apply clip_of_le_left
    rw [← ha]
    exact hX.monotone (Fin.zero_le _)
  have hl : x (Fin.last m) = b.1 := by
    apply clip_of_le_right h.le
    rw [← hb]
    exact hX.monotone (Fin.le_last _)
  have hsum := trap_telescope _ (edge_trap_add a b) m x
  rw [h0,hl] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro j _
  symm
  apply trap_clip h _ _ (hX j.castSucc_lt_succ)
  · rw [← ha]
    exact no_gridpoint_between hX j ja
  · rw [← hb]
    exact no_gridpoint_between hX j jb


end ReflexivityWalk

namespace ReflexivityWalk

open scoped BigOperators

noncomputable def slabTerm (a b : Pt66) (x y : ℝ) : ℝ :=
  if a.1 ≤ x ∧ y ≤ b.1 then -(trap (edgeHeight a b) x y)
  else if b.1 ≤ x ∧ y ≤ a.1 then trap (edgeHeight a b) x y
  else 0

theorem trap_rev {f : ℝ → ℝ} (x y : ℝ) : trap f y x = -(trap f x y) := by
  unfold trap
  ring

theorem slabTerm_symm (a b : Pt66) (h : a.1 ≠ b.1) (x y : ℝ) (hxy : x < y) :
    slabTerm b a x y = -slabTerm a b x y := by
  unfold slabTerm
  by_cases h1 : a.1 ≤ x ∧ y ≤ b.1
  · have h2 : ¬ (b.1 ≤ x ∧ y ≤ a.1) := by rintro ⟨h2,h3⟩; linarith
    rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1, neg_neg]
    unfold trap
    rw [edgeHeight_symm b a h.symm x, edgeHeight_symm b a h.symm y]
  · by_cases h2 : b.1 ≤ x ∧ y ≤ a.1
    · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
      unfold trap
      rw [edgeHeight_symm b a h.symm x, edgeHeight_symm b a h.symm y]
    · simp [h1,h2]

theorem sum_slabTerm_edge {m : ℕ} (X : Fin (m+1) → ℝ) (hX : StrictMono X)
    (a b : Pt66) (ha : ∃ j, X j = a.1) (hb : ∃ j, X j = b.1)
    (hne : a.1 ≠ b.1) :
    (∑ j : Fin m, slabTerm a b (X j.castSucc) (X j.succ)) =
      -trap (edgeHeight a b) a.1 b.1 := by
  classical
  have ascending (a b : Pt66) (ha : ∃ j, X j = a.1) (hb : ∃ j, X j = b.1)
      (hlt : a.1 < b.1) :
      (∑ j : Fin m, slabTerm a b (X j.castSucc) (X j.succ)) =
        -trap (edgeHeight a b) a.1 b.1 := by
    rw [← slab_trap_sum X hX a b ha hb hlt, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hno : ¬ (b.1 ≤ X j.castSucc ∧ X j.succ ≤ a.1) := by
      have hh := hX j.castSucc_lt_succ
      rintro ⟨hlo,hhi⟩
      linarith
    unfold slabTerm
    by_cases hyes : a.1 ≤ X j.castSucc ∧ X j.succ ≤ b.1 <;> simp [hyes,hno]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ascending a b ha hb hlt
  · calc
      _ = ∑ j : Fin m, -slabTerm b a (X j.castSucc) (X j.succ) :=
        Finset.sum_congr rfl fun j _ =>
          slabTerm_symm b a hne.symm _ _ (hX j.castSucc_lt_succ)
      _ = -(-trap (edgeHeight b a) b.1 a.1) := by
        rw [Finset.sum_neg_distrib, ascending b a hb ha hgt]
      _ = _ := by rw [neg_neg, trap_rev, show edgeHeight b a = edgeHeight a b by
          funext x; exact edgeHeight_symm b a hne.symm x]

theorem area_sum_slabs {n m : ℕ} (p : Fin n → Pt66) (X : Fin (m+1) → ℝ)
    (hX : StrictMono X) (covers : ∀ i, ∃ j, X j = (p i).1)
    (hne : ∀ i, (p i).1 ≠ (p (next66 i)).1) :
    twiceArea66 p =
      ∑ j : Fin m, ∑ i : Fin n,
        slabTerm (p i) (p (next66 i)) (X j.castSucc) (X j.succ) := by
  rw [area_sum_trap p hne, ← Finset.sum_neg_distrib, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact (sum_slabTerm_edge X hX _ _ (covers i) (covers (next66 i)) (hne i)).symm


end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

open Finset

/-- One event can remove or insert a pair, or replace one crossing by one
crossing. The unchanged crossings keep the parity of their ranks. -/
theorem rank_parity_at_event {ι : Type*} [DecidableEq ι] (old new keep : Finset ι)
    (inEdge outEdge : ι) (hie : inEdge ≠ outEdge)
    (hnin : inEdge ∉ keep) (hnout : outEdge ∉ keep)
    (hshape :
      (old = keep ∧ new = insert inEdge (insert outEdge keep)) ∨
      (old = insert inEdge (insert outEdge keep) ∧ new = keep) ∨
      (old = insert inEdge keep ∧ new = insert outEdge keep) ∨
      (old = insert outEdge keep ∧ new = insert inEdge keep) ∨
      (old = keep ∧ new = keep)) :
    old.card % 2 = new.card % 2 := by
  have hpair : (insert inEdge (insert outEdge keep)).card = keep.card + 2 := by
    rw [card_insert_of_notMem (by simp [hie, hnin]), card_insert_of_notMem hnout]
  have hsingle_in := card_insert_of_notMem hnin
  have hsingle_out := card_insert_of_notMem hnout
  rcases hshape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

/-- This is the count of crossings below a given edge. Local geometric
comparisons decide which incident edges lie in its filter. -/
theorem rank_parity_of_local_counts {ι : Type*} [DecidableEq ι]
    (old new keep : Finset ι) (inEdge outEdge : ι) (hie : inEdge ≠ outEdge)
    (hkeepOld : (old.erase inEdge).erase outEdge = keep)
    (hkeepNew : (new.erase inEdge).erase outEdge = keep)
    (hcount : ((if inEdge ∈ old then 1 else 0) + (if outEdge ∈ old then 1 else 0)) % 2 =
      ((if inEdge ∈ new then 1 else 0) + (if outEdge ∈ new then 1 else 0)) % 2) :
    old.card % 2 = new.card % 2 := by
  have hdecomp (s : Finset ι) (hs : (s.erase inEdge).erase outEdge = keep) :
      s.card = keep.card + (if inEdge ∈ s then 1 else 0) +
        (if outEdge ∈ s then 1 else 0) := by
    have ho : outEdge ∈ s.erase inEdge ↔ outEdge ∈ s := by simp [Ne.symm hie]
    have hkeep := congrArg Finset.card hs
    simp only [Finset.card_erase_eq_ite, ho] at hkeep
    by_cases h1 : inEdge ∈ s
    · have hs1 := card_pos.mpr ⟨inEdge,h1⟩
      by_cases h2 : outEdge ∈ s
      · have hs2 : 0 < (s.erase inEdge).card := card_pos.mpr ⟨outEdge,ho.mpr h2⟩
        rw [card_erase_of_mem h1] at hs2
        simp only [ite_eq_left h1, ite_eq_left h2] at hkeep ⊢
        omega
      · simp only [ite_eq_left h1, ite_eq_right h2] at hkeep ⊢
        omega
    · by_cases h2 : outEdge ∈ s
      · have hs2 := card_pos.mpr ⟨outEdge,h2⟩
        simp only [ite_eq_right h1, ite_eq_left h2] at hkeep ⊢
        omega
      · simp only [ite_eq_right h1, ite_eq_right h2, add_zero] at hkeep ⊢
        exact hkeep
  rw [hdecomp _ hkeepOld, hdecomp _ hkeepNew]
  omega


end ReflexivityWalk

end

section

open scoped BigOperators Topology
open Filter

namespace ReflexivityWalk

open Finset

noncomputable def edgeAt {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ) : ℝ :=
  edgeHeight (p i) (p (next66 i)) x

noncomputable def sectionBelow {n : ℕ} (p : Fin n → Pt66) (target : Fin n) (x : ℝ) :
    Finset (Fin n) :=
  univ.filter (fun i => crossesLine p i x ∧ edgeAt p i x < edgeAt p target x)

theorem edgeAt_simp_rev {n : ℕ} (p : Fin n → Pt66) (x : ℝ) (i : Fin n)
    (h : (p i).1 ≠ (p (next66 i)).1) :
    edgeAt p i x = edgeHeight (p (next66 i)) (p i) x :=
  edgeHeight_symm _ _ h x

theorem edgeAt_mem {n : ℕ} (p : Fin n → Pt66) (x : ℝ) (i : Fin n)
    (h : crossesLine p i x) :
    (x,edgeAt p i x) ∈ openSegment ℝ (p i) (p (next66 i)) := by
  rcases h with h | h
  · exact section_point _ _ (h.1.trans h.2) _ h.1 h.2
  · have hn : (p i).1 ≠ (p (next66 i)).1 := (h.1.trans h.2).ne'
    rw [edgeAt_simp_rev p x i hn, openSegment_symm ℝ (p i)]
    exact section_point _ _ (h.1.trans h.2) _ h.1 h.2

theorem heights_ne_of_simple {n : ℕ} (p : Fin n → Pt66) (hp : simple66 p)
    (x : ℝ) {i j : Fin n} (hi : crossesLine p i x) (hj : crossesLine p j x)
    (hne : i ≠ j) : edgeAt p i x ≠ edgeAt p j x := by
  intro he
  have ha := edgeAt_mem p x i hi
  have hb := edgeAt_mem p x j hj
  exact Set.disjoint_left.mp (hp i j hne) ha (he.symm ▸ hb)

theorem height_diff_continuous {n : ℕ} (p : Fin n → Pt66) (i j : Fin n) :
    Continuous (fun x : ℝ => edgeAt p i x - edgeAt p j x) := by
  unfold edgeAt edgeHeight
  fun_prop

theorem height_order_near_cut {n : ℕ} (p : Fin n → Pt66) (i j : Fin n) (x : ℝ)
    (h : edgeAt p i x ≠ edgeAt p j x) :
    ∀ᶠ z in 𝓝 x, edgeAt p i z < edgeAt p j z ↔ edgeAt p i x < edgeAt p j x := by
  let f (i : Fin n) := edgeAt p i
  have hf (i : Fin n) : Continuous (f i) := by
    unfold f edgeAt edgeHeight
    fun_prop
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [(hf i).continuousAt.eventually_lt (hf j).continuousAt h] with y hy
    exact iff_of_true hy h
  · filter_upwards [(hf j).continuousAt.eventually_lt (hf i).continuousAt h] with y hy
    exact iff_of_false (not_lt_of_gt hy) (not_lt_of_gt h)

theorem spans_cut_eventually {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ)
    (hi : (p i).1 ≠ x) (hj : (p (next66 i)).1 ≠ x) :
    ∀ᶠ y in 𝓝 x, crossesLine p i y ↔ crossesLine p i x := by
  have localSign (a : ℝ) (ha : a ≠ x) :
      ∀ᶠ y : ℝ in 𝓝 x, (a < y ↔ a < x) ∧ (y < a ↔ x < a) := by
    rcases lt_or_gt_of_ne ha with ha | ha
    · filter_upwards [eventually_gt_nhds ha] with y hy
      exact ⟨iff_of_true hy ha, iff_of_false hy.not_gt ha.not_gt⟩
    · filter_upwards [eventually_lt_nhds ha] with y hy
      exact ⟨iff_of_false hy.not_gt ha.not_gt, iff_of_true hy ha⟩
  filter_upwards [localSign _ hi, localSign _ hj] with y h₁ h₂
  simp only [crossesLine, rises, falls, h₁.1, h₁.2, h₂.1, h₂.2]


end ReflexivityWalk

end

section

open scoped BigOperators Topology
open Filter

namespace ReflexivityWalk

open Finset

abbrev before {n : ℕ} (i : Fin n) : Fin n := (finRotate n).symm i

@[simp] theorem next_before {n : ℕ} (i : Fin n) : next66 (before i) = i := by
  rw [next_eq_rotate, Equiv.apply_symm_apply]

@[simp] theorem before_next {n : ℕ} (i : Fin n) : before (next66 i) = i := by
  rw [next_eq_rotate]
  exact (finRotate n).symm_apply_apply i

theorem nonincident_height_ne {n : ℕ} (p : Fin n → Pt66) (hp : general66 p)
    (hm : 2 ≤ n) (v i : Fin n) (hi : i ≠ v) (hj : next66 i ≠ v)
    (hx : (p i).1 ≠ (p (next66 i)).1) :
    edgeAt p i (p v).1 ≠ (p v).2 := by
  intro h
  apply hp.2 i (next66 i) v (next_ne_self hm i).symm hi hj
  unfold edgeAt edgeHeight at h
  unfold turn66
  have hden : (p (next66 i)).1 - (p i).1 ≠ 0 := sub_ne_zero.mpr hx.symm
  field_simp [hden] at h
  nlinarith only [h]

theorem edgeAt_at_vertex {n : ℕ} (p : Fin n → Pt66) (i v : Fin n)
    (h : i = v ∨ next66 i = v) (hxy : (p i).1 ≠ (p (next66 i)).1) :
    edgeAt p i (p v).1 = (p v).2 := by
  rcases h with rfl | h
  · exact edgeHeight_first _ _
  · rw [← h]
    exact edgeHeight_last _ _ hxy

noncomputable def unaffectedBelow {n : ℕ} (p : Fin n → Pt66) (v : Fin n) :
    Finset (Fin n) :=
  univ.filter fun i => (i ≠ v ∧ i ≠ before v) ∧ crossesLine p i (p v).1 ∧
    edgeAt p i (p v).1 < (p v).2

theorem unaffected_stable_at_vertex {n : ℕ} (hn : 2 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (hx : Function.Injective fun i => (p i).1)
    (v i : Fin n) (hi : i = v ∨ i = before v) :
    ∀ᶠ z in 𝓝 (p v).1,
      ((sectionBelow p i z).erase v).erase (before v) = unaffectedBelow p v := by
  classical
  have hxy (j : Fin n) : (p j).1 ≠ (p (next66 j)).1 :=
    fun h => next_ne_self hn j (hx h).symm
  have hv : edgeAt p i (p v).1 = (p v).2 := by
    apply edgeAt_at_vertex p i v _ (hxy i)
    exact hi.elim Or.inl (fun h => Or.inr (by rw [h,next_before]))
  have local_mem (j : Fin n) : ∀ᶠ z in 𝓝 (p v).1,
      j ∈ ((sectionBelow p i z).erase v).erase (before v) ↔ j ∈ unaffectedBelow p v := by
    by_cases h1 : j = v
    · exact Eventually.of_forall fun z => by simp [unaffectedBelow, h1]
    by_cases h2 : j = before v
    · exact Eventually.of_forall fun z => by simp [unaffectedBelow, h2]
    have h3 : next66 j ≠ v := fun h => h2 ((before_next j).symm.trans (congrArg before h))
    have ha := spans_cut_eventually p j (p v).1 (hx.ne h1) (hx.ne h3)
    have hne := nonincident_height_ne p hp hn v j h1 h3 (hxy j)
    have hne' : edgeAt p j (p v).1 ≠ edgeAt p i (p v).1 := hv.symm ▸ hne
    have hb := height_order_near_cut p j i (p v).1 hne'
    filter_upwards [ha,hb] with z hza hzb
    simp [sectionBelow, unaffectedBelow, h1, hza, hzb, hv]
  filter_upwards [Filter.eventually_all.mpr local_mem] with z hz
  exact Finset.ext hz


end ReflexivityWalk

end

section

open scoped BigOperators Topology
open Filter

namespace ReflexivityWalk

theorem edgeAt_sub_at_vertex {n : ℕ} (p : Fin n → Pt66) (v : Fin n)
    (hin : (p (before v)).1 ≠ (p v).1)
    (x : ℝ) :
    edgeAt p (before v) x - edgeAt p v x =
      (x - (p v).1) * (raySlope (p v) (p (before v)) - raySlope (p v) (p (next66 v))) := by
  unfold edgeAt
  rw [next_before, edgeHeight_symm _ _ hin]
  unfold edgeHeight raySlope
  ring

theorem slope_delta_ne {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66) (hp : general66 p)
    (hx : Function.Injective fun i => (p i).1) (v : Fin n) :
    raySlope (p v) (p (before v)) ≠ raySlope (p v) (p (next66 v)) := by
  have hb : before v ≠ v := fun h => next_ne_self (by omega) v (by
    have hh := next_before v
    rwa [h] at hh)
  have hnext := next_ne_self (by omega : 2 ≤ n) v
  have hdiff : before v ≠ next66 v := fun h => next_next_ne_self hn v (by
    have hh := next_before v
    rwa [h] at hh)
  intro he
  apply hp.2 v (before v) (next66 v) hb.symm hnext.symm hdiff
  unfold turn66
  unfold raySlope at he
  have h1 := sub_ne_zero.mpr (hx.ne hb)
  have h2 := sub_ne_zero.mpr (hx.ne hnext)
  field_simp [h1,h2] at he
  nlinarith only [he]

theorem incident_order_right {n : ℕ} (p : Fin n → Pt66) (v : Fin n)
    (hin : (p (before v)).1 ≠ (p v).1)
    {x : ℝ} (hx : (p v).1 < x) :
    edgeAt p (before v) x < edgeAt p v x ↔
      raySlope (p v) (p (before v)) < raySlope (p v) (p (next66 v)) := by
  rw [← sub_neg, edgeAt_sub_at_vertex p v hin, mul_neg_iff]
  have he := sub_pos.mpr hx
  simp [he, he.not_gt, sub_neg]

theorem incident_order_left {n : ℕ} (p : Fin n → Pt66) (v : Fin n)
    (hin : (p (before v)).1 ≠ (p v).1)
    {x : ℝ} (hx : x < (p v).1) :
    edgeAt p (before v) x < edgeAt p v x ↔
      raySlope (p v) (p (next66 v)) < raySlope (p v) (p (before v)) := by
  rw [← sub_neg, edgeAt_sub_at_vertex p v hin, mul_neg_iff]
  have he := sub_neg.mpr hx
  simp [he, he.not_gt, sub_pos]


end ReflexivityWalk

end
