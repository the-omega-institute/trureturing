/- GID: D5/S3/Geometry/Polygons/WeightedReflexivity/SignedArea
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The leftmost turn of a simple polygon has the sign of its signed area. -/

import D5.S3.Geometry.Polygons.WeightedReflexivity.EdgeOrientation
import D5.S3.Geometry.Polygons.WeightedReflexivity.Polygonalization

/-! The leftmost turn of a simple polygon has the sign of its signed area. -/

section

open scoped BigOperators
open Finset

namespace ReflexivityWalk

noncomputable def slabEdges {n : ℕ} (p : Fin n → Pt66) (x : ℝ) : Finset (Fin n) :=
  univ.filter (fun i => crossesLine p i x)

theorem slab_sort {n : ℕ} (p : Fin n → Pt66) (hs : simple66 p) (x : ℝ) :
    ∃ e : Fin (slabEdges p x).card ≃ slabEdges p x,
      StrictMono (fun j => edgeAt p (e j).val x) := by
  classical
  let s := slabEdges p x
  let f : s → ℝ := fun i => edgeAt p i.val x
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    by_contra hn
    exact (heights_ne_of_simple p hs x (mem_filter.mp i.property).2
      (mem_filter.mp j.property).2 hn) h
  let img : Finset ℝ := univ.image f
  have hc : img.card = s.card := by simp [img, card_image_of_injective _ hf]
  let g : s ≃ img := Equiv.ofBijective
    (fun i => ⟨f i, mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), fun ⟨v,hv⟩ => by
      obtain ⟨i,_,he⟩ := mem_image.mp hv
      exact ⟨i, Subtype.ext he⟩⟩
  let iso := img.orderIsoOfFin hc
  let e : Fin s.card ≃ s := iso.toEquiv.trans g.symm
  refine ⟨e,?_⟩
  intro i j hij
  have h (i : Fin s.card) : f (e i) = (iso i).val :=
    congrArg Subtype.val (g.apply_symm_apply (iso i))
  change f (e i) < f (e j)
  rw [h,h]
  exact iso.strictMono hij

theorem slab_rank {n : ℕ} (p : Fin n → Pt66) (x : ℝ)
    (hx : ∀ i, (p i).1 ≠ x) (e : Fin (slabEdges p x).card ≃ slabEdges p x)
    (he : StrictMono fun j => edgeAt p (e j).val x) (j : Fin (slabEdges p x).card) :
    edgeParity p (e j).val x = j.val % 2 := by
  classical
  unfold edgeParity
  rw [halfBelow_regular p _ _ hx]
  have hcard : (sectionBelow p (e j).val x).card = j.val := by
    let f : Fin (slabEdges p x).card ↪ Fin n := ⟨fun j => (e j).val, fun _ _ h => e.injective (Subtype.ext h)⟩
    have hh : (Finset.Iio j).map f = sectionBelow p (e j).val x := by
      ext i
      constructor
      · intro hi
        obtain ⟨k,hk,rfl⟩ := mem_map.mp hi
        have hk' := mem_Iio.mp hk
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (e k).property).2, he hk'⟩
      · intro hi
        obtain ⟨_,hcross,hl⟩ := mem_filter.mp hi
        let a : slabEdges p x := ⟨i, mem_filter.mpr ⟨mem_univ _,hcross⟩⟩
        let k := e.symm a
        have hk : e k = a := e.apply_symm_apply a
        have h := he.lt_iff_lt.mp (show edgeAt p (e k).val x < edgeAt p (e j).val x by
          rw [hk]
          exact hl)
        exact mem_map.mpr ⟨k, mem_Iio.mpr h, congrArg Subtype.val hk⟩
    rw [← hh,card_map,Fin.card_Iio]
  rw [hcard]


end ReflexivityWalk

end

section

open scoped BigOperators
open Finset

namespace ReflexivityWalk

private theorem span_slab_iff {m : ℕ} (X : Fin (m+1) → ℝ) (hX : StrictMono X)
    (j : Fin m) (a b : Fin (m+1)) :
    X a < (X j.castSucc + X j.succ)/2 ∧ (X j.castSucc + X j.succ)/2 < X b ↔
      X a ≤ X j.castSucc ∧ X j.succ ≤ X b := by
  have h := hX j.castSucc_lt_succ
  have h1 : X j.castSucc < (X j.castSucc + X j.succ)/2 := by linarith
  have h2 : (X j.castSucc + X j.succ)/2 < X j.succ := by linarith
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨le_of_not_gt (fun ht => no_gridpoint_between hX j a ⟨ht,ha.trans h2⟩),
      le_of_not_gt (fun ht => no_gridpoint_between hX j b ⟨h1.trans hb,ht⟩)⟩
  · exact fun h => ⟨h.1.trans_lt h1,h2.trans_le h.2⟩

private theorem height_average_strict {n : ℕ} (p : Fin n → Pt66) (a b : ℝ) {i j : Fin n}
    (hm : edgeAt p i ((a+b)/2) < edgeAt p j ((a+b)/2)) :
    edgeAt p i a + edgeAt p i b < edgeAt p j a + edgeAt p j b := by
  rw [show (a+b)/2 = (1-(1/2:ℝ))*a+(1/2:ℝ)*b by ring] at hm
  simp only [edgeAt, height_interpolate] at hm ⊢
  linarith

noncomputable def areaDirection {m : ℕ} (p : Fin (m+1) → Pt66) : ℝ :=
  if sideParity p 0 = 0 then 1 else -1

theorem slab_sign {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1) (hs : simple66 p)
    (X : Fin (m+1) → ℝ) (hX : StrictMono X) (covers : ∀ i, ∃ j, X j = (p i).1)
    (j : Fin m) :
    let a := X j.castSucc
    let b := X j.succ
    let mid := (a+b)/2
    (0 ≤ areaDirection p * ∑ i, slabTerm (p i) (p (next66 i)) a b) ∧
      ((slabEdges p mid).Nonempty → 0 < areaDirection p * ∑ i, slabTerm (p i) (p (next66 i)) a b) := by
  classical
  let a := X j.castSucc
  let b := X j.succ
  let mid := (a+b)/2
  change (0 ≤ areaDirection p * ∑ i, slabTerm (p i) (p (next66 i)) a b) ∧
    ((slabEdges p mid).Nonempty → 0 < areaDirection p * ∑ i, slabTerm (p i) (p (next66 i)) a b)
  have hab : a < b := hX j.castSucc_lt_succ
  have hx (i : Fin (m+1)) : (p i).1 ≠ mid := by
    obtain ⟨k,hk⟩ := covers i
    rw [← hk]
    intro h
    exact no_gridpoint_between hX j k ⟨by change a < X k; rw [h]; dsimp [mid]; linarith,
      by change X k < b; rw [h]; dsimp [mid]; linarith⟩
  have span (u v : Fin (m+1)) :
      ((p u).1 < mid ∧ mid < (p v).1) ↔ ((p u).1 ≤ a ∧ b ≤ (p v).1) := by
    obtain ⟨k,hk⟩ := covers u
    obtain ⟨l,hl⟩ := covers v
    rw [← hk,← hl]
    exact span_slab_iff X hX j k l
  have term_zero (i) (hi : ¬crossesLine p i mid) :
      slabTerm (p i) (p (next66 i)) a b = 0 := by
    unfold slabTerm
    rw [ite_eq_right (fun h => hi (Or.inl ((span _ _).mpr h))),
      ite_eq_right (fun h => hi (Or.inr ((span _ _).mpr h)))]
  obtain ⟨e,he⟩ := slab_sort p hs mid
  let k := (slabEdges p mid).card
  have hEven : Even k := section_intersects_even p mid hx
  obtain ⟨t,ht⟩ := hEven
  have ht' : 2*t = k := by omega
  let ei : Fin (2*t) ≃ slabEdges p mid := (finCongr ht').trans e
  have eiMono : StrictMono fun j => edgeAt p (ei j).val mid := by
    intro i j h
    exact he (by exact h)
  let f (j : Fin (2*t)) : ℝ :=
    edgeAt p (ei j).val a + edgeAt p (ei j).val b
  have fmono : StrictMono f := fun i j h => height_average_strict p a b (eiMono h)
  have hsum :
      (∑ i, slabTerm (p i) (p (next66 i)) a b) =
        areaDirection p * ((b-a) * ∑ j, if j.val % 2 = 0 then -(f j) else f j) := by
    have restrict :
        (∑ i, slabTerm (p i) (p (next66 i)) a b) =
          ∑ v : slabEdges p mid, slabTerm (p v.val) (p (next66 v.val)) a b := by
      have hh := Finset.sum_filter (s := (univ : Finset (Fin (m+1)))) (p := fun i => crossesLine p i mid)
        (f := fun i => slabTerm (p i) (p (next66 i)) a b)
      rw [show (univ.filter fun i => crossesLine p i mid) = slabEdges p mid from rfl] at hh
      have hsub : (∑ i ∈ slabEdges p mid, slabTerm (p i) (p (next66 i)) a b) =
          ∑ i : slabEdges p mid, slabTerm (p i.val) (p (next66 i.val)) a b :=
        Finset.sum_subtype (slabEdges p mid)
        (fun i => Iff.rfl : ∀ i : Fin (m+1), i ∈ slabEdges p mid ↔ i ∈ slabEdges p mid)
        (fun i => slabTerm (p i) (p (next66 i)) a b)
      rw [← hsub]
      refine Eq.trans ?_ hh.symm
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with h
      · rfl
      · exact term_zero i h
    rw [restrict, Finset.mul_sum, Finset.mul_sum]
    symm
    apply Fintype.sum_equiv ei
    intro l
    symm
    let i := (ei l).val
    have hi : crossesLine p i mid := (Finset.mem_filter.mp (ei l).property).2
    have hr :
        edgeParity p i mid = l.val % 2 := by
      exact slab_rank p mid hx e he ((finCongr ht') l)
    have hpar := sideParity_constant hm p hp hxy hs i
    have hs2 : sideParity p 0 < 2 := Nat.mod_lt _ (by decide)
    rw [sideParity_at_cut (by omega) p hp hxy hs i mid hi, hr] at hpar
    change slabTerm (p i) (p (next66 i)) a b =
      areaDirection p * ((b-a) * (if l.val%2 = 0 then -(edgeAt p i a + edgeAt p i b)
        else (edgeAt p i a + edgeAt p i b)))
    have hleft : l.val % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases hi with hi | hi
    · have hdir : (p i).1 < (p (next66 i)).1 := hi.1.trans hi.2
      rw [ite_eq_left hdir, add_zero] at hpar
      rw [slabTerm, ite_eq_left ((span _ _).mp hi)]
      by_cases hzero : l.val % 2 = 0
      · rw [ite_eq_left hzero, areaDirection, ite_eq_left (hpar.symm.trans (by omega))]
        unfold trap edgeAt
        ring
      · have hz : sideParity p 0 ≠ 0 := by omega
        rw [ite_eq_right hzero, areaDirection, ite_eq_right hz]
        unfold trap edgeAt
        ring
    · have hdir : ¬ (p i).1 < (p (next66 i)).1 := (hi.1.trans hi.2).not_gt
      rw [ite_eq_right hdir] at hpar
      have hno : ¬ ((p i).1 ≤ a ∧ b ≤ (p (next66 i)).1) :=
        fun h => hdir (h.1.trans_lt (hab.trans_le h.2))
      rw [slabTerm, ite_eq_right hno, ite_eq_left ((span _ _).mp hi)]
      by_cases hzero : l.val % 2 = 0
      · have hz : sideParity p 0 ≠ 0 := by omega
        rw [ite_eq_left hzero, areaDirection, ite_eq_right hz]
        unfold trap edgeAt
        ring
      · have hz : sideParity p 0 = 0 := by omega
        rw [ite_eq_right hzero, areaDirection, ite_eq_left hz]
        unfold trap edgeAt
        ring

  have hdir : areaDirection p * areaDirection p = 1 := by
    unfold areaDirection
    split_ifs <;> norm_num
  rw [hsum, ← mul_assoc, hdir, one_mul]
  refine ⟨mul_nonneg (sub_nonneg.mpr hab.le) (alternating_heights_nonneg t f fmono.monotone),?_⟩
  intro h
  have hk : 0 < k := Finset.card_pos.mpr h
  exact mul_pos (sub_pos.mpr hab) (alternating_heights_pos t (by omega) f fmono)


end ReflexivityWalk

end

section

open scoped BigOperators
open Finset

namespace ReflexivityWalk

theorem area_direction_positive {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1) (hs : simple66 p) :
    0 < areaDirection p * twiceArea66 p := by
  classical
  let xs := (univ : Finset (Fin (m+1))).image fun j => (p j).1
  have hc : xs.card = m+1 := by simp [xs,card_image_of_injective _ hxy]
  let X : Fin (m+1) → ℝ := xs.orderEmbOfFin hc
  have hX : StrictMono X := (xs.orderEmbOfFin hc).strictMono
  have covers (i : Fin (m+1)) : ∃ j, X j = (p i).1 := by
    have h : (p i).1 ∈ xs := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    change (p i).1 ∈ Set.range (xs.orderEmbOfFin hc)
    rwa [range_orderEmbOfFin]
  have hne (i : Fin (m+1)) : (p i).1 ≠ (p (next66 i)).1 :=
    hxy.ne (next_ne_self (by omega) i).symm
  rw [area_sum_slabs p X hX covers hne, Finset.mul_sum]
  have nonneg (j : Fin m) := (slab_sign hm p hp hxy hs X hX covers j).1
  obtain ⟨k,hk⟩ := covers (0 : Fin (m+1))
  obtain ⟨l,hl⟩ := covers (next66 (0 : Fin (m+1)))
  have hex : ∃ j : Fin m, crossesLine p 0 ((X j.castSucc + X j.succ)/2) := by
    have hkne : k ≠ l := fun h => hne 0 (hk.symm.trans (h ▸ hl))
    rcases lt_or_gt_of_ne hkne with h | h
    · have hklt : k.val < m := by have := l.isLt; omega
      let j : Fin m := ⟨k.val,hklt⟩
      have hcast : j.castSucc = k := Fin.ext rfl
      have hsucc : j.succ ≤ l := by change k.val+1 ≤ l.val; exact h
      have ht := hX j.castSucc_lt_succ
      refine ⟨j, Or.inl ⟨?_,?_⟩⟩
      · rw [← hk, ← hcast]
        linarith
      · rw [← hl]
        linarith [hX.monotone hsucc]
    · have hllt : l.val < m := by have := k.isLt; omega
      let j : Fin m := ⟨l.val,hllt⟩
      have hcast : j.castSucc = l := Fin.ext rfl
      have hsucc : j.succ ≤ k := by change l.val+1 ≤ k.val; exact h
      have ht := hX j.castSucc_lt_succ
      refine ⟨j, Or.inr ⟨?_,?_⟩⟩
      · rw [← hl, ← hcast]
        linarith
      · rw [← hk]
        linarith [hX.monotone hsucc]
  obtain ⟨j,hj⟩ := hex
  have hpos := (slab_sign hm p hp hxy hs X hX covers j).2
    ⟨0,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  exact hpos.trans_le (single_le_sum (fun i _ => nonneg i) (mem_univ _))

theorem area_sign_parity {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1) (hs : simple66 p) :
    twiceArea66 p ≠ 0 ∧ (0 < twiceArea66 p ↔ sideParity p 0 = 0) := by
  have h := area_direction_positive hm p hp hxy hs
  unfold areaDirection at h
  by_cases hp : sideParity p 0 = 0
  · rw [ite_eq_left hp,one_mul] at h
    exact ⟨h.ne',iff_of_true h hp⟩
  · rw [ite_eq_right hp,neg_one_mul] at h
    exact ⟨(neg_pos.mp h).ne,iff_of_false (neg_pos.mp h).not_gt hp⟩


end ReflexivityWalk

end

section

open scoped Topology
open Filter Finset

namespace ReflexivityWalk

theorem leftmost_area_distinct {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hx : Function.Injective fun i => (p i).1)
    (hs : simple66 p) (v : Fin (m+1))
    (hleft : ∀ j, j ≠ v → (p v).1 < (p j).1) :
    twiceArea66 p ≠ 0 ∧
      (0 < twiceArea66 p ↔ 0 < turn66 (p (before v)) (p v) (p (next66 v))) := by
  classical
  have hn : 3 ≤ m+1 := by omega
  have hvn : next66 v ≠ v := next_ne_self (by omega) v
  have hvb : before v ≠ v := fun h => hvn (by
    have hh := next_before v
    rwa [h] at hh)
  have hA := hleft (before v) hvb
  have hB := hleft (next66 v) hvn
  have base : unaffectedBelow p v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hh := (mem_filter.mp hi).2
    have hnxt : next66 i ≠ v := fun h =>
      hh.1.2 ((before_next i).symm.trans (congrArg before h))
    exact hh.2.1.elim (fun h => (hleft i hh.1.1).not_gt h.1)
      (fun h => (hleft (next66 i) hnxt).not_gt h.1)
  have ev := unaffected_half_stable (by omega) p hp hx v v (Or.inl rfl)
  have avoids : ∀ᶠ x in 𝓝 (p v).1, ∀ j, j ≠ v → x < (p j).1 := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : j = v
    · exact Eventually.of_forall fun _ h => (h hj).elim
    · exact (eventually_lt_nhds (hleft j hj)).mono fun _ h _ => h
  have ev' : ∀ᶠ x in 𝓝[>] (p v).1,
      (p v).1 < x ∧ (∀ j, j ≠ v → x < (p j).1) ∧
      ((halfBelow p v x).erase v).erase (before v) = ∅ := by
    filter_upwards [self_mem_nhdsWithin, avoids.filter_mono nhdsWithin_le_nhds,
      ev.filter_mono nhdsWithin_le_nhds] with x h1 h2 h3
    exact ⟨h1,h2,h3.trans base⟩
  obtain ⟨x,hxv,hothers,hbase⟩ := ev'.exists
  have hreg (j : Fin (m+1)) : (p j).1 ≠ x := by
    by_cases h : j = v
    · rw [h]; exact hxv.ne
    · exact (hothers j h).ne'
  have hsout : crossesLine p v x := Or.inl ⟨hxv,hothers _ hvn⟩
  have hsin : crossesLine p (before v) x := Or.inr ⟨by rwa [next_before],hothers _ hvb⟩
  have hout : v ∉ halfBelow p v x := by simp [halfBelow]
  have hp_in :
      before v ∈ halfBelow p v x ↔ edgeAt p (before v) x < edgeAt p v x := by
    rw [halfBelow_regular p v x hreg]
    exact (mem_filter.trans (by simpa only [mem_univ,true_and] using
      (and_iff_right hsin : (crossesLine p (before v) x ∧ edgeAt p (before v) x <
        edgeAt p v x) ↔ _)))
  have hpar : sideParity p 0 = edgeParity p v x := by
    rw [← sideParity_constant hm p hp hx hs v, sideParity_at_cut hn p hp hx hs v x hsout]
    simp only [ite_eq_left hB,add_zero,edgeParity,Nat.mod_mod]
  have rank : edgeParity p v x = 0 ↔ ¬ edgeAt p (before v) x < edgeAt p v x := by
    unfold edgeParity
    rw [erase_eq_of_notMem hout] at hbase
    by_cases h : before v ∈ halfBelow p v x
    · have hcard := card_erase_of_mem h
      rw [hbase,card_empty] at hcard
      have hpos := card_pos.mpr ⟨before v,h⟩
      have h1 : (halfBelow p v x).card = 1 := by omega
      rw [h1]
      exact iff_of_false (by decide) (not_not.mpr (hp_in.mp h))
    · rw [erase_eq_of_notMem h, ← card_eq_zero] at hbase
      rw [hbase]
      exact iff_of_true (by decide) (fun ht => h (hp_in.mpr ht))
  have ho := incident_order_right p v hA.ne' hxv
  have hsl := slope_delta_ne hn p hp hx v
  have hturn : ¬ edgeAt p (before v) x < edgeAt p v x ↔
      0 < turn66 (p (before v)) (p v) (p (next66 v)) := by
    rw [ho]
    have he : turn66 (p (before v)) (p v) (p (next66 v)) =
        -turn66 (p v) (p (before v)) (p (next66 v)) := by unfold turn66; ring
    rw [he,neg_pos,turn_slope _ _ _ hA hB]
    have hd : 0 < ((p (before v)).1-(p v).1)*((p (next66 v)).1-(p v).1) :=
      mul_pos (sub_pos.mpr hA) (sub_pos.mpr hB)
    rw [mul_neg_iff,sub_neg,sub_pos]
    constructor
    · intro hn
      exact Or.inl ⟨hd, lt_of_le_of_ne (le_of_not_gt hn) hsl.symm⟩
    · rintro (h | h)
      · exact h.2.not_gt
      · exact (hd.not_gt h.1).elim
  have h := area_sign_parity hm p hp hx hs
  exact ⟨h.1,h.2.trans (by rw [hpar]; exact rank.trans hturn)⟩


end ReflexivityWalk

end

section

open scoped Topology
open Filter

namespace ReflexivityWalk

theorem shear_leftmost_distinct {m : ℕ} (p : Fin (m+1) → Pt66)
    (hp : Function.Injective p) (v : Fin (m+1))
    (hleft : ∀ j, j ≠ v → (p v).1 < (p j).1) :
    ∃ t : ℝ, (Function.Injective fun i => (shear t (p i)).1) ∧
      ∀ j, j ≠ v → (shear t (p v)).1 < (shear t (p j)).1 := by
  classical
  have eventually_left : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      ∀ j, j ≠ v → (shear t (p v)).1 < (shear t (p j)).1 := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : j = v
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have hcont (j : Fin (m+1)) : Continuous fun t => (shear t (p j)).1 := by
      unfold shear
      dsimp
      fun_prop
    have h0 : (shear 0 (p v)).1 < (shear 0 (p j)).1 := by
      simpa [shear] using hleft j hj
    exact ((hcont v).continuousAt.eventually_lt (hcont j).continuousAt h0).mono
      (fun _ h _ => h)
  let bad : Fin (m+1) × Fin (m+1) → ℝ := fun ij =>
    ((p ij.2).1 - (p ij.1).1) / ((p ij.1).2 - (p ij.2).2)
  obtain ⟨l,r,⟨hl,hr⟩,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp eventually_left
  have hi : (Set.Ioo l r : Set ℝ).Infinite := Set.Ioo_infinite (hl.trans hr)
  obtain ⟨t,ht,hnot⟩ := hi.exists_notMem_finite ((Finset.univ.image bad).finite_toSet)
  refine ⟨t,fun i j h => ?_, hI ht⟩
  by_cases hy : (p i).2 = (p j).2
  · have hx : (p i).1 = (p j).1 := by
      change (p i).1 + t*(p i).2 = (p j).1 + t*(p j).2 at h
      rw [hy] at h
      linarith
    exact hp (Prod.ext hx hy)
  · exfalso
    apply hnot
    change t ∈ Finset.univ.image bad
    refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,?_⟩
    change ((p j).1 - (p i).1) / ((p i).2 - (p j).2) = t
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    change (p i).1 + t*(p i).2 = (p j).1 + t*(p j).2 at h
    linarith [show t*((p i).2-(p j).2) = t*(p i).2-t*(p j).2 by ring]

theorem leftmost_area {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hs : simple66 p) (v : Fin (m+1))
    (hleft : ∀ j, j ≠ v → (p v).1 < (p j).1) :
    twiceArea66 p ≠ 0 ∧
      (0 < twiceArea66 p ↔ 0 < turn66 (p (before v)) (p v) (p (next66 v))) := by
  obtain ⟨t,ht,hl⟩ := shear_leftmost_distinct p hp.1 v hleft
  have h := leftmost_area_distinct hm (shear t ∘ p) (general_shear p hp t) ht
    ((simple_shear p t).mpr hs) v hl
  simpa only [area_shear, Function.comp_apply, turn_shear] using h

theorem orientationLaw_proved (m : ℕ) (hm : 2 ≤ m) :
    orientationLaw m := by
  intro p hp hl σ hs
  let v := σ.symm 0
  have hv : σ v = 0 := σ.apply_symm_apply 0
  have hg : general66 (p ∘ σ) :=
    ⟨hp.1.comp σ.injective, fun i j k hij hik hjk =>
      hp.2 _ _ _ (σ.injective.ne hij) (σ.injective.ne hik) (σ.injective.ne hjk)⟩
  have hleft (j : Fin (m+1)) (hj : j ≠ v) : ((p ∘ σ) v).1 < ((p ∘ σ) j).1 := by
    change (p (σ v)).1 < (p (σ j)).1
    rw [hv]
    exact hl _ (fun h => hj (σ.injective ((Fin.ext h).trans hv.symm)))
  have h := leftmost_area hm (p ∘ σ) hg hs v hleft
  refine ⟨h.1,?_⟩
  rw [h.2]
  constructor
  · intro hh
    have hval : (σ (next66 (before v))).val = 0 := by
      rw [next_before,hv]
      rfl
    have ht := hh (before v) hval
    simpa only [turnsLeft,realSigns,decide_eq_true_eq, next_before, Function.comp_apply] using ht
  · intro hh i hi
    have hi' : next66 i = v := σ.injective ((Fin.ext hi).trans hv.symm)
    have he : i = before v := (before_next i).symm.trans (congrArg before hi')
    subst i
    simpa only [turnsLeft,realSigns,decide_eq_true_eq,next_before,Function.comp_apply] using hh


end ReflexivityWalk

end
