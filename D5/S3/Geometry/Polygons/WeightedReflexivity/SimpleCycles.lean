/- GID: D5/S3/Geometry/Polygons/WeightedReflexivity/SimpleCycles
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The determinant tests identify simple polygonalizations and bound their weights. -/

import D5.S3.Geometry.Polygons.WeightedReflexivity.Model
import Mathlib.Tactic
import D5.S3.Geometry.Polygons.WeightedReflexivity.WeightedWalks
import Mathlib.Data.Fin.Rev

/-! The determinant tests identify simple polygonalizations and bound their weights. -/

section

namespace ReflexivityWalk

def betweenPoint (a b : Pt66) (t : ℝ) : Pt66 :=
  ((1-t)*a.1+t*b.1, (1-t)*a.2+t*b.2)

theorem mem_segment_iff_between (a b x : Pt66) :
    x ∈ openSegment ℝ a b ↔ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ betweenPoint a b t = x := by
  constructor
  · rintro ⟨u,t,hu,ht,htotal,hx⟩
    have he : u = 1 - t := by linarith
    subst u
    exact ⟨t, ht, by linarith, hx⟩
  · rintro ⟨t,ht,ht',rfl⟩
    exact ⟨1-t,t, by linarith,ht,by ring,rfl⟩

theorem turn_between (a b c d : Pt66) (t : ℝ) :
    turn66 a b (betweenPoint c d t) =
      (1-t)*turn66 a b c + t*turn66 a b d := by
  unfold turn66 betweenPoint
  ring

theorem turn_between_self (a b : Pt66) (t : ℝ) :
    turn66 a b (betweenPoint a b t) = 0 := by
  unfold turn66 betweenPoint
  ring

theorem opposite_of_weighted_zero {x y t : ℝ} (hx : x ≠ 0) (ht : 0 < t) (ht' : t < 1)
    (h : (1-t)*x + t*y = 0) : x*y < 0 := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · apply mul_neg_of_neg_of_pos hn
    by_contra! hy
    have h1 := mul_neg_of_pos_of_neg (sub_pos.mpr ht') hn
    have h2 := mul_nonpos_of_nonneg_of_nonpos ht.le hy
    linarith
  · apply mul_neg_of_pos_of_neg hp
    by_contra! hy
    have h1 := mul_pos (sub_pos.mpr ht') hp
    have h2 := mul_nonneg ht.le hy
    linarith

theorem ratio_between {x y : ℝ} (h : x*y < 0) :
    0 < x / (x-y) ∧ x / (x-y) < 1 := by
  rcases mul_neg_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hd : 0 < x-y := by linarith
    exact ⟨div_pos hx hd, (div_lt_iff₀ hd).mpr (by linarith)⟩
  · have hd : x-y < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg hx hd, (div_lt_iff_of_neg hd).mpr (by linarith)⟩

theorem intersection_iff_opposite_turns (a b c d : Pt66)
    (hab : turn66 a b c ≠ 0) (hcd : turn66 c d a ≠ 0) :
    (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty ↔
      turn66 a b c * turn66 a b d < 0 ∧ turn66 c d a * turn66 c d b < 0 := by
  constructor
  · rintro ⟨z, hzab, hzcd⟩
    obtain ⟨u,hu,hu',he⟩ := (mem_segment_iff_between a b z).mp hzab
    obtain ⟨v,hv,hv',hf⟩ := (mem_segment_iff_between c d z).mp hzcd
    constructor
    · apply opposite_of_weighted_zero hab hv hv'
      rw [← turn_between, hf, ← he, turn_between_self]
    · apply opposite_of_weighted_zero hcd hu hu'
      rw [← turn_between, he, ← hf, turn_between_self]
  · rintro ⟨h1,h2⟩
    let u := turn66 c d a / (turn66 c d a - turn66 c d b)
    let v := turn66 a b c / (turn66 a b c - turn66 a b d)
    obtain ⟨hu,hu'⟩ := ratio_between h2
    obtain ⟨hv,hv'⟩ := ratio_between h1
    have hneq {x y : ℝ} (h : x*y < 0) : x-y ≠ 0 := by
      intro he
      have heq := sub_eq_zero.mp he
      rw [heq] at h
      exact (not_lt_of_ge (mul_self_nonneg _)) h
    have h := hneq h1
    have h' := hneq h2
    have e : betweenPoint a b u = betweenPoint c d v := by
      apply Prod.ext
      all_goals
        dsimp [betweenPoint, u, v]
        field_simp [h,h']
        unfold turn66
        ring
    refine ⟨betweenPoint a b u, (mem_segment_iff_between _ _ _).mpr ⟨u,hu,hu',rfl⟩,
      (mem_segment_iff_between _ _ _).mpr ⟨v,hv,hv',e.symm⟩⟩


end ReflexivityWalk

namespace ReflexivityWalk

theorem shared_endpoint_disjoint (a b c : Pt66) (h : turn66 a b c ≠ 0) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ a c) := by
  apply Set.disjoint_left.mpr
  intro z hzab hzac
  obtain ⟨u,_,_,hu⟩ := (mem_segment_iff_between a b z).mp hzab
  obtain ⟨v,hv,_,hvz⟩ := (mem_segment_iff_between a c z).mp hzac
  have hzero : turn66 a b a = 0 := by simp [turn66]
  have he : turn66 a b (betweenPoint a c v) = 0 := by
    rw [hvz, ← hu, turn_between_self]
  rw [turn_between, hzero, mul_zero, zero_add] at he
  exact (mul_ne_zero hv.ne' h) he

theorem nonempty_intersection_iff_signs (a b c d : Pt66)
    (h1 : turn66 a b c ≠ 0) (h2 : turn66 a b d ≠ 0)
    (h3 : turn66 c d a ≠ 0) (h4 : turn66 c d b ≠ 0) :
    (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty ↔
      (decide (0 < turn66 a b c) : Bool) ≠ decide (0 < turn66 a b d) ∧
      (decide (0 < turn66 c d a) : Bool) ≠ decide (0 < turn66 c d b) := by
  rw [intersection_iff_opposite_turns a b c d h1 h3]
  have h {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
      x*y < 0 ↔ (decide (0 < x) : Bool) ≠ decide (0 < y) := by
    rcases lt_or_gt_of_ne hx with hx | hx <;>
      rcases lt_or_gt_of_ne hy with hy | hy <;>
      simp [hx,hy,not_lt_of_gt, mul_neg_iff]
  rw [h h1 h2, h h3 h4]

def gridInReal {w : ℕ} (x : Grid66 w) : Pt66 := (x.1.val,x.2.val)

theorem grid_turn {w : ℕ} (a b c : Grid66 w) :
    turn66 (gridInReal a) (gridInReal b) (gridInReal c) = (orient66 a b c : ℝ) := by
  unfold turn66 gridInReal orient66
  push_cast
  rfl

theorem grid_turn_decide {n w : ℕ} (p : Fin n → Grid66 w) (i j k : Fin n) :
    signs66 p i j k = decide (0 < turn66 (gridInReal (p i)) (gridInReal (p j))
      (gridInReal (p k))) := by
  simp [signs66, grid_turn]

end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

open Finset

noncomputable def realSigns {n : ℕ} (p : Fin n → Pt66) : Signs66 n :=
  fun i j k => decide (0 < turn66 (p i) (p j) (p k))

theorem gridInReal_signs {n w : ℕ} (p : Fin n → Grid66 w) :
    realSigns (gridInReal ∘ p) = signs66 p := by
  funext i j k
  exact (grid_turn_decide p i j k).symm

theorem arc_disjoint_of_plane {n : ℕ} (p : Fin n → Pt66) (hp : general66 p)
    (g : Finset (Arc66 n)) (hg : plane66 (realSigns p) g = true)
    {a b : Arc66 n} (ha : a ∈ g) (hb : b ∈ g) (hne : a ≠ b)
    (hrev : a ≠ (b.2,b.1)) :
    Disjoint (openSegment ℝ (p a.1) (p a.2)) (openSegment ℝ (p b.1) (p b.2)) := by
  simp only [plane66, Bool.and_eq_true, decide_eq_true_eq] at hg
  have hna := (hg.1 a ha).1
  have hnb := (hg.1 b hb).1
  by_cases h11 : a.1 = b.1
  · have h22 : a.2 ≠ b.2 := fun h => hne (Prod.ext h11 h)
    rw [← h11]
    exact shared_endpoint_disjoint _ _ _ (hp.2 _ _ _ hna (h11 ▸ hnb) h22)
  by_cases h12 : a.1 = b.2
  · have h21 : a.2 ≠ b.1 := fun h => hrev (Prod.ext h12 h)
    rw [openSegment_symm ℝ (p b.1), ← h12]
    exact shared_endpoint_disjoint _ _ _ (hp.2 _ _ _ hna (h12 ▸ hnb.symm) h21)
  by_cases h21 : a.2 = b.1
  · rw [openSegment_symm ℝ (p a.1), ← h21]
    exact shared_endpoint_disjoint _ _ _ (hp.2 _ _ _ hna.symm (h21 ▸ hnb) h12)
  by_cases h22 : a.2 = b.2
  · rw [openSegment_symm ℝ (p a.1), openSegment_symm ℝ (p b.1), ← h22]
    exact shared_endpoint_disjoint _ _ _ (hp.2 _ _ _ hna.symm (h22 ▸ hnb.symm) h11)
  have hsign := hg.2 a b
  simp only [ha, hb, h11, h12, h21, h22, not_true_eq_false, false_or] at hsign
  refine Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp ?_)
  rw [nonempty_intersection_iff_signs _ _ _ _
    (hp.2 _ _ _ hna h11 h21) (hp.2 _ _ _ hna h12 h22)
    (hp.2 _ _ _ hnb (Ne.symm h11) (Ne.symm h12)) (hp.2 _ _ _ hnb (Ne.symm h21) (Ne.symm h22))]
  exact fun h => hsign.elim h.1 h.2

theorem next_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : next66 i ≠ i := by
  intro he
  have hv := congrArg Fin.val he
  change (i.val + 1) % n = i.val at hv
  have hi := i.isLt
  by_cases hl : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hl] at hv
    omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self] at hv
    omega

theorem next_next_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : next66 (next66 i) ≠ i := by
  intro he
  have hv := congrArg Fin.val he
  change ((i.val + 1) % n + 1) % n = i.val at hv
  have hi := i.isLt
  by_cases h1 : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at hv
    by_cases h2 : i.val + 1 + 1 < n
    · rw [Nat.mod_eq_of_lt h2] at hv
      omega
    · rw [show i.val + 1 + 1 = n by omega, Nat.mod_self] at hv
      omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (show 1 < n by omega)] at hv
    omega

theorem simple_of_plane_arcs {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (g : Finset (Arc66 n)) (hg : plane66 (realSigns p) g = true)
    (σ : Equiv.Perm (Fin n)) (hm : ∀ i, cyclicArcs σ i ∈ g) : simple66 (p ∘ σ) := by
  intro i j hij
  have hne : cyclicArcs σ i ≠ cyclicArcs σ j :=
    fun he => hij (σ.injective (congrArg Prod.fst he))
  have hrev : cyclicArcs σ i ≠ ((cyclicArcs σ j).2,(cyclicArcs σ j).1) := by
    intro h
    have h1 : i = next66 j := σ.injective (congrArg Prod.fst h)
    have h2 : next66 i = j := σ.injective (congrArg Prod.snd h)
    exact next_next_ne_self hn j (h1 ▸ h2)
  exact arc_disjoint_of_plane p hp g hg (hm i) (hm j) hne hrev


end ReflexivityWalk

end

section

namespace ReflexivityWalk

open Finset

def reverseArc {n : ℕ} (e : Arc66 n) : Arc66 n := (e.2,e.1)

def cycleGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Arc66 n) :=
  univ.image (cyclicArcs σ) ∪ univ.image (reverseArc ∘ cyclicArcs σ)

theorem mem_cycleGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    cyclicArcs σ i ∈ cycleGraph σ := by
  unfold cycleGraph
  exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem mem_cycleGraph_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Arc66 n) :
    e ∈ cycleGraph σ ↔
      (∃ i, cyclicArcs σ i = e) ∨ (∃ i, reverseArc (cyclicArcs σ i) = e) := by
  simp only [cycleGraph, mem_union, mem_image, mem_univ, true_and, Function.comp_apply]

theorem arc_disjoint_of_simple {n : ℕ} (p : Fin n → Pt66)
    (σ : Equiv.Perm (Fin n)) (hs : simple66 (p ∘ σ))
    {a b : Arc66 n} (ha : a ∈ cycleGraph σ) (hb : b ∈ cycleGraph σ)
    (h : a.1 ≠ b.1) :
    Disjoint (openSegment ℝ (p a.1) (p a.2)) (openSegment ℝ (p b.1) (p b.2)) ∨
      a.2 = b.1 ∨ a.1 = b.2 := by
  rcases (mem_cycleGraph_iff σ a).mp ha with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases (mem_cycleGraph_iff σ b).mp hb with ⟨j,rfl⟩ | ⟨j,rfl⟩
  all_goals
    by_cases hident : i = j
    · subst j
      first | exact False.elim (h rfl) | exact Or.inr (Or.inl rfl)
    · left
      have hj : Disjoint (openSegment ℝ (p (σ i)) (p (σ (next66 i))))
          (openSegment ℝ (p (σ j)) (p (σ (next66 j)))) :=
        hs i j hident
      first
      | exact hj
      | exact (openSegment_symm ℝ (p (σ j)) (p (σ (next66 j)))) ▸ hj
      | exact (openSegment_symm ℝ (p (σ i)) (p (σ (next66 i)))) ▸ hj
      | exact (openSegment_symm ℝ (p (σ i)) (p (σ (next66 i)))) ▸
          (openSegment_symm ℝ (p (σ j)) (p (σ (next66 j)))) ▸ hj

theorem plane_cycleGraph {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66) (hp : general66 p)
    (σ : Equiv.Perm (Fin n)) (hs : simple66 (p ∘ σ)) :
    plane66 (realSigns p) (cycleGraph σ) = true := by
  simp only [plane66, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro e he
    rcases (mem_cycleGraph_iff σ e).mp he with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨fun h => next_ne_self (by omega) i (σ.injective h.symm),
        (mem_cycleGraph_iff σ _).mpr (Or.inr ⟨i,rfl⟩)⟩
    · exact ⟨fun h => next_ne_self (by omega) i (σ.injective h),
        mem_cycleGraph σ i⟩
  · intro a b
    by_cases ha : a ∈ cycleGraph σ
    · by_cases hb : b ∈ cycleGraph σ
      · simp only [ha,hb,not_true_eq_false,false_or]
        by_cases h11 : a.1 = b.1
        · exact Or.inl h11
        by_cases h12 : a.1 = b.2
        · exact Or.inr (Or.inl h12)
        by_cases h21 : a.2 = b.1
        · exact Or.inr (Or.inr (Or.inl h21))
        by_cases h22 : a.2 = b.2
        · exact Or.inr (Or.inr (Or.inr (Or.inl h22)))
        simp only [h11,h12,h21,h22,false_or]
        have hna : a.1 ≠ a.2 := by
          rcases (mem_cycleGraph_iff σ a).mp ha with ⟨i,rfl⟩ | ⟨i,rfl⟩
          · exact fun h => next_ne_self (by omega) i (σ.injective h.symm)
          · exact fun h => next_ne_self (by omega) i (σ.injective h)
        have hnb : b.1 ≠ b.2 := by
          rcases (mem_cycleGraph_iff σ b).mp hb with ⟨i,rfl⟩ | ⟨i,rfl⟩
          · exact fun h => next_ne_self (by omega) i (σ.injective h.symm)
          · exact fun h => next_ne_self (by omega) i (σ.injective h)
        have hd := (arc_disjoint_of_simple p σ hs ha hb h11).resolve_right
          (fun hv => hv.elim h21 h12)
        have he : ¬ (openSegment ℝ (p a.1) (p a.2) ∩
            openSegment ℝ (p b.1) (p b.2)).Nonempty :=
          Set.not_nonempty_iff_eq_empty.mpr (Set.disjoint_iff_inter_eq_empty.mp hd)
        rw [nonempty_intersection_iff_signs _ _ _ _
          (hp.2 _ _ _ hna h11 h21) (hp.2 _ _ _ hna h12 h22)
          (hp.2 _ _ _ hnb (Ne.symm h11) (Ne.symm h12))
          (hp.2 _ _ _ hnb (Ne.symm h21) (Ne.symm h22))] at he
        simpa only [realSigns, not_and_or, not_not] using he
      · exact Or.inr (Or.inl hb)
    · exact Or.inl ha


end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

open Finset

def atLeftTurnsPositive {n : ℕ} (s : Signs66 n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, (σ (next66 i)).val = 0 → turnsLeft s σ i = true

theorem admits_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    (s : Signs66 n) (σ : Equiv.Perm (Fin n))
    (h : atLeftTurnsPositive s σ) : admitsWalk s (cycleGraph σ) σ := by
  intro i
  refine ⟨mem_cycleGraph σ i, mem_cycleGraph σ (next66 i),
    fun e => next_next_ne_self hn i (σ.injective e).symm, ?_⟩
  by_cases hz : (σ (next66 i)).val = 0
  · exact Or.inl (h i hz)
  · exact Or.inr hz

theorem leftTurns_add_reflex {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66) (hp : general66 p)
    (σ : Equiv.Perm (Fin n)) (ha : 0 < twiceArea66 (p ∘ σ)) :
    leftTurns (realSigns p) σ + reflex66 (p ∘ σ) = n := by
  classical
  unfold leftTurns reflex66
  have h (i : Fin n) : ¬ (turnsLeft (realSigns p) σ i = true) ↔
      turn66 ((p ∘ σ) i) ((p ∘ σ) (next66 i)) ((p ∘ σ) (next66 (next66 i))) *
        twiceArea66 (p ∘ σ) < 0 := by
    have h1 := next_ne_self (by omega : 2 ≤ n) i
    have h2 := next_ne_self (by omega : 2 ≤ n) (next66 i)
    have h3 := next_next_ne_self hn i
    have hd := hp.2 _ _ _ (fun e => h1 (σ.injective e).symm)
      (fun e => h3 (σ.injective e).symm) (fun e => h2 (σ.injective e).symm)
    simp only [turnsLeft, realSigns, decide_eq_true_eq, Function.comp_apply,
      mul_neg_iff, ha, not_lt_of_gt ha, and_true, and_false, false_or]
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) hd, fun h => not_lt_of_gt h⟩
  simp_rw [← h]
  exact (card_filter_add_card_filter_not (s := univ) (turnsLeft (realSigns p) σ · = true)).trans
    (by simp)

theorem weight_bounds_of_positive_cycles (m w : ℕ) (hn : 3 ≤ m+1)
    (p : Fin (m + 1) → Pt66) (hp : general66 p) (k : ℕ)
    (orientation : ∀ σ : Equiv.Perm (Fin (m + 1)), simple66 (p ∘ σ) →
      (atLeftTurnsPositive (realSigns p) σ ↔ 0 < twiceArea66 (p ∘ σ)))
    (hbest : ∃ σ : Equiv.Perm (Fin (m + 1)),
      simple66 (p ∘ σ) ∧ 0 < twiceArea66 (p ∘ σ) ∧ reflex66 (p ∘ σ) = k)
    (hmin : ∀ σ : Equiv.Perm (Fin (m + 1)), simple66 (p ∘ σ) → k ≤ reflex66 (p ∘ σ)) :
    let b := radix66 (m+1) w
    b ^ (2 * (m+1-k)) ≤ weight66 b (realSigns p) ∧
      weight66 b (realSigns p) < b ^ (2 * (m+1-k) + 1) := by
  apply weight66_bounds m w (realSigns p) (m+1-k)
  · intro g σ hg hwalk
    have hs := simple_of_plane_arcs hn p hp g hg σ fun i => (hwalk i).1
    have hpos := (orientation σ hs).mp fun i h =>
      (hwalk i).2.2.2.resolve_right (fun hh => hh h)
    have hturn := leftTurns_add_reflex hn p hp σ hpos
    have hh := hmin σ hs
    omega
  · obtain ⟨σ, hs, hpos, hmin⟩ := hbest
    have hturn := leftTurns_add_reflex hn p hp σ hpos
    exact ⟨cycleGraph σ, σ, plane_cycleGraph hn p hp σ hs,
      admits_cycleGraph hn (realSigns p) σ ((orientation σ hs).mpr hpos), by omega⟩


end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

theorem rev_next {n : ℕ} (i : Fin n) :
    (next66 i).rev = (finRotate n).symm i.rev := by
  apply (finRotate n).injective
  rw [Equiv.apply_symm_apply, ← next_eq_rotate]
  apply Fin.ext
  have hi := i.isLt
  simp only [next66, Fin.val_rev, Fin.val_mk]
  have hrev (k : ℕ) : n - (k+1) = n - 1 - k := by omega
  rw [hrev ((i.val+1)%n), hrev i.val]
  by_cases h : i.val+1 < n
  · rw [Nat.mod_eq_of_lt h]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have he : i.val+1 = n := by omega
    rw [he, Nat.mod_self, Nat.sub_zero]
    rw [show n-1+1=n by omega, Nat.mod_self]
    omega

theorem twiceArea_reverse {n : ℕ} (p : Fin n → Pt66) :
    twiceArea66 (p ∘ (Fin.revPerm : Equiv.Perm (Fin n))) = -twiceArea66 p := by
  unfold twiceArea66
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv ((Fin.revPerm : Equiv.Perm (Fin n)).trans (finRotate n).symm)
  intro i
  change turn66 (0,0) (p i.rev) (p (next66 i).rev) =
    -turn66 (0,0) (p ((finRotate n).symm i.rev))
      (p (next66 ((finRotate n).symm i.rev)))
  rw [rev_next, next_eq_rotate, Equiv.apply_symm_apply]
  unfold turn66
  ring

theorem simple_reverse {n : ℕ} (p : Fin n → Pt66) (hp : simple66 p) :
    simple66 (p ∘ (Fin.revPerm : Equiv.Perm (Fin n))) := by
  intro i j hij
  let e := (Fin.revPerm : Equiv.Perm (Fin n)).trans (finRotate n).symm
  have h := hp (e i) (e j) (e.injective.ne hij)
  change Disjoint (openSegment ℝ (p i.rev) (p (next66 i).rev))
    (openSegment ℝ (p j.rev) (p (next66 j).rev))
  change Disjoint (openSegment ℝ (p ((finRotate n).symm i.rev))
      (p (next66 ((finRotate n).symm i.rev))))
    (openSegment ℝ (p ((finRotate n).symm j.rev))
      (p (next66 ((finRotate n).symm j.rev)))) at h
  rw [next_eq_rotate, next_eq_rotate, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  rw [rev_next, rev_next,
    openSegment_symm ℝ (p i.rev), openSegment_symm ℝ (p j.rev)]
  exact h

theorem reflex_reverse {n : ℕ} (p : Fin n → Pt66) :
    reflex66 (p ∘ (Fin.revPerm : Equiv.Perm (Fin n))) = reflex66 p := by
  classical
  let e := (Fin.revPerm : Equiv.Perm (Fin n)).trans
    ((finRotate n).symm.trans (finRotate n).symm)
  unfold reflex66
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_filter]
  apply Fintype.sum_equiv e
  intro i
  have hfirst : next66 (e i) = (next66 i).rev := by
    change next66 ((finRotate n).symm ((finRotate n).symm i.rev)) = (next66 i).rev
    rw [rev_next, next_eq_rotate, Equiv.apply_symm_apply]
  have hsecond : next66 (next66 (e i)) = i.rev := by
    rw [hfirst, rev_next, next_eq_rotate, Equiv.apply_symm_apply]
  have hlast : (next66 (next66 i)).rev = e i := by
    rw [rev_next, rev_next]
    rfl
  have ht : turn66 (p i.rev) (p (next66 i).rev) (p (next66 (next66 i)).rev) =
      -turn66 (p (e i)) (p (next66 (e i))) (p (next66 (next66 (e i)))) := by
    rw [hsecond, hfirst, ← hlast]
    unfold turn66
    ring
  simp only [Function.comp_apply, Fin.revPerm_apply, twiceArea_reverse]
  rw [ht, neg_mul_neg]


end ReflexivityWalk

namespace ReflexivityWalk

theorem exists_positive_minimizer {n : ℕ} (p : Fin n → Pt66) (k : ℕ)
    (hnonzero : ∀ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ) → twiceArea66 (p ∘ σ) ≠ 0)
    (hbest : ∃ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ) ∧ reflex66 (p ∘ σ) = k) :
    ∃ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ) ∧
      0 < twiceArea66 (p ∘ σ) ∧ reflex66 (p ∘ σ) = k := by
  obtain ⟨σ, hs, hr⟩ := hbest
  rcases lt_or_gt_of_ne (hnonzero σ hs) with hn | hp
  · refine ⟨Fin.revPerm.trans σ, simple_reverse (p ∘ σ) hs, ?_, ?_⟩
    · change 0 < twiceArea66 ((p ∘ σ) ∘ Fin.revPerm)
      rw [twiceArea_reverse]
      exact neg_pos.mpr hn
    · change reflex66 ((p ∘ σ) ∘ Fin.revPerm) = k
      rw [reflex_reverse, hr]
  · exact ⟨σ,hs,hp,hr⟩


end ReflexivityWalk

end
