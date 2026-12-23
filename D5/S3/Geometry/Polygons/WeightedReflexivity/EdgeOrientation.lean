/- GID: D5/S3/Geometry/Polygons/WeightedReflexivity/EdgeOrientation
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Rank parities across vertex events determine a uniform orientation sign. -/

import D5.S3.Geometry.Polygons.WeightedReflexivity.VerticalSweep
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue

/-! Rank parities across vertex events determine a uniform orientation sign. -/

section

open scoped BigOperators Topology
open Filter

namespace ReflexivityWalk

open Finset

abbrev crossesHalfOpen {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ) : Prop :=
  ((p i).1 ≤ x ∧ x < (p (next66 i)).1) ∨
    ((p (next66 i)).1 ≤ x ∧ x < (p i).1)

noncomputable def halfBelow {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ) :
    Finset (Fin n) :=
  univ.filter fun j => crossesHalfOpen p j x ∧ edgeAt p j x < edgeAt p i x

theorem half_open_same_if_regular {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ)
    (ha : (p i).1 ≠ x) (hb : (p (next66 i)).1 ≠ x) :
    crossesHalfOpen p i x ↔ crossesLine p i x := by
  constructor
  · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
    · exact Or.inl ⟨lt_of_le_of_ne h1 ha,h2⟩
    · exact Or.inr ⟨lt_of_le_of_ne h1 hb,h2⟩
  · exact Or.imp (fun h => ⟨h.1.le,h.2⟩) (fun h => ⟨h.1.le,h.2⟩)

theorem halfBelow_regular {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ)
    (h : ∀ j, (p j).1 ≠ x) : halfBelow p i x = sectionBelow p i x := by
  ext j
  simp only [halfBelow,sectionBelow,mem_filter,mem_univ,true_and,
    half_open_same_if_regular p j x (h j) (h (next66 j))]

theorem half_open_stable_regular {n : ℕ} (p : Fin n → Pt66) (j : Fin n) (x : ℝ)
    (h1 : (p j).1 ≠ x) (h2 : (p (next66 j)).1 ≠ x) :
    ∀ᶠ z in 𝓝 x, crossesHalfOpen p j z ↔ crossesHalfOpen p j x := by
  have avoids (a : ℝ) (ha : a ≠ x) : ∀ᶠ z in 𝓝 x, a ≠ z := by
    rcases lt_or_gt_of_ne ha with ha | ha
    · exact (eventually_gt_nhds ha).mono (fun _ hz => hz.ne)
    · exact (eventually_lt_nhds ha).mono (fun _ hz => hz.ne')
  filter_upwards [spans_cut_eventually p j x h1 h2, avoids _ h1, avoids _ h2] with z hz ha hb
  rw [half_open_same_if_regular p j z ha hb, half_open_same_if_regular p j x h1 h2]
  exact hz

theorem half_open_outgoing {n : ℕ} (p : Fin n → Pt66) (v : Fin n)
    (he : (p v).1 ≠ (p (next66 v)).1) :
    ∀ᶠ z in 𝓝 (p v).1,
      crossesHalfOpen p v z ↔
        if z < (p v).1 then (p (next66 v)).1 < (p v).1 else (p v).1 < (p (next66 v)).1 := by
  rcases lt_or_gt_of_ne he with h | h
  · filter_upwards [eventually_lt_nhds h] with z hz
    by_cases hz' : z < (p v).1
    · simp [crossesHalfOpen, h.not_gt, hz', hz.not_ge, hz'.not_ge]
    · simp [crossesHalfOpen, h, hz', hz, le_of_not_gt hz']
  · filter_upwards [eventually_gt_nhds h] with z hz
    by_cases hz' : z < (p v).1
    · simp [crossesHalfOpen, h, hz', hz.le, hz'.not_ge]
    · simp [crossesHalfOpen, h.not_gt, hz', hz.not_gt]

theorem half_open_incoming {n : ℕ} (p : Fin n → Pt66) (v : Fin n)
    (he : (p v).1 ≠ (p (before v)).1) :
    ∀ᶠ z in 𝓝 (p v).1,
      crossesHalfOpen p (before v) z ↔
        if z < (p v).1 then (p (before v)).1 < (p v).1 else (p v).1 < (p (before v)).1 := by
  have hchange (z : ℝ) : crossesHalfOpen p (before v) z ↔
      ((p (before v)).1 ≤ z ∧ z < (p v).1) ∨
      ((p v).1 ≤ z ∧ z < (p (before v)).1) := by
    unfold crossesHalfOpen
    rw [next_before]
  rcases lt_or_gt_of_ne he with h | h
  · filter_upwards [eventually_lt_nhds h] with z hz
    rw [hchange]
    by_cases hz' : z < (p v).1
    · simp [-finRotate_symm_apply, h.not_gt, hz', hz.not_ge, hz'.not_ge]
    · simp [-finRotate_symm_apply, h, hz', hz, le_of_not_gt hz']
  · filter_upwards [eventually_gt_nhds h] with z hz
    rw [hchange]
    by_cases hz' : z < (p v).1
    · simp [-finRotate_symm_apply, h, hz', hz.le, hz'.not_ge]
    · simp [-finRotate_symm_apply, h.not_gt, hz', hz.not_gt]


end ReflexivityWalk

namespace ReflexivityWalk

open Finset

theorem unaffected_half_stable {n : ℕ} (hn : 2 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (hx : Function.Injective fun i => (p i).1)
    (v i : Fin n) (hi : i = v ∨ i = before v) :
    ∀ᶠ z in 𝓝 (p v).1,
      ((halfBelow p i z).erase v).erase (before v) = unaffectedBelow p v := by
  classical
  have hxy (j : Fin n) : (p j).1 ≠ (p (next66 j)).1 :=
    fun h => next_ne_self hn j (hx h).symm
  have hv : edgeAt p i (p v).1 = (p v).2 := by
    apply edgeAt_at_vertex p i v _ (hxy i)
    exact hi.elim Or.inl (fun h => Or.inr (by rw [h,next_before]))
  have local_mem (j : Fin n) : ∀ᶠ z in 𝓝 (p v).1,
      j ∈ ((halfBelow p i z).erase v).erase (before v) ↔ j ∈ unaffectedBelow p v := by
    by_cases h1 : j = v
    · exact Eventually.of_forall fun z => by simp [unaffectedBelow, h1]
    by_cases h2 : j = before v
    · exact Eventually.of_forall fun z => by simp [unaffectedBelow, h2]
    have h3 : next66 j ≠ v := fun h => h2 ((before_next j).symm.trans (congrArg before h))
    have ha := half_open_stable_regular p j (p v).1 (hx.ne h1) (hx.ne h3)
    have hb := height_order_near_cut p j i (p v).1
      (hv.symm ▸ nonincident_height_ne p hp hn v j h1 h3 (hxy j))
    filter_upwards [ha,hb] with z hza hzb
    simp [halfBelow, unaffectedBelow, h1, hza, hzb, hv,
      half_open_same_if_regular p j (p v).1 (hx.ne h1) (hx.ne h3)]
  filter_upwards [Filter.eventually_all.mpr local_mem] with z hz
  exact Finset.ext hz

end ReflexivityWalk

end

section

open scoped BigOperators Topology
open Filter

namespace ReflexivityWalk

open Finset

theorem half_rank_regular {n : ℕ} (p : Fin n → Pt66) (hp : simple66 p)
    (i : Fin n) (x : ℝ) (hi : crossesLine p i x)
    (hx : ∀ j, (p j).1 ≠ x) :
    ∀ᶠ z in 𝓝 x, halfBelow p i z = halfBelow p i x := by
  classical
  have each (j : Fin n) : ∀ᶠ z in 𝓝 x, j ∈ halfBelow p i z ↔ j ∈ halfBelow p i x := by
    by_cases hji : j = i
    · subst j
      exact Eventually.of_forall fun z => by simp [halfBelow]
    have hs := half_open_stable_regular p j x (hx j) (hx (next66 j))
    by_cases hj : crossesLine p j x
    · have hh := height_order_near_cut p j i x (heights_ne_of_simple p hp x hj hi hji)
      filter_upwards [hs,hh] with z hz ht
      simp only [halfBelow, mem_filter,mem_univ,true_and, hz,ht]
    · have h : ¬ crossesHalfOpen p j x := fun h =>
        hj ((half_open_same_if_regular p j x (hx j) (hx (next66 j))).mp h)
      filter_upwards [hs] with z hz
      simp [halfBelow,hz,h]
  filter_upwards [Filter.eventually_all.mpr each] with z hz
  exact Finset.ext hz

theorem half_rank_stable_nonincident {n : ℕ}
    (p : Fin n → Pt66) (hxy : Function.Injective fun j => (p j).1)
    (hsimple : simple66 p) (i v : Fin n) (hi : crossesLine p i (p v).1) :
    ∀ᶠ z in 𝓝 (p v).1,
      ((halfBelow p i z).erase v).erase (before v) =
        ((halfBelow p i (p v).1).erase v).erase (before v) := by
  classical
  have each (j : Fin n) : ∀ᶠ z in 𝓝 (p v).1,
      j ∈ ((halfBelow p i z).erase v).erase (before v) ↔
        j ∈ ((halfBelow p i (p v).1).erase v).erase (before v) := by
    by_cases h1 : j = v
    · subst j
      exact Eventually.of_forall fun z => by simp
    by_cases h2 : j = before v
    · subst j
      exact Eventually.of_forall fun z => by simp
    have hnnext : next66 j ≠ v := fun h =>
      h2 ((before_next j).symm.trans (congrArg before h))
    have hs := half_open_stable_regular p j (p v).1 (hxy.ne h1) (hxy.ne hnnext)
    by_cases hj : crossesLine p j (p v).1
    · by_cases hji : j = i
      · subst j
        exact Eventually.of_forall fun z => by simp [halfBelow]
      have hh := height_order_near_cut p j i _ (heights_ne_of_simple p hsimple _ hj hi hji)
      filter_upwards [hs,hh] with z hz ht
      simp only [mem_erase,halfBelow,mem_filter,mem_univ,true_and,hz,ht]
    · have h : ¬ crossesHalfOpen p j (p v).1 := fun h =>
        hj ((half_open_same_if_regular p j _ (hxy.ne h1) (hxy.ne hnnext)).mp h)
      filter_upwards [hs] with z hz
      simp [halfBelow,hz,h]
  filter_upwards [Filter.eventually_all.mpr each] with z hz
  exact Finset.ext hz


end ReflexivityWalk

namespace ReflexivityWalk

open Finset

theorem span_left_ne {n : ℕ} {p : Fin n → Pt66} {i : Fin n} {x : ℝ}
    (hi : crossesLine p i x) : (p i).1 ≠ x :=
  hi.elim (fun h => h.1.ne) (fun h => h.2.ne')

theorem span_right_ne {n : ℕ} {p : Fin n → Pt66} {i : Fin n} {x : ℝ}
    (hi : crossesLine p i x) : (p (next66 i)).1 ≠ x :=
  hi.elim (fun h => h.2.ne') (fun h => h.1.ne)

theorem half_rank_parity_near_vertex {n : ℕ} (hn : 3 ≤ n)
    (p : Fin n → Pt66) (hp : general66 p) (hxy : Function.Injective fun j => (p j).1)
    (hs : simple66 p) (i v : Fin n) (hi : crossesLine p i (p v).1) :
    ∀ᶠ z in 𝓝 (p v).1, (halfBelow p i z).card % 2 = (halfBelow p i (p v).1).card % 2 := by
  classical
  let L := (p v).1
  let a := (p (before v)).1
  let b := (p (next66 v)).1
  let low := (p v).2 < edgeAt p i L
  have hv1 : v ≠ next66 v := (next_ne_self (by omega) v).symm
  have hv2 : before v ≠ v := fun h => hv1 (by
    have he := next_before v
    rw [h] at he
    exact he.symm)
  have hvi : i ≠ v := fun h => span_left_ne hi (congrArg (fun j => (p j).1) h)
  have hvin : next66 i ≠ v := fun h => span_right_ne hi (congrArg (fun j => (p j).1) h)
  have exy : (p i).1 ≠ (p (next66 i)).1 := hxy.ne (next_ne_self (by omega) i).symm
  have hneq := nonincident_height_ne p hp (by omega) v i hvi hvin exy
  have he1 := edgeAt_at_vertex p v v (Or.inl rfl) (hxy.ne hv1)
  have he2 := edgeAt_at_vertex p (before v) v (Or.inr (next_before v))
    (by rw [next_before]; exact hxy.ne hv2)
  have ho := height_order_near_cut p v i L (by rw [he1]; exact hneq.symm)
  have ht := height_order_near_cut p (before v) i L (by rw [he2]; exact hneq.symm)
  have hA : a ≠ L := hxy.ne hv2
  have hB : L ≠ b := hxy.ne hv1
  have hlin : crossesHalfOpen p (before v) L ↔ L < a := by
    unfold crossesHalfOpen
    rw [next_before]
    constructor
    · rintro (⟨_,h⟩ | ⟨_,h⟩)
      · exact (lt_irrefl _ h).elim
      · exact h
    · exact fun h => Or.inr ⟨le_rfl,h⟩
  have hlout : crossesHalfOpen p v L ↔ L < b := by
    unfold crossesHalfOpen
    constructor
    · rintro (⟨_,h⟩ | ⟨_,h⟩)
      · exact h
      · exact (lt_irrefl _ h).elim
    · exact fun h => Or.inl ⟨le_rfl,h⟩
  filter_upwards [half_rank_stable_nonincident p hxy hs i v hi,
    half_open_outgoing p v hB, half_open_incoming p v hA.symm, ho, ht] with z hz hzo hzi hvo hvt
  apply rank_parity_of_local_counts _ _ _ v (before v) hv2.symm hz rfl
  have memZ (j : Fin n) : j ∈ halfBelow p i z ↔
      crossesHalfOpen p j z ∧ edgeAt p j z < edgeAt p i z := by simp [halfBelow]
  have memL (j : Fin n) : j ∈ halfBelow p i L ↔
      crossesHalfOpen p j L ∧ edgeAt p j L < edgeAt p i L := by simp [halfBelow]
  change ((if v ∈ halfBelow p i z then 1 else 0) +
      (if before v ∈ halfBelow p i z then 1 else 0)) % 2 =
    ((if v ∈ halfBelow p i L then 1 else 0) +
      (if before v ∈ halfBelow p i L then 1 else 0)) % 2
  have h1 : edgeAt p v L = (p v).2 := he1
  have h2 : edgeAt p (before v) L = (p v).2 := he2
  simp only [memZ,memL,hzo,hzi,hvo,hvt,h1,h2,hlin,hlout]
  change ((if (if z < L then b < L else L < b) ∧ low then 1 else 0) +
      (if (if z < L then a < L else L < a) ∧ low then 1 else 0)) % 2 =
    ((if L < b ∧ low then 1 else 0) + (if L < a ∧ low then 1 else 0)) % 2
  by_cases hlow : low
  · rcases lt_or_gt_of_ne hA with ha | ha <;>
      rcases lt_or_gt_of_ne hB with hb | hb <;>
      by_cases hzl : z < L <;>
      simp [hlow,hzl,ha,hb,ha.not_gt,hb.not_gt]
  · simp [hlow]


end ReflexivityWalk

end

section

open scoped Topology
open Filter

namespace ReflexivityWalk

noncomputable def edgeParity {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (z : ℝ) : ℕ :=
  (halfBelow p i z).card % 2

theorem edgeParity_locally {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1)
    (hs : simple66 p) (i : Fin n) (z : ℝ) (hi : crossesLine p i z) :
    ∀ᶠ x in 𝓝 z, edgeParity p i x = edgeParity p i z := by
  classical
  by_cases h : ∃ v, (p v).1 = z
  · obtain ⟨v,rfl⟩ := h
    exact half_rank_parity_near_vertex hn p hp hxy hs i v hi
  · have hh (j : Fin n) : (p j).1 ≠ z := fun e => h ⟨j,e⟩
    exact (half_rank_regular p hs i z hi hh).mono fun x h => by rw [edgeParity,edgeParity,h]

theorem edgeParity_constant {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1)
    (hs : simple66 p) (i : Fin n) (x y : ℝ) (hx : crossesLine p i x)
    (hy : crossesLine p i y) : edgeParity p i x = edgeParity p i y := by
  let I := Set.Ioo (min (p i).1 (p (next66 i)).1) (max (p i).1 (p (next66 i)).1)
  have hi (z : ℝ) : z ∈ I ↔ crossesLine p i z := by
    dsimp [I]
    rcases le_total (p i).1 (p (next66 i)).1 with h | h
    · rw [min_eq_left h,max_eq_right h]
      exact ⟨Or.inl, fun hr => hr.elim id (fun hr => (hr.1.not_ge (hr.2.le.trans h)).elim)⟩
    · rw [min_eq_right h,max_eq_left h]
      exact ⟨Or.inr, fun hr => hr.elim (fun hr => (hr.1.not_ge (hr.2.le.trans h)).elim) id⟩
  have hcont : ContinuousOn (edgeParity p i) I := by
    intro z hz
    have h := edgeParity_locally hn p hp hxy hs i z ((hi z).mp hz)
    have hc : ContinuousAt (fun _ : ℝ => edgeParity p i z) z := continuousAt_const
    have he : (fun _ : ℝ => edgeParity p i z) =ᶠ[𝓝 z] edgeParity p i :=
      h.mono (fun _ hh => hh.symm)
    exact (hc.congr he).continuousWithinAt
  have hsub := (isPreconnected_Ioo.image _ hcont).subsingleton
  exact hsub (Set.mem_image_of_mem _ ((hi x).mpr hx)) (Set.mem_image_of_mem _ ((hi y).mpr hy))



end ReflexivityWalk

end

section

open scoped Topology
open Filter Finset

namespace ReflexivityWalk

private theorem rank_card_decomp {α : Type*} [DecidableEq α] (s : Finset α)
    (a b : α) (hab : a ≠ b) :
    s.card = ((s.erase a).erase b).card + (if a ∈ s then 1 else 0) +
      (if b ∈ s then 1 else 0) := by
  have hb : b ∈ s.erase a ↔ b ∈ s := by simp [hab.symm]
  by_cases ha : a ∈ s
  · have hsa := card_pos.mpr ⟨a,ha⟩
    by_cases hbs : b ∈ s
    · have hem := hb.mpr hbs
      have hse := card_pos.mpr ⟨b,hem⟩
      rw [card_erase_of_mem hem, card_erase_of_mem ha, ite_eq_left ha, ite_eq_left hbs]
      rw [card_erase_of_mem ha] at hse
      omega
    · have hem := fun h => hbs (hb.mp h)
      rw [erase_eq_of_notMem hem, card_erase_of_mem ha, ite_eq_left ha, ite_eq_right hbs]
      omega
  · rw [erase_eq_of_notMem ha, ite_eq_right ha]
    by_cases hbs : b ∈ s
    · have hsb := card_pos.mpr ⟨b,hbs⟩
      rw [card_erase_of_mem hbs, ite_eq_left hbs]
      omega
    · rw [erase_eq_of_notMem hbs, ite_eq_right hbs, add_zero, add_zero]

private theorem eventually_choose_side {x : ℝ} {P : ℝ → Prop} (hp : ∀ᶠ z in 𝓝 x, P z) :
    (∃ z < x, P z) ∧ (∃ z > x, P z) := by
  have hl : ∀ᶠ z in 𝓝[<] x, P z ∧ z < x :=
    (hp.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hr : ∀ᶠ z in 𝓝[>] x, P z ∧ x < z :=
    (hp.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨l,hl,hl'⟩ := hl.exists
  obtain ⟨r,hr,hr'⟩ := hr.exists
  exact ⟨⟨l,hl',hl⟩,⟨r,hr',hr⟩⟩

theorem oriented_parity_at_neighbors {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (hx : Function.Injective fun j => (p j).1)
    (hs : simple66 p) (v : Fin n) (x y : ℝ) (hi : crossesLine p (before v) x)
    (ho : crossesLine p v y) :
    (edgeParity p (before v) x + (if (p (before v)).1 < (p v).1 then 0 else 1)) % 2 =
      (edgeParity p v y + (if (p v).1 < (p (next66 v)).1 then 0 else 1)) % 2 := by
  classical
  let L := (p v).1
  let a := (p (before v)).1
  let b := (p (next66 v)).1
  have hv : v ≠ next66 v := (next_ne_self (by omega) v).symm
  have hv' : before v ≠ v := fun h => hv (by
    have hh := next_before v
    rw [h] at hh
    exact hh.symm)
  have ha : a ≠ L := hx.ne hv'
  have hb : b ≠ L := hx.ne hv.symm
  have evIn := unaffected_half_stable (by omega) p hp hx v (before v) (Or.inr rfl)
  have evOut := unaffected_half_stable (by omega) p hp hx v v (Or.inl rfl)
  have choose : ∃ l r : ℝ, l < L ∧ L < r ∧
      (∀ j, (p j).1 ≠ l) ∧ (∀ j, (p j).1 ≠ r) ∧
      (∀ u, u = l ∨ u = r →
        (crossesLine p (before v) u ↔ if u < L then a < L else L < a) ∧
        (crossesLine p v u ↔ if u < L then b < L else L < b) ∧
        ((halfBelow p (before v) u).erase v).erase (before v) = unaffectedBelow p v ∧
        ((halfBelow p v u).erase v).erase (before v) = unaffectedBelow p v) := by
    have avoids : ∀ᶠ u in 𝓝 L, ∀ j, j ≠ v → (p j).1 ≠ u := by
      apply Filter.eventually_all.mpr
      intro j
      by_cases hj : j = v
      · exact Eventually.of_forall fun _ h => (h hj).elim
      rcases lt_or_gt_of_ne (show (p j).1 ≠ L from hx.ne hj) with h | h
      · exact (eventually_gt_nhds h).mono (fun _ hu _ => hu.ne)
      · exact (eventually_lt_nhds h).mono (fun _ hu _ => hu.ne')
    let P (u : ℝ) := (∀ j, j ≠ v → (p j).1 ≠ u) ∧
      (crossesHalfOpen p (before v) u ↔ if u < L then a < L else L < a) ∧
      (crossesHalfOpen p v u ↔ if u < L then b < L else L < b) ∧
      ((halfBelow p (before v) u).erase v).erase (before v) = unaffectedBelow p v ∧
      ((halfBelow p v u).erase v).erase (before v) = unaffectedBelow p v
    have evP : ∀ᶠ u in 𝓝 L, P u := by
      filter_upwards [avoids, half_open_incoming p v ha.symm,
        half_open_outgoing p v hb.symm, evIn, evOut] with u h1 h2 h3 h4 h5
      exact ⟨h1,h2,h3,h4,h5⟩
    obtain ⟨⟨l,hl,hPl⟩,⟨r,hr,hPr⟩⟩ := eventually_choose_side evP
    have reg (u : ℝ) (h : L ≠ u) (hP : P u) (j : Fin n) : (p j).1 ≠ u := by
      by_cases hj : j = v
      · simpa only [hj] using h
      · exact hP.1 j hj
    refine ⟨l,r,hl,hr,reg l hl.ne' hPl,reg r hr.ne hPr,?_⟩
    intro u hu
    have hregular : ∀ j, (p j).1 ≠ u := hu.elim
      (fun h => h.symm ▸ reg l hl.ne' hPl) (fun h => h.symm ▸ reg r hr.ne hPr)
    have hP : P u := hu.elim (fun h => h.symm ▸ hPl) (fun h => h.symm ▸ hPr)
    have hconvert (j : Fin n) := half_open_same_if_regular p j u (hregular j) (hregular (next66 j))
    exact ⟨(hconvert _).symm.trans hP.2.1, (hconvert _).symm.trans hP.2.2.1,
      hP.2.2.2.1,hP.2.2.2.2⟩
  obtain ⟨l,r,hl,hr,hlreg,hrreg,hc⟩ := choose
  have hleft := hc l (Or.inl rfl)
  have hright := hc r (Or.inr rfl)
  let k := (unaffectedBelow p v).card
  have incomingRank (u : ℝ) (h : ((halfBelow p (before v) u).erase v).erase (before v) =
      unaffectedBelow p v) :
      edgeParity p (before v) u = (k + (if v ∈ halfBelow p (before v) u then 1 else 0)) % 2 := by
    have he := rank_card_decomp (halfBelow p (before v) u) v (before v) hv'.symm
    rw [h] at he
    have hself : before v ∉ halfBelow p (before v) u := by simp [halfBelow]
    simp only [ite_eq_right hself,add_zero] at he
    exact congrArg (· % 2) he
  have outgoingRank (u : ℝ) (h : ((halfBelow p v u).erase v).erase (before v) =
      unaffectedBelow p v) :
      edgeParity p v u = (k + (if before v ∈ halfBelow p v u then 1 else 0)) % 2 := by
    have he := rank_card_decomp (halfBelow p v u) v (before v) hv'.symm
    rw [h] at he
    have hself : v ∉ halfBelow p v u := by simp [halfBelow]
    simp only [ite_eq_right hself,add_zero] at he
    exact congrArg (· % 2) he
  have cross_mem (i j : Fin n) (u : ℝ) (hu : ∀ t, (p t).1 ≠ u) :
      j ∈ halfBelow p i u ↔ crossesLine p j u ∧ edgeAt p j u < edgeAt p i u := by
    rw [halfBelow_regular p i u hu]
    simp [sectionBelow]
  have sameSide (u : ℝ) (hu : ∀ t, (p t).1 ≠ u)
      (hiu : crossesLine p (before v) u) (hou : crossesLine p v u)
      (hir : ((halfBelow p (before v) u).erase v).erase (before v) = unaffectedBelow p v)
      (hor : ((halfBelow p v u).erase v).erase (before v) = unaffectedBelow p v) :
      edgeParity p (before v) x ≠ edgeParity p v y := by
    rw [edgeParity_constant hn p hp hx hs _ x u hi hiu,
      edgeParity_constant hn p hp hx hs _ y u ho hou, incomingRank u hir,
      outgoingRank u hor]
    simp only [show (v ∈ halfBelow p (before v) u) ↔ edgeAt p v u < edgeAt p (before v) u by
      exact (cross_mem _ _ u hu).trans (and_iff_right hou)]
    simp only [show (before v ∈ halfBelow p v u) ↔ edgeAt p (before v) u < edgeAt p v u by
      exact (cross_mem _ _ u hu).trans (and_iff_right hiu)]
    rcases lt_or_gt_of_ne (heights_ne_of_simple p hs u hiu hou hv') with h | h
    · rw [ite_eq_right h.not_gt, ite_eq_left h]; omega
    · rw [ite_eq_left h, ite_eq_right h.not_gt]; omega
  have differentSide (u w : ℝ) (hu : ∀ t, (p t).1 ≠ u) (hw : ∀ t, (p t).1 ≠ w)
      (hiu : crossesLine p (before v) u) (how : crossesLine p v w)
      (hou : ¬ crossesLine p v u) (hiw : ¬ crossesLine p (before v) w)
      (hir : ((halfBelow p (before v) u).erase v).erase (before v) = unaffectedBelow p v)
      (hor : ((halfBelow p v w).erase v).erase (before v) = unaffectedBelow p v) :
      edgeParity p (before v) x = edgeParity p v y := by
    rw [edgeParity_constant hn p hp hx hs _ x u hi hiu,
      edgeParity_constant hn p hp hx hs _ y w ho how, incomingRank u hir, outgoingRank w hor]
    have h1 : v ∉ halfBelow p (before v) u := fun hm => hou ((cross_mem _ _ u hu).mp hm).1
    have h2 : before v ∉ halfBelow p v w := fun hm => hiw ((cross_mem _ _ w hw).mp hm).1
    simp only [ite_eq_right h1,ite_eq_right h2]
  have ep0 : edgeParity p (before v) x < 2 := Nat.mod_lt _ (by decide)
  have ep1 : edgeParity p v y < 2 := Nat.mod_lt _ (by decide)
  change (edgeParity p (before v) x + (if a < L then 0 else 1)) % 2 =
    (edgeParity p v y + (if L < b then 0 else 1)) % 2
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · have hn := sameSide l hlreg (by simpa [hl,ha] using hleft.1)
      (by simpa [hl,hb] using hleft.2.1) hleft.2.2.1 hleft.2.2.2
    simp only [ite_eq_left ha,ite_eq_right hb.not_gt]
    omega
  · have he := differentSide l r hlreg hrreg
      (by simpa [hl,ha] using hleft.1) (by simpa [hr.not_gt,hb] using hright.2.1)
      (by simpa [hl,hb.not_gt] using hleft.2.1)
      (by simpa [hr.not_gt,ha.not_gt] using hright.1) hleft.2.2.1 hright.2.2.2
    rw [ite_eq_left ha, ite_eq_left hb, he]
  · have he := differentSide r l hrreg hlreg
      (by simpa [hr.not_gt,ha] using hright.1) (by simpa [hl,hb] using hleft.2.1)
      (by simpa [hr.not_gt,hb.not_gt] using hright.2.1)
      (by simpa [hl,ha.not_gt] using hleft.1) hright.2.2.1 hleft.2.2.2
    rw [ite_eq_right ha.not_gt, ite_eq_right hb.not_gt, he]
  · have hn := sameSide r hrreg (by simpa [hr.not_gt,ha] using hright.1)
      (by simpa [hr.not_gt,hb] using hright.2.1) hright.2.2.1 hright.2.2.2
    simp only [ite_eq_right ha.not_gt,ite_eq_left hb]
    omega


end ReflexivityWalk

end

section

open scoped BigOperators Topology
open Filter Finset

namespace ReflexivityWalk

noncomputable def edgeMidpointX {n : ℕ} (p : Fin n → Pt66) (i : Fin n) : ℝ :=
  ((p i).1 + (p (next66 i)).1) / 2

theorem edgeMidpoint_spans {n : ℕ} (p : Fin n → Pt66)
    (hxy : Function.Injective fun j => (p j).1) (hn : 2 ≤ n) (i : Fin n) :
    crossesLine p i (edgeMidpointX p i) := by
  have h := hxy.ne (next_ne_self hn i).symm
  unfold edgeMidpointX
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inl ⟨by linarith,by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith⟩

noncomputable def sideParity {n : ℕ} (p : Fin n → Pt66) (i : Fin n) : ℕ :=
  (edgeParity p i (edgeMidpointX p i) + if (p i).1 < (p (next66 i)).1 then 0 else 1) % 2

theorem sideParity_next {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1)
    (hs : simple66 p) (i : Fin n) :
    sideParity p i = sideParity p (next66 i) := by
  have hh := oriented_parity_at_neighbors hn p hp hxy hs (next66 i)
    (edgeMidpointX p (before (next66 i))) (edgeMidpointX p (next66 i))
    (edgeMidpoint_spans p hxy (by omega) _) (edgeMidpoint_spans p hxy (by omega) _)
  unfold sideParity
  simpa only [before_next] using hh

theorem sideParity_constant {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1)
    (hs : simple66 p) (i : Fin (m+1)) :
    sideParity p i = sideParity p 0 := by
  have each (k : ℕ) (hk : k < m+1) : sideParity p ⟨k,hk⟩ = sideParity p 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hl : k < m+1 := by omega
      have hstep : next66 (⟨k,hl⟩ : Fin (m+1)) = ⟨k+1,hk⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hk
      simpa only [hstep, ih hl] using (sideParity_next (by omega) p hp hxy hs ⟨k,hl⟩).symm
  exact each i.val i.isLt

theorem sideParity_at_cut {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1)
    (hs : simple66 p) (i : Fin n) (x : ℝ) (hx : crossesLine p i x) :
    sideParity p i = (edgeParity p i x + if (p i).1 < (p (next66 i)).1 then 0 else 1) % 2 := by
  unfold sideParity
  rw [edgeParity_constant hn p hp hxy hs i _ x (edgeMidpoint_spans p hxy (by omega) i) hx]


end ReflexivityWalk

end
