/- GID: D5/S3/Arith/FiniteFields/ProjectiveSidon11
   generality: I
   mirror-B: D5/B/S3/Arith/FiniteFields/ProjectiveSidon11
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Field.ZMod, mathlib/module/Mathlib.Data.Finset.Powerset]
   utility: kind=checker; basis=terminal=gid:D5/S3/Arith/FiniteFields/ProjectiveSidon11.result; instance=D5/S3/Arith/FiniteFields/ProjectiveSidon11.certificate_valid; result=D5/S3/Arith/FiniteFields/ProjectiveSidon11.result
   digest: The largest projective 2-Sidon set over the field with eleven elements has size six. -/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-! # Projective 2-Sidon sets over the field with eleven elements

The case `q = 11`, `h = 2` of
[Nagy and Weiner, Problem 6.4](https://arxiv.org/html/2610.28541v1#S6.Thmtheorem4).
The coefficient charts certify the attaining set. Reflections exclude every seven-element set.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.FiniteFields.ProjectiveSidon11

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev F := ZMod 11

private def pairCount (s : Finset F) (a b c : F) : ℕ :=
  ((s ×ˢ s).filter fun p =>
    p.1.val < p.2.val ∧ a * p.1 * p.2 + b * (p.1 + p.2) + c = 0).card

private def Good (s : Finset F) : Prop :=
  ∀ a b c : F, b ^ 2 - a * c ≠ 0 → pairCount s a b c ≤ 2

private def ChartGood (s : Finset F) : Prop :=
  (∀ c : F, pairCount s 0 1 c ≤ 2) ∧
    ∀ b c : F, b ^ 2 - c ≠ 0 → pairCount s 1 b c ≤ 2

local instance (s : Finset F) : Decidable (ChartGood s) := by
  unfold ChartGood
  infer_instance

private def witness : Finset F := {0, 1, 2, 3, 4, 6}

private theorem witness_card : witness.card = 6 := by
  decide +kernel

private theorem pairCount_scale (s : Finset F) (a b c k : F) (hk : k ≠ 0) :
    pairCount s (k*a) (k*b) (k*c) = pairCount s a b c := by
  unfold pairCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p _
  have hp : k*a*p.1*p.2 + k*b*(p.1+p.2) + k*c =
      k*(a * p.1 * p.2 + b * (p.1 + p.2) + c) := by ring
  rw [hp]
  simp [hk]

private theorem chartGood_iff (s : Finset F) : ChartGood s ↔ Good s := by
  constructor
  · rintro ⟨linear, nonlinear⟩ a b c hd
    by_cases ha : a = 0
    · subst a
      have hb : b ≠ 0 := by
        intro hb
        simp [hb] at hd
      have hs := pairCount_scale s 0 b c b⁻¹ (inv_ne_zero hb)
      rw [mul_zero, inv_mul_cancel₀ hb] at hs
      rw [← hs]
      exact linear _
    · have hd' : (a⁻¹*b)^2 - (a⁻¹*c) ≠ 0 := by
        have hscale : (a⁻¹*b)^2 - (a⁻¹*a)*(a⁻¹*c) =
            (a⁻¹)^2*(b^2-a*c) := by ring
        rw [inv_mul_cancel₀ ha] at hscale
        rw [one_mul] at hscale
        rw [hscale]
        exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero ha)) hd
      have hs := pairCount_scale s a b c a⁻¹ (inv_ne_zero ha)
      rw [inv_mul_cancel₀ ha] at hs
      rw [← hs]
      exact nonlinear _ _ hd'
  · intro h
    exact ⟨fun c => h 0 1 c (by simp), fun b c hd => h 1 b c (by simpa using hd)⟩

private def fieldList : List F := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

private theorem fieldList_univ : (fieldList : Multiset F) = (Finset.univ : Finset F).val := by
  decide +kernel

-- For each c, list the five distinct-element pairs with u + v + c = 0.
private def reflectLists : List (F × List (F × F)) := [
  (0, [(1,10), (2,9), (3,8), (4,7), (5,6)]),
  (1, [(0,10), (1,9), (2,8), (3,7), (4,6)]),
  (2, [(0,9), (1,8), (2,7), (3,6), (4,5)]),
  (3, [(0,8), (1,7), (2,6), (3,5), (9,10)]),
  (4, [(0,7), (1,6), (2,5), (3,4), (8,10)]),
  (5, [(0,6), (1,5), (2,4), (7,10), (8,9)]),
  (6, [(0,5), (1,4), (2,3), (6,10), (7,9)]),
  (7, [(0,4), (1,3), (5,10), (6,9), (7,8)]),
  (8, [(0,3), (1,2), (4,10), (5,9), (6,8)]),
  (9, [(0,2), (3,10), (4,9), (5,8), (6,7)]),
  (10, [(0,1), (2,10), (3,9), (4,8), (5,7)])]

private theorem reflectLists_nodup : ∀ r ∈ reflectLists, r.2.Nodup := by
  decide +kernel

private theorem reflectLists_sound : ∀ r ∈ reflectLists, ∀ p ∈ r.2,
    p.1.val < p.2.val ∧ p.1 + p.2 + r.1 = 0 := by
  decide +kernel

private def fastReflect (s : List F) : Bool :=
  reflectLists.any fun r =>
    decide (2 < r.2.countP (fun p => s.contains p.1 && s.contains p.2))

private theorem fastReflect_sound (s : List F) (hs : fastReflect s = true) :
    ∃ c : F, 2 < pairCount s.toFinset 0 1 c := by
  obtain ⟨r, hr, hw⟩ := List.any_eq_true.mp hs
  refine ⟨r.1, ?_⟩
  let P : F × F → Prop := fun p => p.1 ∈ s.toFinset ∧ p.2 ∈ s.toFinset
  have hcount :
      (r.2.toFinset.filter P).card ≤ pairCount s.toFinset 0 1 r.1 := by
    apply Finset.card_le_card
    intro p hp
    have ⟨hpair, hmem⟩ := Finset.mem_filter.mp hp
    have ⟨hlt, heq⟩ := reflectLists_sound r hr p (List.mem_toFinset.mp hpair)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr hmem, hlt, by simpa using heq⟩
  apply lt_of_lt_of_le _ hcount
  rw [(reflectLists_nodup r hr).card_eq_countP]
  rw [decide_eq_true_eq] at hw
  convert hw using 2
  funext p
  simp [P]

private def certificate : Bool :=
  decide (ChartGood witness) && (fieldList.sublistsLen 7).all fastReflect

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 3000 in
private theorem certificate_valid : certificate = true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨decide_eq_true (by decide +kernel), rfl⟩

private theorem seven_reflect (s : Finset F)
    (hs : s ∈ (Finset.univ : Finset F).powersetCard 7) :
    ∃ c : F, 2 < pairCount s 0 1 c := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  have h : s.val ∈ (Finset.univ : Finset F).val.powersetCard 7 :=
    Multiset.mem_powersetCard.mpr ⟨Finset.val_le_iff.mpr hsub, hcard⟩
  rw [← fieldList_univ, Multiset.powersetCard_coe, Multiset.mem_coe, List.mem_map] at h
  obtain ⟨l, hl, hls⟩ := h
  have heq : l.toFinset = s := by
    apply Finset.val_injective
    change ((l : Multiset F).toFinset).val = s.val
    rw [hls, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr s.nodup]
  rw [← heq]
  have checked := (Bool.and_eq_true_iff.mp certificate_valid).2
  exact fastReflect_sound l (List.all_eq_true.mp checked l hl)

private theorem card_le_six (s : Finset F) (hs : Good s) : s.card ≤ 6 := by
  by_contra! h
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 7 ≤ s.card from h)
  have ht : t ∈ (Finset.univ : Finset F).powersetCard 7 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, htc⟩
  obtain ⟨c, hc⟩ := seven_reflect t ht
  have hle : pairCount t 0 1 c ≤ pairCount s 0 1 c :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hts hts))
  exact (not_lt_of_ge (hle.trans (hs 0 1 c (by simp)))) hc

private noncomputable def unorderedPairCount (s : Finset F) (a b c : F) : ℕ := by
  classical
  exact ((s.powersetCard 2).filter fun t => ∃ u v : F,
    u ≠ v ∧ t = {u, v} ∧ a * u * v + b * (u + v) + c = 0).card

-- The smaller residue comes first in the unique representative of each two-element subset.
private theorem pairCount_eq_unordered (s : Finset F) (a b c : F) :
    pairCount s a b c = unorderedPairCount s a b c := by
  unfold pairCount unorderedPairCount
  apply Finset.card_bij (fun p _ => {p.1, p.2})
  · intro p hp
    obtain ⟨hmem, hlt, hzero⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
    have hne : p.1 ≠ p.2 := fun he => (ne_of_lt hlt) (congrArg ZMod.val he)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, p.1, p.2, hne, rfl, hzero⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv
  · rintro ⟨u,v⟩ hp ⟨x,y⟩ hq he
    have hp_lt : u.val < v.val := (Finset.mem_filter.mp hp).2.1
    have hq_lt : x.val < y.val := (Finset.mem_filter.mp hq).2.1
    have hu : u = x ∨ u = y := by
      have h : u ∈ ({x,y} : Finset F) := he ▸ (by simp)
      simpa using h
    have hv : v = x ∨ v = y := by
      have h : v ∈ ({x,y} : Finset F) := he ▸ (by simp)
      simpa using h
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (Nat.lt_irrefl _ hp_lt).elim
    · rfl
    · exact (Nat.lt_asymm hp_lt hq_lt).elim
    · exact (Nat.lt_irrefl _ hp_lt).elim
  · intro t ht
    obtain ⟨hcard, u, v, hne, rfl, hzero⟩ := Finset.mem_filter.mp ht
    have hsub := (Finset.mem_powersetCard.mp hcard).1
    have hu : u ∈ s := hsub (by simp)
    have hv : v ∈ s := hsub (by simp)
    rcases lt_or_gt_of_ne (fun h => hne (ZMod.val_injective 11 h)) with hlt | hlt
    · exact ⟨(u,v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩, hlt, hzero⟩, rfl⟩
    · have hzero' : a * v * u + b * (v + u) + c = 0 := by
        simpa only [mul_assoc, mul_comm v u, add_comm v u] using hzero
      exact ⟨(v,u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv,hu⟩, hlt, hzero'⟩,
        Finset.pair_comm v u⟩

/-- Each admissible projective coefficient triple has at most two solutions among the
two-element subsets of `s`. Nonzero rescaling preserves the equation and admissibility. -/
def IsProjectiveTwoSidon (s : Finset (ZMod 11)) : Prop :=
  ∀ a b c : ZMod 11, b ^ 2 - a * c ≠ 0 → unorderedPairCount s a b c ≤ 2

private theorem isProjectiveTwoSidon_iff (s : Finset F) : IsProjectiveTwoSidon s ↔ Good s := by
  simp only [IsProjectiveTwoSidon, Good, pairCount_eq_unordered]

/-- The displayed set attains the maximum size of a projective 2-Sidon set over `ZMod 11`. -/
theorem result :
    ({0, 1, 2, 3, 4, 6} : Finset (ZMod 11)).card = 6 ∧
      IsProjectiveTwoSidon {0, 1, 2, 3, 4, 6} ∧
      ∀ s : Finset (ZMod 11), IsProjectiveTwoSidon s → s.card ≤ 6 := by
  have checked := of_decide_eq_true (Bool.and_eq_true_iff.mp certificate_valid).1
  refine ⟨witness_card, (isProjectiveTwoSidon_iff _).mpr ((chartGood_iff _).mp checked), ?_⟩
  exact fun s hs => card_le_six s ((isProjectiveTwoSidon_iff s).mp hs)

end D5.S3.Arith.FiniteFields.ProjectiveSidon11
