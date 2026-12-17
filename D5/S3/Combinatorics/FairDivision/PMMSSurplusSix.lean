/- GID: D5/S3/Combinatorics/FairDivision/PMMSSurplusSix
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FairDivision/PMMSSurplusSix
   mirror-E: none(waiver:kernel-replayed-certificate)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/FairDivision/PMMSSurplusSix.surplus_six_family; instance=D5/S3/Combinatorics/FairDivision/PMMSSurplusSix/CoreD.upperD00_checked; result=D5/S3/Combinatorics/FairDivision/PMMSSurplusSix.surplus_six_family
   digest: Surplus-six full-rank PMMS families attain the sharp score 78/79. -/

import D5.S3.Combinatorics.FairDivision.PMMSSurplusSix.CoreC
import D5.S3.Combinatorics.FairDivision.PMMSSurplusSix.CoreD
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.FairDivision.PMMSSurplusSix

open private Agent Good Allocation CoreCut coreRows row rowA rowB rowC rowD goods goods_complete
  allocation_of_partition sumGoods own corePart sideWith unionWeight Blocks blocks_iff_positive_min CoreObstructed agent_cases
  special_free_row_bounds special_free_two_specials special_free_mixed coreAllocation attaining_D from
  D5.S3.Combinatorics.FairDivision.PMMSSurplusSix.Core
open private upper_C from D5.S3.Combinatorics.FairDivision.PMMSSurplusSix.CoreC
open private upper_D from D5.S3.Combinatorics.FairDivision.PMMSSurplusSix.CoreD

variable {k : Nat}

abbrev Player (k : Nat) := Agent ⊕ Fin k
abbrev Item (k : Nat) := Good ⊕ Fin k
abbrev Owners (k : Nat) := Item k → Player k
private abbrev Cut (k : Nat) := Item k → Bool

private def A : Player k := .inl 1
private def B : Player k := .inl 2
private def D : Player k := .inl 0

private def oldRow : Player k → Good → Nat
  | .inl i => coreRows rowD i
  | .inr _ => rowC

def weight (i : Player k) : Item k → Nat
  | .inl g => (k + 1) * oldRow i g
  | .inr j =>
    match i with
    | .inl i => if i = 0 then 224 * (k + 1) + j.val else j.val + 1
    | .inr i => 224 * (k + 1) + j.val + if i = j then k + 1 else 0

/-- The bundle of a player under a complete labelled allocation. -/
def bundle (f : Owners k) (i : Player k) : Finset (Item k) :=
  univ.filter fun g => f g = i

@[simp] private theorem mem_bundle {f : Owners k} {i : Player k} {g : Item k} :
    g ∈ bundle f i ↔ f g = i := by simp [bundle]

/-- The additive value of a bundle to its observing player. -/
def value (i : Player k) (s : Finset (Item k)) : Nat := ∑ g ∈ s, weight i g

private def part (f : Owners k) (i j : Player k) (cut : Cut k) (side : Bool) : Nat :=
  value i (((bundle f i) ∪ (bundle f j)).filter fun g => cut g = side)

private def Obstructed (f : Owners k) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ cut : Cut k,
    Blocks (value i (bundle f i)) (part f i j cut true) (part f i j cut false)

private def Guarantees (f : Owners k) : Prop :=
  ∀ i j, i ≠ j → ∀ cut : Cut k,
    78 * min (part f i j cut true) (part f i j cut false) ≤ 79 * value i (bundle f i)

private def SpecialFree (f : Owners k) (i : Player k) : Prop :=
  ∀ d : Fin k, f (.inr d) ≠ i

private def Heavy (i : Player k) : Prop := i ≠ A ∧ i ≠ B

private theorem oldRow_heavy {i : Player k} (hi : Heavy i) :
    oldRow i = rowC ∨ oldRow i = rowD := by
  cases i with
  | inl i =>
    rcases agent_cases i with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact (hi.1 rfl).elim
    · exact (hi.2 rfl).elim
  | inr i => exact Or.inl rfl

private theorem oldRow_ge_two (i : Player k) (g : Good) : 2 ≤ oldRow i g := by
  have h : ∀ i : Agent, ∀ g : Good, 2 ≤ coreRows rowD i g := by decide +kernel
  cases i with
  | inl i => exact h i g
  | inr i => exact (special_free_row_bounds.2.2 g).1

private theorem old_weight_ge (i : Player k) (g : Good) : 2 * (k + 1) ≤ weight i (.inl g) := by
  simpa only [weight, Nat.mul_comm 2] using Nat.mul_le_mul_left (k + 1) (oldRow_ge_two i g)

private theorem heavy_weight_ge {i : Player k} (hi : Heavy i) (d : Fin k) :
    224 * (k + 1) ≤ weight i (.inr d) := by
  cases i with
  | inl i =>
    rcases agent_cases i with rfl | rfl | rfl
    · simp [weight]
    · exact (hi.1 rfl).elim
    · exact (hi.2 rfl).elim
  | inr i => simp [weight, Nat.le_add_right_of_le]

private theorem light_weight_lt {i : Player k} (hi : i = A ∨ i = B) (d : Fin k) :
    weight i (.inr d) < k + 1 := by
  rcases hi with rfl | rfl
  · simp [A, weight]
  · simp [B, weight]

private theorem weight_pos (i : Player k) (g : Item k) : 0 < weight i g := by
  cases g with
  | inl g => have h := old_weight_ge i g; omega
  | inr g =>
    by_cases h : Heavy i
    · have hh := heavy_weight_ge h g
      omega
    · have hi : i = A ∨ i = B := by
        by_cases hA : i = A
        · exact Or.inl hA
        · by_cases hB : i = B
          · exact Or.inr hB
          · exact (h ⟨hA, hB⟩).elim
      rcases hi with rfl | rfl <;> simp [A, B, weight]

private theorem val_mono (i : Player k) {s t : Finset (Item k)} (hst : s ⊆ t) :
    value i s ≤ value i t := by
  exact Finset.sum_le_sum_of_subset hst

private def oldItems : Finset (Item k) := (univ : Finset Good).map Function.Embedding.inl

@[simp] private theorem inl_mem_oldItems (g : Good) : (Sum.inl g : Item k) ∈ oldItems := by
  simp [oldItems]

@[simp] private theorem inr_not_mem_oldItems (d : Fin k) : (Sum.inr d : Item k) ∉ oldItems := by
  simp [oldItems]

private theorem subset_oldItems {s : Finset (Item k)} (h : ∀ d : Fin k, Sum.inr d ∉ s) :
    s ⊆ oldItems := by
  intro g hg
  cases g with
  | inl g => simp
  | inr d => exact (h d hg).elim

private theorem bundle_subset_oldItems {f : Owners k} {i : Player k} (hi : SpecialFree f i) :
    bundle f i ⊆ oldItems :=
  subset_oldItems fun d hd => hi d (mem_bundle.mp hd)

private theorem sumGoods_eq_sum (w : Good → Nat) : sumGoods goods w = ∑ g : Good, w g := by
  have hu : goods.toFinset = (univ : Finset Good) := by
    ext g
    simp [goods_complete.2 g]
  rw [← hu, List.sum_toFinset w goods_complete.1]
  rfl

private theorem val_oldItems (i : Player k) :
    value i oldItems = (k + 1) * sumGoods goods (oldRow i) := by
  rw [value, oldItems, Finset.sum_map, sumGoods_eq_sum, Finset.mul_sum]
  rfl

private theorem heavy_old_value_bound {i : Player k} (hi : Heavy i) {s : Finset (Item k)}
    (hs : s ⊆ oldItems) : value i s ≤ 220 * (k + 1) := by
  have h := val_mono i hs
  rw [val_oldItems] at h
  rcases oldRow_heavy hi with hc | hd
  · rw [hc, special_free_row_bounds.1] at h
    omega
  · rw [hd, special_free_row_bounds.2.1] at h
    omega

private def isolate (x : Item k) : Cut k := fun g => decide (g = x)

private theorem isolate_true (f : Owners k) (i j : Player k) {x : Item k}
    (hx : x ∈ bundle f i ∪ bundle f j) :
    part f i j (isolate x) true = weight i x := by
  have he : ((bundle f i ∪ bundle f j).filter fun g => isolate x g = true) = {x} := by
    ext g
    simp only [mem_filter, isolate, decide_eq_true_eq, mem_singleton]
    exact ⟨And.right, fun e => ⟨e ▸ hx, e⟩⟩
  simp [part, he, value]

private theorem isolate_false_ge (f : Owners k) (i j : Player k) {x : Item k}
    {s : Finset (Item k)} (hs : s ⊆ bundle f i ∪ bundle f j) (hx : x ∉ s) :
    value i s ≤ part f i j (isolate x) false := by
  apply val_mono
  intro g hg
  exact mem_filter.mpr ⟨hs hg, by
    simpa [isolate] using (show g ≠ x from fun e => hx (e ▸ hg))⟩

private theorem special_free_heavy_exists (f : Owners k) :
    ∃ i, Heavy i ∧ SpecialFree f i := by
  classical
  by_contra h
  let embed : Option (Fin k) → Player k := fun d => d.elim D Sum.inr
  have hembed : Function.Injective embed := by
    intro x y he
    cases x <;> cases y <;> simp_all [embed, D]
  have hh (d : Option (Fin k)) : Heavy (embed d) := by
    cases d <;> simp [embed, Heavy, A, B, D]
  have hex (d : Option (Fin k)) : ∃ g : Fin k, f (.inr g) = embed d := by
    by_contra hn
    exact h ⟨embed d, hh d, fun g hg => hn ⟨g, hg⟩⟩
  choose pick hpick using hex
  have hcard := Fintype.card_le_of_injective pick (fun x y e =>
    hembed ((hpick x).symm.trans (e ▸ hpick y)))
  simp at hcard

private theorem two_item_cut (f : Owners k) (i j : Player k) {x y : Item k}
    (hx : f x = j) (hy : f y = j) (hxy : x ≠ y) :
    weight i x ≤ part f i j (isolate x) true ∧ weight i y ≤ part f i j (isolate x) false := by
  rw [isolate_true f i j (mem_union_right _ (mem_bundle.mpr hx))]
  refine ⟨Nat.le_refl _, ?_⟩
  have hsub : {y} ⊆ bundle f i ∪ bundle f j :=
    singleton_subset_iff.mpr (mem_union_right _ (mem_bundle.mpr hy))
  simpa [value] using isolate_false_ge f i j hsub (by simpa using hxy)

private theorem special_singleton {f : Owners k} (h : ¬ Obstructed f) (d : Fin k) :
    bundle f (f (.inr d)) = {.inr d} := by
  obtain ⟨i, hi, hfree⟩ := special_free_heavy_exists f
  let j := f (.inr d)
  have hne : i ≠ j := (hfree d).symm
  apply subset_antisymm ?_ (singleton_subset_iff.mpr (mem_bundle.mpr rfl))
  intro g hg
  rw [mem_singleton]
  by_contra hgd
  have hgOwner : f g = j := mem_bundle.mp hg
  have hlarge := heavy_weight_ge hi d
  apply h
  cases g with
  | inr e =>
    have hde : (Sum.inr d : Item k) ≠ .inr e := fun e => hgd e.symm
    obtain ⟨hl, hr⟩ := two_item_cut f i j rfl hgOwner hde
    exact ⟨i, j, hne, isolate (.inr d),
      special_free_two_specials (by omega) (heavy_old_value_bound hi (bundle_subset_oldItems hfree))
        (hlarge.trans hl) ((heavy_weight_ge hi e).trans hr)⟩
  | inl g =>
    let s := insert (Sum.inl g) (bundle f i)
    have hnot : Sum.inl g ∉ bundle f i := fun he => hne ((mem_bundle.mp he).symm.trans hgOwner)
    have hnew : value i s = value i (bundle f i) + weight i (.inl g) := by
      change (∑ x ∈ insert (Sum.inl g) (bundle f i), weight i x) = _
      rw [sum_insert hnot, Nat.add_comm]
      rfl
    have hs : s ⊆ oldItems := insert_subset (inl_mem_oldItems g) (bundle_subset_oldItems hfree)
    have ht : s ⊆ bundle f i ∪ bundle f j :=
      insert_subset (mem_union_right _ hg) subset_union_left
    have hdx : Sum.inr d ∉ s := by
      intro hd
      exact inr_not_mem_oldItems d (hs hd)
    have hr := isolate_false_ge f i j ht hdx
    have hl := isolate_true f i j (mem_union_right _ (mem_bundle.mpr (rfl : f (.inr d) = j)))
    have htotal := val_mono i hs
    rw [hnew, val_oldItems] at htotal
    have hcore : (value i (bundle f i) + weight i (.inl g) ≤ 105 * (k + 1) ∧
                  2 * (k + 1) ≤ weight i (.inl g)) ∨
                 (value i (bundle f i) + weight i (.inl g) ≤ 220 * (k + 1) ∧
                  3 * (k + 1) ≤ weight i (.inl g)) := by
      rcases oldRow_heavy hi with hc | hd
      · rw [hc, special_free_row_bounds.1] at htotal
        exact Or.inl ⟨by omega, old_weight_ge i g⟩
      · rw [hd, special_free_row_bounds.2.1] at htotal
        have hv := Nat.mul_le_mul_left (k + 1) (special_free_row_bounds.2.2 g).2
        simp only [weight, hd] at *
        exact Or.inr ⟨by omega, by omega⟩
    rw [hnew] at hr
    exact ⟨i, j, hne, isolate (.inr d),
      special_free_mixed (by omega) hcore (by omega) hr⟩

private def specialOwners (f : Owners k) : Finset (Player k) :=
  univ.image fun d : Fin k => f (.inr d)

@[simp] private theorem mem_specialOwners {f : Owners k} {i : Player k} :
    i ∈ specialOwners f ↔ ∃ d : Fin k, f (.inr d) = i := by simp [specialOwners]

private theorem specialFree_iff {f : Owners k} {i : Player k} :
    SpecialFree f i ↔ i ∈ (specialOwners f)ᶜ := by
  simp [SpecialFree]

private theorem old_owner_free {f : Owners k} (h : ¬ Obstructed f) (g : Good) :
    SpecialFree f (f (.inl g)) := by
  intro d hd
  have hg : Sum.inl g ∈ bundle f (f (.inr d)) := mem_bundle.mpr hd.symm
  simp [special_singleton h d] at hg

private theorem free_card {f : Owners k} (h : ¬ Obstructed f) : ((specialOwners f)ᶜ).card = 3 := by
  have hinj : Function.Injective (fun d : Fin k => f (.inr d)) := by
    intro d e hde
    have hm : Sum.inr d ∈ bundle f (f (.inr e)) := mem_bundle.mpr hde
    simpa [special_singleton h e] using hm
  unfold specialOwners
  rw [Finset.card_compl, Finset.card_image_of_injective _ hinj]
  simp

private theorem two_old_goods_same_owner {f : Owners k} (h : ¬ Obstructed f) :
    ∃ g t : Good, g ≠ t ∧ f (.inl g) = f (.inl t) := by
  let target := (specialOwners f)ᶜ
  let into : Good → target := fun g => ⟨f (.inl g), specialFree_iff.mp (old_owner_free h g)⟩
  have hc : Fintype.card target < Fintype.card Good := by
    rw [Fintype.card_coe, Fintype.card_fin]
    change ((specialOwners f)ᶜ).card < 9
    rw [free_card h]
    decide
  obtain ⟨g, t, hgt, he⟩ := Fintype.exists_ne_map_eq_of_card_lt into hc
  exact ⟨g, t, hgt, congrArg Subtype.val he⟩

private theorem light_is_free {f : Owners k} {i : Player k} (h : ¬ Obstructed f)
    (hi : i = A ∨ i = B) : SpecialFree f i := by
  intro d hd
  obtain ⟨g, t, hgt, he⟩ := two_old_goods_same_owner h
  let j := f (.inl g)
  have hne : i ≠ j := fun hij => old_owner_free h g d (hd.trans hij)
  have heq : bundle f i = {.inr d} := hd ▸ special_singleton h d
  have hou : value i (bundle f i) < k + 1 := by
    rw [heq]
    simpa [value] using light_weight_lt hi d
  have hgt' : (Sum.inl g : Item k) ≠ .inl t := fun e => hgt (Sum.inl.inj e)
  obtain ⟨hl, hr⟩ := two_item_cut f i j rfl he.symm hgt'
  have hg := old_weight_ge i g
  have ht := old_weight_ge i t
  exact h ⟨i, j, hne, isolate (.inl g), by unfold Blocks; omega⟩

private theorem val_old_pred (i : Player k) (s : Finset (Item k)) (p : Good → Prop)
    [DecidablePred p] (hold : s ⊆ oldItems) (hmem : ∀ g, Sum.inl g ∈ s ↔ p g) :
    value i s = (k + 1) * sumGoods goods (fun g => if p g then oldRow i g else 0) := by
  have he : s = (univ.filter p).map Function.Embedding.inl := by
    ext g
    cases g with
    | inl g => simpa using hmem g
    | inr d =>
      have hn : Sum.inr d ∉ s := fun hd => inr_not_mem_oldItems d (hold hd)
      simp [hn]
  rw [he, value, Finset.sum_map, Finset.sum_filter, sumGoods_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : p g <;> simp [hg, weight]

private def corePlayers (c : Player k) (i : Agent) : Player k :=
  if i = 0 then c else if i = 1 then A else B

private theorem corePlayers_injective {c : Player k} (hc : Heavy c) :
    Function.Injective (corePlayers c) := by
  obtain ⟨hca, hcb⟩ := hc
  intro i j h
  rcases agent_cases i with rfl | rfl | rfl <;>
    rcases agent_cases j with rfl | rfl | rfl <;>
    simp_all [corePlayers, A, B]

private theorem corePlayers_row (c : Player k) (i : Agent) :
    oldRow (corePlayers c i) = coreRows (oldRow c) i := by
  rcases agent_cases i with rfl | rfl | rfl <;> rfl

private theorem core_relabel {f : Owners k} (h : ¬ Obstructed f) {c : Player k} (hc : Heavy c)
    (hfree : SpecialFree f c) :
    (∀ i, SpecialFree f (corePlayers c i)) ∧
    ∃ a : Allocation, ∀ g i, a g = i ↔ f (.inl g) = corePlayers c i := by
  have hA := light_is_free h (i := A) (Or.inl rfl)
  have hB := light_is_free h (i := B) (Or.inr rfl)
  have hplayers (i : Agent) : SpecialFree f (corePlayers c i) := by
    rcases agent_cases i with rfl | rfl | rfl
    · exact hfree
    · exact hA
    · exact hB
  refine ⟨hplayers, ?_⟩
  have he : univ.image (corePlayers c) = (specialOwners f)ᶜ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact specialFree_iff.mp (hplayers i)
    · rw [Finset.card_image_of_injective _ (corePlayers_injective hc), free_card h]
      simp
  apply allocation_of_partition
  intro g
  have hg : f (.inl g) ∈ univ.image (corePlayers c) := by
    rw [he]
    exact specialFree_iff.mp (old_owner_free h g)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hg
  exact ⟨i, hi.symm, fun j hj => corePlayers_injective hc (hj.symm.trans hi.symm)⟩

private theorem restrict_own (f : Owners k) (a : Allocation) (p : Agent → Player k)
    (ha : ∀ g i, a g = i ↔ f (.inl g) = p i) (i : Agent) (hi : SpecialFree f (p i)) :
    value (p i) (bundle f (p i)) = (k + 1) * own (oldRow (p i)) a i := by
  exact val_old_pred _ _ (fun g => a g = i) (bundle_subset_oldItems hi) (fun g =>
    mem_bundle.trans (ha g i).symm)

private theorem restrict_part (f : Owners k) (a : Allocation) (p : Agent → Player k)
    (ha : ∀ g i, a g = i ↔ f (.inl g) = p i) (i j : Agent)
    (hi : SpecialFree f (p i)) (hj : SpecialFree f (p j))
    (cut : CoreCut) (extended : Cut k)
    (hcut : ∀ g, extended (.inl g) = cut g) (side : Bool) :
    part f (p i) (p j) extended side =
      (k + 1) * corePart (oldRow (p i)) a i j cut side := by
  unfold part
  have hold :=
    Finset.filter_subset (fun g => extended g = side) (bundle f (p i) ∪ bundle f (p j))
  rw [val_old_pred _ _ (fun g => (a g = i ∨ a g = j) ∧ cut g = side)
      (hold.trans (Finset.union_subset (bundle_subset_oldItems hi) (bundle_subset_oldItems hj)))
      (by intro g; simp [← ha, hcut])]
  congr 1
  unfold corePart
  apply congrArg (sumGoods goods)
  funext g
  by_cases hmem : a g = i ∨ a g = j <;>
    by_cases hside : cut g = side <;> simp [sideWith, unionWeight, hmem, hside]

private theorem all_allocations_obstructed (k : Nat) (f : Owners k) : Obstructed f := by
  by_contra h
  obtain ⟨c, hc, hfree⟩ := special_free_heavy_exists f
  obtain ⟨hall, a, ha⟩ := core_relabel h hc hfree
  have hcert : CoreObstructed (coreRows (oldRow c)) a := by
    rcases oldRow_heavy hc with he | he
    · rw [he]; exact upper_C a
    · rw [he]; exact upper_D a
  obtain ⟨i, j, hne, cut, hb⟩ := hcert
  let extended : Cut k := fun g => g.elim cut (fun _ => false)
  apply h
  refine ⟨corePlayers c i, corePlayers c j, fun e => hne (corePlayers_injective hc e), extended, ?_⟩
  rw [restrict_own f a (corePlayers c) ha i (hall i),
    restrict_part f a (corePlayers c) ha i j (hall i) (hall j) cut extended (fun _ => rfl) true,
    restrict_part f a (corePlayers c) ha i j (hall i) (hall j) cut extended (fun _ => rfl) false,
    corePlayers_row]
  obtain ⟨hl, hr, hlu, hru⟩ := hb
  exact ⟨Nat.mul_pos (by omega) hl, Nat.mul_pos (by omega) hr,
    by simpa [Nat.mul_left_comm] using Nat.mul_le_mul_left (k + 1) hlu,
    by simpa [Nat.mul_left_comm] using Nat.mul_le_mul_left (k + 1) hru⟩

def explicit (k : Nat) : Owners k :=
  Sum.elim (fun g => .inl (coreAllocation g)) Sum.inr

private theorem explicit_special_bundle (d : Fin k) :
    bundle (explicit k) (.inr d) = {Sum.inr d} := by
  ext x
  cases x <;> simp [explicit]

private theorem explicit_old_free (i : Agent) : SpecialFree (explicit k) (.inl i) := by
  intro d
  simp [explicit]

-- The cut side that excludes x has value bounded by any set covering the remaining union.
private theorem min_part_le_without (f : Owners k) (i j : Player k) (cut : Cut k)
    (x : Item k) (s : Finset (Item k))
    (hs : ∀ g ∈ bundle f i ∪ bundle f j, g ≠ x → g ∈ s) :
    min (part f i j cut true) (part f i j cut false) ≤ value i s := by
  have hside (side : Bool) (hcut : cut x ≠ side) : part f i j cut side ≤ value i s := by
    apply val_mono
    intro g hg
    obtain ⟨hg, hb⟩ := mem_filter.mp hg
    exact hs g hg (fun e => hcut (e ▸ hb))
  cases hx : cut x with
  | false => exact (Nat.min_le_left ..).trans (hside true (by simp [hx]))
  | true => exact (Nat.min_le_right ..).trans (hside false (by simp [hx]))

private theorem attaining_explicit (k : Nat) : Guarantees (explicit k) := by
  intro i j hne cut
  cases j with
  | inr d =>
    have hmin := min_part_le_without (explicit k) i (.inr d) cut (.inr d)
      (bundle (explicit k) i) (by
        intro g hg hgd
        rcases mem_union.mp hg with hin | hout
        · exact hin
        · rw [explicit_special_bundle, mem_singleton] at hout
          exact (hgd hout).elim)
    omega
  | inl j =>
    cases i with
    | inr d =>
      have hheavy : Heavy (Sum.inr d : Player k) := by simp [Heavy, A, B]
      have hmin := min_part_le_without (explicit k) (.inr d) (.inl j) cut (.inr d)
        oldItems (by
          intro g hg hgd
          rcases mem_union.mp hg with hin | hout
          · rw [explicit_special_bundle, mem_singleton] at hin
            exact (hgd hin).elim
          · exact bundle_subset_oldItems (explicit_old_free j) hout)
      have hbound := heavy_old_value_bound hheavy (Subset.rfl : (oldItems : Finset (Item k)) ⊆ oldItems)
      have hown : 224 * (k + 1) ≤ value (.inr d) (bundle (explicit k) (.inr d)) := by
        rw [explicit_special_bundle]
        simpa [value] using heavy_weight_ge hheavy d
      omega
    | inl i =>
      let aCut : CoreCut := fun g => cut (.inl g)
      have ha (g : Good) (i : Agent) : coreAllocation g = i ↔ (explicit k) (.inl g) = .inl i := by
        simp [explicit]
      rw [restrict_own (explicit k) coreAllocation Sum.inl ha i (explicit_old_free i),
        restrict_part (explicit k) coreAllocation Sum.inl ha i j (explicit_old_free i)
          (explicit_old_free j) aCut cut (fun _ => rfl) true,
        restrict_part (explicit k) coreAllocation Sum.inl ha i j (explicit_old_free i)
          (explicit_old_free j) aCut cut (fun _ => rfl) false]
      have hcore := attaining_D i j (fun e => hne (congrArg Sum.inl e)) aCut
      change 78 * min ((k + 1) * corePart (coreRows rowD i) coreAllocation i j aCut true)
                     ((k + 1) * corePart (coreRows rowD i) coreAllocation i j aCut false) ≤
             79 * ((k + 1) * own (coreRows rowD i) coreAllocation i)
      rw [Nat.mul_min_mul_left]
      simpa only [Nat.mul_left_comm] using Nat.mul_le_mul_left (k + 1) hcore

private theorem instance_dimensions (k : Nat) :
    Fintype.card (Player k) = k + 3 ∧ Fintype.card (Item k) = k + 9 := by
  simp [Nat.add_comm]



private theorem oldRow_le (i : Player k) (g : Good) : oldRow i g ≤ 55 := by
  cases i with
  | inl i => exact (by decide +kernel : ∀ i : Agent, ∀ g : Good, coreRows rowD i g ≤ 55) i g
  | inr i => exact (by decide +kernel : ∀ g : Good, rowC g ≤ 55) g

private theorem old_weight_le (i : Player k) (g : Good) :
    weight i (.inl g) ≤ 55 * (k + 1) := by
  simpa only [weight, Nat.mul_comm 55] using Nat.mul_le_mul_left (k + 1) (oldRow_le i g)

def maxWeight : Nat → Nat
  | 0 => 55
  | k + 1 => 225 * (k + 2) + k

private theorem weight_le_maxWeight (i : Player k) (g : Item k) : weight i g ≤ maxWeight k := by
  cases k with
  | zero =>
    cases g with
    | inl g => simpa [maxWeight] using old_weight_le i g
    | inr g => exact Fin.elim0 g
  | succ k =>
    cases g with
    | inl g => have h := old_weight_le i g; simp only [maxWeight]; omega
    | inr g =>
      have hg := g.isLt
      cases i with
      | inl i => simp only [weight, maxWeight]; split <;> omega
      | inr i => simp only [weight, maxWeight]; split <;> omega

private theorem maxWeight_attained (k : Nat) :
    ∃ (i : Player k) (g : Item k), weight i g = maxWeight k := by
  cases k with
  | zero => exact ⟨D, .inl 8, rfl⟩
  | succ k =>
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    refine ⟨.inr last, .inr last, ?_⟩
    simp only [weight, ite_true, maxWeight, last]
    omega

private theorem maxWeight_lt (k : Nat) : maxWeight k < 226 * (k + 3 - 2) := by
  cases k <;> simp only [maxWeight] <;> omega

private theorem oldRow_injective (i : Player k) : Function.Injective (oldRow i) := by
  cases i with
  | inl i =>
    exact (by decide +kernel :
      ∀ i : Agent, ∀ g h : Good, coreRows rowD i g = coreRows rowD i h → g = h) i
  | inr i =>
    exact (by decide +kernel : ∀ g h : Good, rowC g = rowC h → g = h)

private theorem old_special_ne (i : Player k) (g : Good) (d : Fin k) :
    weight i (.inl g) ≠ weight i (.inr d) := by
  by_cases hi : Heavy i
  · have hlo := heavy_weight_ge hi d
    have hhi := old_weight_le i g
    omega
  · have hil : i = A ∨ i = B := by
      by_contra h
      exact hi ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
    have hlo := old_weight_ge i g
    have hhi := light_weight_lt hil d
    omega

private theorem weight_injective (i : Player k) : Function.Injective (weight i) := by
  intro x y h
  cases x with
  | inl g =>
    cases y with
    | inl h' =>
      exact congrArg Sum.inl <| oldRow_injective i <|
        (Nat.mul_left_cancel_iff (Nat.succ_pos k)).mp h
    | inr d => exact (old_special_ne i g d h).elim
  | inr d =>
    cases y with
    | inl g => exact (old_special_ne i g d h.symm).elim
    | inr e =>
      apply congrArg Sum.inr
      apply Fin.ext
      have hd := d.isLt
      have he := e.isLt
      cases i with
      | inl i =>
        simp only [weight] at h
        split at h <;> omega
      | inr i =>
        simp only [weight] at h
        split at h <;> split at h <;> omega

private theorem lift_old_reversal {i j : Player k}
    (witness : ∃ g h : Good, oldRow i g < oldRow i h ∧ oldRow j h < oldRow j g) :
    ∃ g h : Item k, weight i g < weight i h ∧ weight j h < weight j g := by
  obtain ⟨g, h, hi, hj⟩ := witness
  exact ⟨.inl g, .inl h, Nat.mul_lt_mul_of_pos_left hi (Nat.succ_pos k),
    Nat.mul_lt_mul_of_pos_left hj (Nat.succ_pos k)⟩

private theorem core_clone_reversal :
    ∀ i : Agent, ∃ g h : Good, coreRows rowD i g < coreRows rowD i h ∧ rowC h < rowC g := by
  decide +kernel

private theorem rankings_reversed {i j : Player k} (hne : i ≠ j) :
    ∃ g h : Item k, weight i g < weight i h ∧ weight j h < weight j g := by
  cases i with
  | inl i =>
    apply lift_old_reversal
    cases j with
    | inl j =>
      have distinct : i ≠ j := fun eq => hne (congrArg Sum.inl eq)
      exact (by decide +kernel : ∀ i j : Agent, i ≠ j →
        ∃ g h : Good, coreRows rowD i g < coreRows rowD i h ∧ coreRows rowD j h < coreRows rowD j g)
        i j distinct
    | inr j => exact core_clone_reversal i
  | inr i =>
    cases j with
    | inl j =>
      apply lift_old_reversal
      obtain ⟨g, h, hj, hi⟩ := core_clone_reversal j
      exact ⟨h, g, hi, hj⟩
    | inr j =>
      have distinct : i ≠ j := fun eq => hne (congrArg Sum.inr eq)
      have hi := i.isLt
      have hj := j.isLt
      refine ⟨.inr j, .inr i, ?_, ?_⟩ <;>
        simp only [weight, ite_true, ite_eq_right distinct, ite_eq_right distinct.symm] <;> omega


def realMatrix (k : Nat) : Matrix (Player k) (Item k) ℝ :=
  fun i g => (weight i g : ℝ)

private theorem core_coefficients_eq_zero (d a b c : ℝ)
    (h : ∀ g : Good, d * (rowD g : ℝ) + a * (rowA g : ℝ) +
      b * (rowB g : ℝ) + c * (rowC g : ℝ) = 0) :
    d = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  -- The first four old columns give the audited four-row minor.
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [rowD, rowA, rowB, rowC, row] at h0 h1 h2 h3
  exact ⟨by linarith only [h0, h1, h2, h3], by linarith only [h0, h1, h2, h3],
    by linarith only [h0, h1, h2, h3], by linarith only [h0, h1, h2, h3]⟩

private theorem real_rows_independent (k : Nat) : LinearIndependent ℝ (realMatrix k).row := by
  rw [Fintype.linearIndependent_iff]
  intro coeff relation
  have column (g : Item k) : ∑ i, coeff i * (weight i g : ℝ) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, realMatrix]
      using congrFun relation g
  have scale_ne : ((k + 1 : Nat) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero k
  let cloneSum := ∑ i : Fin k, coeff (.inr i)
  have old_relation (g : Good) :
      coeff D * (rowD g : ℝ) + coeff A * (rowA g : ℝ) +
        coeff B * (rowB g : ℝ) + cloneSum * (rowC g : ℝ) = 0 := by
    have scaled : ((k + 1 : Nat) : ℝ) * (∑ i, coeff i * (oldRow i g : ℝ)) = 0 := by
      rw [Finset.mul_sum]
      simpa only [weight, Nat.cast_mul, mul_left_comm] using column (.inl g)
    have unscaled := (mul_eq_zero.mp scaled).resolve_left scale_ne
    rw [Fintype.sum_sum_type, Fin.sum_univ_three] at unscaled
    simpa [oldRow, coreRows, A, B, D, cloneSum, Finset.sum_mul] using unscaled
  obtain ⟨hd, ha, hb, hsum⟩ :=
    core_coefficients_eq_zero (coeff D) (coeff A) (coeff B) cloneSum old_relation
  intro i
  cases i with
  | inl i =>
    rcases agent_cases i with rfl | rfl | rfl
    · exact hd
    · exact ha
    · exact hb
  | inr j =>
    have special := column (.inr j)
    rw [Fintype.sum_sum_type, Fin.sum_univ_three] at special
    change coeff D * _ + coeff A * _ + coeff B * _ + _ = 0 at special
    simp only [hd, ha, hb, zero_mul, zero_add] at special
    let baseline : ℝ := (↑(224 * (k + 1) + j.val : Nat) : ℝ)
    have special_weight (i : Fin k) :
        (weight (.inr i) (.inr j) : ℝ) =
          baseline + if i = j then ((k + 1 : Nat) : ℝ) else 0 := by
      simp only [weight, baseline, Nat.cast_add, Nat.cast_ite, Nat.cast_zero]
    simp_rw [special_weight, mul_add, Finset.sum_add_distrib] at special
    rw [← Finset.sum_mul] at special
    change cloneSum * baseline + _ = 0 at special
    simp only [hsum, zero_mul, zero_add, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at special
    exact (mul_eq_zero.mp special).resolve_right scale_ne

/-- The two-way maximin share on the union of the two players' bundles. -/
def benchmark (f : Owners k) (i j : Player k) : Nat :=
  (univ : Finset (Cut k)).sup fun cut => min (part f i j cut true) (part f i j cut false)

private theorem cut_le_benchmark (f : Owners k) (i j : Player k) (cut : Cut k) :
    min (part f i j cut true) (part f i j cut false) ≤ benchmark f i j :=
  Finset.le_sup (f := fun t => min (part f i j t true) (part f i j t false)) (mem_univ cut)

private theorem benchmark_attained (f : Owners k) (i j : Player k) :
    ∃ cut : Cut k, benchmark f i j = min (part f i j cut true) (part f i j cut false) := by
  let : Nonempty (Cut k) := ⟨fun _ => false⟩
  obtain ⟨cut, _, h⟩ := Finset.exists_mem_eq_sup (univ : Finset (Cut k)) univ_nonempty
    (fun t => min (part f i j t true) (part f i j t false))
  exact ⟨cut, h⟩

/-- The clipped ordered-pair ratio. A diagonal or zero-benchmark pair contributes the neutral 1. -/
def pairScore (f : Owners k) (i j : Player k) : ℚ :=
  if i = j ∨ benchmark f i j = 0 then 1
  else min 1 ((value i (bundle f i) : ℚ) / benchmark f i j)

/-- The paper's PMMS score for a complete allocation. -/
def allocationScore (f : Owners k) : ℚ :=
  (univ : Finset (Player k × Player k)).inf'
    ⟨(D, D), mem_univ _⟩ fun p => pairScore f p.1 p.2

private theorem score_upper (f : Owners k) : allocationScore f ≤ (78 : ℚ) / 79 := by
  obtain ⟨i, j, hne, cut, hb⟩ := all_allocations_obstructed k f
  obtain ⟨hpos, hbound⟩ := (blocks_iff_positive_min _ _ _).mp hb
  have hbenchmark := cut_le_benchmark f i j cut
  have hbpos : 0 < benchmark f i j := hpos.trans_le hbenchmark
  have hcross : 79 * value i (bundle f i) ≤ 78 * benchmark f i j :=
    hbound.trans (Nat.mul_le_mul_left 78 hbenchmark)
  have hq : (79 : ℚ) * value i (bundle f i) ≤ 78 * benchmark f i j := by
    exact_mod_cast hcross
  have hdiv : (value i (bundle f i) : ℚ) / benchmark f i j ≤ (78 : ℚ) / 79 := by
    apply (div_le_div_iff₀ (by exact_mod_cast hbpos) (by norm_num : (0 : ℚ) < 79)).2
    simpa only [mul_comm (79 : ℚ)] using hq
  refine (Finset.inf'_le (f := fun p : Player k × Player k => pairScore f p.1 p.2)
    (mem_univ (i, j))).trans ?_
  rw [pairScore, ite_eq_right (not_or.mpr ⟨hne, hbpos.ne'⟩)]
  exact (min_le_right _ _).trans hdiv

private theorem score_lower (k : Nat) : (78 : ℚ) / 79 ≤ allocationScore (explicit k) := by
  apply Finset.le_inf'
  rintro ⟨i, j⟩ _
  change (78 : ℚ) / 79 ≤ pairScore (explicit k) i j
  rw [pairScore]
  split
  · norm_num
  · rename_i h
    have hne := (not_or.mp h).1
    have hpos := Nat.pos_of_ne_zero (not_or.mp h).2
    obtain ⟨cut, hcut⟩ := benchmark_attained (explicit k) i j
    have hcross : 78 * benchmark (explicit k) i j ≤ 79 * value i (bundle (explicit k) i) := by
      rw [hcut]
      exact attaining_explicit k i j hne cut
    have hq : (78 : ℚ) * benchmark (explicit k) i j ≤ 79 * value i (bundle (explicit k) i) := by
      exact_mod_cast hcross
    apply le_min (by norm_num)
    apply (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 79) (by exact_mod_cast hpos)).2
    simpa only [mul_comm (79 : ℚ)] using hq

/-- At surplus six the explicit family has full real row rank, distinct strict rankings,
an attained linear maximum weight, and PMMS optimum exactly 78/79. -/
theorem surplus_six_family (k : Nat) :
    (Fintype.card (Player k) = k + 3 ∧ Fintype.card (Item k) = k + 9) ∧
    (∀ i g, 0 < weight (k := k) i g ∧ weight i g ≤ maxWeight k) ∧
    (∃ i g, weight (k := k) i g = maxWeight k) ∧
    maxWeight k < 226 * (k + 3 - 2) ∧
    (∀ i : Player k, Function.Injective (weight i)) ∧
    (∀ i j : Player k, i ≠ j →
      ∃ g h : Item k, weight i g < weight i h ∧ weight j h < weight j g) ∧
    (realMatrix k).rank = Fintype.card (Player k) ∧
    ((∀ f : Owners k, allocationScore f ≤ (78 : ℚ) / 79) ∧
      allocationScore (explicit k) = (78 : ℚ) / 79) :=
  ⟨instance_dimensions k, fun i g => ⟨weight_pos i g, weight_le_maxWeight i g⟩,
    maxWeight_attained k, maxWeight_lt k, weight_injective,
    fun _ _ => rankings_reversed, (real_rows_independent k).rank_matrix,
    score_upper, le_antisymm (score_upper _) (score_lower k)⟩

end D5.S3.Combinatorics.FairDivision.PMMSSurplusSix
