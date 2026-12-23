/- GID: D5/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/ZeroSum/BanakhRavskyConstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.Finset.Powerset]
   utility: none
   digest: Exact minimum zero-sum size in the power-of-two counterexample family. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.ZeroSum.BanakhRavsky

/-- A nonempty finite set in which every element is the sum of two elements. -/
def Decomposable {G : Type*} [Add G] (D : Finset G) : Prop :=
  D.Nonempty ∧ ∀ x ∈ D, ∃ y ∈ D, ∃ w ∈ D, x = y + w

private noncomputable def zeroSizes {G : Type*} [AddCommMonoid G] (D : Finset G) :
    Finset ℕ := by
  classical
  exact insert (D.card + 1) ((D.powerset.filter
    (fun T => T.Nonempty ∧ (∑ x ∈ T, x) = 0)).image Finset.card)

/-- The minimum size of a nonempty zero-sum subset, with fallback `D.card + 1`. -/
noncomputable def z {G : Type*} [AddCommMonoid G] (D : Finset G) : ℕ :=
  (zeroSizes D).min' (Finset.insert_nonempty _ _)

private theorem z_eq_of_bounds {G : Type*} [AddCommMonoid G] {D T : Finset G}
    (hT : T ⊆ D) (hne : T.Nonempty) (hsum : (∑ x ∈ T, x) = 0)
    (hmin : ∀ S ⊆ D, S.Nonempty → (∑ x ∈ S, x) = 0 → T.card ≤ S.card) :
    z D = T.card := by
  classical
  apply le_antisymm
  · apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, hne, hsum⟩, rfl⟩)
  · apply Finset.le_min'
    intro m hm
    rcases Finset.mem_insert.mp hm with h | h
    · have := Finset.card_le_card hT
      omega
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hS, hneS, hsumS⟩ := Finset.mem_filter.mp hS
      exact hmin S (Finset.mem_powerset.mp hS) hneS hsumS

/-- The injective integer inclusion used for the real instances. -/
def intToReal : ℤ ↪ ℝ := ⟨Int.cast, Int.cast_injective⟩

private theorem sum_intToReal (T : Finset ℤ) :
    (∑ x ∈ T.map intToReal, x) = ((∑ x ∈ T, x) : ℤ) := by
  rw [Finset.sum_map, Int.cast_sum]
  rfl

private theorem decomposable_intToReal {D : Finset ℤ} (hD : Decomposable D) :
    Decomposable (D.map intToReal) := by
  refine ⟨Finset.map_nonempty.mpr hD.1, ?_⟩
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y, hy, w, hw, h⟩ := hD.2 a ha
  exact ⟨(y : ℝ), Finset.mem_map.mpr ⟨y, hy, rfl⟩,
    (w : ℝ), Finset.mem_map.mpr ⟨w, hw, rfl⟩, by
      change (a : ℝ) = (y : ℝ) + (w : ℝ)
      exact_mod_cast h⟩

private def powerOfTwo : ℕ ↪ ℤ :=
  ⟨fun j => 2 ^ j, (pow_right_strictMono₀ (by decide : (1 : ℤ) < 2)).injective⟩

private def low (k : ℕ) : Finset ℤ := (Finset.range k).map powerOfTwo

private theorem mem_low {k : ℕ} {x : ℤ} :
    x ∈ low k ↔ ∃ j < k, (2 : ℤ) ^ j = x := by
  simp [low, powerOfTwo]

private theorem low_bounds {k : ℕ} {x : ℤ} (hx : x ∈ low k) :
    0 < x ∧ x < (2 : ℤ) ^ k := by
  obtain ⟨j, hj, rfl⟩ := mem_low.mp hx
  exact ⟨pow_pos (by decide) _, pow_lt_pow_right₀ (by decide) hj⟩

private theorem sum_low (k : ℕ) : (∑ x ∈ low k, x) = (2 : ℤ) ^ k - 1 := by
  simp only [low, Finset.sum_map, powerOfTwo, Function.Embedding.coeFn_mk]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private def coefficients : Finset ℤ := {-4, -3, -2, 1, 4, 5, 6}

private def offset (a : ℤ) : ℤ := if 4 ≤ a then 1 else 0

private def value (h a : ℤ) : ℤ := a * h + offset a

private theorem value_injective {h : ℤ} (hh : 0 < h) : Function.Injective (value h) := by
  apply StrictMono.injective
  intro a b hab
  have hmul := mul_lt_mul_of_pos_right hab hh
  have hoff : offset a ≤ offset b := by
    unfold offset
    split_ifs <;> omega
  exact add_lt_add_of_lt_of_le hmul hoff

private theorem disjoint_low_values (k : ℕ) {U : Finset ℤ} (hU : U ⊆ coefficients) :
    Disjoint (low k) (U.image (value (2 ^ k))) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
  have h := low_bounds hx
  have hpow : (0 : ℤ) < 2 ^ k := pow_pos (by decide) _
  have ha' := hU ha
  simp only [coefficients, Finset.mem_insert, Finset.mem_singleton] at ha'
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [value, offset] at h <;> omega

/-- The issue's integer family, with the power `2 ^ k` included among the seven displayed values. -/
def A (k : ℕ) : Finset ℤ := low k ∪ coefficients.image (value (2 ^ k))

/-- The same family embedded in the reals. -/
def AReal (k : ℕ) : Finset ℝ := (A k).map intToReal

private theorem mem_A {k : ℕ} {x : ℤ} (h : x ∈ coefficients.image (value (2 ^ k))) :
    x ∈ A k :=
  Finset.mem_union_right _ h

private theorem mem_A_value {k : ℕ} {a : ℤ} (ha : a ∈ coefficients) :
    value (2 ^ k) a ∈ A k :=
  mem_A (Finset.mem_image_of_mem _ ha)

private theorem mem_A_power {k j : ℕ} (hj : j ≤ k) : (2 : ℤ) ^ j ∈ A k := by
  rcases lt_or_eq_of_le hj with hj | rfl
  · exact Finset.mem_union_left _ (mem_low.mpr ⟨j, hj, rfl⟩)
  · simpa [value, offset] using (mem_A_value (k := j) (a := 1) (by decide))

private theorem decomposable_A {k : ℕ} : Decomposable (A k) := by
  have h₁ := mem_A_power (show 0 ≤ k from Nat.zero_le k)
  have hn₄ := mem_A_value (k := k) (a := -4) (by decide)
  have hn₃ := mem_A_value (k := k) (a := -3) (by decide)
  have hn₂ := mem_A_value (k := k) (a := -2) (by decide)
  have hh := mem_A_value (k := k) (a := 1) (by decide)
  have hp₄ := mem_A_value (k := k) (a := 4) (by decide)
  have hp₅ := mem_A_value (k := k) (a := 5) (by decide)
  have hp₆ := mem_A_value (k := k) (a := 6) (by decide)
  have powerStep (j : ℕ) (hj : j + 1 ≤ k) :
      ∃ y ∈ A k, ∃ w ∈ A k, (2 : ℤ) ^ (j + 1) = y + w := by
    have hm := mem_A_power (show j ≤ k by omega)
    exact ⟨_, hm, _, hm, by rw [pow_succ]; ring⟩
  refine ⟨⟨_, h₁⟩, ?_⟩
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨j, hj, rfl⟩ := mem_low.mp hx
    cases j with
    | zero => exact ⟨_, hp₄, _, hn₄, by norm_num [value, offset]⟩
    | succ j => exact powerStep j (by omega)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    simp only [coefficients, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, hn₂, _, hn₂, by norm_num [value, offset]; ring⟩
    · exact ⟨_, hn₄, _, hh, by norm_num [value, offset]; ring⟩
    · exact ⟨_, hn₃, _, hh, by norm_num [value, offset]; ring⟩
    · by_cases hk : k = 0
      · subst k
        exact ⟨_, hp₄, _, hn₄, by norm_num [value, offset]⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        simpa [value, offset] using powerStep j (show j + 1 ≤ j + 1 from le_rfl)
    · exact ⟨_, hp₆, _, hn₂, by norm_num [value, offset]; ring⟩
    · exact ⟨_, hp₄, _, hh, by norm_num [value, offset]; ring⟩
    · exact ⟨_, hp₅, _, hh, by norm_num [value, offset]; ring⟩

private theorem card_A (k : ℕ) : (A k).card = k + 7 := by
  have hh : (0 : ℤ) < 2 ^ k := pow_pos (by decide) _
  rw [A, Finset.card_union_of_disjoint (disjoint_low_values k (Finset.Subset.refl _)),
    Finset.card_image_of_injOn (value_injective hh).injOn]
  rw [show coefficients.card = 7 by decide]
  simp [low]

set_option maxRecDepth 4096 in
/-- The coefficient check only enumerates subsets of the seven distinguished values. -/
private theorem coefficient_check :
    ∀ U ∈ coefficients.powerset,
      let c := ∑ a ∈ U, a
      let b := ∑ a ∈ U, offset a
      (0 ≤ b) ∧ (2 ≤ b → 0 ≤ c) ∧ (b = 0 → c = 0 → U = ∅) ∧
        (b = 1 → c = -1 → 3 ≤ U.card) := by
  decide

private theorem lower_bound {k : ℕ} {S : Finset ℤ}
    (hS : S ⊆ A k) (hne : S.Nonempty) (hzero : (∑ x ∈ S, x) = 0) :
    k + 3 ≤ S.card := by
  let h : ℤ := 2 ^ k
  have hh : 0 < h := pow_pos (by decide) _
  let L := S ∩ low k
  have hL : L ⊆ low k := Finset.inter_subset_right
  have hsplit : (S \ low k) ∪ L = S := by
    ext x
    simp only [L, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hRest : S \ low k ⊆ coefficients.image (value h) := by
    intro x hx
    obtain ⟨hxS, hxLow⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hS hxS)).resolve_left hxLow
  obtain ⟨U, hU, hImage⟩ := Finset.subset_image_iff.mp hRest
  have hRep : U.image (value h) ∪ L = S := by rw [hImage, hsplit]
  have hDisjoint : Disjoint (U.image (value h)) L :=
    (disjoint_low_values k hU).symm.mono_right hL
  let c := ∑ a ∈ U, a
  let b := ∑ a ∈ U, offset a
  let t := ∑ x ∈ L, x
  have hValue : (∑ x ∈ U.image (value h), x) = c * h + b := by
    rw [Finset.sum_image (value_injective hh).injOn]
    simp only [value, Finset.sum_add_distrib, Finset.sum_mul, c, b]
  have hEq : c * h + b + t = 0 := by
    rw [← hValue, ← Finset.sum_union hDisjoint, hRep]
    exact hzero
  have ht₀ : 0 ≤ t :=
    Finset.sum_nonneg (fun x hx => (low_bounds (hL hx)).1.le)
  have ht₁ : t ≤ h - 1 := by
    rw [← sum_low k]
    exact Finset.sum_le_sum_of_subset_of_nonneg hL
      (fun x hx _ => (low_bounds hx).1.le)
  obtain ⟨hb₀, hMany, hEmpty, hCard⟩ := coefficient_check U (Finset.mem_powerset.mpr hU)
  change 0 ≤ b at hb₀
  change 2 ≤ b → 0 ≤ c at hMany
  change b = 0 → c = 0 → U = ∅ at hEmpty
  change b = 1 → c = -1 → 3 ≤ U.card at hCard
  have hb₂ : b < 2 := by
    by_contra! hb₂
    have := mul_nonneg (hMany hb₂) hh.le
    omega
  have hcLow : -1 ≤ c := by
    by_contra! hcLow
    have hm : c * h ≤ -2 * h := mul_le_mul_of_nonneg_right (by omega) hh.le
    omega
  have hcHigh : c ≤ 0 := by
    by_contra! hcHigh
    have hm : 1 * h ≤ c * h := mul_le_mul_of_nonneg_right (by omega) hh.le
    omega
  have hb : b = 1 := by
    by_contra hb
    have hbz : b = 0 := by omega
    have hcz : c = 0 := by
      by_contra hcz
      have hc : c = -1 := by omega
      rw [hc] at hEq
      omega
    have htz : t = 0 := by rw [hcz, hbz] at hEq; omega
    have hUz := hEmpty hbz hcz
    have hLz : L = ∅ := by
      by_contra hLz
      have hpos : 0 < t :=
        Finset.sum_pos (fun x hx => (low_bounds (hL hx)).1)
          (Finset.nonempty_iff_ne_empty.mpr hLz)
      omega
    apply hne.ne_empty
    rw [← hRep, hUz, hLz]
    simp
  have hc : c = -1 := by
    by_contra hc
    have hcz : c = 0 := by omega
    rw [hcz, hb] at hEq
    omega
  have ht : t = h - 1 := by rw [hc, hb] at hEq; omega
  have hComplete : L = low k := by
    apply hL.antisymm
    intro x hx
    by_contra hxL
    have hlt : t < ∑ y ∈ low k, y :=
      Finset.sum_lt_sum_of_subset hL hx hxL (low_bounds hx).1
        (fun y hy _ => (low_bounds hy).1.le)
    rw [sum_low k] at hlt
    omega
  rw [← hRep, Finset.card_union_of_disjoint hDisjoint, hComplete,
    Finset.card_image_of_injOn (value_injective hh).injOn]
  have hcard := hCard hb hc
  have hlowCard : (low k).card = k := by simp [low]
  omega

private def zeroWitness (k : ℕ) : Finset ℤ :=
  low k ∪ ({-3, -2, 4} : Finset ℤ).image (value (2 ^ k))

private theorem zeroWitness_spec (k : ℕ) :
    zeroWitness k ⊆ A k ∧ (zeroWitness k).Nonempty ∧
      (∑ x ∈ zeroWitness k, x) = 0 ∧ (zeroWitness k).card = k + 3 := by
  have hcoeff : ({-3, -2, 4} : Finset ℤ) ⊆ coefficients := by decide
  have hd := disjoint_low_values k hcoeff
  have hh : (0 : ℤ) < 2 ^ k := pow_pos (by decide) _
  have hs : ({-3, -2, 4} : Finset ℤ).card = 3 := by decide
  refine ⟨Finset.union_subset_union (Finset.Subset.refl _) (Finset.image_subset_image hcoeff),
    ⟨value (2 ^ k) 4, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by decide))⟩,
    ?_, ?_⟩
  · rw [zeroWitness, Finset.sum_union hd, sum_low,
      Finset.sum_image (value_injective hh).injOn]
    norm_num [Finset.sum_insert, value, offset]
    ring
  · rw [zeroWitness, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injOn (value_injective hh).injOn, hs]
    simp [low]

/-- The integer construction and its real image have the same exact minimum. -/
theorem construction {k : ℕ} :
    (Decomposable (A k) ∧ (A k).card = k + 7 ∧ z (A k) = k + 3) ∧
    (Decomposable (AReal k) ∧ (AReal k).card = k + 7 ∧ z (AReal k) = k + 3) := by
  obtain ⟨hT, hne, hsum, hcard⟩ := zeroWitness_spec k
  have hmin : z (A k) = k + 3 := by
    rw [← hcard]
    exact z_eq_of_bounds hT hne hsum (fun S hS hneS hsumS =>
      hcard ▸ lower_bound hS hneS hsumS)
  have hDec := decomposable_A (k := k)
  refine ⟨⟨hDec, card_A k, hmin⟩, ⟨decomposable_intToReal hDec, ?_, ?_⟩⟩
  · rw [AReal, Finset.card_map, card_A]
  · have hCardMap : ((zeroWitness k).map intToReal).card = k + 3 := by
      rw [Finset.card_map, hcard]
    rw [← hCardMap]
    apply z_eq_of_bounds (Finset.map_subset_map.mpr hT) (Finset.map_nonempty.mpr hne)
    · rw [sum_intToReal, hsum, Int.cast_zero]
    · intro S hS hneS hsumS
      obtain ⟨U, hU, rfl⟩ := Finset.subset_map_iff.mp hS
      rw [Finset.card_map, Finset.card_map, hcard]
      apply lower_bound hU (Finset.map_nonempty.mp hneS)
      rw [sum_intToReal] at hsumS
      exact_mod_cast hsumS

end D5.S3.Combinatorics.ZeroSum.BanakhRavsky
