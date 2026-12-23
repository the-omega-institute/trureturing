/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/DistanceTwentySeven
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/DistanceTwentySeven
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Attained Johnson–Ravi maxima for 29 or 30 shifts at residue distance 27. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.Maximum
import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.Rounding
import Mathlib.Data.ZMod.QuotientGroup

/-! Johnson–Ravi Problem 7.1 for 29 or 30 shifts at residue distance 27 modulo 81. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.DistanceTwentySeven

open Finset TwentyFourToTwentySeven
open scoped BigOperators Pointwise symmDiff

private abbrev loss {G : Type*} [AddCommGroup G] [DecidableEq G] (B : Finset G) (a : G) : ℕ :=
  B.card - shiftCount B a

section Group

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def stabilizer (B : Finset G) : AddSubgroup G where
  carrier := {a | ∀ x, a + x ∈ B ↔ x ∈ B}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x
    rw [add_assoc, ha, hb]
  neg_mem' := by
    intro a ha x
    simpa using (ha (-a + x)).symm

private theorem loss_ge_stabilizer_card (B : Finset G) (a : G)
    (ha : a ∉ stabilizer B) : Nat.card (stabilizer B) ≤ loss B a :=
  Nat.le_of_dvd
    (Nat.pos_of_ne_zero fun h => ha ((Rounding.loss_eq_zero_iff_stabilizes B a).mp h))
    (Rounding.card_addSubgroup_dvd_loss (stabilizer B) B a (fun _ hh => hh))

omit [DecidableEq G] in
private theorem three_dvd_card_of_stable (C : Finset G) (a : G)
    (ha : 3 • a = 0) (hne : a ≠ 0) (hstable : a ∈ stabilizer C) : 3 ∣ C.card := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsub : AddSubgroup.zmultiples a ≤ stabilizer C := AddSubgroup.zmultiples_le.mpr hstable
  have hd := Rounding.card_dvd_of_stabilized
    (AddSubgroup.zmultiples a) C (fun _ hx => hsub hx)
  rwa [Nat.card_zmultiples, addOrderOf_eq_prime ha hne] at hd

omit [AddCommGroup G] in
private theorem card_symmDiff_eq_edits (B C : Finset G) :
    (B ∆ C).card = (B \ C).card + (C \ B).card := by
  rw [Finset.symmDiff_def, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1

variable [Fintype G]

/-- Each mixed three-cycle contributes one exit and one minority point. -/
private theorem majority_round (B : Finset G) (a : G) (ha : 3 • a = 0) :
    ∃ C : Finset G, a ∈ stabilizer C ∧ (B ∆ C).card = loss B a := by
  let C := univ.filter (fun x : G =>
    (x ∈ B ∧ a + x ∈ B) ∨ (a + x ∈ B ∧ a + (a + x) ∈ B) ∨
    (a + (a + x) ∈ B ∧ x ∈ B))
  have hcycle (x : G) : a + (a + (a + x)) = x := by
    rw [← add_assoc a a x, ← add_assoc, ← three_nsmul, ha, zero_add]
  have hstable (x : G) : a + x ∈ C ↔ x ∈ C := by
    simp only [C, mem_filter, mem_univ, true_and, hcycle]
    tauto
  let Y := (C \ B).map (Equiv.addLeft (-a)).toEmbedding
  have hY (x : G) : x ∈ Y ↔ a + x ∈ C ∧ a + x ∉ B := by
    simp [Y, mem_map_equiv]
  have hExit : B.filter (fun x => a + x ∉ B) = (B \ C) ∪ Y := by
    ext x
    simp only [mem_filter, mem_union, mem_sdiff, hY, hstable x, C, mem_univ, true_and]
    tauto
  have hdisj : Disjoint (B \ C) Y := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp hx).2 ((hstable x).mp ((hY x).mp hy).1)
  refine ⟨C, hstable, ?_⟩
  rw [card_symmDiff_eq_edits]
  change _ = B.card - shiftCount B a
  rw [Rounding.loss_eq_card_filter, hExit, card_union_of_disjoint hdisj, card_map]

private theorem no_loss_one (B : Finset G) (a : G) (ha : 3 • a = 0)
    (hB : 3 ∣ B.card) (hpos : 0 < loss B a) : 2 ≤ loss B a := by
  have hane : a ≠ 0 := by
    rintro rfl
    simp [loss, shiftCount] at hpos
  obtain ⟨C, hC, hdist⟩ := majority_round B a ha
  have hcard := three_dvd_card_of_stable C a ha hane hC
  have h₁ := card_sdiff_add_card_inter B C
  have h₂ := card_sdiff_add_card_inter C B
  rw [inter_comm C B] at h₂
  rw [card_symmDiff_eq_edits] at hdist
  omega

omit [DecidableEq G] in
private theorem outside_card (A : Finset G) (H : AddSubgroup G)
    [DecidablePred (· ∈ H)] :
    A.card - Nat.card H ≤ (A.filter fun a => a ∉ H).card := by
  classical
  have hin : (A.filter fun a => a ∈ H).card ≤ Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    refine card_le_card_of_injOn (fun x : G => (if hx : x ∈ H then ⟨x, hx⟩ else 0 : H))
      (fun _ _ => mem_univ _) ?_
    intro x hx y hy heq
    simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
    simpa [hx.2, hy.2] using congrArg Subtype.val heq
  have htotal := card_filter_add_card_filter_not (s := A) (fun a => a ∈ H)
  omega

private theorem sum_ge_outside (A B : Finset G) (H : AddSubgroup G) (m : ℕ)
    (h : ∀ a ∈ A, a ∉ H → m ≤ loss B a) :
    m * (A.card - Nat.card H) ≤ ∑ a ∈ A, loss B a := by
  classical
  calc
    _ ≤ m * (A.filter fun a => a ∉ H).card := Nat.mul_le_mul_left _ (outside_card A H)
    _ = ∑ a ∈ A.filter (fun a => a ∉ H), m := by simp [Nat.mul_comm]
    _ ≤ ∑ a ∈ A.filter (fun a => a ∉ H), loss B a := by
      exact sum_le_sum fun a ha => h a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

omit [Fintype G] in
/-- Both the set cardinality and its directional losses scale by the order of a
subgroup of translations preserving the set. -/
private theorem quotient_scaling (B : Finset G) (H : AddSubgroup G)
    [DecidableEq (G ⧸ H)] (hH : H ≤ stabilizer B) (a : G) :
    let q := QuotientAddGroup.mk' H
    let Q := B.image q
    B.card = Nat.card H * Q.card ∧ loss B a = Nat.card H * loss Q (q a) := by
  classical
  intro q Q
  have hq (x : G) : q x ∈ Q ↔ x ∈ B := by
    change q x ∈ B.image q ↔ x ∈ B
    constructor
    · intro hx
      obtain ⟨y, hy, heq⟩ := mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := (QuotientAddGroup.mk'_eq_mk' H).mp heq
      simpa [add_comm y z] using ((hH hz) y).mpr hy
    · intro hx
      exact mem_image.mpr ⟨x, hx, rfl⟩
  have hscale (S : Finset G) (hS : H ≤ stabilizer S) :
      S.card = Nat.card H * (S.image q).card := by
    have hsat : (S : Set G) + (H : Set G) = (S : Set G) := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx
        simpa [add_comm y z] using ((hS hz) y).mpr hy
      · intro hx
        exact Set.mem_add.mpr ⟨x, hx, 0, H.zero_mem, add_zero x⟩
    have hc := AddSubgroup.card_add_eq_card_addSubgroup_add_card_quotient H (S : Set G)
    rw [hsat] at hc
    change Nat.card (S : Set G) = Nat.card H * Nat.card (q '' (S : Set G)) at hc
    rw [← show (S.image q : Set (G ⧸ H)) = q '' (S : Set G) from coe_image] at hc
    change Nat.card S = Nat.card H * Nat.card (S.image q) at hc
    rwa [Nat.card_eq_finsetCard, Nat.card_eq_finsetCard] at hc
  refine ⟨hscale B hH, ?_⟩
  let E := B.filter (fun x => a + x ∉ B)
  have hE : H ≤ stabilizer E := by
    intro z hz x
    have h : ∀ y, z + y ∈ B ↔ y ∈ B := hH hz
    simp only [E, mem_filter, add_left_comm a z x, h]
  have hImage : E.image q = Q.filter (fun x => q a + x ∉ Q) := by
    ext x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective (s := H) x
    change q y ∈ E.image q ↔ q y ∈ Q.filter (fun x => q a + x ∉ Q)
    simp only [mem_filter, ← map_add, hq]
    constructor
    · intro hy
      obtain ⟨z, hz, heq⟩ := mem_image.mp hy
      obtain ⟨w, hw, rfl⟩ := (QuotientAddGroup.mk'_eq_mk' H).mp heq
      have hzw : z + w ∈ E := by simpa only [add_comm z w] using ((hE hw) z).mpr hz
      exact mem_filter.mp hzw
    · intro hy
      exact mem_image.mpr ⟨y, mem_filter.mpr hy, rfl⟩
  change B.card - shiftCount B a = Nat.card H * (Q.card - shiftCount Q (q a))
  rw [Rounding.loss_eq_card_filter, Rounding.loss_eq_card_filter, ← hImage]
  exact hscale E hE

private theorem sum_ge_outside_with_baseline (A B : Finset G) (H : AddSubgroup G) (m b : ℕ)
    (hb : ∀ a ∈ A, a ≠ 0 → b ≤ loss B a)
    (hm : ∀ a ∈ A, a ∉ H → m + b ≤ loss B a) :
    m * (A.card - Nat.card H) + b * (A.card - 1) ≤ ∑ a ∈ A, loss B a := by
  classical
  have hbot : Nat.card (⊥ : AddSubgroup G) = 1 := AddSubgroup.card_eq_one.mpr rfl
  have hnz := outside_card A (⊥ : AddSubgroup G)
  rw [hbot] at hnz
  simp only [AddSubgroup.mem_bot] at hnz
  have hp (a : G) (ha : a ∈ A) :
      (if a ∉ H then m else 0) + (if a ≠ 0 then b else 0) ≤ loss B a := by
    by_cases h : a ∈ H
    · by_cases hz : a = 0
      · simp [hz]
      · simpa [h, hz] using hb a ha hz
    · have hz : a ≠ 0 := fun he => h (he ▸ H.zero_mem)
      simpa [h, hz] using hm a ha h
  have hsum := sum_le_sum hp
  rw [sum_add_distrib, ← sum_filter, ← sum_filter] at hsum
  simp only [sum_const, nsmul_eq_mul] at hsum
  rw [Nat.mul_comm _ m, Nat.mul_comm _ b] at hsum
  exact (Nat.add_le_add (Nat.mul_le_mul_left m (outside_card A H))
    (Nat.mul_le_mul_left b hnz)).trans hsum

end Group

private abbrev Ambient (n : ℕ) := Fin n → ZMod 3

private theorem three_smul {n : ℕ} (a : Ambient n) : 3 • a = 0 := by
  ext i
  change 3 • a i = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem stabilizer_orders {n : ℕ} (B : Finset (Ambient n))
    (hr : B.card % 81 = 27 ∨ B.card % 81 = 54) :
    Nat.card (stabilizer B) = 1 ∨ Nat.card (stabilizer B) = 3 ∨
      Nat.card (stabilizer B) = 9 ∨ Nat.card (stabilizer B) = 27 := by
  have hd := (stabilizer B).card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α := Ambient n), Fintype.card_fun, Fintype.card_fin, ZMod.card] at hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd
  have hsmall : k < 4 := by
    by_contra! hlarge
    have h81 : 81 ∣ Nat.card (stabilizer B) := by
      rw [hk]
      exact pow_dvd_pow 3 hlarge
    have hcard := Rounding.card_dvd_of_stabilized (stabilizer B) B (fun _ hh => hh)
    have hz := Nat.mod_eq_zero_of_dvd (h81.trans hcard)
    omega
  interval_cases k <;> simp_all

private theorem loss_sum_29 {n : ℕ} (A B : Finset (Ambient n)) (hs : A.card = 29)
    (hr : B.card % 81 = 27 ∨ B.card % 81 = 54) :
    54 ≤ ∑ a ∈ A, loss B a := by
  have h3 : 3 ∣ B.card := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  rcases stabilizer_orders B hr with h | h | h | h
  · have hb := sum_ge_outside A B (stabilizer B) 2 fun a _ ha =>
      no_loss_one B a (three_smul a) h3
        (Nat.pos_of_ne_zero fun hz => ha ((Rounding.loss_eq_zero_iff_stabilizes B a).mp hz))
    omega
  all_goals
    have hb := sum_ge_outside A B (stabilizer B) (Nat.card (stabilizer B))
      (fun a _ => loss_ge_stabilizer_card B a)
    rw [h, hs] at hb
    omega

private theorem loss_sum_30 {n : ℕ} (A B : Finset (Ambient n)) (hs : A.card = 30)
    (hr : B.card % 81 = 27 ∨ B.card % 81 = 54) :
    81 ≤ ∑ a ∈ A, loss B a := by
  have h3 : 3 ∣ B.card := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  rcases stabilizer_orders B hr with h | h | h | h
  · have hbot := AddSubgroup.card_eq_one.mp h
    have hbase (a : Ambient n) (ha : a ≠ 0) : 2 ≤ loss B a := by
      have hpos : 0 < loss B a := by
        apply Nat.pos_of_ne_zero
        intro hz
        apply ha
        exact AddSubgroup.mem_bot.mp (hbot ▸ (Rounding.loss_eq_zero_iff_stabilizes B a).mp hz)
      exact no_loss_one B a (three_smul a) h3 hpos
    by_cases htwo : ∃ u, loss B u = 2
    · obtain ⟨u, hu⟩ := htwo
      have hune : u ≠ 0 := by
        rintro rfl
        simp [loss, shiftCount] at hu
      obtain ⟨C, huC, hdist⟩ := majority_round B u (three_smul u)
      rw [hu] at hdist
      have hline := three_dvd_card_of_stable C u (three_smul u) hune huC
      have hcard : C.card = B.card := by
        have h₁ := card_sdiff_add_card_inter B C
        have h₂ := card_sdiff_add_card_inter C B
        rw [inter_comm C B] at h₂
        have hedits := card_symmDiff_eq_edits B C
        have hone : (B \ C).card = 1 ∧ (C \ B).card = 1 := by omega
        omega
      have hrC : C.card % 81 = 27 ∨ C.card % 81 = 54 := hcard.symm ▸ hr
      have houtside (a : Ambient n) (ha : a ∉ stabilizer C) :
          Nat.card (stabilizer C) ≤ loss B a + 2 := by
        by_contra! h
        have hsmall : B.card - shiftCount B a + (B ∆ C).card < Nat.card (stabilizer C) := by
          rw [hdist]
          exact h
        exact ha ((Rounding.loss_eq_zero_iff_stabilizes C a).mp
          (Rounding.loss_eq_zero_of_loss_add_card_symmDiff_lt
            (stabilizer C) B C a (fun _ hh => hh) hsmall))
      rcases stabilizer_orders C hrC with hC | hC | hC | hC
      · exact (hune (AddSubgroup.mem_bot.mp (AddSubgroup.card_eq_one.mp hC ▸ huC))).elim
      · have hout (a : Ambient n) (ha : a ∉ stabilizer C) : 4 ≤ loss B a := by
          classical
          let H := stabilizer C
          let _ : DecidableEq (Ambient n ⧸ H) := Classical.decEq _
          let q := QuotientAddGroup.mk' H
          let Q := C.image q
          let _ : Fintype (Ambient n ⧸ H) := Fintype.ofFinite _
          obtain ⟨hc, hl⟩ := quotient_scaling C H le_rfl a
          change C.card = Nat.card H * Q.card at hc
          change loss C a = Nat.card H * loss Q (q a) at hl
          have hH : Nat.card H = 3 := hC
          rw [hH] at hc hl
          have h9 : C.card % 9 = 0 := by omega
          have hd : 3 ∣ Q.card := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
          have hq : 3 • q a = 0 := by rw [← map_nsmul, three_smul, map_zero]
          have hp := loss_ge_stabilizer_card C a ha
          rw [hC, hl] at hp
          have hpos : 0 < loss Q (q a) := by omega
          have hh := no_loss_one Q (q a) hq hd hpos
          have he : loss C a ≤ loss B a + 2 := by
            simpa only [loss, symmDiff_comm C B, hdist] using
              Rounding.loss_le_loss_add_card_symmDiff C B a
          omega
        have ht := sum_ge_outside A B (stabilizer C) 4 (fun a _ => hout a)
        omega
      · have ht := sum_ge_outside A B (stabilizer C) 7 (fun a _ ha => by
          have he := houtside a ha
          omega)
        omega
      · have ht := sum_ge_outside_with_baseline A B (stabilizer C) 23 2
          (fun a _ => hbase a) (fun a _ ha => by
            have he := houtside a ha
            omega)
        omega
    · have ht := sum_ge_outside A B (stabilizer B) 3 (fun a _ ha => by
        have hne : a ≠ 0 := fun he => ha (he ▸ (stabilizer B).zero_mem)
        have hlow := hbase a hne
        have hh : loss B a ≠ 2 := fun he => htwo ⟨a, he⟩
        omega)
      omega
  all_goals
    have hb := sum_ge_outside A B (stabilizer B) (Nat.card (stabilizer B))
      (fun a _ => loss_ge_stabilizer_card B a)
    rw [h, hs] at hb
    omega

/-- The distance-27 upper bound for shifts of size 29 or 30. -/
private theorem upper {n : ℕ} (A B : Finset (Fin n → ZMod 3))
    (hs : A.card = 29 ∨ A.card = 30) (hq : min (B.card % 81) (81 - B.card % 81) = 27) :
    shiftTripleCount A B ≤ A.card * B.card - 27 * (A.card - 27) := by
  have hr : B.card % 81 = 27 ∨ B.card % 81 = 54 := by omega
  have h : 27 * (A.card - 27) ≤ ∑ a ∈ A, loss B a := by
    rcases hs with hs | hs
    · rw [hs]
      exact loss_sum_29 A B hs hr
    · rw [hs]
      exact loss_sum_30 A B hs hr
  rw [Twenty.sum_losses_eq] at h
  omega

/-- The construction attains the distance-27 upper bound. -/
theorem greatest_ordered_triple_count {n s t : ℕ}
    (hs : s = 29 ∨ s = 30) (ht : t < 3 ^ n) (hq : min (t % 81) (81 - t % 81) = 27) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - 27 * (s - 27)) := by
  have hn : 4 ≤ n := by
    have hr : 27 ≤ t % 81 := by
      rw [← hq]
      exact min_le_left _ _
    have h27 := hr.trans (Nat.mod_le t 81)
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) (show n ≤ 3 by omega)
    omega
  constructor
  · exact LowResidues.Endpoint.attainment hn (by omega) (by omega) ht le_rfl hq.symm
  · rintro k ⟨A, B, rfl, rfl, rfl⟩
    exact upper A B hs hq

/-- Problem 7.1 in its signed form at distance 27 for shift counts 29 and 30. -/
theorem problem_7_1 {n s t : ℕ}
    (hs : s = 29 ∨ s = 30) (ht : t < 3 ^ n) (hq : min (t % 81) (81 - t % 81) = 27) :
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81))) := by
  intro r
  have hmax := greatest_ordered_triple_count hs ht hq
  rw [LowResidues.Endpoint.publishedInteger_eq_cast_of_le_twentyseven
    (by omega) (rfl : t % 81 = r) hq.symm le_rfl]
  constructor
  · obtain ⟨A, B, hA, hB, hcount⟩ := hmax.1
    exact ⟨A, B, hA, hB, congrArg (fun k : ℕ => (k : ℤ)) hcount⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    exact_mod_cast hmax.2 ⟨A, B, hA, hB, rfl⟩

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.DistanceTwentySeven
