/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ReplicationTen
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/ReplicationTen
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A second moment bound supplies replication-ten points for extensions. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.FreeInvolutionExtension

/-! Counting replication-ten points in the involution argument of Research 23. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem replication_ten_count (hv : Fintype.card V = 112)
    (C : Finset (Finset V)) (hk : ∀ B ∈ C, B.card = 11)
    (hl : ∀ ⦃A B : Finset V⦄, A ∈ C → B ∈ C → A ≠ B → (A ∩ B).card ≤ 1)
    (partner : ∀ B ∈ C, ∃ A ∈ C, Disjoint B A)
    (lo : 100 ≤ C.card) (hi : C.card ≤ 111) :
    (C.card - 99) * (112 - C.card) ≤
      (univ.filter fun x : V => (C.filter fun B => x ∈ B).card = 10).card := by
  classical
  let r := fun x : V => (C.filter fun B => x ∈ B).card
  have count (U : Finset V) : ∑ x ∈ U, r x = ∑ B ∈ C, (B ∩ U).card := by
    calc
      _ = ∑ x ∈ U, ∑ B ∈ C, if x ∈ B then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro B _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1
        ext x
        simp [and_comm]
  have total : ∑ x, r x = C.card * 11 := by
    rw [count, sum_congr rfl (g := fun _ => 11) (fun B h => by simp [hk B h]),
      sum_const, smul_eq_mul]
  have cap (B : Finset V) (hb : B ∈ C) : ∑ x ∈ B, r x ≤ C.card + 9 := by
    obtain ⟨A, ha, dis⟩ := partner B hb
    have ab : A ≠ B := by
      rintro rfl
      simp at dis
      have := hk A ha
      simp [dis] at this
    have ac := mem_erase.mpr ⟨ab, ha⟩
    have bd : ∑ D ∈ (C.erase B).erase A, (D ∩ B).card ≤
        ((C.erase B).erase A).card := by
      calc
        _ ≤ ∑ _D ∈ (C.erase B).erase A, 1 := sum_le_sum fun D h =>
          hl (mem_of_mem_erase (mem_of_mem_erase h)) hb (mem_erase.mp (mem_of_mem_erase h)).1
        _ = _ := by simp
    rw [count, ← sum_erase_add _ _ hb, ← sum_erase_add _ _ ac,
      disjoint_iff_inter_eq_empty.mp dis.symm, inter_self, hk B hb, card_empty]
    rw [card_erase_of_mem ac, card_erase_of_mem hb] at bd
    omega
  have upper : ∑ x, r x * r x ≤ C.card * (C.card + 9) := by
    calc
      _ = ∑ x, ∑ B ∈ C, if x ∈ B then r x else 0 := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter, sum_const, smul_eq_mul]
      _ = ∑ B ∈ C, ∑ x ∈ B, r x := by
        rw [sum_comm]
        apply sum_congr rfl
        intro B _
        rw [← sum_filter]
        simp
      _ ≤ ∑ _B ∈ C, (C.card + 9) := sum_le_sum cap
      _ = _ := by rw [sum_const, smul_eq_mul]
  have lower : ∑ x, 20 * r x ≤ ∑ x, (r x * r x + 99 + if r x = 10 then 1 else 0) := by
    apply sum_le_sum
    intro x _
    split
    · next h => rw [h]
    · next h =>
        rcases lt_or_gt_of_ne h with h | h
        · nlinarith [Nat.sub_add_cancel (show r x ≤ 9 by omega),
            Nat.zero_le ((9 - r x) * (9 - r x))]
        · nlinarith
  rw [← mul_sum, total, sum_add_distrib, sum_add_distrib, ← sum_filter,
    sum_const, sum_const, card_univ, hv, smul_eq_mul, smul_eq_mul, mul_one] at lower
  have eq : (C.card - 99) * (112 - C.card) + C.card * (C.card + 9) + 112 * 99 =
      20 * (C.card * 11) := by
    have p := Nat.sub_add_cancel (show 99 ≤ C.card by omega)
    have q := Nat.sub_add_cancel (show C.card ≤ 112 by omega)
    nlinarith only [congrArg (fun t => t * (112 - C.card)) p,
      congrArg (fun t => C.card * t) q, q]
  change _ ≤ (univ.filter fun x => r x = 10).card
  omega

theorem free_involution_pair (hv : Fintype.card V = 112)
    (C : Finset (Finset V)) (hk : ∀ B ∈ C, B.card = 11)
    (hl : ∀ ⦃A B : Finset V⦄, A ∈ C → B ∈ C → A ≠ B → (A ∩ B).card ≤ 1)
    (many : 104 ≤ C.card) (hi : C.card ≤ 111)
    (f : V → V) (inv : Function.Involutive f)
    (free : ∀ x, f x ≠ x) (act : ∀ B ∈ C, B.image f ∈ C) :
    ∃ B : Finset V, B.card = 11 ∧ (B.image f).card = 11 ∧ Disjoint B (B.image f) ∧
      ∀ A ∈ C, (A ∩ B).card ≤ 1 ∧ (A ∩ B.image f).card ≤ 1 := by
  classical
  have partner (B : Finset V) (hb : B ∈ C) : ∃ A ∈ C, Disjoint B A := by
    have ne : B ≠ B.image f := by
      intro e
      let g := Fintype.equivFin V
      let p := fun x => g x < g (f x)
      have map (x : V) (hx : x ∈ B) : f x ∈ B := e.symm ▸ mem_image_of_mem f hx
      have flip (x : V) : p (f x) ↔ ¬ p x := by
        have h : g x ≠ g (f x) := fun a => free x (g.injective a.symm)
        unfold p
        rw [inv, not_lt]
        exact lt_iff_le_and_ne.trans (and_iff_left (Ne.symm h))
      have same : (B.filter p).card = (B.filter fun x => ¬ p x).card := by
        apply card_bij (fun x _ => f x)
        · intro x hx
          obtain ⟨xb, px⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨map x xb, fun h => (flip x).mp h px⟩
        · exact fun _ _ _ _ h => inv.injective h
        · intro x hx
          obtain ⟨xb, px⟩ := mem_filter.mp hx
          exact ⟨f x, mem_filter.mpr ⟨map x xb, (flip x).mpr px⟩, inv x⟩
      have := card_filter_add_card_filter_not (s := B) p
      have := hk B hb
      omega
    refine ⟨B.image f, act B hb, disjoint_left.mpr ?_⟩
    intro x xb xf
    obtain ⟨y, yb, rfl⟩ := mem_image.mp xf
    exact free y (card_le_one.mp (hl hb (act B hb) ne) (f y)
      (mem_inter.mpr ⟨xb, mem_image_of_mem f yb⟩) y
      (mem_inter.mpr ⟨yb, mem_image.mpr ⟨f y, xb, inv y⟩⟩))
  have bound := replication_ten_count hv C hk hl partner (by omega) hi
  obtain ⟨z, hz⟩ := card_pos.mp (lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) bound)
  exact free_involution_extension hv C hk hl many f inv free act z (mem_filter.mp hz).2

end CPECCBridge
