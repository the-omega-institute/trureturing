/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SevenPointClosure
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/SevenPointClosure
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Six four-point traces on seven points force a seventh. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.QuotientColumns

/-! Seven-point closure from Research 23, comment 7887461862. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

variable {W : Type*} [DecidableEq W]

private theorem count_hits (R : Finset (Finset W)) (D : Finset W) :
    (∑ B ∈ R, (D ∩ B).card) = ∑ x ∈ D, (R.filter fun B => x ∈ B).card := by
  calc
    _ = ∑ B ∈ R, ∑ x ∈ D, if x ∈ B then 1 else (0 : ℕ) := by
      apply sum_congr rfl
      intro B _
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      congr 1
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]

private theorem hit_moments (P : Finset W) (R : Finset (Finset W))
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (D : Finset W) (dp : D ⊆ P) (nd : D.card = 7) :
    (∑ B ∈ R, (D ∩ B).card) = 77 ∧
    (∑ B ∈ R, (D ∩ B).card * (D ∩ B).card) = 161 := by
  obtain ⟨col,both⟩ := quotient_columns P R np nr sub size pair
  constructor
  · rw [count_hits,sum_congr rfl (g := fun _ => 11) (fun x hx => col x (dp hx)),
      sum_const,smul_eq_mul,nd]
  have one (x : W) (hx : x ∈ D) :
      (∑ B ∈ R.filter (fun B => x ∈ B), (D ∩ B).card) = 23 := by
    rw [count_hits,← add_sum_erase D _ hx]
    simp only [filter_filter, and_self, col x (dp hx)]
    rw [sum_congr rfl (g := fun _ => 2) (fun y hy =>
      both x (dp hx) y (dp (mem_of_mem_erase hy)) (mem_erase.mp hy).1),
      sum_const,smul_eq_mul,card_erase_of_mem hx,nd]
  calc
    _ = ∑ B ∈ R, ∑ x ∈ D, if x ∈ B then (D ∩ B).card else 0 := by
      apply sum_congr rfl
      intro B _
      have e : D.filter (fun x => x ∈ B) = D ∩ B := by ext x; simp
      rw [← sum_filter,sum_const,smul_eq_mul,e]
    _ = ∑ _x ∈ D, (23 : ℕ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter,one x hx]
    _ = 161 := by rw [sum_const,smul_eq_mul,nd]

private theorem outside_once {P D : Finset W} {H : Finset (Finset W)}
    (sub : ∀ A ∈ H, A ⊆ P) (size : ∀ A ∈ H, A.card = 11)
    (pair : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card = 2)
    (dp : D ⊆ P) (nd : D.card = 7) (nh : H.card = 6)
    (hit : ∀ A ∈ H, (D ∩ A).card = 4) :
    ∀ x ∈ P, x ∉ D → (H.filter fun A => x ∈ A).card ≤ 1 := by
  let r := fun x : W => (H.filter fun A => x ∈ A).card
  obtain ⟨a,b⟩ := row_moments P H sub size pair
  rw [nh] at a b
  change (∑ x ∈ P, r x) = _ at a
  change (∑ x ∈ P, r x * r x) = _ at b
  have c : ∑ x ∈ D, r x = 24 := by
    unfold r
    rw [← count_hits,sum_congr rfl hit,sum_const,smul_eq_mul,nh]
  let f := fun x => r x + if x ∈ D then 6 * r x else 0
  let g := fun x => r x * r x + if x ∈ D then 12 else 0
  have bound (x : W) : r x < 7 := Nat.lt_succ_of_le ((card_filter_le _ _).trans nh.le)
  have le : ∀ x ∈ P, f x ≤ g x := by
    intro x _
    unfold f g
    split
    · exact (show ∀ i : Fin 7, i.val + 6*i.val ≤ i.val*i.val + 12 by decide) ⟨r x,bound x⟩
    · exact (show ∀ i : Fin 7, i.val + 0 ≤ i.val*i.val + 0 by decide) ⟨r x,bound x⟩
  have eq : (∑ x ∈ P, f x) = ∑ x ∈ P, g x := by
    have e : P.filter (fun x => x ∈ D) = D := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun h => dp h)
    unfold f g
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,e,← mul_sum,
      a,b,c,sum_const,smul_eq_mul,nd]
    decide
  intro x hx dx
  have h := (sum_eq_sum_iff_of_le le).mp eq x hx
  simp only [f,g,ite_eq_right dx,add_zero] at h
  exact (show ∀ i : Fin 7, i.val = i.val*i.val → i.val ≤ 1 by decide) ⟨r x,bound x⟩ h

private theorem concentrated {L : Finset (Finset W)} (t : Finset W → ℕ)
    (nl : L.card = 50) (a : ∑ B ∈ L, t B = 53) (b : ∑ B ∈ L, t B * t B = 65)
    (pos : ∀ B ∈ L, 1 ≤ t B) :
    ∃ X ∈ L, t X = 4 ∧ ∀ Y ∈ L, Y ≠ X → t Y = 1 := by
  have lower (X) (h : X ∈ L) : (L.erase X).card ≤ ∑ Y ∈ L.erase X, t Y := by
    simpa using (sum_le_sum (s := L.erase X) (f := fun _ => (1 : ℕ)) (g := t)
      (fun Y hy => pos Y (mem_of_mem_erase hy)))
  have pick : ∃ X ∈ L, t X = 4 := by
    by_contra! bad
    have le : ∀ X ∈ L, t X * t X + 3 ≤ 4 * t X := by
      intro X hx
      have h := lower X hx
      rw [card_erase_of_mem hx,nl] at h
      have s := a
      rw [← add_sum_erase L t hx] at s
      have p := pos X hx
      have ne := bad X hx
      exact (show ∀ i : Fin 4, 1 ≤ i.val → i.val*i.val + 3 ≤ 4*i.val by decide)
        ⟨t X,by omega⟩ p
    have e := sum_le_sum le
    rw [sum_add_distrib,b,sum_const,smul_eq_mul,nl,← mul_sum,a] at e
    omega
  obtain ⟨X,hx,e⟩ := pick
  rw [← add_sum_erase L t hx,e] at a
  have eq : (∑ _Y ∈ L.erase X, (1 : ℕ)) = ∑ Y ∈ L.erase X, t Y := by
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,nl]
    omega
  have le : ∀ Y ∈ L.erase X, 1 ≤ t Y := fun Y h => pos Y (mem_of_mem_erase h)
  exact ⟨X,hx,e,fun Y hy ne => ((sum_eq_sum_iff_of_le le).mp eq Y (mem_erase.mpr ⟨ne,hy⟩)).symm⟩

theorem seven_point_closure (P : Finset W) (R : Finset (Finset W))
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (D : Finset W) (dp : D ⊆ P) (nd : D.card = 7)
    (H : Finset (Finset W)) (hr : H ⊆ R) (hit : ∀ A ∈ H, (D ∩ A).card = 4)
    (nh : H.card = 6) :
    ∃ X ∈ R \ H, (D ∩ X).card = 4 ∧ ∀ Y ∈ R \ H, Y ≠ X → (D ∩ Y).card = 1 := by
  have cap := outside_once (fun A h => sub A (hr h)) (fun A h => size A (hr h))
    (fun A h B k => pair A (hr h) B (hr k)) dp nd nh hit
  obtain ⟨s,q⟩ := hit_moments P R np nr sub size pair D dp nd
  let t := fun B => (D ∩ B).card
  have a : ∑ A ∈ H, t A = 24 := by rw [sum_congr rfl hit,sum_const,smul_eq_mul,nh]
  have b : ∑ A ∈ H, t A * t A = 96 := by
    rw [sum_congr rfl (g := fun _ => 4 * 4) (fun A h => by unfold t; rw [hit A h]),
      sum_const,smul_eq_mul,nh]
  apply concentrated t (by rw [card_sdiff_of_subset hr,nr,nh])
  · have e := sum_sdiff hr (f := t)
    rw [a,s] at e
    omega
  · have e := sum_sdiff hr (f := fun B => t B * t B)
    rw [b,q] at e
    omega
  intro B hb
  obtain ⟨br,bh⟩ := mem_sdiff.mp hb
  by_contra! bad
  have le : (∑ x ∈ B, (H.filter fun A => x ∈ A).card) ≤ ∑ _x ∈ B, (1 : ℕ) := by
    apply sum_le_sum
    intro x hx
    apply cap x (sub B br hx)
    intro d
    exact (Nat.not_lt_of_ge (show 1 ≤ t B from card_pos.mpr
      ⟨x,mem_inter.mpr ⟨d,hx⟩⟩)) bad
  rw [← count_hits,sum_congr rfl (g := fun _ => 2)
    (fun A h => pair B br A (hr h) (fun e => bh (e.symm ▸ h))),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,nh,size B br] at le
  omega

end CPECCBridge.Biplane
