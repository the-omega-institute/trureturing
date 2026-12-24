/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionQuotient
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionQuotient
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Free involutions project full packings to 56 rows with pairwise overlap two. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.InvolutionCompletion
import Mathlib.Tactic.Linarith

/-! Orbit projection and the row count from Research 23, comment 7774519903. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V : Type*} [DecidableEq V]

theorem quotient_intersections (P : Finset V) (C : Finset (Finset V))
    (np : P.card = 56) (nc : C.card = 56)
    (sub : ∀ A ∈ C, A ⊆ P) (size : ∀ A ∈ C, A.card = 11)
    (cap : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).card ≤ 2) :
    ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).card = 2 := by
  classical
  let r := fun x : V => (C.filter fun A => x ∈ A).card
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
  have total : ∑ x ∈ P, r x = 616 := by
    rw [count, sum_congr rfl (g := fun _ => 11) (fun B h => by
      rw [inter_eq_left.mpr (sub B h), size B h]), sum_const, smul_eq_mul, nc]
  have lower : 6776 ≤ ∑ x ∈ P, r x * r x := by
    have h : ∑ x ∈ P, 22 * r x ≤ ∑ x ∈ P, (r x * r x + 121) := by
      apply sum_le_sum
      intro x _
      rcases le_total (r x) 11 with e | e <;> nlinarith
    rw [← mul_sum, total, sum_add_distrib, sum_const, smul_eq_mul, np] at h
    omega
  have iden : ∑ x ∈ P, r x * r x = ∑ A ∈ C, ∑ B ∈ C, (B ∩ A).card := by
    calc
      _ = ∑ x ∈ P, ∑ A ∈ C, if x ∈ A then r x else 0 := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter, sum_const, smul_eq_mul]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro A ha
        rw [← sum_filter, ← count]
        have eq : P.filter (fun x => x ∈ A) = A := by
          ext x
          exact mem_filter.trans (and_iff_right_of_imp (fun h => sub A ha h))
        rw [eq]
  let w := fun A B : Finset V => if B = A then 11 else (2 : ℕ)
  have le (A : Finset V) (ha : A ∈ C) (B : Finset V) (hb : B ∈ C) :
      (B ∩ A).card ≤ w A B := by
    by_cases h : B = A
    · simp [h, w, size A ha]
    · simpa [w, h] using cap B hb A ha h
  have row (A : Finset V) (ha : A ∈ C) : ∑ B ∈ C, w A B = 121 := by
    rw [← add_sum_erase C _ ha]
    have e : ∑ B ∈ C.erase A, w A B = ∑ _B ∈ C.erase A, 2 := by
      apply sum_congr rfl
      intro B hb
      simp [w, (mem_erase.mp hb).1]
    rw [e, sum_const, smul_eq_mul, card_erase_of_mem ha, nc]
    simp [w]
  rw [iden] at lower
  have ub (A : Finset V) (ha : A ∈ C) : ∑ B ∈ C, (B ∩ A).card ≤ 121 :=
    (sum_le_sum (le A ha)).trans_eq (row A ha)
  have eq : (∑ A ∈ C, ∑ B ∈ C, (B ∩ A).card) = ∑ _A ∈ C, 121 := by
    apply le_antisymm (sum_le_sum ub)
    simpa [nc] using lower
  intro B hb A ha ne
  have a := (sum_eq_sum_iff_of_le ub).mp eq A ha
  have b := (sum_eq_sum_iff_of_le (le A ha)).mp (a.trans (row A ha).symm) B hb
  simpa [w, ne] using b

private theorem half_image {U W : Type*} [DecidableEq W] (S : Finset U)
    (h : S.card = 112) (q : U → W) (g : U → U)
    (mate : ∀ x ∈ S, g x ∈ S) (free : ∀ x ∈ S, x ≠ g x)
    (fiber : ∀ x ∈ S, ∀ y ∈ S, q y = q x ↔ y = x ∨ y = g x) :
    (S.image q).card = 56 := by
  classical
  have e : S.card = ∑ _z ∈ S.image q, 2 := by
    rw [card_eq_sum_card_image q S]
    apply sum_congr rfl
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have eq : S.filter (fun y => q y = q x) = {x, g x} := by
      ext y
      simp only [mem_filter, mem_insert, mem_singleton]
      refine ⟨fun a => (fiber x hx y a.1).mp a.2, fun a => ?_⟩
      have hy : y ∈ S := by rcases a with rfl | rfl <;> first | exact hx | exact mate x hx
      exact ⟨hy, (fiber x hx y hy).mpr a⟩
    simp [eq, free x hx]
  rw [sum_const, smul_eq_mul] at e
  omega

variable [Fintype V]

theorem involution_quotient (hv : Fintype.card V = 112)
    (C : Finset (Finset V)) (nc : C.card = 112) (hk : ∀ B ∈ C, B.card = 11)
    (hl : ∀ ⦃A B : Finset V⦄, A ∈ C → B ∈ C → A ≠ B → (A ∩ B).card ≤ 1)
    (f : V → V) (inv : Function.Involutive f)
    (free : ∀ x, f x ≠ x) (act : ∀ B ∈ C, B.image f ∈ C) :
    let q := fun x => ({x, f x} : Finset V)
    let P := univ.image q
    let R := C.image (fun A => A.image q)
    P.card = 56 ∧ R.card = 56 ∧ (∀ A ∈ R, A ⊆ P) ∧
      (∀ A ∈ R, A.card = 11) ∧ (∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2) := by
  classical
  intro q P R
  have flip (x : V) : q (f x) = q x := by simp [q, inv x, pair_comm]
  have same (x y : V) : q y = q x ↔ y = x ∨ y = f x := by
    constructor
    · intro h
      have a : y ∈ q x := h ▸ (show y ∈ q y by simp [q])
      simpa [q] using a
    · rintro (rfl | rfl)
      · rfl
      · exact flip x
  have np : P.card = 56 := half_image univ (by simpa using hv) q f
    (fun _ _ => mem_univ _) (fun x _ => (free x).symm) (fun x _ y _ => same x y)
  have ne (B : Finset V) (hb : B ∈ C) : B ≠ B.image f := by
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
  have weight (B : Finset V) (hb : B ∈ C) : (B.image q).card = 11 := by
    rw [← hk B hb]
    apply card_image_of_injOn
    intro x hx y hy h
    rcases (same y x).mp h with eq | eq
    · exact eq
    · subst x
      exact card_le_one.mp (hl hb (act B hb) (ne B hb)) (f y)
        (mem_inter.mpr ⟨hx, mem_image_of_mem f hy⟩) y
        (mem_inter.mpr ⟨hy, mem_image.mpr ⟨f y, hx, inv y⟩⟩)
  have bound (A : Finset V) (ha : A ∈ C) (B : Finset V) (hb : B ∈ C)
      (ab : A ≠ B) (af : A ≠ B.image f) : (A.image q ∩ B.image q).card ≤ 2 := by
    have sub : A.image q ∩ B.image q ⊆ ((A ∩ B) ∪ (A ∩ B.image f)).image q := by
      intro z hz
      obtain ⟨u,v⟩ := mem_inter.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp u
      obtain ⟨y,hy,e⟩ := mem_image.mp v
      refine mem_image.mpr ⟨x, mem_union.mpr ?_, rfl⟩
      rcases (same y x).mp e.symm with rfl | h
      · exact .inl (mem_inter.mpr ⟨hx, hy⟩)
      · exact .inr (mem_inter.mpr ⟨hx, mem_image.mpr ⟨y, hy, h.symm⟩⟩)
    exact (card_le_card sub).trans (card_image_le.trans
      ((card_union_le _ _).trans (Nat.add_le_add (hl ha hb ab) (hl ha (act B hb) af))))
  have mate (A : Finset V) : (A.image f).image q = A.image q := by
    rw [image_image, show q ∘ f = q from funext flip]
  have nr : R.card = 56 := by
    apply half_image C nc (fun A => A.image q) (fun A => A.image f) act ne
    intro B hb A ha
    constructor
    · intro h
      by_contra! bad
      have a := bound A ha B hb bad.1 bad.2
      rw [h, inter_self, weight B hb] at a
      omega
    · rintro (rfl | rfl)
      · rfl
      · exact mate B
  have sub : ∀ A ∈ R, A ⊆ P := by
    intro A ha
    obtain ⟨B, _, rfl⟩ := mem_image.mp ha
    exact image_mono q (subset_univ B)
  have size : ∀ A ∈ R, A.card = 11 := by
    intro A ha
    obtain ⟨B, hb, rfl⟩ := mem_image.mp ha
    exact weight B hb
  refine ⟨np, nr, sub, size, quotient_intersections P R np nr sub size ?_⟩
  intro U hu W hw diff
  obtain ⟨A, ha, rfl⟩ := mem_image.mp hu
  obtain ⟨B, hb, rfl⟩ := mem_image.mp hw
  exact bound A ha B hb (fun e => diff (congrArg (fun X : Finset V => X.image q) e))
    (fun e => diff ((congrArg (fun X : Finset V => X.image q) e).trans (mate B)))

end CPECCBridge
