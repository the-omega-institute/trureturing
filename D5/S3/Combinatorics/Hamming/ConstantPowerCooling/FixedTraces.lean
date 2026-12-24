/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FixedTraces
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/FixedTraces
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A nonempty proper fixed trace has seven objects on either side. -/

import Mathlib.GroupTheory.PGroup

/-! The fixed substructure of a seven-group before choosing cyclic coordinates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane.FixedTraces

open Finset
open scoped Classical

noncomputable section

variable {G P B : Type} [Group G] [Fintype P] [Fintype B]
  [MulAction G P] [MulAction G B]

def fixed (G X : Type) [Group G] [Fintype X] [MulAction G X] : Finset X :=
  univ.filter fun x => ∀ g : G, g • x = x

def pencil (R : P → B → Prop) (x : P) := univ.filter (R x)

def regular (R : P → B → Prop) : Prop :=
  (∀ x, (pencil R x).card = 11) ∧
  ∀ x y, x ≠ y → (pencil R x ∩ pencil R y).card = 2

def trace (R : P → B → Prop) (X : Finset P) (Y : Finset B) : Prop :=
  (∀ x ∈ X, (pencil R x ∩ Y).card = 4) ∧
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (pencil R x ∩ pencil R y ∩ Y).card = 2

private theorem count (p : IsPGroup 7 G) (s : Finset P)
    (hs : ∀ g : G, ∀ x ∈ s, g • x ∈ s) :
    s.card ≡ (s ∩ fixed G P).card [MOD 7] := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  letI : MulAction G ↥s := {
    smul := fun g x => ⟨g • x.val,hs g x.val x.property⟩
    one_smul := fun x => Subtype.ext (one_smul G x.val)
    mul_smul := fun g h x => Subtype.ext (mul_smul g h x.val) }
  let e : MulAction.fixedPoints G ↥s ≃ ↥(s ∩ fixed G P) := {
    toFun := fun x => ⟨x.val.val,mem_inter.mpr ⟨x.val.property,mem_filter.mpr
      ⟨mem_univ _,fun g => congrArg Subtype.val (x.property g)⟩⟩⟩
    invFun := fun x => ⟨⟨x.val,(mem_inter.mp x.property).1⟩,
      fun g => Subtype.ext ((mem_filter.mp (mem_inter.mp x.property).2).2 g)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h := p.card_modEq_card_fixedPoints ↥s
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_coe,Fintype.card_coe] at h
  exact h

private theorem pair (p : IsPGroup 7 G) (R : P → B → Prop) (r : regular R)
    (a : ∀ (g : G) x b, R x b → R (g • x) (g • b))
    (x : P) (hx : x ∈ fixed G P) (y : P) (hy : y ∈ fixed G P) (ne : x ≠ y) :
    pencil R x ∩ pencil R y ⊆ fixed G B := by
  have h := count p (pencil R x ∩ pencil R y) (by
    intro g b hb
    simp only [mem_inter,pencil,mem_filter,mem_univ,true_and] at hb ⊢
    exact ⟨by simpa only [(mem_filter.mp hx).2 g] using a g x b hb.1,
      by simpa only [(mem_filter.mp hy).2 g] using a g y b hb.2⟩)
  have n := r.2 x y ne
  have le : (pencil R x ∩ pencil R y ∩ fixed G B).card ≤
      (pencil R x ∩ pencil R y).card := card_le_card inter_subset_left
  unfold Nat.ModEq at h
  have eq : (pencil R x ∩ pencil R y ∩ fixed G B).card = (pencil R x ∩ pencil R y).card :=
    by omega
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left eq.ge)

private theorem traces (p : IsPGroup 7 G) (R : P → B → Prop)
    (r : regular R) (s : regular (flip R))
    (a : ∀ (g : G) x b, R x b → R (g • x) (g • b))
    (m : ∃ y : P, y ∉ fixed G P) : trace R (fixed G P) (fixed G B) := by
  constructor
  · intro x hx
    obtain ⟨y,hy⟩ := m
    have n := r.1 x
    have h := count p (pencil R x) (by
      intro g b hb
      simp only [pencil,mem_filter,mem_univ,true_and] at hb ⊢
      simpa only [(mem_filter.mp hx).2 g] using a g x b hb)
    have lt : (pencil R x ∩ fixed G B).card < (pencil R x).card := by
      by_contra! le
      have all : pencil R x ⊆ fixed G B :=
        inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left le)
      have ne : x ≠ y := by rintro rfl; exact hy hx
      obtain ⟨b,c,hbc,e⟩ := card_eq_two.mp (r.2 x y ne)
      have hb := mem_inter.mp (show b ∈ pencil R x ∩ pencil R y by rw [e]; simp)
      have hc := mem_inter.mp (show c ∈ pencil R x ∩ pencil R y by rw [e]; simp)
      apply hy
      apply pair p (flip R) s (fun g u v => a g v u) b (all hb.1) c (all hc.1) hbc
      simpa [pencil,flip] using And.intro hb.2 hc.2
    unfold Nat.ModEq at h
    omega
  · intro x hx y hy ne
    rw [inter_eq_left.mpr (pair p R r a x hx y hy ne)]
    exact r.2 x y ne

private theorem seven (R : P → B → Prop) (X : Finset P) (Y : Finset B)
    (h : trace R X Y) (k : trace (flip R) Y X) (x : P) (hx : x ∈ X) :
    X.card = 7 := by
  let T := pencil R x ∩ Y
  have ht : T.card = 4 := h.1 x hx
  have eq : ∑ b ∈ T, (∑ y ∈ X.erase x, if R y b then 1 else (0 : Nat)) =
      ∑ y ∈ X.erase x, (∑ b ∈ T, if R y b then 1 else (0 : Nat)) := sum_comm
  have left : ∀ b ∈ T, (∑ y ∈ X.erase x, if R y b then 1 else (0 : Nat)) = 3 := by
    intro b hb
    have size := k.1 b (mem_inter.mp hb).2
    have xb : x ∈ pencil (flip R) b ∩ X :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_inter.mp hb).1).2⟩,hx⟩
    have e : (X.erase x).filter (fun y => R y b) = (pencil (flip R) b ∩ X).erase x := by
      ext y
      simp only [pencil,flip,mem_filter,mem_erase,mem_inter,mem_univ,true_and]
      tauto
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,e,card_erase_of_mem xb,size]
  have right : ∀ y ∈ X.erase x, (∑ b ∈ T, if R y b then 1 else (0 : Nat)) = 2 := by
    intro y hy
    have e : T.filter (R y) = pencil R x ∩ pencil R y ∩ Y := by
      ext b
      simp only [T,pencil,mem_filter,mem_inter,mem_univ,true_and]
      tauto
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,e]
    exact h.2 x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
  rw [sum_congr rfl left,sum_congr rfl right,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul,ht,card_erase_of_mem hx] at eq
  omega

theorem fixed_traces {G P : Type} [Group G] [Fintype P] [MulAction G P] (p : IsPGroup 7 G) :
    (∀ S : Finset P, (∀ g : G, ∀ x ∈ S, g • x ∈ S) →
      S.card ≡ (S ∩ fixed G P).card [MOD 7]) ∧
    ∀ {B : Type} [Fintype B] [MulAction G B] (R : P → B → Prop),
      regular R → regular (flip R) →
      (∀ (g : G) x b, R x b → R (g • x) (g • b)) →
      (∃ y : P, y ∉ fixed G P) → (∃ b : B, b ∉ fixed G B) →
      trace R (fixed G P) (fixed G B) ∧ trace (flip R) (fixed G B) (fixed G P) ∧
      ((fixed G P = ∅ ∧ fixed G B = ∅) ∨
        ((fixed G P).card = 7 ∧ (fixed G B).card = 7)) := by
  refine ⟨count p,?_⟩
  intro B _ _ R r s a m n
  have h := traces p R r s a m
  have k := traces p (flip R) s r (fun g u v => a g v u) n
  refine ⟨h,k,?_⟩
  by_cases e : fixed G P = ∅
  · left
    refine ⟨e,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro b hb
    have bad := k.1 b hb
    simp [e] at bad
  · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr e
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (pencil R x ∩ fixed G B).card by
      rw [h.1 x hx]; decide)
    exact Or.inr ⟨seven R _ _ h k x hx,seven (flip R) _ _ k h b (mem_inter.mp hb).2⟩

end
end CPECCBridge.Biplane.FixedTraces
