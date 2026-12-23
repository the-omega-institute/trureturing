/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientSigning
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientSigning
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Involution quotients inherit a signing and a subfamily parity restriction. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OddMultiplicity

/-! Quotient signings from Research 23, comment 7810774483. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem quotient_signing (hv : Fintype.card V = 112)
    (C : Finset (Finset V)) (nc : C.card = 112) (hk : ∀ B ∈ C, B.card = 11)
    (hl : ∀ ⦃A B : Finset V⦄, A ∈ C → B ∈ C → A ≠ B → (A ∩ B).card ≤ 1)
    (f : V → V) (inv : Function.Involutive f)
    (free : ∀ x, f x ≠ x) (act : ∀ B ∈ C, B.image f ∈ C) :
    ∃ s, PairSigning (C.image fun A => A.image fun x => ({x, f x} : Finset V)) s := by
  classical
  let q := fun x => ({x, f x} : Finset V)
  let R := C.image fun A => A.image q
  have flip (x : V) : q (f x) = q x := by simp [q, inv x, pair_comm]
  obtain ⟨_,_,sub,_,over⟩ := involution_quotient hv C nc hk hl f inv free act
  have pick (i : Finset (Finset V)) : ∃ A : Finset V, i ∈ R → A ∈ C ∧ A.image q = i := by
    by_cases h : i ∈ R
    · obtain ⟨A,ha,e⟩ := mem_image.mp h
      exact ⟨A, fun _ => ⟨ha,e⟩⟩
    · exact ⟨∅, fun hi => (h hi).elim⟩
  choose A ha using pick
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have point (j : Finset V) : ∃ x : V, j ∈ univ.image q → q x = j := by
    by_cases h : j ∈ univ.image q
    · obtain ⟨x,_,e⟩ := mem_image.mp h
      exact ⟨x, fun _ => e⟩
    · exact ⟨Classical.arbitrary V, fun hj => (h hj).elim⟩
  choose x hx using point
  let B := fun i (t : ZMod 2) => if t = 0 then A i else (A i).image f
  let P := fun j (t : ZMod 2) => if t = 0 then x j else f (x j)
  have proj (j : Finset V) (hj : j ∈ univ.image q) (t : ZMod 2) : q (P j t) = j := by
    unfold P
    split <;> simp [flip, hx j hj]
  have lift (i) (hi : i ∈ R) (t : ZMod 2) : B i t ∈ C ∧ (B i t).image q = i := by
    unfold B
    split
    · exact ha i hi
    · refine ⟨act _ (ha i hi).1, ?_⟩
      rw [image_image, show q ∘ f = q from funext flip, (ha i hi).2]
  have bit (i : Finset (Finset V)) (j : Finset V) :
      ∃ z : ZMod 2, i ∈ R → j ∈ i → ∀ t, P j (z + t) ∈ B i t := by
    by_cases h : i ∈ R ∧ j ∈ i
    · obtain ⟨hi,mem⟩ := h
      have hj := sub i hi mem
      rw [← (ha i hi).2] at mem
      obtain ⟨y,hy,e⟩ := mem_image.mp mem
      have yy : y ∈ q (x j) := by rw [hx j hj, ← e]; simp [q]
      have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      simp only [q, mem_insert, mem_singleton] at yy
      rcases yy with h | h
      · subst y
        refine ⟨0, fun _ _ t => ?_⟩
        rcases two t with rfl | rfl
        · simpa [P,B] using hy
        · simpa [P,B] using mem_image_of_mem f hy
      · subst y
        refine ⟨1, fun _ _ t => ?_⟩
        rcases two t with rfl | rfl
        · simpa [P,B] using hy
        · have sum : (1 : ZMod 2) + 1 = 0 := by decide
          simpa [P,B,sum,inv (x j)] using mem_image_of_mem f hy
    · exact ⟨0, fun hi hj => (h ⟨hi,hj⟩).elim⟩
  choose s hs using bit
  refine ⟨s, ?_⟩
  intro a ar b br ab
  obtain ⟨c,d,cd,eq⟩ := card_eq_two.mp (over a ar b br ab)
  have hc : c ∈ a ∩ b := by simp [eq]
  have hd : d ∈ a ∩ b := by simp [eq]
  obtain ⟨ac,bc⟩ := mem_inter.mp hc
  obtain ⟨ad,bd⟩ := mem_inter.mp hd
  have ds (i j : Finset (Finset V)) : directed s i j = ∑ k ∈ i ∩ j, s i k := by
    unfold directed
    rw [← sum_filter, filter_mem_eq_inter]
  rw [ds, ds, inter_comm b a, eq, sum_pair cd, sum_pair cd]
  have parity : ∀ u v w z : ZMod 2, u + v + (w + z) ≠ 1 →
      ∃ t, w + t = u ∧ z + t = v := by decide
  by_contra bad
  obtain ⟨t,e,g⟩ := parity _ _ _ _ bad
  have ne : B a 0 ≠ B b t := by
    intro same
    exact ab ((lift a ar 0).2.symm.trans
      ((congrArg (fun S : Finset V => S.image q) same).trans (lift b br t).2))
  have same : P c (s a c) = P d (s a d) := by
    apply card_le_one.mp (hl (lift a ar 0).1 (lift b br t).1 ne)
    · exact mem_inter.mpr ⟨by simpa using hs a c ar ac 0, e ▸ hs b c br bc t⟩
    · exact mem_inter.mpr ⟨by simpa using hs a d ar ad 0, g ▸ hs b d br bd t⟩
  exact cd ((proj c (sub a ar ac) _).symm.trans ((congrArg q same).trans (proj d (sub a ar ad) _)))

theorem quotient_subfamily_parity (hv : Fintype.card V = 112)
    (C : Finset (Finset V)) (nc : C.card = 112) (hk : ∀ B ∈ C, B.card = 11)
    (hl : ∀ ⦃A B : Finset V⦄, A ∈ C → B ∈ C → A ≠ B → (A ∩ B).card ≤ 1)
    (f : V → V) (inv : Function.Involutive f)
    (free : ∀ x, f x ≠ x) (act : ∀ B ∈ C, B.image f ∈ C)
    (S : Finset (Finset (Finset V)))
    (subset : S ⊆ C.image fun A => A.image fun x => ({x, f x} : Finset V))
    (odd : OddUses S) : (S.card.choose 2 : ZMod 2) = 0 := by
  obtain ⟨s,h⟩ := quotient_signing hv C nc hk hl f inv free act
  exact odd_pair_count S s (fun a ha b hb => h a (subset ha) b (subset hb)) odd

end CPECCBridge.Biplane
