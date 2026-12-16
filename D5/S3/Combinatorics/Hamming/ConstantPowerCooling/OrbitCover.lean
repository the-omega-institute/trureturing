/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitCover
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitCover
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A partial covering hypothesis on quotients implies the 102-block bound. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.InvolutionQuotient
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.PairedIncidence

/-! The partial classification reduction from Research 23, comment 7779159667. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

def RowCover (W : Type*) [DecidableEq W] : Prop :=
  ∀ (P : Finset W) (R : Finset (Finset W)), P.card = 56 → R.card = 56 →
    (∀ A ∈ R, A ⊆ P) → (∀ A ∈ R, A.card = 11) →
    (∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2) →
    ∃ (M : List ℕ) (I : Finset ℕ) (r : ℕ → Finset W) (c : ℕ → W),
      (M = supportA ∨ M = supportB ∨ M = supportC ∨ M = supportD ∨ M = supportE) ∧
      I ⊆ range 56 ∧ 48 ≤ I.card ∧ (∀ i ∈ I, r i ∈ R) ∧
      (∀ i ∈ I, ∀ j ∈ I, i < j → r i ≠ r j) ∧
      (∀ j, j < 56 → c j ∈ P) ∧ (∀ i j, i < j → j < 56 → c i ≠ c j) ∧
      ∀ i ∈ I, ∀ j : ℕ, j < 56 → (M[i]?.getD 0).testBit (55 - j) = true → c j ∈ r i

private theorem even_orbits {U : Type*} [Finite U] (B : Finset U)
    (f : U → U) (inv : Function.Involutive f)
    (map : ∀ x ∈ B, f x ∈ B) (free : ∀ x ∈ B, f x ≠ x) :
    ∃ n : ℕ, B.card = n + n := by
  classical
  letI := Fintype.ofFinite U
  let g := Fintype.equivFin U
  let p := fun x => g x < g (f x)
  have flip (x : U) (xb : x ∈ B) : p (f x) ↔ ¬ p x := by
    have h : g x ≠ g (f x) := fun a => free x xb (g.injective a.symm)
    unfold p
    rw [inv, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left (Ne.symm h))
  have same : (B.filter p).card = (B.filter fun x => ¬ p x).card := by
    apply card_bij (fun x _ => f x)
    · intro x hx
      obtain ⟨xb, px⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨map x xb, fun h => (flip x xb).mp h px⟩
    · exact fun _ _ _ _ h => inv.injective h
    · intro x hx
      obtain ⟨xb, px⟩ := mem_filter.mp hx
      exact ⟨f x, mem_filter.mpr ⟨map x xb, (flip x xb).mpr px⟩, inv x⟩
  have := card_filter_add_card_filter_not (s := B) p
  exact ⟨(B.filter p).card, by omega⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exclude_full (cover : RowCover (Finset V)) (hv : Fintype.card V = 112)
    (C : Finset (Finset V)) (nc : C.card = 112) (hk : ∀ B ∈ C, B.card = 11)
    (hl : ∀ ⦃A B : Finset V⦄, A ∈ C → B ∈ C → A ≠ B → (A ∩ B).card ≤ 1)
    (f : V → V) (inv : Function.Involutive f)
    (free : ∀ x, f x ≠ x) (act : ∀ B ∈ C, B.image f ∈ C) : False := by
  classical
  let q := fun x => ({x, f x} : Finset V)
  have flip (x : V) : q (f x) = q x := by simp [q, inv x, pair_comm]
  obtain ⟨np,nr,sub,size,over⟩ := involution_quotient hv C nc hk hl f inv free act
  obtain ⟨M,I,r,c,list,rows,many,hr,ir,hc,ic,inc⟩ :=
    cover (univ.image q) (C.image fun A => A.image q) np nr sub size over
  have pick (i : ℕ) : ∃ A : Finset V, i ∈ I → A ∈ C ∧ A.image q = r i := by
    by_cases h : i ∈ I
    · obtain ⟨A,ha,e⟩ := mem_image.mp (hr i h)
      exact ⟨A, fun _ => ⟨ha,e⟩⟩
    · exact ⟨∅, fun hi => (h hi).elim⟩
  choose A ha using pick
  have point (j : ℕ) : ∃ x : V, j < 56 → q x = c j := by
    obtain ⟨x,_,e⟩ := mem_image.mp (hc (j % 56) (Nat.mod_lt _ (by decide)))
    exact ⟨x, fun h => by simpa [Nat.mod_eq_of_lt h] using e⟩
  choose x hx using point
  let B := fun i (t : ZMod 2) => if t = 0 then A i else (A i).image f
  let P := fun j (t : ZMod 2) => if t = 0 then x j else f (x j)
  have proj (j : ℕ) (hj : j < 56) (t : ZMod 2) : q (P j t) = c j := by
    unfold P
    split <;> simp [flip, hx j hj]
  have lift (i : ℕ) (hi : i ∈ I) (t : ZMod 2) : B i t ∈ C ∧ (B i t).image q = r i := by
    unfold B
    split
    · exact ha i hi
    · refine ⟨act _ (ha i hi).1, ?_⟩
      rw [image_image, show q ∘ f = q from funext flip, (ha i hi).2]
  suffices 2 * I.card ≤ 94 by omega
  refine paired_bound M list I (fun i t => (B i t : Set V)) P ?_ ?_ ?_ rows
  · intro i j ij hj u v e
    exact ic i j ij hj ((proj i (lt_trans ij hj) u).symm.trans
      ((congrArg q e).trans (proj j hj v)))
  · intro i hi j hj ij t u v ui vi uj vj
    have ne : B i 0 ≠ B j t := by
      intro e
      exact ir i hi j hj ij ((lift i hi 0).2.symm.trans
        ((congrArg (fun S : Finset V => S.image q) e).trans (lift j hj t).2))
    exact card_le_one.mp (hl (lift i hi 0).1 (lift j hj t).1 ne)
      u (mem_inter.mpr ⟨ui,uj⟩) v (mem_inter.mpr ⟨vi,vj⟩)
  · intro i hi j hj bit
    have mem := inc i hi j hj bit
    rw [← (ha i hi).2] at mem
    obtain ⟨y,hy,e⟩ := mem_image.mp mem
    have yy : y ∈ q (x j) := by rw [hx j hj, ← e]; simp [q]
    have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    simp only [q, mem_insert, mem_singleton] at yy
    rcases yy with h | h
    · subst y
      refine ⟨0, fun t => ?_⟩
      rcases two t with rfl | rfl
      · simpa [P,B] using hy
      · simpa [P,B] using mem_image_of_mem f hy
    · subst y
      refine ⟨1, fun t => ?_⟩
      rcases two t with rfl | rfl
      · simpa [P,B] using hy
      · have sum : (1 : ZMod 2) + 1 = 0 := by decide
        simpa [P,B,sum,inv (x j)] using mem_image_of_mem f hy

theorem orbit_cover_bound (cover : RowCover (Finset V)) (hv : Fintype.card V = 112)
    (C : Finset (Finset V)) (hk : ∀ B ∈ C, B.card = 11)
    (hl : ∀ ⦃A B : Finset V⦄, A ∈ C → B ∈ C → A ≠ B → (A ∩ B).card ≤ 1)
    (f : V → V) (inv : Function.Involutive f)
    (free : ∀ x, f x ≠ x) (act : ∀ B ∈ C, B.image f ∈ C) : C.card ≤ 102 := by
  classical
  let r := fun x : V => (C.filter fun B => x ∈ B).card
  have cap (x : V) : r x ≤ 11 := by
    have h := card_le_univ ((packedGraph C id).neighborFinset x)
    rw [SimpleGraph.card_neighborFinset_eq_degree, packedGraph_degree C id 11 hk hl, hv] at h
    change (11 - 1) * r x ≤ 112 at h
    omega
  have total : ∑ x, r x = C.card * 11 := by
    calc
      _ = ∑ x, ∑ B ∈ C, if x ∈ B then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ = ∑ _B ∈ C, 11 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro B hb
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        simpa using hk B hb
      _ = _ := by rw [sum_const, smul_eq_mul]
  have ub : ∑ x, r x ≤ ∑ _x : V, 11 := sum_le_sum (fun x _ => cap x)
  rw [total, sum_const, smul_eq_mul, card_univ, hv] at ub
  have mov (B : Finset V) (hb : B ∈ C) : B.image f ≠ B := by
    intro e
    obtain ⟨m,hm⟩ := even_orbits B f inv
      (fun x h => e ▸ mem_image_of_mem f h) (fun x _ => free x)
    have := hk B hb
    omega
  have twice : Function.Involutive (fun B : Finset V => B.image f) := by
    intro B
    change (B.image f).image f = B
    rw [image_image, show f ∘ f = id from funext inv, image_id]
  obtain ⟨n,hn⟩ := even_orbits C _ twice act mov
  by_contra bad
  obtain ⟨D,_,nd,sd,ld,fd,_⟩ :=
    free_involution_completion hv C hk hl (by omega) (by omega) f inv free act
  exact exclude_full cover hv D nd sd ld f inv free fd

end CPECCBridge.Biplane
