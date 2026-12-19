/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Four rows in a biplane admit at most one unordered odd-use completion. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowCompletion

/-! The triple-point argument from Research 23, comment 7863806858. -/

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
    (D : Finset W) (dp : D ⊆ P) (nd : D.card = 10) :
    (∑ B ∈ R, (D ∩ B).card) = 110 ∧
    (∑ B ∈ R, (D ∩ B).card * (D ∩ B).card) = 290 := by
  obtain ⟨col,both⟩ := quotient_columns P R np nr sub size pair
  constructor
  · rw [count_hits,sum_congr rfl (g := fun _ => 11) (fun x hx => col x (dp hx)),
      sum_const,smul_eq_mul,nd]
  have one (x : W) (hx : x ∈ D) :
      (∑ B ∈ R.filter (fun B => x ∈ B), (D ∩ B).card) = 29 := by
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
    _ = ∑ _x ∈ D, (29 : ℕ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter,one x hx]
    _ = 290 := by rw [sum_const,smul_eq_mul,nd]

private def triples (P : Finset W) (H : Finset (Finset W)) :=
  P.filter fun x => (H.filter fun A => x ∈ A).card = 3

set_option maxHeartbeats 800000 in
-- Sum the two quadratic inequalities and recover equality at each row.
private theorem hit_profile (P : Finset W) (R H : Finset (Finset W))
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (incl : H ⊆ R) (nh : H.card = 6) (o : OddUses H) :
    ∀ B ∈ R, (B ∈ H → (triples P H ∩ B).card = 5) ∧
      (B ∉ H → (triples P H ∩ B).card ≤ 2) := by
  let D := triples P H
  let t := fun B => (D ∩ B).card
  have nd : D.card = 10 := (six_row_profile P R H np nr sub size pair incl nh o).2.2.1
  obtain ⟨s,q⟩ := hit_moments P R np nr sub size pair D (filter_subset _ _) nd
  have inside : (∑ B ∈ H, t B) = 30 := by
    unfold t
    have hit (x : W) (hx : x ∈ D) : (H.filter fun A => x ∈ A).card = 3 :=
      (mem_filter.mp hx).2
    rw [count_hits,sum_congr rfl (g := fun _ => 3) hit,
      sum_const,smul_eq_mul,nd]
  let f := fun B => 3 * t B + (if B ∈ H then 7 * t B else 0)
  let g := fun B => t B * t B + 2 + (if B ∈ H then 23 else 0)
  have bound (B : Finset W) : t B < 11 :=
    Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans nd.le)
  have le : ∀ B ∈ R, f B ≤ g B := by
    intro B _
    unfold f g
    by_cases h : B ∈ H
    · rw [ite_eq_left h,ite_eq_left h]
      exact (show ∀ n : Fin 11, 3*n.val + 7*n.val ≤ n.val*n.val + 2 + 23 by decide)
        ⟨t B,bound B⟩
    · rw [ite_eq_right h,ite_eq_right h]
      exact (show ∀ n : Fin 11, 3*n.val + 0 ≤ n.val*n.val + 2 + 0 by decide)
        ⟨t B,bound B⟩
  have eq : (∑ B ∈ R, f B) = ∑ B ∈ R, g B := by
    have e : R.filter (fun B => B ∈ H) = H := by
      ext B
      exact mem_filter.trans (and_iff_right_of_imp fun h => incl h)
    change (∑ B ∈ R, t B) = 110 at s
    change (∑ B ∈ R, t B * t B) = 290 at q
    simp only [f,g,sum_add_distrib,← sum_filter,e,← mul_sum,s,q,inside,sum_const,
      smul_eq_mul,nr,nh] <;> decide
  intro B hb
  have point := (sum_eq_sum_iff_of_le le).mp eq B hb
  change (B ∈ H → t B = 5) ∧ (B ∉ H → t B ≤ 2)
  unfold f g at point
  constructor
  · intro h
    rw [ite_eq_left h,ite_eq_left h] at point
    exact (show ∀ n : Fin 11, 3*n.val + 7*n.val = n.val*n.val + 2 + 23 →
      n.val = 5 by decide) ⟨t B,bound B⟩ point
  · intro h
    rw [ite_eq_right h,ite_eq_right h] at point
    exact (show ∀ n : Fin 11, 3*n.val + 0 = n.val*n.val + 2 + 0 →
      n.val ≤ 2 by decide) ⟨t B,bound B⟩ point

private theorem covers {P : Finset W} {S : Finset (Finset W)} {X Y U V : Finset W}
    (xs : X ∉ S) (ys : Y ∉ S) (_xy : X ≠ Y)
    (o : OddUses (insert U (insert V S))) :
    let D := triples P (insert X (insert Y S))
    ((D ∩ X) ∪ (D ∩ Y)) ⊆ (X ∩ Y) ∪ ((D ∩ U) ∪ (D ∩ V)) := by
  intro D x hx
  have dx : x ∈ D := (mem_union.mp hx).elim (fun h => (mem_inter.mp h).1)
    (fun h => (mem_inter.mp h).1)
  by_cases both : x ∈ X ∩ Y
  · exact mem_union_left _ both
  have three := (mem_filter.mp dx).2
  have two : (S.filter fun A => x ∈ A).card = 2 := by
    simp only [mem_union,mem_inter] at hx
    rw [mem_inter] at both
    by_cases a : x ∈ X
    · have b : x ∉ Y := fun e => both ⟨a,e⟩
      simpa [filter_insert,a,b,xs] using three
    · have b : x ∈ Y := by tauto
      simpa [filter_insert,a,b,ys] using three
  apply mem_union_right
  by_cases u : x ∈ U
  · exact mem_union_left _ (mem_inter.mpr ⟨dx,u⟩)
  by_cases v : x ∈ V
  · exact mem_union_right _ (mem_inter.mpr ⟨dx,v⟩)
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < (S.filter fun A => x ∈ A).card by omega)
  obtain ⟨hs,ax⟩ := mem_filter.mp ha
  have bad := o A (mem_insert_of_mem (mem_insert_of_mem hs)) x ax
  rw [filter_insert,ite_eq_right u,filter_insert,ite_eq_right v,two] at bad
  exact absurd bad (by decide)

set_option maxHeartbeats 800000 in
-- Compare two completions on the ten triple points of the first six-set.
theorem two_row_unique (P : Finset W) (R S : Finset (Finset W))
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (incl : S ⊆ R) (ns : S.card = 4) (F : Finset (Finset (Finset W)))
    (valid : ∀ T ∈ F, CompletesTwo R S T) : F.card ≤ 1 := by
  apply card_le_one.mpr
  intro T ht Z hz
  obtain ⟨X,xr,Y,yr,xs,ys,xy,rfl,oh⟩ := valid T ht
  obtain ⟨U,ur,V,vr,us,vs,uv,rfl,ok⟩ := valid Z hz
  let H := insert X (insert Y S)
  have hi : H ⊆ R := insert_subset xr (insert_subset yr incl)
  have nh : H.card = 6 := by
    unfold H
    rw [card_insert_of_notMem (by simp [xy,xs]),card_insert_of_notMem ys,ns]
  have hits := hit_profile P R H np nr sub size pair hi nh oh
  let D := triples P H
  have common : U ∈ H ∨ V ∈ H := by
    by_contra! bad
    have a : (D ∩ X).card = 5 := (hits X xr).1 (by simp [H])
    have b : (D ∩ Y).card = 5 := (hits Y yr).1 (by simp [H])
    have c : (D ∩ U).card ≤ 2 := (hits U ur).2 bad.1
    have d : (D ∩ V).card ≤ 2 := (hits V vr).2 bad.2
    have i : ((D ∩ X) ∩ (D ∩ Y)).card ≤ 2 := by
      rw [← pair X xr Y yr xy]
      exact card_le_card (inter_subset_inter inter_subset_right inter_subset_right)
    have lower := card_union_add_card_inter (D ∩ X) (D ∩ Y)
    have upper : ((D ∩ X) ∪ (D ∩ Y)).card ≤
        (X ∩ Y).card + ((D ∩ U) ∪ (D ∩ V)).card :=
      (card_le_card (covers (P := P) xs ys xy ok)).trans (card_union_le _ _)
    have := card_union_le (D ∩ U) (D ∩ V)
    rw [pair X xr Y yr xy] at upper
    omega
  have same (A B C : Finset W) (ar : A ∈ R) (br : B ∈ R) (cr : C ∈ R)
      (bs : B ∉ S) (cs : C ∉ S) (ab : A ≠ B) (ac : A ≠ C)
      (p : OddUses (insert A (insert B S))) (q : OddUses (insert A (insert C S))) :
      B = C := by
    rw [insert_comm] at p q
    exact odd_completion_unique P R (insert A S) np nr sub size pair
      (insert_subset ar incl) ⟨A,mem_insert_self _ _⟩ B C br cr
      (by simp [bs,ab.symm]) (by simp [cs,ac.symm]) p q
  simp only [H,mem_insert,us,vs,or_false] at common
  rcases common with (e | e) | (e | e)
  · subst X
    rw [same U Y V ur yr vr ys vs xy uv oh ok]
  · subst Y
    rw [insert_comm] at oh
    rw [same U X V ur xr vr xs vs xy.symm uv oh ok,pair_comm]
  · subst X
    rw [insert_comm] at ok
    rw [same V Y U vr yr ur ys us xy uv.symm oh ok,pair_comm]
  · subst Y
    rw [insert_comm] at oh ok
    rw [same V X U vr xr ur xs us xy.symm uv.symm oh ok]

end CPECCBridge.Biplane
