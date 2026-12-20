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

private theorem remainderPair {R H S : Finset (Finset W)} (hr : H ⊆ R)
    (sh : S ⊆ H) (ns : S.card = 4) (nh : H.card = 6) (o : OddUses H) :
    CompletesTwo R S (H \ S) := by
  have n : (H \ S).card = 2 := by rw [card_sdiff_of_subset sh,nh,ns]
  obtain ⟨X,Y,ne,e⟩ := card_eq_two.mp n
  obtain ⟨xh,xs⟩ := mem_sdiff.mp (show X ∈ H \ S by simp [e])
  obtain ⟨yh,ys⟩ := mem_sdiff.mp (show Y ∈ H \ S by simp [e])
  have eq := sdiff_union_of_subset sh
  rw [e,insert_union,singleton_union] at eq
  exact ⟨X,hr xh,Y,hr yh,xs,ys,ne,e,eq.symm ▸ o⟩


private theorem other_point {D : Finset W} {p : W} (n : D.card = 2) (h : p ∈ D) :
    ∃ x : W, x ≠ p ∧ D = {p,x} := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp n
  rw [mem_insert,mem_singleton] at h
  rcases h with rfl | rfl
  · exact ⟨y,ne.symm,rfl⟩
  · exact ⟨x,ne,pair_comm _ _⟩

private theorem saturated {D : Finset (Finset W)} {A B : Finset W}
    (n : D.card = 2) (a : A ∈ D) (b : B ∈ D) (ne : A ≠ B) : D = {A,B} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b))
  rw [n,card_pair ne]

set_option maxHeartbeats 1200000 in
-- Compare the traces of both remaining rows after removing a triangle in the link.
private theorem triangle_free {P : Finset W} {R H : Finset (Finset W)}
    {A B C X : Finset W} {p x y : W}
    (sub : ∀ U ∈ R, U ⊆ P)
    (pair : ∀ U ∈ R, ∀ V ∈ R, U ≠ V → (U ∩ V).card = 2)
    (col : ∀ i ∈ P, ∀ j ∈ P, j ≠ i → (R.filter fun U => i ∈ U ∧ j ∈ U).card = 2)
    (hr : H ⊆ R) (nh : H.card = 6) (o : OddUses H)
    (ah : A ∈ H) (bh : B ∈ H) (ch : C ∈ H) (xh : X ∈ H)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (xs : X ∉ ({A,B,C} : Finset (Finset W)))
    (b : A ∩ B = {p,x}) (c : A ∩ C = {p,y}) (d : A ∩ X = {x,y})
    (xp : x ≠ p) (yp : y ≠ p) (xy : x ≠ y) : False := by
  let S : Finset (Finset W) := {X,A,B,C}
  have sh : S ⊆ H := insert_subset xh (insert_subset ah (insert_subset bh
    (singleton_subset_iff.mpr ch)))
  have n : S.card = 4 := by
    unfold S
    rw [card_insert_of_notMem xs]
    simp [ab,ac,bc]
  obtain ⟨U,ur,V,vr,us,vs,uv,_,odd⟩ := remainderPair hr sh n nh o
  have eq : A ∩ U = A ∩ V := by
    ext z
    by_cases az : z ∈ A
    · have even : (S.filter fun T => z ∈ T).card = 1 ∨
          (S.filter fun T => z ∈ T).card = 3 := by
        have zb : z ∈ B ↔ z = p ∨ z = x := by
          simpa [az] using (show z ∈ A ∩ B ↔ z = p ∨ z = x by rw [b]; simp)
        have zc : z ∈ C ↔ z = p ∨ z = y := by
          simpa [az] using (show z ∈ A ∩ C ↔ z = p ∨ z = y by rw [c]; simp)
        have zd : z ∈ X ↔ z = x ∨ z = y := by
          simpa [az] using (show z ∈ A ∩ X ↔ z = x ∨ z = y by rw [d]; simp)
        have upd (D : Finset (Finset W)) (T : Finset W) (h : T ∉ D) :
            ((insert T D).filter fun L => z ∈ L).card =
              (D.filter fun L => z ∈ L).card + if z ∈ T then 1 else 0 := by
          by_cases m : z ∈ T <;> simp [filter_insert,m,h]
        unfold S
        rw [upd _ X xs,upd _ A (by simp [ab,ac]),upd _ B (by simp [bc])]
        have last : (({C} : Finset (Finset W)).filter fun L => z ∈ L).card =
            if z ∈ C then 1 else 0 := by simpa using upd ∅ C (by simp)
        rw [last]
        by_cases zp : z = p
        · subst z
          simp [az,zb,zc,zd,xp.symm,yp.symm]
        by_cases zx : z = x
        · subst z
          simp [az,zb,zc,zd,xp,xy]
        simp [az,zb,zc,zd,zp,zx]
        split <;> decide
      have t := (odd_insert_iff (insert V S) U (by simp [us,uv])).mp odd A
        (mem_insert_of_mem (show A ∈ S by simp [S])) z az
      rw [mem_inter,mem_inter,and_iff_right az,and_iff_right az,t]
      by_cases zv : z ∈ V <;> rcases even with e | e <;>
        simp [filter_insert,zv,vs,e] <;> decide
    · simp [az]
  have ua : U ≠ A := by rintro rfl; exact us (by simp [S])
  have va : V ≠ A := by rintro rfl; exact vs (by simp [S])
  obtain ⟨i,j,ne,k⟩ := card_eq_two.mp (pair A (hr ah) U ur ua.symm)
  have iu := mem_inter.mp (show i ∈ A ∩ U by simp [k])
  have ju := mem_inter.mp (show j ∈ A ∩ U by simp [k])
  have e := saturated (col i (sub A (hr ah) iu.1) j (sub A (hr ah) ju.1) ne.symm)
    (mem_filter.mpr ⟨ur,iu.2,ju.2⟩) (mem_filter.mpr ⟨hr ah,iu.1,ju.1⟩) ua
  have v : V ∈ R.filter fun T => i ∈ T ∧ j ∈ T :=
    mem_filter.mpr ⟨vr,(mem_inter.mp (show i ∈ A ∩ V by rw [← eq,k]; simp)).2,
      (mem_inter.mp (show j ∈ A ∩ V by rw [← eq,k]; simp)).2⟩
  simp [e,va,uv.symm] at v


private theorem double_hit {P : Finset W} {R H : Finset (Finset W)} {A B : Finset W}
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (hr : H ⊆ R) (nh : H.card = 6) (o : OddUses H)
    (ah : A ∈ H) (bh : B ∈ H) (ab : A ≠ B) {x : W} (ax : x ∈ A) (bx : x ∈ B) :
    x ∈ triples P H ∧ ∃ X ∈ H, x ∈ X ∧ X ≠ A ∧ X ≠ B := by
  have px := sub A (hr ah) ax
  let L := H.filter fun U => x ∈ U
  have a : A ∈ L := mem_filter.mpr ⟨ah,ax⟩
  have b : B ∈ L := mem_filter.mpr ⟨bh,bx⟩
  have le : 2 ≤ L.card := by
    rw [← card_pair ab]
    exact card_le_card (insert_subset a (singleton_subset_iff.mpr b))
  have k := (six_row_profile P R H np nr sub size pair hr nh o).2.2.2 x px
  change L.card = 0 ∨ L.card = 1 ∨ L.card = 3 at k
  have n : L.card = 3 := by omega
  refine ⟨mem_filter.mpr ⟨px,n⟩,?_⟩
  by_contra! h
  have small : L ⊆ {A,B} := by
    intro U hu
    obtain ⟨uh,xu⟩ := mem_filter.mp hu
    rw [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (h U uh xu)
  have := card_le_card small
  rw [card_pair ab,n] at this
  omega

def ConcurrentSix (R : Finset (Finset W)) (A B C : Finset W) (H : Finset (Finset W)) :=
  A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ (∃ p ∈ A, p ∈ B ∧ p ∈ C) ∧
  ({A,B,C} : Finset (Finset W)) ⊆ H ∧ H ⊆ R ∧ H.card = 6 ∧ OddUses H

set_option maxHeartbeats 3000000 in
-- Exclude both diagonal rows, then inject extensions into the seven remaining rows.
theorem concurrent_bound (P : Finset W) (R : Finset (Finset W)) (A B C : Finset W)
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (F : Finset (Finset (Finset W))) (valid : ∀ H ∈ F, ConcurrentSix R A B C H) :
    F.card ≤ 7 := by
  classical
  by_cases h : F.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨H,hH⟩ := h
  obtain ⟨ab,ac,bc,⟨p,pa,pb,pc⟩,sh,hr,nh,o⟩ := valid H hH
  have ah : A ∈ H := sh (by simp)
  have bh : B ∈ H := sh (by simp)
  have ch : C ∈ H := sh (by simp)
  have ar := hr ah
  have br := hr bh
  have cr := hr ch
  obtain ⟨deg,col⟩ := quotient_columns P R np nr sub size pair
  obtain ⟨x,xp,b⟩ := other_point (pair A ar B br ab) (mem_inter.mpr ⟨pa,pb⟩)
  obtain ⟨y,yp,c⟩ := other_point (pair A ar C cr ac) (mem_inter.mpr ⟨pa,pc⟩)
  obtain ⟨z,zp,d⟩ := other_point (pair B br C cr bc) (mem_inter.mpr ⟨pb,pc⟩)
  obtain ⟨ax,bx⟩ := mem_inter.mp (show x ∈ A ∩ B by simp [b])
  obtain ⟨ay,cy⟩ := mem_inter.mp (show y ∈ A ∩ C by simp [c])
  obtain ⟨bz,cz⟩ := mem_inter.mp (show z ∈ B ∩ C by simp [d])
  have px := sub A ar ax
  have py := sub A ar ay
  have pz := sub B br bz
  have no (i : W) (pi : i ∈ P) (ip : i ≠ p) (a : i ∈ A) (bb : i ∈ B) (cc : i ∈ C) :
      False := by
    have e := saturated (col p (sub A ar pa) i pi ip) (mem_filter.mpr ⟨ar,pa,a⟩)
      (mem_filter.mpr ⟨br,pb,bb⟩) ab
    have t : C ∈ R.filter fun U => p ∈ U ∧ i ∈ U := mem_filter.mpr ⟨cr,pc,cc⟩
    simp [e,ac.symm,bc.symm] at t
  have xc := no x px xp ax bx
  have yb : y ∉ B := fun e => no y py yp ay e cy
  have za : z ∉ A := fun e => no z pz zp e bz cz
  have xy : x ≠ y := fun e => xc (e.symm ▸ cy)
  have xz : x ≠ z := fun e => xc (e.symm ▸ cz)
  have yz : y ≠ z := fun e => yb (e.symm ▸ bz)
  obtain ⟨U,ua,eu⟩ := other_point (col x px y py xy.symm) (mem_filter.mpr ⟨ar,ax,ay⟩)
  obtain ⟨V,vb,ev⟩ := other_point (col x px z pz xz.symm) (mem_filter.mpr ⟨br,bx,bz⟩)
  obtain ⟨ur,xu,yu⟩ := mem_filter.mp (show U ∈ R.filter fun T => x ∈ T ∧ y ∈ T by simp [eu])
  obtain ⟨vr,xv,zv⟩ := mem_filter.mp (show V ∈ R.filter fun T => x ∈ T ∧ z ∈ T by simp [ev])
  have ub : U ≠ B := fun e => yb (e ▸ yu)
  have va : V ≠ A := fun e => za (e ▸ zv)
  have uc : U ≠ C := fun e => xc (e ▸ xu)
  have vc : V ≠ C := fun e => xc (e ▸ xv)
  have au : A ∩ U = {x,y} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨ax,xu⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨ay,yu⟩)))
    rw [pair A ar U ur ua.symm,card_pair xy]
  have bv : B ∩ V = {x,z} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨bx,xv⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨bz,zv⟩)))
    rw [pair B br V vr vb.symm,card_pair xz]
  have avoid (K : Finset (Finset W)) (hk : K ∈ F) : U ∉ K ∧ V ∉ K := by
    obtain ⟨_,_,_,_,sk,kr,nk,ok⟩ := valid K hk
    have a : A ∈ K := sk (by simp)
    have bb : B ∈ K := sk (by simp)
    have cc : C ∈ K := sk (by simp)
    exact ⟨fun u => triangle_free sub pair col kr nk ok a bb cc u ab ac bc
      (by simp [ua,ub,uc]) b c au xp yp xy,
      fun v => triangle_free sub pair col kr nk ok bb a cc v ab.symm bc ac
        (by simp [va,vb,vc]) ((inter_comm B A).trans b) d bv xp zp xz⟩
  have uv : U ≠ V := by
    intro e
    have tx := (double_hit np nr sub size pair hr nh o ah bh ab ax bx).1
    have ty := (double_hit np nr sub size pair hr nh o ah ch ac ay cy).1
    have tz := (double_hit np nr sub size pair hr nh o bh ch bc bz cz).1
    have le := (hit_profile P R H np nr sub size pair hr nh o U ur).2 (avoid H hH).1
    have small : ({x,y,z} : Finset W) ⊆ triples P H ∩ U :=
      insert_subset (mem_inter.mpr ⟨tx,xu⟩) (insert_subset (mem_inter.mpr ⟨ty,yu⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨tz,e.symm ▸ zv⟩)))
    have bad := (card_le_card small).trans le
    simp [xy,xz,yz] at bad
  let L := R.filter fun T => x ∈ T
  let D : Finset (Finset W) := {A,B,U,V}
  have dl : D ⊆ L := insert_subset (mem_filter.mpr ⟨ar,ax⟩)
    (insert_subset (mem_filter.mpr ⟨br,bx⟩) (insert_subset (mem_filter.mpr ⟨ur,xu⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨vr,xv⟩))))
  have nd : D.card = 4 := by simp [D,ab,ua.symm,va.symm,ub.symm,vb.symm,uv]
  have n : (L \ D).card = 7 := by rw [card_sdiff_of_subset dl,nd,show L.card = 11 from deg x px]
  have pick (K : Finset (Finset W)) :
      ∃ X : Finset W, K ∈ F → X ∈ L \ D ∧ X ∈ K ∧ X ∉ ({A,B,C} : Finset (Finset W)) := by
    by_cases k : K ∈ F
    · obtain ⟨_,_,_,_,sk,kr,nk,ok⟩ := valid K k
      obtain ⟨X,xk,t,xa,xb⟩ := (double_hit np nr sub size pair kr nk ok
        (sk (by simp)) (sk (by simp)) ab ax bx).2
      have a : X ≠ U := fun e => (avoid K k).1 (e ▸ xk)
      have bb : X ≠ V := fun e => (avoid K k).2 (e ▸ xk)
      have cc : X ≠ C := fun e => xc (e ▸ t)
      exact ⟨X,fun _ => ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨kr xk,t⟩,
        by simp [D,xa,xb,a,bb]⟩,xk,by simp [xa,xb,cc]⟩⟩
    · exact ⟨A,fun e => (k e).elim⟩
  choose f hf using pick
  rw [← n]
  apply card_le_card_of_injOn f (fun K k => (hf K k).1)
  intro I i J j eq
  obtain ⟨_,xi,xs⟩ := hf I i
  have xj : f I ∈ J := eq.symm ▸ (hf J j).2.1
  obtain ⟨_,_,_,_,si,ir,ni,oi⟩ := valid I i
  obtain ⟨_,_,_,_,sj,jr,nj,oj⟩ := valid J j
  let S : Finset (Finset W) := {f I,A,B,C}
  have ns : S.card = 4 := by
    unfold S
    rw [card_insert_of_notMem xs]
    simp [ab,ac,bc]
  have a : S ⊆ I := insert_subset xi si
  have bb : S ⊆ J := insert_subset xj sj
  have le := two_row_unique P R S np nr sub size pair (a.trans ir) ns {I \ S,J \ S}
    (by
      intro T ht
      rw [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact remainderPair ir a ns ni oi
      · exact remainderPair jr bb ns nj oj)
  have diff : I \ S = J \ S := card_le_one.mp le _ (by simp) _ (by simp)
  exact (sdiff_union_of_subset a).symm.trans
    ((congrArg (fun T => T ∪ S) diff).trans (sdiff_union_of_subset bb))

end CPECCBridge.Biplane
