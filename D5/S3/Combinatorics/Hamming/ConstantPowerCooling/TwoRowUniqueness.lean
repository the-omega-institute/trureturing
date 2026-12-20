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

/-! Six extensions force a seventh, Research 23, comment 7875197081. -/

private theorem exclusive_points {F : Finset (Finset (Finset W))} (nf : F.card = 6)
    (Q : Finset (Finset W) → Finset W) (n : ∀ H ∈ F, (Q H).card = 6)
    (small : ∀ H ∈ F, ∀ K ∈ F, H ≠ K → (Q H ∩ Q K).card ≤ 1) :
    ∃ T : Finset W, T.card = 6 ∧ ∀ x ∈ T, ∃ H ∈ F, x ∈ Q H ∧
      ∀ K ∈ F, x ∈ Q K → H = K := by
  classical
  obtain ⟨H₀,h₀⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨x₀,_⟩ := card_pos.mp (show 0 < (Q H₀).card by rw [n H₀ h₀]; decide)
  have pick (H : Finset (Finset W)) :
      ∃ x, H ∈ F → x ∈ Q H ∧ ∀ K ∈ F, x ∈ Q K → H = K := by
    by_cases h : H ∈ F
    · suffices ∃ x ∈ Q H, ∀ K ∈ F, x ∈ Q K → H = K by
        obtain ⟨x,hx⟩ := this
        exact ⟨x,fun _ => hx⟩
      by_contra! bad
      have choice (x : W) : ∃ K, x ∈ Q H → K ∈ F.erase H ∧ x ∈ Q K := by
        by_cases hx : x ∈ Q H
        · obtain ⟨K,k,t,e⟩ := bad x hx
          exact ⟨K,fun _ => ⟨mem_erase.mpr ⟨e.symm,k⟩,t⟩⟩
        · exact ⟨H,fun e => (hx e).elim⟩
      choose g hg using choice
      have lt : (F.erase H).card < (Q H).card := by
        rw [card_erase_of_mem h,nf,n H h]
        decide
      obtain ⟨x,hx,y,hy,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to lt
        (f := g) (fun x hx => (hg x hx).1)
      obtain ⟨a,k⟩ := mem_erase.mp (hg x hx).1
      exact ne (card_le_one.mp (small H h _ k a.symm) x (mem_inter.mpr ⟨hx,(hg x hx).2⟩)
        y (mem_inter.mpr ⟨hy,by rw [e]; exact (hg y hy).2⟩))
    · exact ⟨x₀,fun e => (h e).elim⟩
  choose f hf using pick
  refine ⟨F.image f,?_,?_⟩
  · rw [card_image_of_injOn,nf]
    intro H h K k eq
    exact (hf H h).2 K k (eq.symm ▸ (hf K k).1)
  · intro x hx
    obtain ⟨H,h,rfl⟩ := mem_image.mp hx
    exact ⟨H,h,hf H h⟩

private def freq (H : Finset (Finset W)) (x : W) := (H.filter fun B => x ∈ B).card

private theorem ten_force {P T : Finset W} {H : Finset (Finset W)}
    (sub : ∀ A ∈ H, A ⊆ P) (size : ∀ A ∈ H, A.card = 11)
    (pair : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card = 2)
    (nh : H.card = 6) (tp : T ⊆ P) (nt : T.card = 10)
    (hit : ∀ x ∈ T, 3 ≤ freq H x) : OddUses H := by
  obtain ⟨s,q⟩ := row_moments P H sub size pair
  rw [nh] at s q
  let r := freq H
  let f := fun x => r x + if x ∈ T then 6 else 0
  let g := fun x => r x * r x
  have le : ∀ x ∈ P, f x ≤ g x := by
    intro x _
    have b : r x ≤ 6 := (card_filter_le _ _).trans nh.le
    by_cases t : x ∈ T
    · unfold f g
      rw [ite_eq_left t]
      exact (show ∀ i : Fin 7, 3 ≤ i.val → i.val + 6 ≤ i.val*i.val by decide)
        ⟨r x,Nat.lt_succ_of_le b⟩ (hit x t)
    · unfold f g
      rw [ite_eq_right t]
      exact (show ∀ i : Fin 7, i.val + 0 ≤ i.val*i.val by decide) ⟨r x,Nat.lt_succ_of_le b⟩
  have eq : (∑ x ∈ P, f x) = ∑ x ∈ P, g x := by
    have e : P.filter (fun x => x ∈ T) = T := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun h => tp h)
    change (∑ x ∈ P, r x) = _ at s
    change (∑ x ∈ P, g x) = _ at q
    unfold f
    rw [sum_add_distrib,← sum_filter,e,sum_const,smul_eq_mul,nt,s,q]
  intro A ha x hx
  have pos : 0 < r x := card_pos.mpr ⟨A,mem_filter.mpr ⟨ha,hx⟩⟩
  have b : r x ≤ 6 := (card_filter_le _ _).trans nh.le
  have h := (sum_eq_sum_iff_of_le le).mp eq x (sub A ha hx)
  change (r x : ZMod 2) = 1
  unfold f g at h
  exact (show ∀ i : Fin 7, 0 < i.val →
    (i.val + 6 = i.val*i.val ∨ i.val + 0 = i.val*i.val) → (i.val : ZMod 2) = 1 by decide)
    ⟨r x,Nat.lt_succ_of_le b⟩ pos (by
      split at h
      · exact Or.inl h
      · exact Or.inr h)

private def slots (R : Finset (Finset W)) (D : Finset W) :=
  R.filter fun X => (D ∩ X).card = 1

private theorem freq_sub {S H : Finset (Finset W)} (sh : S ⊆ H) (x : W) :
    freq (H \ S) x + freq S x = freq H x := by
  have e : (H \ S).filter (fun U => x ∈ U) =
      H.filter (fun U => x ∈ U) \ S.filter (fun U => x ∈ U) := by
    ext U
    simp only [mem_filter,mem_sdiff]
    tauto
  unfold freq
  rw [e,card_sdiff_of_subset (filter_subset_filter _ sh)]
  exact Nat.sub_add_cancel (card_le_card (filter_subset_filter _ sh))

private theorem total_hits {P D : Finset W} {R : Finset (Finset W)}
    (col : ∀ x ∈ P, ∀ y ∈ P, y ≠ x → (R.filter fun B => x ∈ B ∧ y ∈ B).card = 2)
    (dp : D ⊆ P) (nd : D.card = 3) {x : W} (px : x ∈ P) :
    (∑ B ∈ R.filter (fun B => x ∈ B), (D ∩ B).card) =
      if x ∈ D then freq R x + 4 else 6 := by
  rw [count_hits]
  by_cases h : x ∈ D
  · rw [ite_eq_left h,← add_sum_erase D _ h]
    simp only [filter_filter,and_self]
    rw [sum_congr rfl (g := fun _ => 2) (fun y hy =>
        col x px y (dp (mem_of_mem_erase hy)) (mem_erase.mp hy).1),
      sum_const,smul_eq_mul,card_erase_of_mem h,nd]
    rfl
  · rw [ite_eq_right h]
    simp only [filter_filter]
    rw [sum_congr rfl (g := fun _ => 2) (fun y hy =>
        col x px y (dp hy) (by rintro rfl; contradiction)),
      sum_const,smul_eq_mul,nd]

private theorem slot_count {P D : Finset W} {R : Finset (Finset W)}
    (col : ∀ x ∈ P, ∀ y ∈ P, y ≠ x → (R.filter fun B => x ∈ B ∧ y ∈ B).card = 2)
    (deg : ∀ x ∈ P, freq R x = 11)
    (dp : D ⊆ P) (nd : D.card = 3)
    (cap : ∀ U ∈ R, (D ∩ U).card ≤ 2) (x : W) (hx : x ∈ D) :
    freq (slots R D) x = 7 := by
  let L := R.filter fun B => x ∈ B
  have n : L.card = 11 := deg _ (dp hx)
  have s := total_hits col dp nd (dp hx)
  rw [ite_eq_left hx,deg _ (dp hx)] at s
  have eq : (∑ B ∈ L, (D ∩ B).card) +
      (∑ B ∈ L, if (D ∩ B).card = 1 then 1 else 0) = ∑ _B ∈ L, (2 : ℕ) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro B hb
    obtain ⟨br,bx⟩ := mem_filter.mp hb
    have a := cap B br
    have b : 0 < (D ∩ B).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,bx⟩⟩
    split <;> omega
  have f : L.filter (fun B => (D ∩ B).card = 1) = (slots R D).filter (fun B => x ∈ B) := by
    ext B
    simp [L,slots,and_comm,and_left_comm,and_assoc]
  change (∑ B ∈ L, (D ∩ B).card) = _ at s
  rw [s,← sum_filter,f,sum_const,sum_const,smul_eq_mul,smul_eq_mul,n] at eq
  unfold freq
  omega

private theorem one_left {R S : Finset (Finset W)} {D : Finset W}
    {F : Finset (Finset (Finset W))} (nf : F.card = 6)
    (si : ∀ H ∈ F, H \ S ⊆ slots R D)
    (sep : ∀ H ∈ F, ∀ K ∈ F, ∀ X ∈ H \ S, X ∈ K → H = K)
    (avoid : ∀ X ∈ slots R D, X ∉ S)
    (x : W) (seven : freq (slots R D) x = 7)
    (one : ∀ H ∈ F, freq (H \ S) x = 1) :
    freq (slots R D \ F.biUnion id) x = 1 := by
  let L := (slots R D).filter fun B => x ∈ B
  have pick (H : Finset (Finset W)) :
      ∃ X, H ∈ F → (H \ S).filter (fun B => x ∈ B) = {X} := by
    by_cases h : H ∈ F
    · obtain ⟨X,e⟩ := card_eq_one.mp (one H h)
      exact ⟨X,fun _ => e⟩
    · exact ⟨∅,fun e => (h e).elim⟩
  choose f hf using pick
  have hit (H) (h : H ∈ F) : f H ∈ H \ S ∧ x ∈ f H :=
    mem_filter.mp (show f H ∈ (H \ S).filter (fun B => x ∈ B) by rw [hf H h]; simp)
  have sub : F.image f ⊆ L := by
    intro X hx
    obtain ⟨H,h,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨si H h (hit H h).1,(hit H h).2⟩
  have n : (F.image f).card = 6 := by
    rw [card_image_of_injOn,nf]
    intro H h K k e
    exact sep H h K k _ (hit H h).1 (e.symm ▸ (mem_sdiff.mp (hit K k).1).1)
  have e : (slots R D \ F.biUnion id).filter (fun B => x ∈ B) = L \ F.image f := by
    ext X
    rw [mem_filter,mem_sdiff,mem_sdiff]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨mem_filter.mpr ⟨a,c⟩,?_⟩
      intro u
      obtain ⟨H,h,rfl⟩ := mem_image.mp u
      exact b (mem_biUnion.mpr ⟨H,h,(mem_sdiff.mp (hit H h).1).1⟩)
    · rintro ⟨l,b⟩
      obtain ⟨a,c⟩ := mem_filter.mp l
      refine ⟨⟨a,?_⟩,c⟩
      intro u
      obtain ⟨H,h,xh⟩ := mem_biUnion.mp u
      have t : X ∈ (H \ S).filter fun B => x ∈ B :=
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨xh,avoid X a⟩,c⟩
      rw [hf H h,mem_singleton] at t
      exact b (mem_image.mpr ⟨H,h,t.symm⟩)
  unfold freq
  rw [e,card_sdiff_of_subset sub,n,show L.card = 7 from seven]

private theorem slot_has {R : Finset (Finset W)} {D X : Finset W} (h : X ∈ slots R D) :
    ∃ d ∈ D, d ∈ X := by
  obtain ⟨d,k⟩ := card_pos.mp (show 0 < (D ∩ X).card by rw [(mem_filter.mp h).2]; decide)
  exact ⟨d,mem_inter.mp k⟩

private theorem overlap {P D : Finset W} {R S H K : Finset (Finset W)}
    (n : (H \ S).card = 3) (sl : H \ S ⊆ slots R D)
    (dt : D ⊆ triples P K)
    (cap : ∀ X ∈ H \ S, (triples P K ∩ X).card ≤ 2)
    {Q T : Finset W} (td : Disjoint T D) (tt : T ⊆ triples P K)
    (hit : ∀ x ∈ Q, freq (H \ S) x = 2) : (Q ∩ T).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xq,xt⟩ := mem_inter.mp hx
  obtain ⟨yq,yt⟩ := mem_inter.mp hy
  let U := (H \ S).filter fun B => x ∈ B
  let V := (H \ S).filter fun B => y ∈ B
  have u : U.card = 2 := hit x xq
  have v : V.card = 2 := hit y yq
  have w : (U ∪ V).card ≤ 3 :=
    (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans n.le
  have e := card_union_add_card_inter U V
  obtain ⟨X,hxv⟩ := card_pos.mp (show 0 < (U ∩ V).card by omega)
  obtain ⟨a,b⟩ := mem_inter.mp hxv
  obtain ⟨xs,xx⟩ := mem_filter.mp a
  have yy := (mem_filter.mp b).2
  obtain ⟨d,dd,dx⟩ := slot_has (sl xs)
  have xd : x ≠ d := fun g => disjoint_left.mp td xt (g.symm ▸ dd)
  have yd : y ≠ d := fun g => disjoint_left.mp td yt (g.symm ▸ dd)
  by_contra ne
  have l : ({x,y,d} : Finset W) ⊆ triples P K ∩ X :=
    insert_subset (mem_inter.mpr ⟨tt xt,xx⟩) (insert_subset (mem_inter.mpr ⟨tt yt,yy⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨dt dd,dx⟩)))
  have bad := (card_le_card l).trans (cap X xs)
  simp [ne,xd,yd] at bad

private theorem outside_hits {P D : Finset W} {R S H : Finset (Finset W)}
    (col : ∀ x ∈ P, ∀ y ∈ P, y ≠ x → (R.filter fun B => x ∈ B ∧ y ∈ B).card = 2)
    (dp : D ⊆ P) (nd : D.card = 3)
    (sh : S ⊆ H) (hr : H ⊆ R) (si : H \ S ⊆ slots R D)
    (fixed : ∀ X ∈ S, (D ∩ X).card = 2)
    (dt : D ⊆ triples P H)
    (cap : ∀ X ∈ R, X ∉ H → (triples P H ∩ X).card ≤ 2)
    {x : W} (xt : x ∈ triples P H) (xd : x ∉ D) (xs : freq S x = 1) :
    2 ≤ freq (slots R D \ H) x := by
  have px := (mem_filter.mp xt).1
  have xh : freq H x = 3 := (mem_filter.mp xt).2
  let L := R.filter fun B => x ∈ B
  let f := fun B : Finset W => (if B ∈ H then 1 else 0 : ℕ) +
    (if B ∈ S then 1 else 0) + (if B ∈ slots R D \ H then 1 else 0)
  have le : (∑ B ∈ L, (D ∩ B).card) ≤ ∑ B ∈ L, f B := by
    apply sum_le_sum
    intro B hb
    obtain ⟨br,bx⟩ := mem_filter.mp hb
    by_cases bh : B ∈ H
    · by_cases bs : B ∈ S
      · simp [fixed B bs,f,bh,bs]
      · have m := (mem_filter.mp (si (mem_sdiff.mpr ⟨bh,bs⟩))).2
        simp [m,f,bh,bs]
    have m : (D ∩ B).card + 1 ≤ 2 := by
      have a : insert x (D ∩ B) ⊆ triples P H ∩ B :=
        insert_subset (mem_inter.mpr ⟨xt,bx⟩) (inter_subset_inter dt (Subset.refl _))
      have b := (card_le_card a).trans (cap B br bh)
      rw [card_insert_of_notMem (by simp [xd])] at b
      exact b
    by_cases k : (D ∩ B).card = 1
    · have w : B ∈ slots R D := mem_filter.mpr ⟨br,k⟩
      simp [f,w,bh,k]
    · have e : (D ∩ B).card = 0 := by omega
      rw [e]
      exact Nat.zero_le _
  have count (U : Finset (Finset W)) (ur : U ⊆ R) :
      (∑ B ∈ L, if B ∈ U then 1 else (0 : ℕ)) = freq U x := by
    have e : L.filter (fun B => B ∈ U) = U.filter fun B => x ∈ B := by
      ext B
      simp only [L,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ur h.1,h.2⟩,h.1⟩⟩
    rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one]
    rfl
  have total : (∑ B ∈ L, (D ∩ B).card) = 6 :=
    (total_hits col dp nd px).trans (ite_eq_right xd)
  unfold f at le
  rw [total,sum_add_distrib,sum_add_distrib,count H hr,count S (sh.trans hr),
    count (slots R D \ H) (sdiff_subset.trans (filter_subset _ _)),xh,xs] at le
  omega

private theorem region_sum {P D : Finset W} {H S : Finset (Finset W)}
    (ns : S.card = 3)
    (five : ∀ X ∈ S, (triples P H ∩ X).card = 5)
    (core : D ⊆ triples P H) (fixed : ∀ X ∈ S, (D ∩ X).card = 3)
    (n : (triples P H \ D).card = 6)
    (le : ∀ x ∈ triples P H \ D, freq S x ≤ 1) :
    ∀ x ∈ triples P H \ D, freq S x = 1 := by
  let T := triples P H \ D
  have e (X : Finset W) (xs : X ∈ S) : (T ∩ X).card = 2 := by
    have a : T ∩ X = (triples P H ∩ X) \ (D ∩ X) := by
      ext x
      simp only [T,mem_sdiff,mem_inter]
      tauto
    rw [a,card_sdiff_of_subset (inter_subset_inter core (Subset.refl _)),five X xs,fixed X xs]
  have eq : (∑ x ∈ T, freq S x) = ∑ _x ∈ T, (1 : ℕ) := by
    unfold freq
    rw [← count_hits,sum_congr rfl e,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      ns,show T.card = 6 from n]
  exact (sum_eq_sum_iff_of_le le).mp eq

set_option maxHeartbeats 3000000 in
-- Count the unused rows and certify the ten points of multiplicity at least three.
private theorem finish_seventh (P D : Finset W) (p : W) (R S : Finset (Finset W))
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (ns : S.card = 3) (sr : S ⊆ R)
    (nd : D.card = 3) (dp : D ⊆ P) (pd : p ∉ D) (pp : p ∈ P)
    (ps : freq S p = 3) (ds : ∀ x ∈ D, freq S x = 2)
    (fixed : ∀ X ∈ S, (D ∩ X).card = 2)
    (fixedCore : ∀ X ∈ S, (insert p D ∩ X).card = 3)
    (low : ∀ x : W, x ∉ insert p D → freq S x ≤ 1)
    (F : Finset (Finset (Finset W))) (nf : F.card = 6)
    (valid : ∀ H ∈ F, S ⊆ H ∧ H ⊆ R ∧ H.card = 6 ∧ OddUses H)
    (si : ∀ H ∈ F, H \ S ⊆ slots R D)
    (sep : ∀ H ∈ F, ∀ K ∈ F, ∀ X ∈ H \ S, X ∈ K → H = K) :
    ∃ K ∉ F, S ⊆ K ∧ K ⊆ R ∧ K.card = 6 ∧ OddUses K := by
  classical
  let C := insert p D
  let Q := fun H => triples P H \ C
  obtain ⟨deg,col⟩ := quotient_columns P R np nr sub size pair
  have nc : C.card = 4 := by unfold C; rw [card_insert_of_notMem pd,nd]
  have cp : C ⊆ P := insert_subset pp dp
  have core (H) (h : H ∈ F) : C ⊆ triples P H := by
    obtain ⟨sh,hr,nh,o⟩ := valid H h
    intro x hx
    have a : 2 ≤ freq S x := by
      rcases mem_insert.mp hx with e | e
      · rw [e,ps]; decide
      · rw [ds _ e]
    have b := freq_sub sh x
    have t := (six_row_profile P R H np nr sub size pair hr nh o).2.2.2 x (cp hx)
    change freq H x = 0 ∨ freq H x = 1 ∨ freq H x = 3 at t
    exact mem_filter.mpr ⟨cp hx,show freq H x = 3 by omega⟩
  have dt (H) (h : H ∈ F) : D ⊆ triples P H := (subset_insert _ _).trans (core H h)
  have nq (H) (h : H ∈ F) : (Q H).card = 6 := by
    obtain ⟨_,hr,nh,o⟩ := valid H h
    have t : (triples P H).card = 10 :=
      (six_row_profile P R H np nr sub size pair hr nh o).2.2.1
    unfold Q
    rw [card_sdiff_of_subset (core H h),t,nc]
  have profile (H) (h : H ∈ F) := hit_profile P R H np nr sub size pair
    (valid H h).2.1 (valid H h).2.2.1 (valid H h).2.2.2
  have qs (H) (h : H ∈ F) : ∀ x ∈ Q H, freq S x = 1 := by
    have sh := (valid H h).1
    exact region_sum ns (fun X xs => (profile H h X (sr xs)).1 (sh xs))
      (core H h) fixedCore (nq H h) (fun x hx => low x (mem_sdiff.mp hx).2)
  have sepQ (H) (h : H ∈ F) (K) (k : K ∈ F) (ne : H ≠ K) :
      (Q H ∩ Q K).card ≤ 1 := by
    have n : (H \ S).card = 3 := by
      rw [card_sdiff_of_subset (valid H h).1,(valid H h).2.2.1,ns]
    apply overlap n (si H h) (dt K k)
    · intro X xh
      exact (profile K k X ((valid H h).2.1 (mem_sdiff.mp xh).1)).2
        (fun xk => ne (sep H h K k X xh xk))
    · exact disjoint_left.mpr fun x hx dx =>
        (mem_sdiff.mp hx).2 (mem_insert_of_mem dx)
    · exact sdiff_subset
    · intro x hx
      have t : freq H x = 3 := (mem_filter.mp (mem_sdiff.mp hx).1).2
      have a := freq_sub (valid H h).1 x
      rw [qs H h x hx,t] at a
      omega
  obtain ⟨T,nt,t⟩ := exclusive_points nf Q nq sepQ
  let N := slots R D \ F.biUnion id
  have avoid (X) (a : X ∈ slots R D) : X ∉ S := by
    intro xs
    have m := (mem_filter.mp a).2
    rw [fixed X xs] at m
    contradiction
  have cap (X) (xr : X ∈ R) : (D ∩ X).card ≤ 2 := by
    obtain ⟨H,h⟩ := card_pos.mp (show 0 < F.card by omega)
    by_cases xs : X ∈ S
    · exact (fixed X xs).le
    by_cases xh : X ∈ H
    · rw [(mem_filter.mp (si H h (mem_sdiff.mpr ⟨xh,xs⟩))).2]; decide
    exact (card_le_card (inter_subset_inter (dt H h) (Subset.refl _))).trans
      ((profile H h X xr).2 xh)
  have dn (x) (dx : x ∈ D) : freq N x = 1 := by
    apply one_left nf si sep avoid x (slot_count col deg dp nd cap x dx)
    intro H h
    have a := freq_sub (valid H h).1 x
    have b : freq H x = 3 := (mem_filter.mp (dt H h dx)).2
    rw [ds x dx,b] at a
    omega
  have nn : N.card = 3 := by
    have a (B) (b : B ∈ N) : (D ∩ B).card = 1 := (mem_filter.mp (mem_sdiff.mp b).1).2
    have e := count_hits N D
    unfold freq at dn
    rw [sum_congr rfl a,sum_congr rfl dn,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,nd,mul_one] at e
    exact e
  have nr' : N ⊆ R := sdiff_subset.trans (filter_subset _ _)
  have dis : Disjoint N S := disjoint_left.mpr fun X nx => avoid X (mem_sdiff.mp nx).1
  have tc : Disjoint T C := by
    rw [disjoint_left]
    intro x tx
    obtain ⟨H,_,q,_⟩ := t x tx
    exact (mem_sdiff.mp q).2
  have tp : T ⊆ P := by
    intro x tx
    obtain ⟨H,_,q,_⟩ := t x tx
    exact (mem_filter.mp (mem_sdiff.mp q).1).1
  have tn (x) (tx : x ∈ T) : 2 ≤ freq N x := by
    obtain ⟨H,h,q,uniq⟩ := t x tx
    obtain ⟨sh,hr,nh,o⟩ := valid H h
    have xt := (mem_sdiff.mp q).1
    have xd : x ∉ D := fun dx => (mem_sdiff.mp q).2 (mem_insert_of_mem dx)
    have a := outside_hits col dp nd sh hr (si H h) fixed (dt H h)
      (fun X xr => (profile H h X xr).2) xt xd (qs H h x q)
    apply a.trans
    apply card_le_card
    intro X hx
    obtain ⟨b,bx⟩ := mem_filter.mp hx
    obtain ⟨l,xh⟩ := mem_sdiff.mp b
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨l,?_⟩,bx⟩
    intro used
    obtain ⟨K,k,xk⟩ := mem_biUnion.mp used
    obtain ⟨sk,kr,nk,ok⟩ := valid K k
    have pos : 0 < freq (K \ S) x :=
      card_pos.mpr ⟨X,mem_filter.mpr ⟨mem_sdiff.mpr ⟨xk,avoid X l⟩,bx⟩⟩
    have e := freq_sub sk x
    rw [qs H h x q] at e
    have v := (six_row_profile P R K np nr sub size pair kr nk ok).2.2.2 x (tp tx)
    change freq K x = 0 ∨ freq K x = 1 ∨ freq K x = 3 at v
    have same := uniq K k (mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨tp tx,show freq K x = 3 by omega⟩,(mem_sdiff.mp q).2⟩)
    exact xh (same.symm ▸ xk)
  have kn : (N ∪ S).card = 6 := by rw [card_union_of_disjoint dis,nn,ns]
  have kr := union_subset nr' sr
  refine ⟨N ∪ S,?_,subset_union_right,kr,kn,?_⟩
  · intro h
    obtain ⟨X,a⟩ := card_pos.mp (show 0 < N.card by omega)
    exact (mem_sdiff.mp a).2 (mem_biUnion.mpr ⟨N ∪ S,h,mem_union_left _ a⟩)
  apply ten_force (T := T ∪ C) (P := P) (fun X a => sub X (kr a))
    (fun X a => size X (kr a)) (fun X a Y b => pair X (kr a) Y (kr b)) kn
    (union_subset tp cp) (by rw [card_union_of_disjoint tc,nt,nc])
  intro x hx
  have e := freq_sub (show S ⊆ N ∪ S from subset_union_right) x
  have diff : (N ∪ S) \ S = N := by
    ext X
    have a := fun h : X ∈ N => disjoint_left.mp dis h
    simp only [mem_sdiff,mem_union]
    tauto
  rw [diff] at e
  rcases mem_union.mp hx with tx | cx
  · obtain ⟨H,h,q,_⟩ := t x tx
    have u := tn x tx
    rw [qs H h x q] at e
    omega
  rcases mem_insert.mp cx with rfl | dx
  · rw [ps] at e
    omega
  · rw [dn x dx,ds x dx] at e
    omega

private theorem freq_three (A B C : Finset W) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (x : W) : freq {A,B,C} x =
    (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) + (if x ∈ C then 1 else 0) := by
  have upd (D : Finset (Finset W)) (T : Finset W) (h : T ∉ D) :
      freq (insert T D) x = freq D x + if x ∈ T then 1 else 0 := by
    by_cases m : x ∈ T <;> simp [freq,filter_insert,m,h]
  rw [upd _ A (by simp [ab,ac]),upd _ B (by simp [bc])]
  have e : freq {C} x = if x ∈ C then 1 else 0 := by
    simpa [show freq (∅ : Finset (Finset W)) x = 0 by simp [freq]] using upd ∅ C (by simp)
  rw [e]
  omega

set_option maxHeartbeats 4000000 in
-- Identify the three noncentral intersections and check the geometry of each extension.
theorem six_force_seventh (P : Finset W) (R : Finset (Finset W)) (A B C : Finset W)
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (F : Finset (Finset (Finset W))) (valid : ∀ H ∈ F, ConcurrentSix R A B C H) :
    F.card = 6 → ∃ K ∉ F, ConcurrentSix R A B C K := by
  classical
  intro nf
  obtain ⟨H,hH⟩ := card_pos.mp (show 0 < F.card by omega)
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
  let S : Finset (Finset W) := {A,B,C}
  let D : Finset W := {x,y,z}
  have sr : S ⊆ R := sh.trans hr
  have ns : S.card = 3 := by simp [S,ab,ac,bc]
  have nd : D.card = 3 := by simp [D,xy,xz,yz]
  have dp : D ⊆ P := insert_subset px (insert_subset py (singleton_subset_iff.mpr pz))
  have pd : p ∉ D := by simp [D,xp.symm,yp.symm,zp.symm]
  have fr := freq_three A B C ab ac bc
  have ps : freq S p = 3 := by simp [S,fr,pa,pb,pc]
  have ds : ∀ i ∈ D, freq S i = 2 := by
    have xc : x ∉ C := xc
    intro i hi
    simp only [D,mem_insert,mem_singleton] at hi
    rcases hi with e | e | e <;> subst i <;> simp [S,fr,ax,bx,xc,ay,yb,cy,za,bz,cz]
  have fixed (X) (a : X ∈ S) : (D ∩ X).card = 2 := by
    simp only [S,mem_insert,mem_singleton] at a
    rcases a with e | e | e <;> subst X
    · have e : D ∩ A = {x,y} := by
        ext i
        by_cases g : i = x
        · subst i; simp [D,ax]
        by_cases f : i = y
        · subst i; simp [D,ay]
        simp [D,g,f]
        rintro rfl
        exact za
      rw [e,card_pair xy]
    · have e : D ∩ B = {x,z} := by
        ext i
        by_cases g : i = x
        · subst i; simp [D,bx]
        by_cases f : i = z
        · subst i; simp [D,bz]
        simp [D,g,f]
        rintro rfl
        exact yb
      rw [e,card_pair xz]
    · have e : D ∩ C = {y,z} := by
        ext i
        by_cases g : i = y
        · subst i; simp [D,cy]
        by_cases f : i = z
        · subst i; simp [D,cz]
        simp [D,g,f]
        rintro rfl
        exact xc
      rw [e,card_pair yz]
  have fc (X) (a : X ∈ S) : (insert p D ∩ X).card = 3 := by
    have u : p ∈ X := by
      simp only [S,mem_insert,mem_singleton] at a
      rcases a with e | e | e <;> subst X <;> assumption
    have e : insert p D ∩ X = insert p (D ∩ X) := by ext i; simp; grind
    rw [e,card_insert_of_notMem (by simp [pd]),fixed X a]
  have low (i : W) (a : i ∉ insert p D) : freq S i ≤ 1 := by
    simp only [D,mem_insert,mem_singleton,not_or] at a
    have t : i ∉ A ∩ B := by simp [b,a.1,a.2.1]
    have v : i ∉ A ∩ C := by simp [c,a.1,a.2.2.1]
    have w : i ∉ B ∩ C := by simp [d,a.1,a.2.2.2]
    unfold S
    rw [fr]
    simp only [mem_inter] at t v w
    split_ifs <;> first | decide | tauto
  have val (K) (k : K ∈ F) : S ⊆ K ∧ K ⊆ R ∧ K.card = 6 ∧ OddUses K :=
    (valid K k).2.2.2.2
  have si (K) (k : K ∈ F) : K \ S ⊆ slots R D := by
    obtain ⟨sk,kr,nk,ok⟩ := val K k
    have a : A ∈ K := sk (by simp [S])
    have bb : B ∈ K := sk (by simp [S])
    have cc : C ∈ K := sk (by simp [S])
    have single (X) (h : X ∈ K \ S) : (D ∩ X).card ≤ 1 := by
      obtain ⟨xh,xs⟩ := mem_sdiff.mp h
      have xa : X ≠ A := by rintro rfl; simp [S] at xs
      have xb : X ≠ B := by rintro rfl; simp [S] at xs
      have xC : X ≠ C := by rintro rfl; simp [S] at xs
      have eq (U) (uk : U ∈ K) (ne : X ≠ U) (i j : W) (ij : i ≠ j)
          (ui : i ∈ U) (uj : j ∈ U) (xi : i ∈ X) (xj : j ∈ X) : U ∩ X = {i,j} := by
        symm
        apply eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨ui,xi⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨uj,xj⟩)))
        rw [pair U (kr uk) X (kr xh) ne.symm,card_pair ij]
      have exy (u : x ∈ X) (v : y ∈ X) : False :=
        triangle_free sub pair col kr nk ok a bb cc xh ab ac bc xs b c
          (eq A a xa x y xy ax ay u v) xp yp xy
      have exz (u : x ∈ X) (v : z ∈ X) : False :=
        triangle_free sub pair col kr nk ok bb a cc xh ab.symm bc ac
          (by simp [xa,xb,xC]) ((inter_comm B A).trans b) d
          (eq B bb xb x z xz bx bz u v) xp zp xz
      have eyz (u : y ∈ X) (v : z ∈ X) : False :=
        triangle_free sub pair col kr nk ok cc a bb xh ac.symm bc.symm ab
          (by simp [xa,xb,xC]) ((inter_comm C A).trans c) ((inter_comm C B).trans d)
          (eq C cc xC y z yz cy cz u v) yp zp yz
      apply card_le_one.mpr
      intro i hi j hj
      simp only [D,mem_inter,mem_insert,mem_singleton] at hi hj
      grind
    have total (i) (di : i ∈ D) : freq (K \ S) i = 1 := by
      have e := freq_sub sk i
      have u := (six_row_profile P R K np nr sub size pair kr nk ok).2.2.2 i (dp di)
      change freq K i = 0 ∨ freq K i = 1 ∨ freq K i = 3 at u
      rw [ds _ di] at e
      omega
    have equal : (∑ X ∈ K \ S, (D ∩ X).card) = ∑ _X ∈ K \ S, (1 : ℕ) := by
      unfold freq at total
      rw [count_hits,sum_congr rfl total,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
        card_sdiff_of_subset sk,nk,ns,nd]
    intro X xk
    exact mem_filter.mpr ⟨kr (mem_sdiff.mp xk).1,(sum_eq_sum_iff_of_le single).mp equal X xk⟩
  have sep (I) (i : I ∈ F) (J) (j : J ∈ F) (X) (xh : X ∈ I \ S) (xj : X ∈ J) : I = J := by
    obtain ⟨xi,xs⟩ := mem_sdiff.mp xh
    obtain ⟨isub,ir,ni,oi⟩ := val I i
    obtain ⟨jsub,jr,nj,oj⟩ := val J j
    let U := insert X S
    have nu : U.card = 4 := by unfold U; rw [card_insert_of_notMem xs,ns]
    have u : U ⊆ I := insert_subset xi isub
    have v : U ⊆ J := insert_subset xj jsub
    have le := two_row_unique P R U np nr sub size pair (u.trans ir) nu {I \ U,J \ U}
      (by
        intro T ht
        rw [mem_insert,mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact remainderPair ir u nu ni oi
        · exact remainderPair jr v nu nj oj)
    have diff : I \ U = J \ U := card_le_one.mp le _ (by simp) _ (by simp)
    exact (sdiff_union_of_subset u).symm.trans
      ((congrArg (fun T => T ∪ U) diff).trans (sdiff_union_of_subset v))
  obtain ⟨K,k,rest⟩ := finish_seventh P D p R S np nr sub size pair ns sr nd dp pd
    (sub A ar pa) ps ds fixed fc low F nf val si sep
  exact ⟨K,k,ab,ac,bc,⟨p,pa,pb,pc⟩,rest⟩

end CPECCBridge.Biplane
