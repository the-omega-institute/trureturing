/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowCompletion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowCompletion
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Four biplane rows have at most two unordered odd-use completions. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OddRowCompletion
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SixRowProfile

/-! Two-row completions from Research 23, comment 7845643989. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

variable {W : Type*} [DecidableEq W]

def CompletesTwo (R S T : Finset (Finset W)) : Prop :=
  ∃ X ∈ R, ∃ Y ∈ R, X ∉ S ∧ Y ∉ S ∧ X ≠ Y ∧
    T = {X,Y} ∧ OddUses (insert X (insert Y S))

private def evenOn (S : Finset (Finset W)) (A : Finset W) :=
  A.filter fun x => ((S.filter fun B => x ∈ B).card : ZMod 2) = 0

private theorem split_trace {S : Finset (Finset W)} {A X Y : Finset W}
    (ha : A ∈ S) (xs : X ∉ S) (ys : Y ∉ S) (ne : X ≠ Y)
    (o : OddUses (insert X (insert Y S))) (x : W) (ax : x ∈ A) :
    x ∈ evenOn S A ↔ (x ∈ X ∧ x ∉ Y) ∨ (x ∈ Y ∧ x ∉ X) := by
  have fresh : X ∉ insert Y S := by simp [ne,xs]
  have h := (odd_insert_iff _ _ fresh).mp o A (mem_insert_of_mem ha) x ax
  simp only [evenOn,mem_filter,ax,true_and]
  rw [h]
  by_cases b : x ∈ Y
  · have test : ∀ t : ZMod 2, t = 0 ↔ ¬ t + 1 = 0 := by decide
    rw [filter_insert, ite_eq_left b, card_insert_of_notMem (by simp [ys]), Nat.cast_add,
      Nat.cast_one]
    simp only [b,not_true_eq_false,and_false,true_and,false_or]
    exact test _
  · simp [filter_insert,b]

private theorem anchor {P : Finset W} {R S T : Finset (Finset W)}
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (incl : S ⊆ R) (ns : S.card = 4) (t : CompletesTwo R S T) :
    ∃ A ∈ S, (evenOn S A).card = 4 := by
  obtain ⟨X,xr,Y,yr,xs,ys,ne,_,o⟩ := t
  have hsub : insert X (insert Y S) ⊆ R :=
    insert_subset xr (insert_subset yr incl)
  have n : (insert X (insert Y S)).card = 6 := by
    rw [card_insert_of_notMem (by simp [ne,xs]),card_insert_of_notMem ys,ns]
  obtain ⟨_,_,_,profile⟩ := six_row_profile P R _ np nr sub size pair hsub n o
  obtain ⟨u,v,_,eq⟩ := card_eq_two.mp (pair X xr Y yr ne)
  have small (z : W) (h : z ∈ X ∩ Y) : (S.filter fun B => z ∈ B).card ≤ 1 := by
    obtain ⟨hx,hy⟩ := mem_inter.mp h
    have bound := profile z (sub X xr hx)
    simp [filter_insert,hx,hy,ne,xs,ys] at bound
    omega
  have su := small u (by simp [eq])
  have sv := small v (by simp [eq])
  have pick : ∃ A ∈ S, u ∉ A ∧ v ∉ A := by
    by_contra! bad
    have le : S ⊆ (S.filter fun B => u ∈ B) ∪ (S.filter fun B => v ∈ B) := by
      intro B hb
      by_cases h : u ∈ B
      · exact mem_union_left _ (mem_filter.mpr ⟨hb,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hb,bad B hb h⟩)
    have := (card_le_card le).trans (card_union_le _ _)
    omega
  obtain ⟨A,ha,au,av⟩ := pick
  have dis : Disjoint (A ∩ X) (A ∩ Y) := by
    rw [disjoint_left]
    intro z hx hy
    have hz : z ∈ X ∩ Y := mem_inter.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp hy).2⟩
    rw [eq,mem_insert,mem_singleton] at hz
    exact hz.elim (fun e => au (e ▸ (mem_inter.mp hx).1)) (fun e => av (e ▸ (mem_inter.mp hx).1))
  have trace : evenOn S A = (A ∩ X) ∪ (A ∩ Y) := by
    ext z
    by_cases az : z ∈ A
    · have no := fun (a : z ∈ X) (b : z ∈ Y) =>
        disjoint_left.mp dis (mem_inter.mpr ⟨az,a⟩) (mem_inter.mpr ⟨az,b⟩)
      rw [split_trace ha xs ys ne o z az,mem_union,mem_inter,mem_inter]
      tauto
    · simp [evenOn,az]
  refine ⟨A,ha,?_⟩
  rw [trace,card_union_of_disjoint dis,pair A (incl ha) X xr (fun e => xs (e ▸ ha)),
    pair A (incl ha) Y yr (fun e => ys (e ▸ ha))]

private theorem forbidden {S : Finset (Finset W)} {A : Finset W}
    (ha : A ∈ S) (ns : S.card = 4) (n : (evenOn S A).card = 4) :
    ∃ p ∈ evenOn S A, ∃ q ∈ evenOn S A, p ≠ q ∧
      ∃ B ∈ S, B ≠ A ∧ p ∈ B ∧ q ∈ B := by
  have pick (x : W) : ∃ B : Finset W, x ∈ evenOn S A → B ∈ S.erase A ∧ x ∈ B := by
    by_cases h : x ∈ evenOn S A
    · obtain ⟨ax,even⟩ := mem_filter.mp h
      have other : ∃ B ∈ S.erase A, x ∈ B := by
        by_contra! bad
        have eq : S.filter (fun B => x ∈ B) = {A} := by
          ext B
          rw [mem_filter,mem_singleton]
          constructor
          · rintro ⟨hb,xb⟩
            by_contra ne
            exact bad B (mem_erase.mpr ⟨ne,hb⟩) xb
          · rintro rfl
            exact ⟨ha,ax⟩
        rw [eq] at even
        simp at even
      obtain ⟨B,hb,xb⟩ := other
      exact ⟨B,fun _ => ⟨hb,xb⟩⟩
    · exact ⟨A,fun e => (h e).elim⟩
  choose f hf using pick
  have lt : (S.erase A).card < (evenOn S A).card := by rw [card_erase_of_mem ha,ns,n]; decide
  obtain ⟨p,hp,q,hq,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to lt
    (f := f) (fun x hx => (hf x hx).1)
  obtain ⟨ba,hb⟩ := mem_erase.mp (hf p hp).1
  exact ⟨p,hp,q,hq,ne,f p,hb,ba,(hf p hp).2,by rw [eq]; exact (hf q hq).2⟩

private theorem partner {R S T : Finset (Finset W)} {A : Finset W} {p : W}
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (ar : A ∈ R) (ha : A ∈ S) (n : (evenOn S A).card = 4)
    (hp : p ∈ evenOn S A) (t : CompletesTwo R S T) :
    ∃ z ∈ evenOn S A, z ≠ p ∧ ∃ X ∈ R, ∃ Y ∈ R, X ∉ S ∧ Y ∉ S ∧ X ≠ Y ∧
      T = {X,Y} ∧ OddUses (insert Y (insert X S)) ∧ p ∈ X ∧ z ∈ X := by
  obtain ⟨X,xr,Y,yr,xs,ys,ne,eq,o⟩ := t
  have ap := (mem_filter.mp hp).1
  have pick : ∃ U ∈ R, ∃ V ∈ R, U ∉ S ∧ V ∉ S ∧ U ≠ V ∧ T = {U,V} ∧
      OddUses (insert V (insert U S)) ∧ p ∈ U := by
    rcases (split_trace ha xs ys ne o p ap).mp hp with h | h
    · exact ⟨X,xr,Y,yr,xs,ys,ne,eq,by rw [insert_comm]; exact o,h.1⟩
    · exact ⟨Y,yr,X,xr,ys,xs,ne.symm,eq.trans (pair_comm _ _),o,h.1⟩
  obtain ⟨U,ur,V,vr,us,vs,uv,tu,ov,pu⟩ := pick
  have au := pair A ar U ur (fun e => us (e ▸ ha))
  have av := pair A ar V vr (fun e => vs (e ▸ ha))
  have cover : evenOn S A = (A ∩ U) ∪ (A ∩ V) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      have az := (mem_filter.mp hz).1
      rcases (split_trace ha vs us uv.symm ov z az).mp hz with h | h
      · exact mem_union_right _ (mem_inter.mpr ⟨az,h.1⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨az,h.1⟩)
    · exact (card_union_le _ _).trans (by rw [au,av,n])
  have existsOther : ∃ z ∈ A ∩ U, z ≠ p := by
    by_contra! bad
    have le := card_le_card (show A ∩ U ⊆ {p} from fun z hz => mem_singleton.mpr (bad z hz))
    rw [au,card_singleton] at le
    omega
  obtain ⟨z,hz,zp⟩ := existsOther
  exact ⟨z,by rw [cover]; exact mem_union_left _ hz,zp,U,ur,V,vr,us,vs,uv,tu,ov,pu,
    (mem_inter.mp hz).2⟩

set_option maxHeartbeats 800000 in
-- Compare two choices via their partner point and the single-row completion theorem.
theorem two_row_bound (P : Finset W) (R S : Finset (Finset W))
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (incl : S ⊆ R) (ns : S.card = 4) (F : Finset (Finset (Finset W)))
    (valid : ∀ T ∈ F, CompletesTwo R S T) : F.card ≤ 2 := by
  classical
  by_cases h : F.Nonempty
  · obtain ⟨T,ht⟩ := h
    obtain ⟨A,ha,n⟩ := anchor np nr sub size pair incl ns (valid T ht)
    obtain ⟨p,hp,q,hq,pq,B,hb,ba,pb,qb⟩ := forbidden ha ns n
    have ap := (mem_filter.mp hp).1
    have unique (z : W) (hz : z ∈ evenOn S A) (zp : z ≠ p)
        (X : Finset W) (xr : X ∈ R) (xa : X ≠ A) (px : p ∈ X) (zx : z ∈ X)
        (Y : Finset W) (yr : Y ∈ R) (ya : Y ≠ A) (py : p ∈ Y) (zy : z ∈ Y) : X = Y := by
      have az := (mem_filter.mp hz).1
      have col := (quotient_columns P R np nr sub size pair).2 p (sub A (incl ha) ap)
        z (sub A (incl ha) az) zp
      have eq : ({X,A} : Finset (Finset W)) = R.filter fun C => p ∈ C ∧ z ∈ C := by
        apply eq_of_subset_of_card_le
        · intro C hc
          simp only [mem_insert,mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact mem_filter.mpr ⟨xr,px,zx⟩
          · exact mem_filter.mpr ⟨incl ha,ap,az⟩
        · simp [col,xa]
      have hy : Y ∈ R.filter fun C => p ∈ C ∧ z ∈ C := mem_filter.mpr ⟨yr,py,zy⟩
      rw [← eq,mem_insert,mem_singleton] at hy
      exact (hy.resolve_right ya).symm
    have choosePoint (U : Finset (Finset W)) :
        ∃ z : W, U ∈ F → z ∈ evenOn S A ∧ z ≠ p ∧ ∃ X ∈ R, ∃ Y ∈ R,
          X ∉ S ∧ Y ∉ S ∧ X ≠ Y ∧ U = {X,Y} ∧
          OddUses (insert Y (insert X S)) ∧ p ∈ X ∧ z ∈ X := by
      by_cases u : U ∈ F
      · obtain ⟨z,hz,rest⟩ := partner pair (incl ha) ha n hp (valid U u)
        exact ⟨z,fun _ => ⟨hz,rest⟩⟩
      · exact ⟨p,fun e => (u e).elim⟩
    choose f hf using choosePoint
    have le : F.card ≤ (((evenOn S A).erase p).erase q).card := by
      apply card_le_card_of_injOn f
      · intro U hu
        obtain ⟨hz,zp,X,xr,_,_,xs,_,_,_,_,px,zx⟩ := hf U hu
        refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨zp,hz⟩⟩
        intro e
        have same := unique q hq pq.symm X xr (fun g => xs (g.symm ▸ ha)) px
          (e ▸ zx) B (incl hb) ba pb qb
        exact xs (same.symm ▸ hb)
      · intro U hu V hv e
        obtain ⟨hz,zp,X,xr,Y,yr,xs,ys,xy,ue,oy,px,zx⟩ := hf U hu
        obtain ⟨_,_,C,cr,D,dr,cs,ds,cd,ve,od,pc,zc⟩ := hf V hv
        have same := unique (f U) hz zp X xr (fun g => xs (g.symm ▸ ha)) px zx
          C cr (fun g => cs (g.symm ▸ ha)) pc (e.symm ▸ zc)
        subst C
        have yd := odd_completion_unique P R (insert X S) np nr sub size pair
          (insert_subset xr incl) ⟨X,mem_insert_self _ _⟩ Y D yr dr
          (by simp [ys,xy.symm]) (by simp [ds,cd.symm]) oy od
        rw [ue,ve,yd]
    rw [card_erase_of_mem (mem_erase.mpr ⟨pq.symm,hq⟩),card_erase_of_mem hp,n] at le
    exact le
  · simp [not_nonempty_iff_eq_empty.mp h]

end CPECCBridge.Biplane
