/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/NonconcurrentTriple
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/NonconcurrentTriple
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Three nonconcurrent rows admit at most four odd-use six-sets. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TwoRowUniqueness

/-! Nonconcurrent extensions from Research 23, comment 7870937896. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

variable {W : Type*} [DecidableEq W]

def ExtendsTriple (R : Finset (Finset W)) (A B C : Finset W) (H : Finset (Finset W)) :=
  A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ Disjoint (A ∩ B) (A ∩ C) ∧
  ({A,B,C} : Finset (Finset W)) ⊆ H ∧ H ⊆ R ∧ H.card = 6 ∧ OddUses H

private theorem remaining {R H S : Finset (Finset W)} (hr : H ⊆ R)
    (sh : S ⊆ H) (ns : S.card = 4) (nh : H.card = 6) (o : OddUses H) :
    CompletesTwo R S (H \ S) := by
  have n : (H \ S).card = 2 := by rw [card_sdiff_of_subset sh,nh,ns]
  obtain ⟨X,Y,ne,e⟩ := card_eq_two.mp n
  obtain ⟨xh,xs⟩ := mem_sdiff.mp (show X ∈ H \ S by simp [e])
  obtain ⟨yh,ys⟩ := mem_sdiff.mp (show Y ∈ H \ S by simp [e])
  have eq := sdiff_union_of_subset sh
  rw [e,insert_union,singleton_union] at eq
  exact ⟨X,hr xh,Y,hr yh,xs,ys,ne,e,eq.symm ▸ o⟩

private theorem unique_row {R : Finset (Finset W)} {A X Y : Finset W} {x y : W}
    (col : (R.filter fun B => x ∈ B ∧ y ∈ B).card = 2)
    (ar : A ∈ R) (ax : x ∈ A) (ay : y ∈ A)
    (xr : X ∈ R) (xa : X ≠ A) (xx : x ∈ X) (xy : y ∈ X)
    (yr : Y ∈ R) (ya : Y ≠ A) (yx : x ∈ Y) (yy : y ∈ Y) : X = Y := by
  have e : ({X,A} : Finset (Finset W)) = R.filter fun B => x ∈ B ∧ y ∈ B := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_filter.mpr ⟨xr,xx,xy⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨ar,ax,ay⟩))
    · rw [col,card_pair xa]
  have h : Y ∈ R.filter fun B => x ∈ B ∧ y ∈ B := mem_filter.mpr ⟨yr,yx,yy⟩
  rw [← e,mem_insert,mem_singleton] at h
  exact (h.resolve_right ya).symm

private theorem cross {P : Finset W} {R H : Finset (Finset W)} {A B C : Finset W}
    (sub : ∀ U ∈ R, U ⊆ P)
    (col : ∀ x ∈ P, ∀ y ∈ P, y ≠ x → (R.filter fun U => x ∈ U ∧ y ∈ U).card = 2)
    (pair : ∀ U ∈ R, ∀ V ∈ R, U ≠ V → (U ∩ V).card = 2)
    (h : ExtendsTriple R A B C H) :
    ∃ p ∈ (A ∩ B) ×ˢ (A ∩ C), ∃ X ∈ H \ {A,B,C}, p.1 ∈ X ∧ p.2 ∈ X := by
  obtain ⟨ab,ac,bc,dis,sh,hr,nh,o⟩ := h
  let S : Finset (Finset W) := {A,B,C}
  have ah : A ∈ H := sh (by simp)
  have bh : B ∈ H := sh (by simp)
  have ch : C ∈ H := sh (by simp)
  have card : ((A ∩ B) ∪ (A ∩ C)).card = 4 := by
    rw [card_union_of_disjoint dis,pair A (hr ah) B (hr bh) ab,pair A (hr ah) C (hr ch) ac]
  have pick (x : W) : ∃ X : Finset W, x ∈ (A ∩ B) ∪ (A ∩ C) → X ∈ H \ S ∧ x ∈ X := by
    by_cases hx : x ∈ (A ∩ B) ∪ (A ∩ C)
    · suffices ∃ X ∈ H \ S, x ∈ X by
        obtain ⟨X,k⟩ := this
        exact ⟨X,fun _ => k⟩
      by_contra! bad
      have eq : H.filter (fun U => x ∈ U) = S.filter (fun U => x ∈ U) := by
        ext U
        simp only [mem_filter]
        exact ⟨fun ⟨hu,xu⟩ => ⟨by
          by_contra us
          exact bad U (mem_sdiff.mpr ⟨hu,us⟩) xu,xu⟩,fun ⟨us,xu⟩ => ⟨sh us,xu⟩⟩
      have ax : x ∈ A := (mem_union.mp hx).elim (fun e => (mem_inter.mp e).1)
        (fun e => (mem_inter.mp e).1)
      have odd := o A ah x ax
      rw [eq] at odd
      have two : (S.filter fun U => x ∈ U).card = 2 := by
        rcases mem_union.mp hx with b | c
        · have nc : x ∉ C := fun e => disjoint_left.mp dis b (mem_inter.mpr ⟨ax,e⟩)
          have z : ({C} : Finset (Finset W)).filter (fun U => x ∈ U) = ∅ := by
            ext U
            simp
            rintro rfl
            exact nc
          simp [S,filter_insert,ax,(mem_inter.mp b).2,z,ab]
        · have nb : x ∉ B := fun e => disjoint_left.mp dis (mem_inter.mpr ⟨ax,e⟩) c
          have z : ({C} : Finset (Finset W)).filter (fun U => x ∈ U) = {C} := by
            ext U
            simp
            rintro rfl
            exact (mem_inter.mp c).2
          simp [S,filter_insert,ax,z,nb,ac]
      rw [two] at odd
      exact absurd odd (by decide)
    · exact ⟨A,fun e => (hx e).elim⟩
  choose f hf using pick
  have lt : (H \ S).card < ((A ∩ B) ∪ (A ∩ C)).card := by
    have ns : S.card = 3 := by simp [S,ab,ac,bc]
    rw [card_sdiff_of_subset (show S ⊆ H from sh),nh,ns,card]
    decide
  obtain ⟨x,hx,y,hy,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to lt
    (f := f) (fun z hz => (hf z hz).1)
  obtain ⟨fx,xx⟩ := hf x hx
  have yy : y ∈ f x := by rw [e]; exact (hf y hy).2
  obtain ⟨fh,fs⟩ := mem_sdiff.mp fx
  have no (U : Finset W) (us : U ∈ S) (ua : U ≠ A)
      (a : x ∈ A ∩ U) (b : y ∈ A ∩ U) : False := by
    obtain ⟨ax,ux⟩ := mem_inter.mp a
    obtain ⟨ay,uy⟩ := mem_inter.mp b
    have same := unique_row (col x (sub A (hr ah) ax) y (sub A (hr ah) ay) ne.symm)
      (hr ah) ax ay (hr fh) (by rintro h; exact fs (h.symm ▸ (show A ∈ S by simp [S])))
      xx yy (hr (sh us)) ua ux uy
    exact fs (same.symm ▸ us)
  rcases mem_union.mp hx with b | c <;> rcases mem_union.mp hy with d | g
  · exact (no B (by simp [S]) ab.symm b d).elim
  · exact ⟨(x,y),mem_product.mpr ⟨b,g⟩,f x,fx,xx,yy⟩
  · exact ⟨(y,x),mem_product.mpr ⟨d,c⟩,f x,fx,yy,xx⟩
  · exact (no C (by simp [S]) ac.symm c g).elim

set_option maxHeartbeats 1000000 in
-- Compare two six-sets by recovering the same fourth row from their chosen pair.
theorem nonconcurrent_bound (P : Finset W) (R : Finset (Finset W)) (A B C : Finset W)
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (F : Finset (Finset (Finset W))) (valid : ∀ H ∈ F, ExtendsTriple R A B C H) :
    F.card ≤ 4 := by
  classical
  by_cases h : F.Nonempty
  · obtain ⟨H₀,h₀⟩ := h
    obtain ⟨ab,ac,bc,dis,sh,hr,_,_⟩ := valid H₀ h₀
    have ar : A ∈ R := hr (sh (by simp))
    have br : B ∈ R := hr (sh (by simp))
    have cr : C ∈ R := hr (sh (by simp))
    have col := (quotient_columns P R np nr sub size pair).2
    let D := (A ∩ B) ×ˢ (A ∩ C)
    have nd : D.card = 4 := by
      unfold D
      rw [card_product,pair A ar B br ab,pair A ar C cr ac]
    obtain ⟨p,_⟩ := card_pos.mp (show 0 < D.card by omega)
    have pick (H : Finset (Finset W)) : ∃ q : W × W, H ∈ F →
        q ∈ D ∧ ∃ X ∈ H \ {A,B,C}, q.1 ∈ X ∧ q.2 ∈ X := by
      by_cases k : H ∈ F
      · obtain ⟨q,hq,w⟩ := cross sub col pair (valid H k)
        exact ⟨q,fun _ => ⟨hq,w⟩⟩
      · exact ⟨p,fun e => (k e).elim⟩
    choose f hf using pick
    rw [← nd]
    apply card_le_card_of_injOn f (fun H k => (hf H k).1)
    intro H hh K hk e
    obtain ⟨q,X,xh,x,y⟩ := hf H hh
    have kv := hf K hk
    rw [← e] at kv
    obtain ⟨_,Y,yk,u,v⟩ := kv
    obtain ⟨l,r⟩ := mem_product.mp q
    have ax := (mem_inter.mp l).1
    have ay := (mem_inter.mp r).1
    have ne : (f H).2 ≠ (f H).1 := fun eq => disjoint_left.mp dis l (eq ▸ r)
    obtain ⟨xh,xs⟩ := mem_sdiff.mp xh
    obtain ⟨yk,ys⟩ := mem_sdiff.mp yk
    obtain ⟨_,_,_,_,hs,hi,hn,ho⟩ := valid H hh
    obtain ⟨_,_,_,_,ks,ki,kn,ko⟩ := valid K hk
    have same := unique_row (col _ (sub A ar ax) _ (sub A ar ay) ne)
      ar ax ay (hi xh) (by rintro rfl; simp at xs) x y
      (ki yk) (by rintro rfl; simp at ys) u v
    subst Y
    let S : Finset (Finset W) := {X,A,B,C}
    have ns : S.card = 4 := by
      unfold S
      rw [card_insert_of_notMem xs]
      simp [ab,ac,bc]
    have a : S ⊆ H := insert_subset xh hs
    have b : S ⊆ K := insert_subset yk ks
    have le := two_row_unique P R S np nr sub size pair (a.trans hi) ns {H \ S,K \ S}
      (by
        intro T ht
        rw [mem_insert,mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact remaining hi a ns hn ho
        · exact remaining ki b ns kn ko)
    have diff : H \ S = K \ S := card_le_one.mp le _ (by simp) _ (by simp)
    exact (sdiff_union_of_subset a).symm.trans
      ((congrArg (fun T => T ∪ S) diff).trans (sdiff_union_of_subset b))
  · simp [not_nonempty_iff_eq_empty.mp h]

end CPECCBridge.Biplane
