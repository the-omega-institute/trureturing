/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorIncidence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorIncidence
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The exterior incidence blocks of a seven-point closure have degree one or two. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SevenPointClosure

/-! Exterior incidence from Research 23, comment 7889221370. -/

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

def exteriorBlock (P D : Finset W) (R K : Finset (Finset W)) : Prop :=
  (∀ A ∈ K, (D ∩ A).card = 4) ∧
  (∀ B ∈ R \ K, (D ∩ B).card = 1) ∧
  (∀ y ∈ P \ D, (K.filter fun A => y ∈ A).card = 1) ∧
  ∀ x ∈ D, ∀ A ∈ K,
    let L := (R \ K).filter fun B => x ∈ B
    let T := A \ D
    let n := if x ∈ A then 1 else 2
    L.card = 7 ∧ T.card = 7 ∧
    (∀ B ∈ L, (T ∩ B).card = n) ∧
    ∀ y ∈ T, (L.filter fun B => y ∈ B).card = n

private theorem difference_count {α : Type*} [DecidableEq α]
    {U V : Finset α} (h : V ⊆ U) (f : α → Prop) [DecidablePred f] :
    ((U \ V).filter f).card = (U.filter f).card - (V.filter f).card := by
  have e : (U \ V).filter f = U.filter f \ V.filter f := by
    ext x
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [e,card_sdiff_of_subset (filter_subset_filter _ h)]

set_option maxHeartbeats 1200000 in
-- Count point incidences on all rows through y, then subtract the core incidences.
theorem exterior_incidence (P : Finset W) (R : Finset (Finset W))
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (D : Finset W) (dp : D ⊆ P) (nd : D.card = 7)
    (H : Finset (Finset W)) (hr : H ⊆ R) (hit : ∀ A ∈ H, (D ∩ A).card = 4)
    (nh : H.card = 6) :
    ∃ K, H ⊆ K ∧ K ⊆ R ∧ K.card = 7 ∧ exteriorBlock P D R K := by
  obtain ⟨X,hx,h4,h1⟩ := seven_point_closure P R np nr sub size pair D dp nd H hr hit nh
  obtain ⟨xr,xh⟩ := mem_sdiff.mp hx
  let K := insert X H
  have kr : K ⊆ R := insert_subset xr hr
  have four (A) (ak : A ∈ K) : (D ∩ A).card = 4 := by
    rcases mem_insert.mp ak with e | h
    · rw [e,h4]
    · exact hit A h
  have one (B) (bk : B ∈ R \ K) : (D ∩ B).card = 1 := by
    simp only [K,mem_sdiff,mem_insert,not_or] at bk
    exact h1 B (mem_sdiff.mpr ⟨bk.1,bk.2.2⟩) bk.2.1
  obtain ⟨deg,col⟩ := quotient_columns P R np nr sub size pair
  have mult (y) (py : y ∈ P) :
      (K.filter fun A => y ∈ A).card = if y ∈ D then 4 else 1 := by
    let F := R.filter fun A => y ∈ A
    have nf : F.card = 11 := deg y py
    have e : F.filter (fun A => A ∈ K) = K.filter fun A => y ∈ A := by
      ext A
      simp only [F,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨kr h.1,h.2⟩,h.1⟩⟩
    have s : (∑ B ∈ F, (D ∩ B).card) = 11 + (K.filter fun A => y ∈ A).card * 3 := by
      calc
        _ = ∑ B ∈ F, (1 + if B ∈ K then 3 else (0 : ℕ)) := by
          apply sum_congr rfl
          intro B hb
          split
          · exact four B (by assumption)
          · exact one B (mem_sdiff.mpr ⟨(mem_filter.mp hb).1,by assumption⟩)
        _ = _ := by
          rw [sum_add_distrib,← sum_filter,e,sum_const,sum_const,smul_eq_mul,smul_eq_mul,nf,mul_one]
    have c (i) (di : i ∈ D) (ne : i ≠ y) : (F.filter fun A => i ∈ A).card = 2 := by
      unfold F
      rw [filter_filter,col y py i (dp di) ne]
    rw [count_hits] at s
    by_cases dy : y ∈ D
    · have yy : (F.filter fun A => y ∈ A).card = 11 := by simp [F,filter_filter,deg y py]
      rw [← add_sum_erase D _ dy,yy,sum_congr rfl (g := fun _ => 2)
        (fun i hi => c i (mem_of_mem_erase hi) (mem_erase.mp hi).1),
        sum_const,smul_eq_mul,card_erase_of_mem dy,nd] at s
      rw [ite_eq_left dy]
      omega
    · rw [sum_congr rfl (g := fun _ => 2) (fun i hi => c i hi (by rintro rfl; contradiction)),
        sum_const,smul_eq_mul,nd] at s
      rw [ite_eq_right dy]
      omega
  have outside (y) (hy : y ∈ P \ D) : (K.filter fun A => y ∈ A).card = 1 := by
    rw [mult y (mem_sdiff.mp hy).1,ite_eq_right (mem_sdiff.mp hy).2]
  refine ⟨K,subset_insert _ _,kr,by unfold K; rw [card_insert_of_notMem xh,nh],
    four,one,outside,?_⟩
  intro x dx A ak L T n
  have ar := kr ak
  refine ⟨?_,?_,?_,?_⟩
  · unfold L
    rw [difference_count kr,deg x (dp dx),mult x (dp dx),ite_eq_left dx]
  · unfold T
    rw [card_sdiff,four A ak,size A ar]
  · intro B bl
    obtain ⟨bk,bx⟩ := mem_filter.mp bl
    have b := mem_sdiff.mp bk
    have eq : D ∩ B = {x} := by
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨dx,bx⟩))
      rw [one B bk,card_singleton]
    have t : T ∩ B = (A ∩ B) \ {x} := by
      rw [← eq]
      ext z
      simp only [T,mem_inter,mem_sdiff]
      tauto
    have ne : A ≠ B := fun e => b.2 (e ▸ ak)
    rw [t,sdiff_singleton_eq_erase]
    by_cases ax : x ∈ A
    · rw [card_erase_of_mem (mem_inter.mpr ⟨ax,bx⟩),pair A ar B b.1 ne]
      simp [n,ax]
    · rw [erase_eq_of_notMem (by simp [ax]),pair A ar B b.1 ne]
      simp [n,ax]
  · intro y yt
    obtain ⟨ya,yd⟩ := mem_sdiff.mp yt
    have py := sub A ar ya
    have eq : K.filter (fun B => y ∈ B) = {A} := by
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨ak,ya⟩))
      rw [outside y (mem_sdiff.mpr ⟨py,yd⟩),card_singleton]
    have e : K.filter (fun B => x ∈ B ∧ y ∈ B) = ({A} : Finset (Finset W)).filter
        (fun B => x ∈ B) := by
      rw [← eq,filter_filter]
      simp only [and_comm]
    unfold L
    rw [filter_filter,difference_count kr,col x (dp dx) y py (by rintro rfl; contradiction),e]
    have k : (({A} : Finset (Finset W)).filter (fun B => x ∈ B)).card =
        if x ∈ A then 1 else 0 := by
      by_cases a : x ∈ A
      · have u : ({A} : Finset (Finset W)).filter (fun B => x ∈ B) = {A} := by
          ext B
          simp
          rintro rfl
          exact a
        rw [u,card_singleton,ite_eq_left a]
      · have u : ({A} : Finset (Finset W)).filter (fun B => x ∈ B) = ∅ := by
          ext B
          simp
          rintro rfl
          exact a
        rw [u,card_empty,ite_eq_right a]
    rw [k]
    unfold n
    split <;> decide

end CPECCBridge.Biplane
