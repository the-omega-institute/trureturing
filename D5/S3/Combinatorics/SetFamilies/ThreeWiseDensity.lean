/- GID: D5/S3/Combinatorics/SetFamilies/ThreeWiseDensity
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transfer the four-point hole or density bound from compressed families to the original family. -/

import D5.S3.Combinatorics.SetFamilies.ThreeWiseSlices

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct

open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit (Family covering)


private def ThreeWiseUnion {n : ℕ} (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A∪B∪C ≠ univ

private def tracesAt {n : ℕ} (F : Family n) (window pattern : Finset (Fin n)) : Family n :=
  (F.filter fun A => A∩window=pattern).image (fun A => A \ window)

private theorem mem_tracesAt {n : ℕ} {F : Family n} {S P B : Finset (Fin n)} :
    B ∈ tracesAt F S P ↔ ∃ A ∈ F, A∩S=P ∧ A\S=B := by
  simp [tracesAt, and_assoc]

private theorem tracesAt_subset {n : ℕ} (F : Family n) (S P : Finset (Fin n)) :
    tracesAt F S P ⊆ Sᶜ.powerset := by
  intro B hB
  obtain ⟨A,_,_,rfl⟩ := mem_tracesAt.mp hB
  exact mem_powerset.mpr (fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2)

private theorem tracesAt_card_le {n : ℕ} (F : Family n) (S P : Finset (Fin n)) :
    (tracesAt F S P).card ≤ 2^Sᶜ.card := by
  simpa only [card_powerset] using card_le_card (tracesAt_subset F S P)

private theorem card_filter_traces {n : ℕ} (F : Family n) (S P : Finset (Fin n)) :
    (tracesAt F S P).card = (F.filter fun A => A∩S=P).card := by
  apply card_image_of_injOn
  intro A hA B hB he
  have ha := (mem_filter.mp hA).2
  have hb := (mem_filter.mp hB).2
  have hu (Q : Finset (Fin n)) : Q ∩ S ∪ Q \ S = Q := by
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  change A \ S = B \ S at he
  rw [←hu A,←hu B,ha,hb,he]

private theorem card_eq_sum_traces {n : ℕ} (F : Family n) (S : Finset (Fin n))
    (patterns : Family n) (hF : ∀ A ∈ F, A∩S ∈ patterns) :
    F.card = ∑ P ∈ patterns, (tracesAt F S P).card := by
  simp_rw [card_filter_traces]
  exact card_eq_sum_card_fiberwise hF

private theorem pair_trace_sum_le {n : ℕ} {F : Family n} (hF : ThreeWiseUnion F)
    {S P Q T : Finset (Fin n)} (hCover : P∪Q∪T=S)
    (hn : (tracesAt F S T).Nonempty) :
    (tracesAt F S P).card+(tracesAt F S Q).card ≤ 2^Sᶜ.card := by
  classical
  let R := Sᶜ
  let imageQ := (tracesAt F S Q).image (fun B => R\B)
  have hinj : Set.InjOn (fun B : Finset (Fin n) => R\B) ↑(tracesAt F S Q) := by
    intro A hA B hB he
    have ha := mem_powerset.mp (tracesAt_subset F S Q hA)
    have hb := mem_powerset.mp (tracesAt_subset F S Q hB)
    change A ⊆ R at ha
    change B ⊆ R at hb
    simpa only [Finset.sdiff_sdiff_eq_self ha,Finset.sdiff_sdiff_eq_self hb] using
      congrArg (fun U => R\U) he
  have hDis : Disjoint (tracesAt F S P) imageQ := by
    apply disjoint_left.mpr
    intro A hA hImg
    obtain ⟨B,hB,hr⟩ := mem_image.mp hImg
    have hBp : B ⊆ R := mem_powerset.mp (tracesAt_subset F S Q hB)
    obtain ⟨U,hUF,hUP,hUR⟩ := mem_tracesAt.mp hA
    obtain ⟨V,hVF,hVQ,hVR⟩ := mem_tracesAt.mp hB
    obtain ⟨C,hC⟩ := hn
    obtain ⟨W,hWF,hWT,_⟩ := mem_tracesAt.mp hC
    apply hF U hUF V hVF W hWF
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ S
    · rw [← hCover,← hUP,← hVQ,← hWT] at hx
      simp only [mem_union,mem_inter] at hx ⊢
      tauto
    · have hxR : x ∈ R := mem_compl.mpr hx
      by_cases hxB : x ∈ B
      · rw [← hVR] at hxB
        exact mem_union_left _ (mem_union_right _ (mem_sdiff.mp hxB).1)
      · have hxA : x ∈ A := hr ▸ mem_sdiff.mpr ⟨hxR,hxB⟩
        rw [← hUR] at hxA
        exact mem_union_left _ (mem_union_left _ (mem_sdiff.mp hxA).1)
  have hSub : (tracesAt F S P) ∪ imageQ ⊆ R.powerset := by
    apply union_subset (tracesAt_subset F S P)
    intro B hB
    obtain ⟨C,_,rfl⟩ := mem_image.mp hB
    exact mem_powerset.mpr sdiff_subset
  have hc := card_le_card hSub
  rw [card_union_of_disjoint hDis, card_powerset, card_image_of_injOn hinj] at hc
  exact hc

private def extraPairs {n : ℕ} (F : Family n) (Y : Finset (Fin n)) (x y : Fin n) :
    Finset (Fin n × Fin n) :=
  (Y ×ˢ ({x,y} : Finset (Fin n))).filter fun p => ({p.1,p.2} : Finset (Fin n)) ∈ F

private def smallPatterns {n : ℕ} (F : Family n) (Y : Finset (Fin n)) (x y : Fin n) : Family n :=
  ({x,y} : Finset (Fin n)).powerset ∪ Y.image singleton ∪
    (extraPairs F Y x y).image (fun p => {p.1,p.2})

private theorem mem_patterns_of_hole {n : ℕ} {F : Family n} {Y : Finset (Fin n)} {x y : Fin n}
    (hx : x∉Y) (hy : y∉Y) (hxy : x≠y)
    (hD : ∀ A ∈ F, ∀ B ⊆ A, B∈F)
    (hY : ∀ A ∈ F, (A∩Y).card ≤ 1)
    (hNo : ∀ z ∈ Y, ¬ ({x,y,z} : Finset (Fin n))∈F) :
    ∀ A ∈ F, A∩(Y∪{x,y}) ∈ smallPatterns F Y x y := by
  intro A hA
  let P : Finset (Fin n) := A∩(Y∪{x,y})
  have hP : P ⊆ Y∪{x,y} := inter_subset_right
  have hPA : P⊆A := inter_subset_left
  have hs : P∩Y ⊆ A∩Y := fun v hv =>
    mem_inter.mpr ⟨hPA (mem_inter.mp hv).1,(mem_inter.mp hv).2⟩
  have hcap : (P∩Y).card ≤ 1 := (card_le_card hs).trans (hY A hA)
  by_cases h : (P∩Y).Nonempty
  · obtain ⟨z,hz⟩ := h
    obtain ⟨hzP,hzY⟩ := mem_inter.mp hz
    have hYz : ∀ a ∈ P, a∈Y → a=z := fun a ha haY =>
      (card_le_one_iff.mp hcap) (mem_inter.mpr ⟨ha,haY⟩) hz
    have hS : P ⊆ {z,x,y} := by
      intro a ha
      rcases mem_union.mp (hP ha) with hYa|hxyA
      · simp [hYz a ha hYa]
      · simp only [mem_insert,mem_singleton] at hxyA ⊢
        tauto
    by_cases hxp : x∈P <;> by_cases hyp : y∈P
    · have hBad : ({x,y,z} : Finset (Fin n)) ⊆ A := by
        intro a ha
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl|rfl
        · exact hPA hxp
        · exact hPA hyp
        · exact hPA hzP
      exact (hNo z hzY (hD A hA _ hBad)).elim
    · have hEq : P = {z,x} := by
        ext a
        constructor
        · intro ha
          have := hS ha
          simp only [mem_insert,mem_singleton] at this ⊢
          rcases this with rfl|rfl|rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hyp ha).elim
        · simp only [mem_insert,mem_singleton]
          rintro (rfl|rfl)
          · exact hzP
          · exact hxp
      refine mem_union_right _ (mem_image.mpr ⟨(z,x),?_ ,hEq.symm⟩)
      exact mem_filter.mpr ⟨mk_mem_product hzY (by simp),hD A hA _ (hEq ▸ hPA)⟩
    · have hEq : P = {z,y} := by
        ext a
        constructor
        · intro ha
          have := hS ha
          simp only [mem_insert,mem_singleton] at this ⊢
          rcases this with rfl|rfl|rfl
          · exact Or.inl rfl
          · exact (hxp ha).elim
          · exact Or.inr rfl
        · simp only [mem_insert,mem_singleton]
          rintro (rfl|rfl)
          · exact hzP
          · exact hyp
      refine mem_union_right _ (mem_image.mpr ⟨(z,y),?_ ,hEq.symm⟩)
      exact mem_filter.mpr ⟨mk_mem_product hzY (by simp),hD A hA _ (hEq ▸ hPA)⟩
    · have hEq : P = {z} := by
        ext a
        constructor
        · intro ha
          have := hS ha
          simp only [mem_insert,mem_singleton] at this ⊢
          rcases this with rfl|rfl|rfl
          · rfl
          · exact (hxp ha).elim
          · exact (hyp ha).elim
        · intro ha
          rwa [mem_singleton.mp ha]
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨z,hzY,hEq.symm⟩))
  · have hMiss : P ⊆ {x,y} := by
      intro a ha
      rcases mem_union.mp (hP ha) with hYa|hxyA
      · exact (h ⟨a,mem_inter.mpr ⟨ha,hYa⟩⟩).elim
      · exact hxyA
    exact mem_union_left _ (mem_union_left _ (mem_powerset.mpr hMiss))

private theorem extraPairs_fst_inj {n : ℕ} {F : Family n} {Y : Finset (Fin n)} {x y : Fin n}
    (hEx : ∀ z∈Y, ¬ (({z,x} : Finset (Fin n))∈F ∧ ({z,y} : Finset (Fin n))∈F)) :
    Set.InjOn Prod.fst (↑(extraPairs F Y x y) : Set (Fin n × Fin n)) := by
  rintro ⟨z,p⟩ hA ⟨w,q⟩ hB hEq
  change z=w at hEq
  subst w
  obtain ⟨hp,hzp⟩ := mem_filter.mp hA
  obtain ⟨hq,hzq⟩ := mem_filter.mp hB
  have hzY : z∈Y := (mem_product.mp hp).1
  have hp' : p=x ∨ p=y := by simpa using (mem_product.mp hp).2
  have hq' : q=x ∨ q=y := by simpa using (mem_product.mp hq).2
  rcases hp' with rfl|rfl <;> rcases hq' with rfl|rfl
  · rfl
  · exact (hEx z hzY ⟨hzp,hzq⟩).elim
  · exact (hEx z hzY ⟨hzq,hzp⟩).elim
  · rfl

private theorem extraPairs_card_le {n : ℕ} {F : Family n} {Y : Finset (Fin n)} {x y : Fin n}
    (hEx : ∀ z∈Y, ¬ (({z,x} : Finset (Fin n))∈F ∧ ({z,y} : Finset (Fin n))∈F)) :
    (extraPairs F Y x y).card ≤ Y.card := by
  have hSub : (extraPairs F Y x y).image Prod.fst ⊆ Y := by
    rintro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact (mem_product.mp (mem_filter.mp hp).1).1
  simpa only [card_image_of_injOn (extraPairs_fst_inj hEx)] using card_le_card hSub

private theorem smallPatterns_card_le {n : ℕ} (F : Family n) (Y : Finset (Fin n)) (x y : Fin n) :
    (smallPatterns F Y x y).card ≤ 4+Y.card+(extraPairs F Y x y).card := by
  have hP : (({x,y} : Finset (Fin n)).powerset).card ≤ 4 := by
    rw [card_powerset]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) card_le_two).trans (by decide)
  unfold smallPatterns
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add hP card_image_le)) card_image_le)

private theorem extraPairs_same_second {n : ℕ} {F : Family n} {Y : Finset (Fin n)}
    {x y : Fin n} (h : 2 < (extraPairs F Y x y).card) :
    ∃ a ∈ extraPairs F Y x y, ∃ b ∈ extraPairs F Y x y, a≠b ∧ a.2=b.2 := by
  classical
  by_contra! hn
  have hinj : Set.InjOn Prod.snd (↑(extraPairs F Y x y) : Set (Fin n × Fin n)) := by
    intro A hA B hB he
    exact by_contra fun hne => hn A hA B hB hne he
  have hc : ((extraPairs F Y x y).image Prod.snd).card ≤ 2 := by
    refine (card_le_card (t := {x,y}) ?_).trans card_le_two
    rintro _ hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    exact (mem_product.mp (mem_filter.mp hp).1).2
  rw [card_image_of_injOn hinj] at hc
  omega

private theorem saved_trace_pair {n : ℕ} {F : Family n} {Y : Finset (Fin n)}
    {x y : Fin n} (hxy : x≠y) (hx : x∉Y) (hy : y∉Y) (hc : Y.card=3)
    (hEx : ∀ z∈Y, ¬ ({z,x} ∈ F ∧ {z,y} ∈ F))
    (hBoth : ∀ p ∈ ({x,y} : Finset (Fin n)), ∃ z ∈ Y, ({z,p} : Finset (Fin n)) ∈ F)
    (hlarge : 2 < (extraPairs F Y x y).card)
    (hU : ThreeWiseUnion F) :
    ∃ P ∈ smallPatterns F Y x y, ∃ Q ∈ smallPatterns F Y x y, P≠Q ∧
      (tracesAt F (Y∪{x,y}) P).card+(tracesAt F (Y∪{x,y}) Q).card ≤
        2^((Y∪{x,y})ᶜ : Finset (Fin n)).card := by
  classical
  obtain ⟨⟨a,p⟩,hA,⟨b,q⟩,hB,hab,hpq⟩ := extraPairs_same_second hlarge
  change p=q at hpq
  subst q
  have hYa : a∈Y := (mem_product.mp (mem_filter.mp hA).1).1
  have hYb : b∈Y := (mem_product.mp (mem_filter.mp hB).1).1
  have hp : p∈({x,y} : Finset (Fin n)) := (mem_product.mp (mem_filter.mp hA).1).2
  have hab' : a≠b := fun e => hab (Prod.ext e rfl)
  have hchoose : ∃ q ∈ ({x,y} : Finset (Fin n)), p≠q := by
    have hp' : p=x ∨ p=y := by simpa using hp
    rcases hp' with rfl | rfl
    · exact ⟨y,by simp,hxy⟩
    · exact ⟨x,by simp,hxy.symm⟩
  obtain ⟨q,hq,hpq⟩ := hchoose
  obtain ⟨c,hYc,hC⟩ := hBoth q hq
  have hCpair : (c,q)∈extraPairs F Y x y :=
    mem_filter.mpr ⟨mk_mem_product hYc hq,hC⟩
  have hinj := extraPairs_fst_inj hEx
  have hac : a≠c := by
    intro hEq
    exact hpq (congrArg Prod.snd (hinj hA hCpair hEq))
  have hbc : b≠c := by
    intro hEq
    exact hpq (congrArg Prod.snd (hinj hB hCpair hEq))
  have hY : ({a,b,c} : Finset (Fin n))=Y := by
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> assumption
    · simp [hc,hab',hac,hbc]
  have hXY : ({p,q} : Finset (Fin n))={x,y} := by
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨hp,singleton_subset_iff.mpr hq⟩
    · simp [hxy,hpq]
  let P : Finset (Fin n) := {a}
  let Q : Finset (Fin n) := {b,p}
  let T : Finset (Fin n) := {c,q}
  let S : Finset (Fin n) := Y∪{x,y}
  have hP : P∈smallPatterns F Y x y :=
    mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a,hYa,rfl⟩))
  have hQ : Q∈smallPatterns F Y x y :=
    mem_union_right _ (mem_image.mpr ⟨(b,p),hB,rfl⟩)
  have hPQ : P≠Q := by
    intro he
    have hb : b∈Q := mem_insert_self _ _
    exact hab'.symm (by simpa [P,←he] using hb)
  have hCov : P∪Q∪T=S := by
    ext z
    simp only [P,Q,T,S,←hXY,←hY,mem_union,mem_insert,mem_singleton]
    tauto
  have hTsub : T⊆S := by rw [←hCov]; exact subset_union_right
  have hT : (tracesAt F S T).Nonempty := by
    refine ⟨∅,mem_tracesAt.mpr ⟨T,hC,?_ ,?_⟩⟩
    · exact inter_eq_left.mpr hTsub
    · exact sdiff_eq_empty_iff_subset.mpr hTsub
  exact ⟨P,hP,Q,hQ,hPQ,pair_trace_sum_le hU hCov hT⟩

private theorem oriented_hole_density {n : ℕ} {F : Family n} {Y : Finset (Fin n)}
    {x y : Fin n} (hxy : x≠y) (hx : x∉Y) (hy : y∉Y) (hc : Y.card=3)
    (hD : ∀ A ∈ F, ∀ B ⊆ A, B∈F)
    (hY : ∀ A ∈ F, (A∩Y).card ≤ 1)
    (hNo : ∀ z∈Y, ¬ ({x,y,z} : Finset (Fin n))∈F)
    (hEx : ∀ z∈Y, ¬ ({z,x} ∈ F ∧ {z,y} ∈ F))
    (hBoth : ∀ p ∈ ({x,y} : Finset (Fin n)), ∃ z ∈ Y, ({z,p} : Finset (Fin n)) ∈ F)
    (hU : ThreeWiseUnion F) :
    32*F.card ≤ 9*2^n := by
  classical
  let S : Finset (Fin n) := Y∪{x,y}
  let P := smallPatterns F Y x y
  let f (Q : Finset (Fin n)) := (tracesAt F S Q).card
  let M := 2^Sᶜ.card
  have hSC : S.card=5 := by
    have hDis : Disjoint Y ({x,y} : Finset (Fin n)) := by
      apply disjoint_left.mpr
      intro z hz h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact hx hz
      · exact hy hz
    rw [show S=Y∪{x,y} by rfl,card_union_of_disjoint hDis,hc]
    simp [hxy]
  have hsum : F.card = ∑ Q ∈ P, f Q :=
    card_eq_sum_traces F S P (mem_patterns_of_hole hx hy hxy hD hY hNo)
  have hf (Q : Finset (Fin n)) : f Q ≤ M := tracesAt_card_le F S Q
  have hcP : P.card ≤ 7+(extraPairs F Y x y).card := by
    change (smallPatterns F Y x y).card ≤ _
    simpa only [hc] using smallPatterns_card_le F Y x y
  have hbound : F.card ≤ 9*M := by
    by_cases hExtra : (extraPairs F Y x y).card ≤ 2
    · rw [hsum]
      have hu := (sum_le_sum (fun Q (_ : Q∈P) => hf Q))
      simpa using hu.trans (by simpa using Nat.mul_le_mul_right M (show P.card≤9 by omega))
    · obtain ⟨p,hp,q,hq,hpq,hPair⟩ :=
        saved_trace_pair hxy hx hy hc hEx hBoth (by omega) hU
      have hqE : q∈P.erase p := mem_erase.mpr ⟨hpq.symm,hq⟩
      have hTen : P.card ≤ 10 := by have := extraPairs_card_le hEx; omega
      have hRest : ((P.erase p).erase q).card ≤ 8 := by
        have hp' := card_erase_add_one (s := P) hp
        have hq' := card_erase_add_one (s := P.erase p) hqE
        omega
      have hRestSum : (∑ k ∈ (P.erase p).erase q, f k) ≤ 8*M := by
        apply le_trans (sum_le_sum (fun k _ => hf k))
        simpa using Nat.mul_le_mul_right M hRest
      rw [hsum,← sum_erase_add P f hp,← sum_erase_add (P.erase p) f hqE]
      change f p+f q ≤ M at hPair
      omega
  have hPower : 2^n = 32*M := by
    have hS : Sᶜ.card+S.card=n := by
      simp [Fintype.card_fin]
    conv_lhs => rw [← hS,pow_add,hSC]
    simp [M,mul_comm]
  rw [hPower]
  have hh := Nat.mul_le_mul_left 32 hbound
  omega

private theorem original_or_shift_mem {n : ℕ} {F : Family n} {x y : Fin n}
    {A : Finset (Fin n)} (hA : A∈F) :
    A∈shiftFamily x y F ∨ shiftSet x y A∈shiftFamily x y F := by
  by_cases hs : shiftSet x y A∈F
  · exact Or.inl (mem_shiftFamily.mpr (Or.inl ⟨hA,hs⟩))
  · exact Or.inr (mem_shiftFamily.mpr (Or.inr ⟨hs,A,hA,rfl⟩))

private theorem shift_fixed_mem {n : ℕ} {F : Family n} {x y : Fin n}
    {A : Finset (Fin n)} (hA : A∈F) (hs : shiftSet x y A = A) :
    A∈shiftFamily x y F :=
  mem_shiftFamily.mpr (Or.inl ⟨hA,hs.symm ▸ hA⟩)

private theorem shift_hole_changed_points {n : ℕ} {F : Family n} {x y : Fin n}
    {Z A : Finset (Fin n)} (hA : A∈F)
    (hbad : 1 < (A∩Z).card)
    (hZ : ∀ B ∈ shiftFamily x y F, (B∩Z).card≤1) : x∈Z ∧ y∉Z := by
  rcases original_or_shift_mem (x := x) (y := y) hA with hOrig | hNew
  · exact (not_lt_of_ge (hZ A hOrig) hbad).elim
  have hDiff : A ≠ shiftSet x y A := by
    intro he
    rw [← he] at hNew
    exact (not_lt_of_ge (hZ A hNew) hbad).elim
  have ⟨hxA,hyA,hyB,hxB⟩ := shiftSet_new rfl hDiff
  have hxZ : x∈Z := by
    by_contra! h
    have hsub : A∩Z ⊆ shiftSet x y A∩Z := by
      intro v hv
      have hvAZ := mem_inter.mp hv
      have hne : v ≠ x := fun he => h (he ▸ hvAZ.2)
      have hne' : v ≠ y := fun he => hyA (he ▸ hvAZ.1)
      exact mem_inter.mpr ⟨(shiftSet_preserves_outside hne hne' A).mpr hvAZ.1,hvAZ.2⟩
    exact (not_lt_of_ge ((card_le_card hsub).trans (hZ _ hNew))) hbad
  refine ⟨hxZ,fun hyZ => ?_⟩
  obtain ⟨z,hz,hzne⟩ := exists_mem_ne (s := A∩Z) (by omega : 1 < (A∩Z).card) x
  have hz' := mem_inter.mp hz
  have hzy : z≠y := fun he => hyA (he ▸ hz'.1)
  have hzS := (shiftSet_preserves_outside hzne hzy A).mpr hz'.1
  exact hzy ((card_le_one_iff.mp (hZ _ hNew))
    (mem_inter.mpr ⟨hzS,hz'.2⟩) (mem_inter.mpr ⟨hyB,hyZ⟩))

private theorem reverse_shift_four_hole_density {n : ℕ} {F : Family n} {x y : Fin n} (hxy : x≠y)
    (hD : ∀ A ∈ F, ∀ B ⊆ A, B∈F) (hU : ThreeWiseUnion F)
    (hHole : HasFourPointHole (shiftFamily x y F)) :
    HasFourPointHole F ∨ 32*F.card ≤ 9*2^n := by
  classical
  by_cases hFH : HasFourPointHole F
  · exact Or.inl hFH
  right
  obtain ⟨Z,hZc,hZ⟩ := hHole
  have hbad : ∃ A∈F, 1 < (A∩Z).card := by
    by_contra! h
    exact hFH ⟨Z,hZc,h⟩
  obtain ⟨A,hA,hAc⟩ := hbad
  obtain ⟨hxZ,hyZ⟩ := shift_hole_changed_points hA hAc hZ
  let Y := Z.erase x
  have hx : x∉Y := notMem_erase _ _
  have hy : y∉Y := fun h => hyZ (erase_subset _ _ h)
  have hc : Y.card=3 := by
    have := card_erase_add_one hxZ
    change Y.card+1 = Z.card at this
    omega
  have hY : ∀ B∈F, (B∩Y).card ≤ 1 := by
    intro B hB
    rcases original_or_shift_mem (x := x) (y := y) hB with hB'|hB'
    · exact (card_le_card (inter_subset_inter (Subset.refl B) (erase_subset _ _))).trans
        (hZ _ hB')
    · have hSub : B∩Y ⊆ shiftSet x y B∩Z := by
        intro v hv
        obtain ⟨hvB,hvY⟩ := mem_inter.mp hv
        have hvx := (mem_erase.mp hvY).1
        have hvy : v≠y := fun e => hy (e ▸ hvY)
        exact mem_inter.mpr ⟨(shiftSet_preserves_outside hvx hvy B).mpr hvB,
          (mem_erase.mp hvY).2⟩
      exact (card_le_card hSub).trans (hZ _ hB')
  have hNo : ∀ z∈Y, ¬ ({x,y,z} : Finset (Fin n))∈F := by
    intro z hz hzF
    have hzZ := (mem_erase.mp hz).2
    have hs : shiftSet x y ({x,y,z} : Finset (Fin n)) = {x,y,z} := by
      simp [shiftSet_eq]
    have hG := hZ _ (shift_fixed_mem hzF hs)
    have hne := (mem_erase.mp hz).1
    apply hne
    exact (card_le_one_iff.mp hG) (mem_inter.mpr ⟨by simp,hzZ⟩)
      (mem_inter.mpr ⟨by simp,hxZ⟩)
  have hEx : ∀ z∈Y, ¬ ({z,x} ∈ F ∧ {z,y} ∈ F) := by
    intro z hz h
    have hzx := (mem_erase.mp hz).1
    have hzy : z≠y := fun e => hy (e ▸ hz)
    have hForm : shiftSet x y ({z,x} : Finset (Fin n)) = {z,y} := by
      ext v
      simp [shiftSet_eq,hzx.symm,hzy.symm,hxy.symm,or_comm]
      constructor
      · rintro (he | ⟨hn, he | he⟩)
        · exact Or.inl he
        · exact (hn he).elim
        · exact Or.inr he
      · rintro (he | he)
        · exact Or.inl he
        · exact Or.inr ⟨fun hn => hzx (he.symm.trans hn), Or.inr he⟩
    have hG := hZ _ (mem_shiftFamily.mpr (Or.inl ⟨h.1,hForm.symm ▸ h.2⟩))
    apply hzx
    exact (card_le_one_iff.mp hG) (mem_inter.mpr ⟨by simp,(mem_erase.mp hz).2⟩)
      (mem_inter.mpr ⟨by simp,hxZ⟩)
  have hBoth : ∀ p∈({x,y} : Finset (Fin n)), ∃ z∈Y, ({z,p} : Finset (Fin n))∈F := by
    intro p hp
    have hpY : p∉Y := by
      have hp' : p=x ∨ p=y := by simpa using hp
      rcases hp' with rfl|rfl <;> assumption
    by_contra! h
    apply hFH
    refine ⟨insert p Y,by simp [hpY,hc],?_⟩
    intro B hB
    apply card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨haB,haY⟩ := mem_inter.mp ha
    obtain ⟨hbB,hbY⟩ := mem_inter.mp hb
    rcases mem_insert.mp haY with haP|haY <;> rcases mem_insert.mp hbY with hbP|hbY
    · exact haP.trans hbP.symm
    · subst a
      exact (h b hbY (hD B hB _ (insert_subset_iff.mpr ⟨hbB,singleton_subset_iff.mpr haB⟩))).elim
    · subst b
      exact (h a haY (hD B hB _ (insert_subset_iff.mpr ⟨haB,singleton_subset_iff.mpr hbB⟩))).elim
    · exact (card_le_one_iff.mp (hY B hB)) (mem_inter.mpr ⟨haB,haY⟩) (mem_inter.mpr ⟨hbB,hbY⟩)
  exact oriented_hole_density hxy hx hy hc hD hY hNo hEx hBoth hU

private theorem shift_of_mem_and_notMem {n : ℕ} {A : Finset (Fin n)} {x y : Fin n}
    (hx : x∈A) (hy : y∉A) :
    shiftSet x y A=insert y (A.erase x) := by simp [shiftSet_eq,hx,hy]

private theorem shift_of_notMem {n : ℕ} {A : Finset (Fin n)} {x y : Fin n}
    (hx : x∉A) : shiftSet x y A=A := by simp [shiftSet_eq,hx]

theorem subsetClosed_shift {n : ℕ} {F : Family n} (hD : SubsetClosed F)
    {x y : Fin n} : SubsetClosed (shiftFamily x y F) := by
  classical
  intro A hA B hBA
  rcases mem_shiftFamily.mp hA with ⟨hA,hAS⟩ | ⟨hAn,C,hC,hCA⟩
  · have hB := hD A hA B hBA
    apply mem_shiftFamily.mpr
    left
    refine ⟨hB,?_⟩
    by_cases hb : x∈B ∧ y∉B
    · rw [shift_of_mem_and_notMem hb.1 hb.2]
      by_cases hyA : y∈A
      · apply hD A hA
        exact insert_subset_iff.mpr ⟨hyA,(erase_subset _ _).trans hBA⟩
      · have he := shift_of_mem_and_notMem (hBA hb.1) hyA
        apply hD _ hAS
        rw [he]
        exact insert_subset_insert y (erase_subset_erase _ hBA)
    · simpa [shiftSet_eq,hb] using hB
  · have hne : C≠A := fun h => hAn (h ▸ hC)
    obtain ⟨hxC,hyC,hyA,hxA⟩ := shiftSet_new hCA hne
    have hForm := shift_of_mem_and_notMem hxC hyC
    rw [hCA] at hForm
    have hxB : x∉B := fun h => hxA (hBA h)
    by_cases hB : B∈F
    · exact mem_shiftFamily.mpr (Or.inl ⟨hB, by simpa [shiftSet_eq,hxB] using hB⟩)
    · have hyB : y∈B := by
        by_contra! hyB
        apply hB
        apply hD C hC
        intro v hv
        have hvA : v∈A := hBA hv
        rw [hForm] at hvA
        exact (mem_erase.mp ((mem_insert.mp hvA).resolve_left (fun e => hyB (e ▸ hv)))).2
      let P := insert x (B.erase y)
      have hPC : P⊆C := by
        apply insert_subset_iff.mpr
        refine ⟨hxC,?_⟩
        intro v hv
        obtain ⟨hvy,hvB⟩ := mem_erase.mp hv
        have hvA := hBA hvB
        rw [hForm] at hvA
        exact (mem_erase.mp ((mem_insert.mp hvA).resolve_left hvy)).2
      have hyP : y∉P := by
        have hxy : x≠y := fun e => hyC (e ▸ hxC)
        simp [P,hxy.symm]
      have hPS : shiftSet x y P=B := by
        rw [shift_of_mem_and_notMem (by exact mem_insert_self _ _) hyP]
        rw [show P=insert x (B.erase y) from rfl, erase_insert (fun h => hxB ((mem_erase.mp h).2))]
        exact insert_erase hyB
      exact mem_shiftFamily.mpr (Or.inr ⟨hB,P,hD C hC P hPC,hPS⟩)

theorem covering_shift {n : ℕ} {F : Family n} (hD : SubsetClosed F) (hC : covering F)
    (x y : Fin n) : covering (shiftFamily x y F) := by
  intro z
  have old (v : Fin n) : ({v} : Finset (Fin n))∈F := by
    obtain ⟨A,hA,hv⟩ := hC v
    exact hD A hA _ (singleton_subset_iff.mpr hv)
  refine ⟨{z},mem_shiftFamily.mpr (Or.inl ⟨old z,?_⟩),mem_singleton_self _⟩
  by_cases hz : z=x
  · subst z
    by_cases hxy : x=y
    · subst y; simpa [shiftSet_eq] using old x
    · rw [shift_of_mem_and_notMem (mem_singleton_self _) (by simp [Ne.symm hxy])]
      simpa using old y
  · simpa [shiftSet_eq,Ne.symm hz] using old z

theorem cross_to_threeWise {n : ℕ} {F : Family n} (hF : CrossOmit 1 (fun _ => F)) :
    ThreeWiseUnion F := by
  intro A hA B hB C hC he
  let T : Fin 3 → Finset (Fin n) := ![A,B,C]
  have hT : ∀ j, T j∈F := by intro j; fin_cases j <;> assumption
  have hEq : univ.biUnion T=univ := by
    apply eq_univ_of_forall
    intro z
    have hz : z∈A∪B∪C := he.symm ▸ mem_univ _
    simp only [mem_union] at hz
    rcases hz with (ha|hb)|hc
    · exact mem_biUnion.mpr ⟨0,mem_univ _,ha⟩
    · exact mem_biUnion.mpr ⟨1,mem_univ _,hb⟩
    · exact mem_biUnion.mpr ⟨2,mem_univ _,hc⟩
  have hh := hF T hT
  simp [hEq] at hh

theorem density_or_four_point_hole {n : ℕ} (hn : 4≤n) {F : Family n}
    (hD : SubsetClosed F) (hC : covering F) (hCross : CrossOmit 1 (fun _ => F)) :
    HasFourPointHole F ∨ 32*F.card ≤ 9*2^n := by
  let P (G : Fin 3 → CubeFamily n) : Prop :=
    ∀ B : Family n, (∀ j, G j=B) → SubsetClosed B → covering B →
      HasFourPointHole B ∨ 32*B.card ≤ 9*2^n
  have h := shift_induction P ?_ ?_ hCross
  · exact h F (fun _ => rfl) hD hC
  · intro G hG hR B hEq hBD hBC
    have he : G = fun _ => B := funext hEq
    rw [he] at hG hR
    exact right_closed_density_or_hole hn hBD (hR 0) hBC hG
  · intro G hG x y hxy h B hEq hBD hBC
    have he : G = fun _ => B := funext hEq
    rw [he] at hG h
    have hh := h (shiftFamily x y B) (fun _ => rfl)
      (subsetClosed_shift hBD) (covering_shift hBD hBC x y)
    rcases hh with hhole|hbound
    · exact reverse_shift_four_hole_density (ne_of_lt hxy) hBD (cross_to_threeWise hG) hhole
    · exact Or.inr (by simpa only [shiftFamily_card] using hbound)

theorem covering_missingSupport {n : ℕ} {F : Family n} (hF : covering F) :
    missingSupport F<1 := by
  have hS : support F=univ := by
    apply eq_univ_of_forall
    intro j
    obtain ⟨A,hA,hj⟩ := hF j
    exact mem_biUnion.mpr ⟨A,hA,hj⟩
  simp [missingSupport,hS]

end D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
