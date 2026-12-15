/- GID: D5/S3/Combinatorics/SetFamilies/FourWiseHole
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamilies/FourWiseHole
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Logic.Equiv.Fin.Basic]
   utility: none
   digest: Three hole links bound the minimum degree and force the Brace–Daykin equality case. -/

import D5.S3.Combinatorics.SetFamilies.FourWiseDeficit
import D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.SetFamilies.FourWiseHole

open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit (Family degree covering downset unionDeficitAtLeast)

def braceDaykin {n : ℕ} (Z : Finset (Fin n)) : Family n :=
  Finset.univ.powerset.filter fun A => (A ∩ Z).card ≤ 1

private def link {n : ℕ} (F : Family n) (x : Fin n) : Family n :=
  (F.filter (fun A => x ∈ A)).image (fun A => A.erase x)

private theorem mem_link {n : ℕ} {F : Family n} {x : Fin n} {B : Finset (Fin n)} :
    B ∈ link F x ↔ x ∉ B ∧ insert x B ∈ F := by
  constructor
  · intro h
    obtain ⟨A,hAF,rfl⟩ := mem_image.mp h
    obtain ⟨hF,hx⟩ := mem_filter.mp hAF
    exact ⟨notMem_erase _ _,by simpa [insert_erase hx] using hF⟩
  · rintro ⟨hx,hF⟩
    refine mem_image.mpr ⟨insert x B,mem_filter.mpr ⟨hF,mem_insert_self _ _⟩,?_⟩
    simp [hx]

private theorem card_link {n : ℕ} (F : Family n) (x : Fin n) :
    (link F x).card = degree F x := by
  apply card_image_of_injOn
  intro A hA B hB e
  have hAx := (mem_filter.mp hA).2
  have hBx := (mem_filter.mp hB).2
  change A.erase x = B.erase x at e
  rw [← insert_erase hAx,← insert_erase hBx,e]

private theorem link_subset_power {n : ℕ} {F : Family n} {H : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ H) (hhole : ∀ A ∈ F, (A ∩ H).card ≤ 1) :
    link F x ⊆ Hᶜ.powerset := by
  intro B hB
  obtain ⟨hxb,hBF⟩ := mem_link.mp hB
  apply mem_powerset.mpr
  intro b hb
  apply mem_compl.mpr
  intro hbH
  have hxx : x ∈ insert x B ∩ H := mem_inter.mpr ⟨mem_insert_self _ _,hx⟩
  have hbb : b ∈ insert x B ∩ H := mem_inter.mpr ⟨mem_insert_of_mem hb,hbH⟩
  have he := (card_le_one_iff.mp (hhole _ hBF)) hxx hbb
  exact hxb (he.symm ▸ hb)

private theorem singleton_mem {n : ℕ} {F : Family n} (hc : covering F) (hd : downset F) (x : Fin n) :
    {x} ∈ F := by
  obtain ⟨A,hAF,hx⟩ := hc x
  exact hd A hAF {x} (singleton_subset_iff.mpr hx)

private theorem prevent_four_cover {n : ℕ} {F : Family n}
    (hu : unionDeficitAtLeast F 4 1)
    (A B C D : Finset (Fin n)) (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hd : D ∈ F) :
    A∪B∪C∪D ≠ univ := by
  intro he
  let E : Fin 4 → Finset (Fin n) := ![A,B,C,D]
  have hE (i : Fin 4) : E i ∈ F := by
    fin_cases i <;> assumption
  have hEq : univ.biUnion E = A∪B∪C∪D := by
    ext v
    constructor
    · intro h
      rcases mem_biUnion.mp h with ⟨i,_,hi⟩
      have hv : v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D := by
        fin_cases i <;> simp_all [E]
      simp only [mem_union]
      tauto
    · intro h
      simp only [mem_union] at h
      rcases h with (((ha | hb) | hc) | hd)
      · exact mem_biUnion.mpr ⟨0,mem_univ _,ha⟩
      · exact mem_biUnion.mpr ⟨1,mem_univ _,hb⟩
      · exact mem_biUnion.mpr ⟨2,mem_univ _,hc⟩
      · exact mem_biUnion.mpr ⟨3,mem_univ _,hd⟩
  have h := hu E hE
  rw [hEq,he,card_univ,Fintype.card_fin] at h
  omega

private theorem link_three_cross_two {n : ℕ} {F : Family n} {x y z : Fin n}
    (hc : covering F) (hd : downset F) (hu : unionDeficitAtLeast F 4 1)
    {A B C : Finset (Fin n)}
    (ha : A ∈ link F x) (hb : B ∈ link F y) (hcc : C ∈ link F z) :
    2 ≤ (({x,y,z} : Finset (Fin n))ᶜ \ (A∪B∪C)).card := by
  have haF := (mem_link.mp ha).2
  have hbF := (mem_link.mp hb).2
  have hcF := (mem_link.mp hcc).2
  let M := ({x,y,z} : Finset (Fin n))ᶜ \ (A∪B∪C)
  change 2 ≤ M.card
  by_contra! h
  have hsmall : M.card ≤ 1 := by omega
  have hx : ∃ v : Fin n, M ⊆ {v} := by
    by_cases hm : M.Nonempty
    · obtain ⟨v,hv⟩ := hm
      refine ⟨v,fun w hw => mem_singleton.mpr (card_le_one_iff.mp hsmall hw hv)⟩
    · exact ⟨x,by rw [not_nonempty_iff_eq_empty.mp hm]; exact empty_subset _⟩
  obtain ⟨v,hv⟩ := hx
  apply prevent_four_cover hu _ _ _ _ haF hbF hcF (singleton_mem hc hd v)
  apply eq_univ_of_forall
  intro w
  by_cases hmem : w ∈ M
  · exact mem_union.mpr (Or.inr (hv hmem))
  · simp only [M,mem_sdiff,mem_compl,mem_insert,mem_singleton,mem_union] at hmem ⊢
    tauto

private theorem mem_brace {n : ℕ} {Z A : Finset (Fin n)} :
    A ∈ braceDaykin Z ↔ (A ∩ Z).card ≤ 1 := by
  simp [braceDaykin]

private theorem brace_link_inside {n : ℕ} {Z : Finset (Fin n)} {x : Fin n} (hx : x ∈ Z) :
    link (braceDaykin Z) x = Zᶜ.powerset := by
  apply Subset.antisymm
  · exact link_subset_power hx (fun _ h => mem_brace.mp h)
  · intro A hA
    have hsub := mem_powerset.mp hA
    have hxA : x ∉ A := fun h => (mem_compl.mp (hsub h)) hx
    have he : insert x A ∩ Z = {x} := by
      ext y
      simp only [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨rfl | hy,hyZ⟩
        · rfl
        · exact False.elim ((mem_compl.mp (hsub hy)) hyZ)
      · rintro rfl
        exact ⟨Or.inl rfl,hx⟩
    exact mem_link.mpr ⟨hxA,mem_brace.mpr (by rw [he,card_singleton])⟩

private theorem brace_degree_lower {n : ℕ} {Z : Finset (Fin n)} (hZ : Z.Nonempty) (x : Fin n) :
    2 ^ Zᶜ.card ≤ degree (braceDaykin Z) x := by
  by_cases hx : x ∈ Z
  · rw [← card_link,brace_link_inside hx,card_powerset]
  obtain ⟨a,ha⟩ := hZ
  let f := fun A : Finset (Fin n) => if x ∈ A then A else insert a (insert x A)
  let P := Zᶜ.powerset
  have hsub : P.image f ⊆ (braceDaykin Z).filter (fun A => x ∈ A) := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    have hA' := mem_powerset.mp hA
    have hAZ : ∀ b ∈ A, b ∉ Z := fun b hb => mem_compl.mp (hA' hb)
    have h₁ : A ∩ Z = ∅ := by
      ext b
      simp only [mem_inter,notMem_empty,iff_false]
      exact fun h => (hAZ b h.1) h.2
    have h₂ : insert a (insert x A) ∩ Z = {a} := by
      ext b
      simp only [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hb,hbZ⟩
        · rfl
        · exact False.elim (hx hbZ)
        · exact False.elim ((hAZ b hb) hbZ)
      · rintro rfl
        exact ⟨Or.inl rfl,ha⟩
    by_cases hxA : x ∈ A
    · have hm : f A = A := ite_eq_left hxA
      exact mem_filter.mpr ⟨by rw [hm,mem_brace,h₁,card_empty]; omega,by rwa [hm]⟩
    · have hm : f A = insert a (insert x A) := ite_eq_right hxA
      exact mem_filter.mpr ⟨by rw [hm,mem_brace,h₂,card_singleton],
        by rw [hm]; exact mem_insert_of_mem (mem_insert_self _ _)⟩
  have hInj : Set.InjOn f P := by
    intro A hAP B hBP he
    have haA : a ∉ A := fun h => (mem_compl.mp (mem_powerset.mp hAP h)) ha
    have haB : a ∉ B := fun h => (mem_compl.mp (mem_powerset.mp hBP h)) ha
    have hax : a ≠ x := fun he => hx (he ▸ ha)
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
    · simpa [f,hxA,hxB] using he
    · have he' : A = insert a (insert x B) := by simpa [f,hxA,hxB] using he
      exact False.elim (haA (he'.symm ▸ mem_insert_self _ _))
    · have he' : insert a (insert x A) = B := by simpa [f,hxA,hxB] using he
      exact False.elim (haB (he' ▸ mem_insert_self _ _))
    · have he' : insert a (insert x A) = insert a (insert x B) := by simpa [f,hxA,hxB] using he
      have hh := congrArg (fun T : Finset (Fin n) => (T.erase a).erase x) he'
      simpa [hax,haA,haB,hxA,hxB] using hh
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hInj] at hcard
  simpa [P,degree,card_powerset] using hcard

private theorem rescale_power {n : ℕ} {Z : Finset (Fin n)} (hZ : Z.card=5) :
    32 * 2 ^ Zᶜ.card = 2 ^ n := by
  have h := card_compl_add_card Z
  rw [hZ,Fintype.card_fin] at h
  calc
    32 * 2 ^ Zᶜ.card = 2 ^ (Zᶜ.card+5) := by rw [pow_add]; norm_num [mul_comm]
    _ = _ := by rw [h]

private theorem brace_equality_of_five {n : ℕ} {F : Family n} {Z : Finset (Fin n)}
    (hZ : Z.card=5) (hF : F = braceDaykin Z) :
    (∃ x : Fin n, 32 * degree F x = 2 ^ n) ∧
      (∀ x : Fin n, 2 ^ n ≤ 32 * degree F x) := by
  subst F
  have hz := card_pos.mp (show 0 < Z.card by omega)
  have ⟨a,ha⟩ := hz
  refine ⟨⟨a,?_⟩,fun x => ?_⟩
  · rw [← card_link,brace_link_inside ha,card_powerset,rescale_power hZ]
  · rw [← rescale_power hZ]
    exact Nat.mul_le_mul_left _ (brace_degree_lower hz x)

private theorem of_common_links {n : ℕ} {F : Family n} {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {P : Finset (Fin n)}
    (hP : P.card = 2) (hDis : Disjoint ({x,y,z} : Finset (Fin n)) P)
    (hu : unionDeficitAtLeast F 4 1) (hd : downset F)
    (hmin : ∀ i : Fin n, 2 ^ n ≤ 32 * degree F i)
    (hlink : ∀ i ∈ ({x,y,z} : Finset (Fin n)),
      link F i = (({x,y,z} : Finset (Fin n)) ∪ P)ᶜ.powerset) :
    ∃ Z : Finset (Fin n), Z.card = 5 ∧ F = braceDaykin Z := by
  let H : Finset (Fin n) := {x,y,z}
  let Z : Finset (Fin n) := H∪P
  let U : Finset (Fin n) := Zᶜ
  have hZ : Z.card = 5 := by
    dsimp [Z,H]
    rw [card_union_of_disjoint hDis, hP]
    simp [hxy,hxz,hyz]
  have hX : x ∈ H := by simp [H]
  have hY : y ∈ H := by simp [H]
  have hZZ : z ∈ H := by simp [H]
  have hLinks (i : Fin n) (hi : i ∈ H) : link F i = U.powerset := hlink i hi
  have hfull (i : Fin n) (hi : i ∈ H) : insert i U ∈ F := by
    have hm : U ∈ link F i := by
      rw [hLinks i hi]
      exact mem_powerset.mpr (Subset.refl _)
    exact (mem_link.mp hm).2
  have hNoP (A : Finset (Fin n)) (hAF : A ∈ F) : ¬ P ⊆ A := by
    intro hsub
    apply prevent_four_cover hu A (insert x U) (insert y U) (insert z U) hAF
      (hfull x hX) (hfull y hY) (hfull z hZZ)
    apply eq_univ_of_forall
    intro w
    by_cases hw : w ∈ Z
    · rcases mem_union.mp hw with hwH | hwP
      · simp only [H,mem_insert,mem_singleton] at hwH
        simp only [mem_union,mem_insert]
        tauto
      · simp only [mem_union,mem_insert]
        exact Or.inl (Or.inl (Or.inl (hsub hwP)))
    · have hwU : w ∈ U := mem_compl.mpr hw
      exact mem_union.mpr (Or.inr (mem_insert_of_mem hwU))
  have hsub : F ⊆ braceDaykin Z := by
    intro A hAF
    apply mem_brace.mpr
    by_cases hAH : (A∩H).Nonempty
    · obtain ⟨i,hi⟩ := hAH
      have ⟨hiA,hiH⟩ := mem_inter.mp hi
      have hLi : A.erase i ∈ link F i := mem_link.mpr
        ⟨notMem_erase _ _,by rwa [insert_erase hiA]⟩
      rw [hLinks i hiH] at hLi
      have he : A∩Z ⊆ {i} := by
        intro w hw
        obtain ⟨hwA,hwZ⟩ := mem_inter.mp hw
        apply mem_singleton.mpr
        by_contra hwi
        have hwU := mem_powerset.mp hLi (mem_erase.mpr ⟨hwi,hwA⟩)
        exact (mem_compl.mp hwU) hwZ
      simpa using card_le_card he
    · have he : A∩Z ⊆ P := by
        intro w hw
        obtain ⟨hwA,hwZ⟩ := mem_inter.mp hw
        rcases mem_union.mp hwZ with hwH | hwP
        · exact False.elim (hAH ⟨w,mem_inter.mpr ⟨hwA,hwH⟩⟩)
        · exact hwP
      have hne : A∩Z ≠ P := by
        intro hh
        exact hNoP A hAF (hh ▸ inter_subset_left)
      have hn := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨he,hne⟩)
      omega
  have hall (i : Fin n) (hi : i ∈ Z) : link F i = U.powerset := by
    have hs : link F i ⊆ U.powerset :=
      link_subset_power hi (fun A hA => mem_brace.mp (hsub hA))
    have hc : (U.powerset).card ≤ (link F i).card := by
      rw [card_powerset,card_link]
      have h := hmin i
      rw [← rescale_power hZ] at h
      dsimp [U]
      omega
    exact eq_of_subset_of_card_le hs hc
  refine ⟨Z,hZ,Subset.antisymm hsub ?_⟩
  intro A hA
  have hAZ := mem_brace.mp hA
  by_cases hnon : (A∩Z).Nonempty
  · obtain ⟨i,hi⟩ := hnon
    obtain ⟨hiA,hiZ⟩ := mem_inter.mp hi
    have hs : A.erase i ⊆ U := by
      intro w hw
      obtain ⟨hne,hwA⟩ := mem_erase.mp hw
      apply mem_compl.mpr
      intro hwZ
      apply hne
      exact (card_le_one_iff.mp hAZ) (mem_inter.mpr ⟨hwA,hwZ⟩) hi
    have he : A.erase i ∈ link F i := by rw [hall i hiZ]; exact mem_powerset.mpr hs
    have hm := (mem_link.mp he).2
    rwa [insert_erase hiA] at hm
  · have hs : A ⊆ U := by
      intro w hw
      apply mem_compl.mpr
      intro hwZ
      exact hnon ⟨w,mem_inter.mpr ⟨hw,hwZ⟩⟩
    exact hd _ (hfull x hX) _ (fun _ hw => mem_insert_of_mem (hs hw))

private def CrossTwoProduct : Prop :=
  ∀ (n : ℕ) (X : Finset (Fin n)) (G₁ G₂ G₃ : Family n),
    2 ≤ X.card →
    G₁ ⊆ X.powerset → G₂ ⊆ X.powerset → G₃ ⊆ X.powerset →
    (∀ A ∈ G₁, ∀ B ∈ G₂, ∀ C ∈ G₃, 2 ≤ (X \ (A∪B∪C)).card) →
    let b := 2^(X.card-2)
    G₁.card*G₂.card*G₃.card ≤ b^3 ∧
    (G₁.card*G₂.card*G₃.card=b^3 →
      ∃ P ⊆ X, P.card=2 ∧
        G₁=(X \ P).powerset ∧ G₂=(X \ P).powerset ∧ G₃=(X \ P).powerset)



variable {n : ℕ} (X : Finset (Fin n))

private noncomputable def groundEmbedding : Fin X.card ↪ Fin n :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm.toEmbedding).trans
    (Function.Embedding.subtype fun x => x ∈ X)

private theorem groundEmbedding_mem (i : Fin X.card) : groundEmbedding X i ∈ X :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm i).2

private theorem groundEmbedding_surj {x : Fin n} (hx : x∈X) : ∃ i, groundEmbedding X i=x := by
  let e : X ≃ Fin X.card := Fintype.equivFinOfCardEq (Fintype.card_coe X)
  refine ⟨e ⟨x,hx⟩,?_⟩
  change (e.symm (e ⟨x,hx⟩)).val = x
  simp

private noncomputable def pack (A : Finset (Fin n)) : Finset (Fin X.card) :=
  univ.filter fun i => groundEmbedding X i ∈ A

@[simp] private theorem mem_pack {A : Finset (Fin n)} {i : Fin X.card} :
    i ∈ pack X A ↔ groundEmbedding X i∈A := by
  simp [pack]

private theorem map_pack {A : Finset (Fin n)} (hA : A⊆X) :
    (pack X A).map (groundEmbedding X) = A := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact (mem_pack X).mp hi
  · intro hx
    obtain ⟨i,rfl⟩ := groundEmbedding_surj X (hA hx)
    exact mem_map.mpr ⟨i,(mem_pack X).mpr hx,rfl⟩

private theorem pack_card {A : Finset (Fin n)} (hA : A⊆X) :
    (pack X A).card = A.card := by
  simpa only [card_map] using congrArg Finset.card (map_pack X hA)

private theorem family_image_card {F : Family n} (hF : F⊆X.powerset) :
    (F.image (pack X)).card = F.card := by
  apply card_image_of_injOn
  intro A hA B hB he
  have h₁ := map_pack X (mem_powerset.mp (hF hA))
  have h₂ := map_pack X (mem_powerset.mp (hF hB))
  rw [he,h₂] at h₁
  exact h₁.symm

private theorem family_image_powerset {F : Family n} (hF : F⊆X.powerset)
    {Z : Finset (Fin X.card)} (hZ : F.image (pack X) = Z.powerset) :
    F = (Z.map (groundEmbedding X)).powerset := by
  apply eq_of_subset_of_card_le
  · intro A hA
    have hP : pack X A ⊆ Z := by
      apply mem_powerset.mp
      rw [← hZ]
      exact mem_image_of_mem _ hA
    rw [mem_powerset, ← map_pack X (mem_powerset.mp (hF hA))]
    exact map_subset_map.mpr hP
  · rw [card_powerset,card_map, ← family_image_card X hF, hZ, card_powerset]

private theorem recode_cross_two {F G H : Family n} (hF : F⊆X.powerset) (hG : G⊆X.powerset)
    (hH : H⊆X.powerset)
    (hCross : ∀ A ∈ F, ∀ B ∈ G, ∀ C ∈ H, 2 ≤ (X \ (A∪B∪C)).card) :
    ∀ A ∈ F.image (pack X), ∀ B ∈ G.image (pack X), ∀ C ∈ H.image (pack X),
      (A∪B∪C).card+2 ≤ X.card := by
  rintro _ ha _ hb _ hc
  obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hc
  have hs : A∪B∪C ⊆ X := union_subset
    (union_subset (mem_powerset.mp (hF hA)) (mem_powerset.mp (hG hB)))
    (mem_powerset.mp (hH hC))
  have he : pack X (A∪B∪C) = pack X A∪pack X B∪pack X C := by ext i; simp
  rw [← he, pack_card X hs]
  have hmiss := hCross A hA B hB C hC
  rw [card_sdiff_of_subset hs] at hmiss
  omega

private theorem cross_two_arbitrary_ground : CrossTwoProduct := by
  intro n X F G H hX hF hG hH hCross
  open _root_.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct in
  have hExact := exact_product_bound (F.image (pack X)) (G.image (pack X)) (H.image (pack X))
    (recode_cross_two X hF hG hH hCross)
  simp only [_root_.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct.sharpProductLimit,
    ite_eq_left hX, Nat.not_lt.mpr hX, false_or] at hExact
  obtain ⟨hb,he⟩ := hExact
  rw [family_image_card X hF,family_image_card X hG,family_image_card X hH] at hb he
  refine ⟨hb,fun heq => ?_⟩
  obtain ⟨Z,hZ,hF_eq,hG_eq,hH_eq⟩ := he.mp heq
  let Z' := Z.map (groundEmbedding X)
  have hZ' : Z' ⊆ X := by
    rintro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact groundEmbedding_mem X i
  have hCard' : Z'.card = X.card-2 := by simpa [Z'] using hZ
  let P := X \ Z'
  have hP : P.card = 2 := by
    rw [card_sdiff_of_subset hZ',hCard']
    omega
  have hBack : X \ P = Z' := by ext x; simp only [P,mem_sdiff]; specialize @hZ' x; tauto
  refine ⟨P,sdiff_subset,hP,?_⟩
  rw [hBack]
  exact ⟨family_image_powerset X hF hF_eq,family_image_powerset X hG hG_eq,
    family_image_powerset X hH hH_eq⟩

theorem minimum_degree_of_three_point_hole {n : ℕ} (F : Family n)
    (hc : covering F) (hd : downset F) (hu : unionDeficitAtLeast F 4 1)
    (hhole : ∃ H : Finset (Fin n), H.card = 3 ∧ ∀ A ∈ F, (A ∩ H).card ≤ 1) :
    (∃ x : Fin n, 32 * degree F x ≤ 2 ^ n) ∧
    (((∃ x : Fin n, 32 * degree F x = 2 ^ n) ∧
        (∀ x : Fin n, 2 ^ n ≤ 32 * degree F x)) ↔
      ∃ Z : Finset (Fin n), Z.card = 5 ∧ F = braceDaykin Z) := by
  obtain ⟨H,hcard,hh⟩ := hhole
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hcard
  let H : Finset (Fin n) := {x,y,z}
  let X : Finset (Fin n) := Hᶜ
  have hx : x ∈ H := by simp [H]
  have hy : y ∈ H := by simp [H]
  have hz : z ∈ H := by simp [H]
  have hem (a : Fin n) : ∅ ∈ link F a := mem_link.mpr
    ⟨notMem_empty _,by simpa using singleton_mem hc hd a⟩
  have hX : 2 ≤ X.card := by
    simpa [X,H] using link_three_cross_two hc hd hu (hem x) (hem y) (hem z)
  have hXC := card_compl_add_card H
  change X.card+H.card = Fintype.card (Fin n) at hXC
  rw [Fintype.card_fin] at hXC
  change H.card=3 at hcard
  let b : ℕ := 2^(X.card-2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hScale : 32*b=2^n := by
    have he : X.card-2+5=n := by omega
    calc
      32*b = 2^(X.card-2+5) := by dsimp [b]; rw [pow_add]; norm_num [mul_comm]
      _ = 2^n := congrArg (fun k : ℕ => 2^k) he
  have hCross' := cross_two_arbitrary_ground n X (link F x) (link F y) (link F z) hX
    (link_subset_power hx hh) (link_subset_power hy hh) (link_subset_power hz hh)
    (fun A hA B hB C hC => link_three_cross_two hc hd hu hA hB hC)
  change _ ≤ b^3 ∧ _ at hCross'
  have hProd : degree F x*degree F y*degree F z ≤ b^3 := by
    simpa only [card_link] using hCross'.1
  constructor
  · by_contra! h
    have hx' : b < degree F x := by have := h x; omega
    have hy' : b < degree F y := by have := h y; omega
    have hz' : b < degree F z := by have := h z; omega
    have hlt : b^3 < degree F x*degree F y*degree F z := by
      rw [pow_succ,pow_two]
      gcongr
    omega
  · constructor
    · rintro ⟨_,hmin⟩
      have hl (i : Fin n) : b ≤ degree F i := by have := hmin i; omega
      have hge : b^3 ≤ degree F x*degree F y*degree F z := by
        rw [pow_succ,pow_two]
        gcongr <;> exact hl _
      have he := le_antisymm hProd hge
      have heLinks : (link F x).card*(link F y).card*(link F z).card = b^3 := by
        simpa only [card_link] using he
      obtain ⟨P,hPX,hP,h₁,h₂,h₃⟩ := hCross'.2 heLinks
      have hdis : Disjoint H P := Finset.disjoint_left.mpr
        (fun v hvH hvP => (mem_compl.mp (hPX hvP)) hvH)
      have hE : X \ P = (H∪P)ᶜ := by
        ext a
        simp only [X,mem_sdiff,mem_compl,mem_union]
        tauto
      rw [hE] at h₁ h₂ h₃
      apply of_common_links hxy hxz hyz hP hdis hu hd hmin
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> assumption
    · rintro ⟨Z,hZ,hF⟩
      exact brace_equality_of_five hZ hF

end D5.S3.Combinatorics.SetFamilies.FourWiseHole
