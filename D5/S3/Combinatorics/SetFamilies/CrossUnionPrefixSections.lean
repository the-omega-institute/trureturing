/- GID: D5/S3/Combinatorics/SetFamilies/CrossUnionPrefixSections
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The prefix inequality gives cross-union deficits for fixed-coordinate sections. -/

import D5.S3.Combinatorics.SetFamilies.ThreeWiseDensity
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct

open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit (Family covering)


def headEmb (m n : ℕ) : Fin m ↪ Fin (m+n) :=
  ⟨Fin.castAdd n,Fin.castAdd_injective m n⟩

def tailEmb (m n : ℕ) : Fin n ↪ Fin (m+n) :=
  ⟨Fin.natAdd m,Fin.natAdd_injective n m⟩

def glue {m n : ℕ} (P : Finset (Fin m)) (A : Finset (Fin n)) : Finset (Fin (m+n)) :=
  (P.map (headEmb m n)) ∪ (A.map (tailEmb m n))

def sectionAt {m n : ℕ} (F : Family (m+n)) (P : Finset (Fin m)) : Family n :=
  univ.filter (fun A => glue P A ∈ F)

theorem mem_sectionAt {m n : ℕ} {F : Family (m+n)} {P : Finset (Fin m)} {A : Finset (Fin n)} :
    A∈sectionAt F P ↔ glue P A∈F := by simp [sectionAt]

private theorem head_tail_ne {m n : ℕ} (i : Fin m) (j : Fin n) :
    headEmb m n i ≠ tailEmb m n j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = m+j.val at hv
  omega

@[local simp] theorem head_mem_glue {m n : ℕ} {P : Finset (Fin m)}
    {A : Finset (Fin n)} {i : Fin m} : headEmb m n i ∈ glue P A ↔ i∈P := by
  simp only [glue,mem_union,mem_map]
  constructor
  · rintro (⟨j,hj,he⟩|⟨j,_,he⟩)
    · exact (headEmb m n).injective he ▸ hj
    · exact (head_tail_ne i j he.symm).elim
  · exact fun h => Or.inl ⟨i,h,rfl⟩

@[local simp] theorem tail_mem_glue {m n : ℕ} {P : Finset (Fin m)}
    {A : Finset (Fin n)} {i : Fin n} : tailEmb m n i ∈ glue P A ↔ i∈A := by
  simp only [glue,mem_union,mem_map]
  constructor
  · rintro (⟨j,_,he⟩|⟨j,hj,he⟩)
    · exact (head_tail_ne j i he).elim
    · exact (tailEmb m n).injective he ▸ hj
  · exact fun h => Or.inr ⟨i,h,rfl⟩

theorem glue_card {m n : ℕ} (P : Finset (Fin m)) (A : Finset (Fin n)) :
    (glue P A).card=P.card+A.card := by
  have hd : Disjoint (P.map (headEmb m n)) (A.map (tailEmb m n)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,he⟩ := mem_map.mp hy
    exact head_tail_ne i j he.symm
  simp [glue,card_union_of_disjoint hd]

private theorem union_glue {m n : ℕ} (P Q : Finset (Fin m)) (A B : Finset (Fin n)) :
    glue P A ∪ glue Q B = glue (P∪Q) (A∪B) := by
  simp only [glue,map_union]
  ac_rfl

private theorem all_glue {m n : ℕ} {S : Finset (Fin (m+n))} :
    ∃ P : Finset (Fin m), ∃ A : Finset (Fin n), glue P A=S := by
  refine ⟨univ.filter (fun i => headEmb m n i ∈ S),
    univ.filter (fun i => tailEmb m n i ∈ S),?_⟩
  ext x
  refine Fin.addCases ?_ ?_ x
  · intro i
    change headEmb m n i ∈ _ ↔ headEmb m n i ∈ S
    simp
  · intro i
    change tailEmb m n i ∈ _ ↔ tailEmb m n i ∈ S
    simp

private theorem cardinality_by_sections {m n : ℕ} (F : Family (m+n)) :
    F.card=∑ P : Finset (Fin m), (sectionAt F P).card := by
  classical
  let D := (univ : Finset (Finset (Fin m))).sigma (fun P => sectionAt F P)
  let f (p : Sigma fun _ : Finset (Fin m) => Finset (Fin n)) := glue p.1 p.2
  have he : D.image f=F := by
    ext x
    constructor
    · rintro h
      obtain ⟨⟨P,A⟩,hp,rfl⟩ := mem_image.mp h
      exact mem_sectionAt.mp (mem_sigma.mp hp).2
    · intro hx
      obtain ⟨P,A,rfl⟩ := all_glue (S := x)
      exact mem_image.mpr ⟨⟨P,A⟩,mem_sigma.mpr ⟨mem_univ _,mem_sectionAt.mpr hx⟩,rfl⟩
  have hi : Set.InjOn f D := by
    intro ⟨P,A⟩ _ ⟨Q,B⟩ _ h
    change glue P A=glue Q B at h
    have hP : P=Q := by
      ext i
      simpa using congrArg (fun T => headEmb m n i∈T) h
    have hA : A=B := by
      ext i
      simpa using congrArg (fun T => tailEmb m n i∈T) h
    cases hP
    cases hA
    rfl
  calc
    F.card = (D.image f).card := congrArg card he.symm
    _ = D.card := card_image_of_injOn hi
    _ = _ := card_sigma _ _



private theorem card_bound_by_prefix {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    S.card + (i.val + 1) ≤ (S ∩ Iic i).card + n := by
  have hs : S ⊆ (S ∩ Iic i) ∪ (Iic i)ᶜ := by
    intro j hj
    by_cases h : j ∈ Iic i
    · exact mem_union_left _ (mem_inter.mpr ⟨hj,h⟩)
    · exact mem_union_right _ (mem_compl.mpr h)
  have h := (card_le_card hs).trans (card_union_le _ _)
  rw [card_compl,Fintype.card_fin,Fin.card_Iic] at h
  omega

private theorem card_prefix_biUnion {n : ℕ} (B : Fin 3 → Finset (Fin n)) (i : Fin n) :
    (univ.biUnion B ∩ Iic i).card ≤ ∑ j : Fin 3, (B j ∩ Iic i).card := by
  have h : univ.biUnion B ∩ Iic i = univ.biUnion (fun j => B j ∩ Iic i) := by
    ext x
    simp only [mem_inter,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨⟨j,hj⟩,hi⟩
      exact ⟨j,hj,hi⟩
    · rintro ⟨j,hj,hi⟩
      exact ⟨⟨j,hj⟩,hi⟩
  rw [h]
  exact card_biUnion_le

theorem crossOmit_sections {m n t : ℕ} (ht : 1 ≤ t)
    {G : Fin 3 → Family (m+n)} (hR : ∀ j, RightClosed (G j)) (hG : CrossOmit t G)
    (P : Fin 3 → Finset (Fin m)) (hFront : (univ.biUnion P).card + t > m) :
    CrossOmit (t + (∑ j : Fin 3, (P j).card) - m) (fun j => sectionAt (G j) (P j)) := by
  intro A hA
  let B (j : Fin 3) := glue (P j) (A j)
  have hB (j : Fin 3) : B j ∈ G j := mem_sectionAt.mp (hA j)
  have htn : t ≤ m+n := by have h := hG B hB; omega
  obtain ⟨i,hi⟩ := grouped_prefix_of_cross_omit ht htn hR hG hB
  refine Fin.addCases ?_ ?_ i hi
  · intro k hk
    have hcompare (j : Fin 3) :
        (P j ∩ Iic k).card ≤ (B j ∩ Iic (Fin.castAdd n k)).card := by
      rw [← card_map (headEmb m n)]
      apply card_le_card
      intro x hx
      obtain ⟨l,hl,rfl⟩ := mem_map.mp hx
      rcases mem_inter.mp hl with ⟨hp,hk⟩
      refine mem_inter.mpr ⟨head_mem_glue.mpr hp,?_⟩
      apply mem_Iic.mpr
      change l.val ≤ k.val
      exact (mem_Iic.mp hk : l ≤ k)
    have hs := sum_le_sum (s := univ) (fun j _ => hcompare j)
    have hu := card_prefix_biUnion P k
    have hb := card_bound_by_prefix (univ.biUnion P) k
    change (∑ j : Fin 3, (B j ∩ Iic (Fin.castAdd n k)).card)+t ≤ k.val+1 at hk
    omega
  · intro k hk
    have hcompare (j : Fin 3) :
        (B j ∩ Iic (Fin.natAdd m k)).card = (P j).card + (A j ∩ Iic k).card := by
      have he : B j ∩ Iic (Fin.natAdd m k) = glue (P j) (A j ∩ Iic k) := by
        ext x
        refine Fin.addCases ?_ ?_ x
        · intro l
          change headEmb m n l ∈ _ ↔ headEmb m n l ∈ _
          have hlt : headEmb m n l ≤ Fin.natAdd m k := by
            change l.val ≤ m+k.val
            omega
          simp only [mem_inter,head_mem_glue,mem_Iic,hlt,and_true,B]
        · intro l
          change tailEmb m n l ∈ _ ↔ tailEmb m n l ∈ _
          have hle : tailEmb m n l ≤ Fin.natAdd m k ↔ l ≤ k := by
            change m+l.val ≤ m+k.val ↔ l.val ≤ k.val
            omega
          simp only [B,mem_inter,tail_mem_glue,mem_Iic,hle]
      rw [he,glue_card]
    simp_rw [hcompare] at hk
    rw [sum_add_distrib] at hk
    change (∑ j : Fin 3, (P j).card) + (∑ j : Fin 3, (A j ∩ Iic k).card) + t ≤ m+k.val+1 at hk
    have hs := card_prefix_biUnion A k
    have hb := card_bound_by_prefix (univ.biUnion A) k
    have hcap : (univ.biUnion A).card ≤ n := by simpa using card_le_univ (univ.biUnion A)
    omega

theorem sectionAt_closed {m n : ℕ} {F : Family (m+n)} (hF : SubsetClosed F)
    (P : Finset (Fin m)) : SubsetClosed (sectionAt F P) := by
  intro A hA B hBA
  apply mem_sectionAt.mpr
  apply hF _ (mem_sectionAt.mp hA) _
  exact union_subset_union Subset.rfl (map_subset_map.mpr hBA)

theorem sectionAt_rightClosed {m n : ℕ} {F : Family (m+n)} (hF : RightClosed F)
    (P : Finset (Fin m)) : RightClosed (sectionAt F P) := by
  intro A hA x hx y hy hxy
  have hlt : tailEmb m n x < tailEmb m n y := by
    change m+x.val < m+y.val
    exact Nat.add_lt_add_left hxy m
  have hMove := hF _ (mem_sectionAt.mp hA) (tailEmb m n x) (tail_mem_glue.mpr hx)
    (tailEmb m n y) (fun h => hy (tail_mem_glue.mp h)) hlt
  have he : insert (tailEmb m n y) ((glue P A).erase (tailEmb m n x)) =
      glue P (insert y (A.erase x)) := by
    ext z
    refine Fin.addCases ?_ ?_ z
    · intro k
      change headEmb m n k ∈ _ ↔ headEmb m n k ∈ _
      simp [head_mem_glue,head_tail_ne]
    · intro k
      change tailEmb m n k ∈ _ ↔ tailEmb m n k ∈ _
      simp [tail_mem_glue,(tailEmb m n).injective.eq_iff]
  exact mem_sectionAt.mpr (he ▸ hMove)

private theorem sectionAt_rightMove {m n : ℕ} {F : Family (m+n)} (hF : RightClosed F)
    {P : Finset (Fin m)} {x y : Fin m} (hx : x ∈ P) (hy : y ∉ P) (hlt : x < y) :
    sectionAt F P ⊆ sectionAt F (insert y (P.erase x)) := by
  intro A hA
  have hlt' : headEmb m n x < headEmb m n y := hlt
  have hMove := hF _ (mem_sectionAt.mp hA) (headEmb m n x) (head_mem_glue.mpr hx)
    (headEmb m n y) (fun h => hy (head_mem_glue.mp h)) hlt'
  have he : insert (headEmb m n y) ((glue P A).erase (headEmb m n x)) =
      glue (insert y (P.erase x)) A := by
    ext z
    refine Fin.addCases ?_ ?_ z
    · intro k
      change headEmb m n k ∈ _ ↔ headEmb m n k ∈ _
      simp [head_mem_glue,(headEmb m n).injective.eq_iff]
    · intro k
      change tailEmb m n k ∈ _ ↔ tailEmb m n k ∈ _
      simp [tail_mem_glue,(head_tail_ne _ _).symm]
  exact mem_sectionAt.mpr (he ▸ hMove)

private theorem singleton_sections_monotone {m n : ℕ} {F : Family (m+n)} (hF : RightClosed F)
    {x y : Fin m} (h : x ≤ y) : sectionAt F {x} ⊆ sectionAt F {y} := by
  rcases h.lt_or_eq with hlt | rfl
  · simpa [hlt.ne.symm] using
      sectionAt_rightMove hF (P := {x}) (mem_singleton_self _) (by simp [hlt.ne.symm]) hlt
  · exact Subset.rfl

theorem sectionAt_cov_of_lowest_pair {m n : ℕ} {F : Family (m+(n+1))}
    (hR : RightClosed F) {x : Fin m}
    (hx : ∀ j : Fin m, x ≤ j) (h : glue (m := m) (n := n+1) {x} {0} ∈ F) :
    ∀ j : Fin m, covering (sectionAt (m := m) (n := n+1) F {j}) := by
  intro j k
  have hR' := sectionAt_rightClosed (m := m) (n := n+1) hR {x}
  have hmono := singleton_sections_monotone (m := m) (n := n+1) hR (hx j)
  refine ⟨{k},hmono ?_,mem_singleton_self _⟩
  by_cases hk : k = 0
  · subst k
    exact mem_sectionAt.mpr h
  · have h' := hR' {0} (mem_sectionAt.mpr h) 0 (mem_singleton_self _) k (by simp [hk])
      (Fin.pos_iff_ne_zero.mpr hk)
    simpa using h'

theorem three_distinct_singleton_density_sum {m n t : ℕ} {F : Family (m+n)}
    (hD : SubsetClosed F) (hR : RightClosed F) (hF : CrossOmit t (fun _ => F))
    (ht : 1 ≤ t) (hm : m < t+3)
    {p : Fin 3 → Fin m} (hp : Function.Injective p)
    (hC : ∀ j, missingSupport (sectionAt F {p j}) < 1)
    (hN : ∀ j, (sectionAt F {p j}).Nonempty) :
    ∑ j : Fin 3, density (sectionAt F {p j}) ≤ 1 := by
  have hFront : ((univ : Finset (Fin 3)).biUnion (fun j => ({p j} : Finset (Fin m)))).card = 3 := by
    have he : (univ : Finset (Fin 3)).biUnion (fun j => ({p j} : Finset (Fin m))) = univ.image p := by
      ext x
      simp [eq_comm]
    rw [he,card_image_of_injective _ hp,card_univ,Fintype.card_fin]
  have hCross := crossOmit_sections ht (fun _ => hR) hF (fun j => {p j}) (by omega)
  have hcrossOne : CrossOmit 1 (fun j => sectionAt F {p j}) := by
    apply cross_deficit_mono ?_ hCross
    simp only [card_singleton, Fin.sum_univ_three]
    omega
  exact crossOne_sum_all_covering (fun j => sectionAt_closed hD {p j})
    (fun j => sectionAt_rightClosed hR {p j}) hcrossOne hN hC

theorem density_by_sections {m n : ℕ} (F : Family (m+n)) :
    (2:ℝ)^m * density F = ∑ P : Finset (Fin m), density (sectionAt F P) := by
  unfold density
  rw [cardinality_by_sections F,Nat.cast_sum,pow_add]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  field_simp

def terminalPair (m : ℕ) (hm : 2 ≤ m) : Finset (Fin m) :=
  {⟨m-2,by omega⟩,⟨m-1,by omega⟩}

theorem terminalPair_card (m : ℕ) (hm : 2 ≤ m) : (terminalPair m hm).card = 2 := by
  have h : (⟨m-2,by omega⟩ : Fin m) ≠ ⟨m-1,by omega⟩ := by
    intro he
    have hv := congrArg Fin.val he
    change m-2=m-1 at hv
    omega
  simp [terminalPair,h]

private theorem head_pair_can_shift {m : ℕ} (hm : 2 ≤ m) {P : Finset (Fin m)} (hP : P.card=2)
    (hNot : P ≠ terminalPair m hm) : ∃ x ∈ P, ∃ y ∉ P, x < y := by
  let Q := terminalPair m hm
  have hQ : Q.card = 2 := terminalPair_card m hm
  have hPQ : ¬ P ⊆ Q := fun h => hNot (eq_of_subset_of_card_le h (by change Q.card ≤ P.card; omega))
  have hQP : ¬ Q ⊆ P := fun h => hNot (eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨x,hxP,hxQ⟩ := not_subset.mp hPQ
  obtain ⟨y,hyQ,hyP⟩ := not_subset.mp hQP
  refine ⟨x,hxP,y,hyP,?_⟩
  simp only [Q,terminalPair,mem_insert,mem_singleton] at hyQ hxQ
  have hx : x.val < m-2 := by
    by_contra! h
    have hxLt := x.isLt
    obtain h' | h' : x.val=m-2 ∨ x.val=m-1 := by omega
    · exact hxQ (Or.inl (Fin.ext h'))
    · exact hxQ (Or.inr (Fin.ext h'))
  rcases hyQ with rfl | rfl
  · exact hx
  · change x.val < m-1
    omega

theorem sectionDeficit_of_large_pattern {m n t : ℕ} {F : Family (m+n)}
    (hR : RightClosed F) (hF : CrossOmit t (fun _ => F)) (ht : 1 ≤ t)
    {P : Finset (Fin m)} (hP : m < P.card+t) :
    CrossOmit (t+3*P.card-m) (fun _ => sectionAt F P) := by
  have he : (univ.biUnion (fun _ : Fin 3 => P)) = P := by
    ext x
    simp
  have h := crossOmit_sections ht (fun _ => hR) hF (fun _ => P)
    (by rw [he]; exact hP)
  convert h using 1
  rw [Fin.sum_univ_three]
  omega

theorem sectionDeficit_of_nonterminal_pair {m n t : ℕ} {F : Family (m+n)}
    (hR : RightClosed F) (hF : CrossOmit t (fun _ => F)) (ht : 1 ≤ t)
    (hm : m=t+2) {P : Finset (Fin m)} (hP : P.card=2)
    (hNot : P ≠ terminalPair m (by omega)) : CrossOmit 4 (fun _ => sectionAt F P) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := head_pair_can_shift (by omega : 2 ≤ m) hP hNot
  let Q := insert y (P.erase x)
  have hy' : y ∉ P.erase x := fun h => hy (mem_erase.mp h).2
  have hQ : Q.card = 2 := by
    rw [card_insert_of_notMem hy', card_erase_of_mem hx,hP]
  let H : Fin 3 → Finset (Fin m) := ![P,P,Q]
  have hSup : insert y P ⊆ univ.biUnion H := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_biUnion.mpr ⟨2,mem_univ _,mem_insert_self _ _⟩
    · exact mem_biUnion.mpr ⟨0,mem_univ _,hz⟩
  have hCard := card_le_card hSup
  rw [card_insert_of_notMem hy,hP] at hCard
  have hCross := crossOmit_sections ht (fun _ => hR) hF H (by omega)
  have hExp : t+(∑ j : Fin 3, (H j).card)-m = 4 := by
    rw [Fin.sum_univ_three]
    change t+(P.card+P.card+Q.card)-m = 4
    omega
  rw [hExp] at hCross
  intro A hA
  apply hCross A
  intro j
  fin_cases j
  · exact hA 0
  · exact hA 1
  · exact sectionAt_rightMove hR hx hy hxy (hA 2)

theorem crossDeficit_with_terminal_pair {m n t : ℕ} {F : Family (m+n)}
    (hR : RightClosed F) (hF : CrossOmit t (fun _ => F)) (ht : 1 ≤ t)
    (hm : m=t+2) {P Q : Finset (Fin m)} (hP : P.card=2) (hQ : Q.card=2) (hne : P ≠ Q) :
    CrossOmit 4 (![sectionAt F Q,sectionAt F Q,sectionAt F P]) := by
  let H : Fin 3 → Finset (Fin m) := ![Q,Q,P]
  have hQP : ¬ P ⊆ Q := fun h => hne (eq_of_subset_of_card_le h (by omega))
  obtain ⟨x,hxP,hxQ⟩ := not_subset.mp hQP
  have hSup : insert x Q ⊆ univ.biUnion H := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_biUnion.mpr ⟨2,mem_univ _,hxP⟩
    · exact mem_biUnion.mpr ⟨0,mem_univ _,hz⟩
  have hCard := card_le_card hSup
  rw [card_insert_of_notMem hxQ,hQ] at hCard
  have hCross := crossOmit_sections ht (fun _ => hR) hF H (by omega)
  have hExp : t+(∑ j : Fin 3, (H j).card)-m = 4 := by
    rw [Fin.sum_univ_three]
    change t+(Q.card+Q.card+P.card)-m = 4
    omega
  rw [hExp] at hCross
  convert hCross using 1
  funext j
  fin_cases j <;> rfl

end D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
