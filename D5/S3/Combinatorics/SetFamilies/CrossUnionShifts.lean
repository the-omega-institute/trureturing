/- GID: D5/S3/Combinatorics/SetFamilies/CrossUnionShifts
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.Hall.Finite, mathlib/module/Mathlib.Combinatorics.SetFamily.Compression.UV, mathlib/module/Mathlib.Data.Fintype.Powerset, mathlib/module/Mathlib.Data.Finset.Max, mathlib/module/Mathlib.Algebra.BigOperators.Fin, mathlib/module/Mathlib.Analysis.Real.Sqrt, mathlib/module/Mathlib.Tactic.NormNum, mathlib/module/Mathlib.Tactic.ByContra, mathlib/module/Mathlib.Tactic.FinCases, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.Positivity, mathlib/module/Mathlib.Tactic.Push, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Tactic.SplitIfs, mathlib/module/Mathlib.Tactic.Tauto]
   utility: none
   digest: Right shifts preserve transversal union deficits and give a finite random-walk bound. -/

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SetFamily.Compression.UV
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct

abbrev CubeFamily (n : ℕ) := Finset (Finset (Fin n))

def productCard {n : ℕ} (G : Fin 3 → CubeFamily n) : ℕ :=
  ∏ j, (G j).card

/-! ## Prefix matching -/

private abbrev Label {n : ℕ} := Fin 3 × Fin n

private def labelsBefore {n : ℕ} (B : Fin 3 → Finset (Fin n)) (i : Fin n) :
    Finset (Label (n := n)) :=
  univ.filter (fun p => p.2 ≤ i ∧ p.2 ∈ B p.1)

private theorem labelsBefore_card {n : ℕ} (B : Fin 3 → Finset (Fin n)) (i : Fin n) :
    (labelsBefore B i).card = ∑ j : Fin 3, (B j ∩ Iic i).card := by
  unfold labelsBefore
  simp only [card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [← card_filter]
  congr 1
  ext a
  simp [and_comm]

private theorem suffix_has_matching {n : ℕ} (B : Fin 3 → Finset (Fin n)) (k : ℕ)
    (h : ∀ i : Fin n, i.val+1-k ≤ (labelsBefore B i).card) :
    ∃ f : {i : Fin n // k ≤ i.val} → Label (n := n), Function.Injective f ∧
      ∀ i, (f i).2 ≤ i.val ∧ (f i).2 ∈ B (f i).1 := by
  classical
  let Tail := {i : Fin n // k ≤ i.val}
  have hHall (S : Finset Tail) : S.card ≤ (S.biUnion (fun i => labelsBefore B i.1)).card := by
    by_cases hS : S.Nonempty
    · obtain ⟨i,hi,hmax⟩ := S.exists_max_image (fun x => x.1.val) hS
      let Val := S.image (fun x => x.1.val)
      have hiCard : S.card ≤ i.1.val + 1 - k := by
        have hsub : Val ⊆ Icc k i.1.val := by
          rintro a ha
          obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
          exact mem_Icc.mpr ⟨x.2,hmax x hx⟩
        have hVal : Val.card = S.card := by
          change (S.image (fun x => x.1.val)).card = S.card
          exact card_image_of_injective _ (fun _ _ e => Subtype.ext (Fin.ext e))
        have hl := card_le_card hsub
        simpa only [hVal,Nat.card_Icc] using hl
      have hsub : labelsBefore B i.1 ⊆ S.biUnion (fun x => labelsBefore B x.1) :=
        fun p hp => mem_biUnion.mpr ⟨i,hi,hp⟩
      exact hiCard.trans ((h i.1).trans (card_le_card hsub))
    · rw [not_nonempty_iff_eq_empty.mp hS]
      simp
  obtain ⟨f,hinj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun i : Tail => labelsBefore B i.1)).mp hHall
  exact ⟨f,hinj,fun i => (mem_filter.mp (hf i)).2⟩

private def prefixDominates {α : Type*} [LinearOrder α] [LocallyFiniteOrderBot α]
    (A T : Finset α) : Prop :=
  ∀ i, (T ∩ Iic i).card ≤ (A ∩ Iic i).card

private theorem split_card {α : Type*} [Fintype α] [LinearOrder α]
    [LocallyFiniteOrderBot α] [LocallyFiniteOrderTop α] (A : Finset α) (i : α) :
    (A∩Iic i).card+(A∩Ioi i).card=A.card := by
  have hd : Disjoint (A∩Iic i) (A∩Ioi i) := disjoint_left.mpr (fun x hx hy =>
    (not_lt_of_ge (mem_Iic.mp (mem_inter.mp hx).2)) (mem_Ioi.mp (mem_inter.mp hy).2))
  rw [← card_union_of_disjoint hd]
  congr 1
  ext x
  simp only [mem_union,mem_inter,mem_Iic,mem_Ioi]
  have ho := le_or_gt x i
  tauto

private theorem complete_to_dominance {α : Type*} [Fintype α] [LinearOrder α]
    [LocallyFiniteOrderBot α] [LocallyFiniteOrderTop α] {A T : Finset α}
    (h : prefixDominates A T) (ht : T.card ≤ A.card) :
    ∃ C : Finset α, T ⊆ C ∧ C.card=A.card ∧ prefixDominates A C := by
  have aux (d : ℕ) (T : Finset α) (h : prefixDominates A T) (he : T.card+d=A.card) :
      ∃ C : Finset α, T ⊆ C ∧ C.card=A.card ∧ prefixDominates A C := by
    induction d generalizing T with
    | zero => exact ⟨T,Subset.refl _,by simpa using he,h⟩
    | succ d ih =>
      have hlt : T.card < A.card := by omega
      have hne : (univ \ T).Nonempty := by
        apply sdiff_nonempty.mpr
        intro hsub
        have hh := card_le_card (show A ⊆ T from (subset_univ _).trans hsub)
        omega
      obtain ⟨b,hb,hmax⟩ := (univ \ T).exists_max_image id hne
      have hbn : b ∉ T := (mem_sdiff.mp hb).2
      have hc : (insert b T).card+d=A.card := by
        rw [card_insert_of_notMem hbn]
        omega
      have hd : prefixDominates A (insert b T) := by
        intro i
        by_cases hbi : b ≤ i
        · have hsub : A∩Ioi i ⊆ T∩Ioi i := by
            rintro x hx
            have hix := mem_Ioi.mp (mem_inter.mp hx).2
            have ht' : x ∈ T := by
              by_contra hn
              have hm : x ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ x,hn⟩
              have hh : x ≤ b := hmax x hm
              exact (not_lt_of_ge hh) (lt_of_le_of_lt hbi hix)
            exact mem_inter.mpr ⟨ht',(mem_inter.mp hx).2⟩
          have hA := split_card A i
          have hT := split_card T i
          have htail := card_le_card hsub
          rw [insert_inter_of_mem (mem_Iic.mpr hbi),
            card_insert_of_notMem (fun hu => hbn (mem_inter.mp hu).1)]
          omega
        · rw [insert_inter_of_notMem (fun hu => hbi (mem_Iic.mp hu))]
          exact h i
      obtain ⟨C,hTC,hCA,hDominance⟩ := ih (insert b T) hd hc
      exact ⟨C,subset_insert _ _ |>.trans hTC,hCA,hDominance⟩
  exact aux (A.card-T.card) T h (by omega)

private theorem dominance_suffix_cover {n : ℕ} (B : Fin 3 → Finset (Fin n)) (k : ℕ)
    (h : ∀ i : Fin n, i.val+1-k ≤ (labelsBefore B i).card) :
    ∃ C : Fin 3 → Finset (Fin n),
      (∀ j, (C j).card = (B j).card ∧ prefixDominates (B j) (C j)) ∧
      ∀ i : Fin n, k ≤ i.val → i ∈ univ.biUnion C := by
  classical
  let Tail := {i : Fin n // k ≤ i.val}
  obtain ⟨f,hfinj,hf⟩ := suffix_has_matching B k h
  let fibre (j : Fin 3) : Finset Tail := univ.filter fun i => (f i).1=j
  let dest (i : Tail) : Fin n := i.1
  let orig (i : Tail) : Fin n := (f i).2
  let T (j : Fin 3) : Finset (Fin n) := (fibre j).image dest
  have hinjD : Function.Injective dest := Subtype.val_injective
  have hinjO (j : Fin 3) : Set.InjOn orig ↑(fibre j) := by
    intro a ha b hb he
    apply hfinj
    apply Prod.ext _ he
    exact ((mem_filter.mp ha).2).trans ((mem_filter.mp hb).2).symm
  have hOrig (j : Fin 3) (i : Tail) (hi : i ∈ fibre j) : orig i ∈ B j := by
    have hji := (mem_filter.mp hi).2
    simpa only [orig,hji] using (hf i).2
  have hT (j : Fin 3) : (T j).card ≤ (B j).card := by
    have hs : (fibre j).image orig ⊆ B j := by
      rintro _ hm
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      exact hOrig j i hi
    have hh := card_le_card hs
    simpa only [T,card_image_of_injOn (hinjO j),card_image_of_injective _ hinjD] using hh
  have hDom (j : Fin 3) : prefixDominates (B j) (T j) := by
    intro a
    let src := (fibre j).filter fun i => dest i ≤ a
    have he : src.image dest = T j ∩ Iic a := by
      ext v
      constructor
      · intro hv
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
        exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hi).1,mem_Iic.mpr (mem_filter.mp hi).2⟩
      · intro hv
        obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hv).1
        exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,mem_Iic.mp (mem_inter.mp hv).2⟩)
    have hs : src.image orig ⊆ B j ∩ Iic a := by
      rintro _ hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      apply mem_inter.mpr
      refine ⟨hOrig j i (mem_filter.mp hi).1,mem_Iic.mpr ?_⟩
      have hh := (hf i).1
      exact (show orig i ≤ dest i from hh).trans (mem_filter.mp hi).2
    have hh := card_le_card hs
    rw [← he,card_image_of_injective _ hinjD]
    rw [card_image_of_injOn ((hinjO j).mono (by intro i hi; exact (mem_filter.mp hi).1))] at hh
    exact hh
  choose C hTC hCard hC using fun j => complete_to_dominance (hDom j) (hT j)
  refine ⟨C,fun j => ⟨hCard j,hC j⟩,?_⟩
  intro i hi
  let i' : Tail := ⟨i,hi⟩
  have hm : i' ∈ fibre (f i').1 := mem_filter.mpr ⟨mem_univ _,rfl⟩
  exact mem_biUnion.mpr ⟨(f i').1,mem_univ _,hTC _ (mem_image_of_mem _ hm)⟩

def RightClosed {α : Type*} [LinearOrder α] (G : Finset (Finset α)) : Prop :=
  ∀ A ∈ G, ∀ x ∈ A, ∀ y ∉ A, x < y → insert y (A.erase x) ∈ G

private theorem mem_of_prefixDominates {α : Type*} [LinearOrder α] [LocallyFiniteOrderBot α]
    {G : Finset (Finset α)} (hclosed : RightClosed G)
    {A C : Finset α} (hA : A ∈ G) (hCard : C.card=A.card) (hD : prefixDominates A C) :
    C ∈ G := by
  classical
  have aux (d : ℕ) (U : Finset α) (hU : U ∈ G) (hcu : C.card=U.card)
      (hdom : prefixDominates U C) (hd : (U \ C).card=d) : C ∈ G := by
    induction d using Nat.strong_induction_on generalizing U with
    | h d ih =>
      by_cases hEq : U=C
      · exact hEq ▸ hU
      have hUC : (U \ C).Nonempty := sdiff_nonempty.mpr
        (fun hsub => hEq (eq_of_subset_of_card_le hsub hcu.le))
      have hCU : (C \ U).Nonempty := sdiff_nonempty.mpr
        (fun hsub => hEq (eq_of_subset_of_card_le hsub hcu.ge).symm)
      obtain ⟨x,hx,hxmin⟩ := (U \ C).exists_min_image id hUC
      obtain ⟨y,hy,hymin⟩ := (C \ U).exists_min_image id hCU
      have ⟨hxU,hxC⟩ := mem_sdiff.mp hx
      have ⟨hyC,hyU⟩ := mem_sdiff.mp hy
      have hxy : x < y := by
        by_contra! hle
        have hne : y ≠ x := fun he => hyU (he.symm ▸ hxU)
        have hyx : y < x := lt_of_le_of_ne hle hne
        have hsub : insert y (U∩Iic y) ⊆ C∩Iic y := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨hyC,mem_Iic.mpr (le_refl _)⟩
          · obtain ⟨hzU,hzy⟩ := mem_inter.mp hz
            apply mem_inter.mpr
            refine ⟨?_,hzy⟩
            by_contra hzC
            exact (not_lt_of_ge (hxmin z (mem_sdiff.mpr ⟨hzU,hzC⟩)))
              ((mem_Iic.mp hzy).trans_lt hyx)
        have hle := card_le_card hsub
        rw [card_insert_of_notMem (fun hy' => hyU (mem_inter.mp hy').1)] at hle
        have hh := hdom y
        omega
      let V := insert y (U.erase x)
      have hV : V ∈ G := hclosed U hU x hxU y hyU hxy
      have hvc : V.card=U.card := by
        dsimp [V]
        rw [card_insert_of_notMem (fun h => hyU (mem_erase.mp h).2),card_erase_of_mem hxU]
        have hp := card_pos.mpr ⟨x,hxU⟩
        omega
      have hdomV : prefixDominates V C := by
        intro z
        by_cases hyz : y ≤ z
        · have hxz := hxy.le.trans hyz
          have hcard : (V∩Iic z).card = (U∩Iic z).card := by
            dsimp [V]
            rw [insert_inter_of_mem (mem_Iic.mpr hyz),erase_inter,
              card_insert_of_notMem (fun hy' => hyU (mem_inter.mp (mem_erase.mp hy').2).1),
              card_erase_of_mem (mem_inter.mpr ⟨hxU,mem_Iic.mpr hxz⟩)]
            have hp := card_pos.mpr ⟨x,mem_inter.mpr ⟨hxU,mem_Iic.mpr hxz⟩⟩
            omega
          rw [hcard]
          exact hdom z
        · by_cases hxz : x ≤ z
          · have hsub : C∩Iic z ⊆ V∩Iic z := by
              intro t ht
              obtain ⟨htC,htz⟩ := mem_inter.mp ht
              have htU : t ∈ U := by
                by_contra! hnot
                exact hyz ((hymin t (mem_sdiff.mpr ⟨htC,hnot⟩)).trans (mem_Iic.mp htz))
              have hne : t ≠ x := fun he => hxC (he ▸ htC)
              exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hne,htU⟩),htz⟩
            exact card_le_card hsub
          · have he : V∩Iic z = U∩Iic z := by
              dsimp [V]
              rw [insert_inter_of_notMem (fun hy' => hyz (mem_Iic.mp hy')),erase_inter]
              exact erase_eq_of_notMem (fun hx' => hxz (mem_Iic.mp (mem_inter.mp hx').2))
            rw [he]
            exact hdom z
      have he : V \ C = (U \ C).erase x := by
        ext t
        by_cases ht : t=y <;> by_cases hxt : t=x <;>
          simp_all [V,mem_sdiff,mem_erase,mem_insert]
      have hsmall : (V \ C).card < d := by
        rw [he,card_erase_of_mem hx,hd]
        have hp := card_pos.mpr ⟨x,hx⟩
        omega
      exact ih _ hsmall V hV (hcu.trans hvc.symm) hdomV rfl
  exact aux _ A hA hCard hD rfl

def CrossOmit {n : ℕ} (t : ℕ) (G : Fin 3 → Finset (Finset (Fin n))) : Prop :=
  ∀ B : Fin 3 → Finset (Fin n), (∀ j, B j ∈ G j) → (univ.biUnion B).card+t ≤ n

private theorem grouped_prefix_of_cross_omit {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    {G : Fin 3 → Finset (Finset (Fin n))} (hG : ∀ j, RightClosed (G j))
    (hcross : CrossOmit t G) {B : Fin 3 → Finset (Fin n)} (hB : ∀ j, B j ∈ G j) :
    ∃ i : Fin n, (∑ j : Fin 3, (B j ∩ Iic i).card)+t ≤ i.val+1 := by
  by_contra! hbad
  have hpre (i : Fin n) : i.val+1-(t-1) ≤ (labelsBefore B i).card := by
    rw [labelsBefore_card]
    have h := hbad i
    omega
  obtain ⟨C,hC,hSuffix⟩ := dominance_suffix_cover B (t-1) hpre
  have hCG (j : Fin 3) : C j ∈ G j :=
    mem_of_prefixDominates (hG j) (hB j) (hC j).1 (hC j).2
  have hUpper := hcross C hCG
  let j : Fin n := ⟨t-1,by omega⟩
  have hSub : Icc j (⟨n-1,by omega⟩ : Fin n) ⊆ univ.biUnion C := by
    intro i hi
    exact hSuffix i (mem_Icc.mp hi).1
  have hCard := card_le_card hSub
  rw [Fin.card_Icc] at hCard
  change n-1+1-(t-1) ≤ (univ.biUnion C).card at hCard
  omega

private theorem weight_grouped_prefix {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    {G : Fin 3 → Finset (Finset (Fin n))} (hG : ∀ j, RightClosed (G j))
    (hcross : CrossOmit t G) {B : Fin 3 → Finset (Fin n)} (hB : ∀ j, B j ∈ G j) :
    ∃ i : Fin n, (3*t : ℤ) ≤
      ∑ j : Fin 3, (((i.val+1 : ℕ):ℤ)-3*((B j ∩ Iic i).card : ℤ)) := by
  obtain ⟨i,hi⟩ := grouped_prefix_of_cross_omit ht htn hG hcross hB
  refine ⟨i,?_⟩
  have hz : (∑ j : Fin 3, ((B j∩Iic i).card : ℤ))+(t:ℤ) ≤ (i.val:ℤ)+1 := by
    exact_mod_cast hi
  rw [sum_sub_distrib,← mul_sum]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  linarith only [hz]

/-! ## Right shifts of families -/

private def shiftSet {n : ℕ} (x y : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  UV.compress {y} {x} A

private def shiftFamily {n : ℕ} (x y : Fin n) (F : Finset (Finset (Fin n))) :=
  UV.compression ({y} : Finset (Fin n)) {x} F

private theorem shiftSet_eq {n : ℕ} (x y : Fin n) (A : Finset (Fin n)) :
    shiftSet x y A = if x ∈ A ∧ y ∉ A then insert y (A.erase x) else A := by
  have hcond : Disjoint ({y} : Finset (Fin n)) A ∧ ({x} : Finset (Fin n)) ≤ A
      ↔ x ∈ A ∧ y ∉ A := by simp [disjoint_singleton_left,and_comm]
  by_cases hc : x ∈ A ∧ y ∉ A
  · rw [shiftSet,UV.compress,ite_eq_left (hcond.mpr hc),ite_eq_left hc]
    have hxy : x ≠ y := fun h => hc.2 (h ▸ hc.1)
    ext z
    simp only [sup_eq_union,mem_sdiff,mem_union,mem_singleton,mem_insert,mem_erase]
    have hh : z = y → z ≠ x := fun he => he.symm ▸ hxy.symm
    tauto
  · rw [shiftSet,UV.compress,ite_eq_right (fun h => hc (hcond.mp h)),ite_eq_right hc]

private theorem shiftSet_preserves_outside {n : ℕ} {x y z : Fin n} (hxx : z ≠ x) (hyy : z ≠ y)
    (A : Finset (Fin n)) : z ∈ shiftSet x y A ↔ z ∈ A := by
  rw [shiftSet_eq]
  split_ifs <;> simp_all

private theorem shiftSet_new {n : ℕ} {x y : Fin n} {A B : Finset (Fin n)}
    (h : shiftSet x y A = B) (hne : A ≠ B) : x ∈ A ∧ y ∉ A ∧ y ∈ B ∧ x ∉ B := by
  rw [shiftSet_eq] at h
  split_ifs at h with hc
  · have hxy : x ≠ y := fun he => hc.2 (he ▸ hc.1)
    rw [← h]
    simp [hc,hxy]
  · exact (hne h).elim

private theorem shiftFamily_card {n : ℕ} (x y : Fin n) (F : Finset (Finset (Fin n))) :
    (shiftFamily x y F).card = F.card := by
  rw [shiftFamily,UV.card_compression]

private theorem mem_shiftFamily {n : ℕ} {F : Finset (Finset (Fin n))} {x y : Fin n}
    {A : Finset (Fin n)} :
    A ∈ shiftFamily x y F ↔ (A ∈ F ∧ shiftSet x y A ∈ F) ∨
      (A ∉ F ∧ ∃ B ∈ F, shiftSet x y B = A) := by
  unfold shiftFamily shiftSet
  rw [UV.mem_compression]

private theorem shift_preserves_cross {n t : ℕ} {G : Fin 3 → Finset (Finset (Fin n))}
    (hG : CrossOmit t G) (x y : Fin n) :
    CrossOmit t (fun j => shiftFamily x y (G j)) := by
  classical
  intro B hB
  have hBefore (i : Fin 3) : ∃ A ∈ G i,
      A=B i ∨ (A≠B i ∧ shiftSet x y A=B i) := by
    rcases mem_shiftFamily.mp (hB i) with ⟨h, _⟩ | ⟨hn,A,hA,he⟩
    · exact ⟨B i,h,Or.inl rfl⟩
    · exact ⟨A,hA,Or.inr ⟨fun h => hn (h ▸ hA),he⟩⟩
  choose A hA hStep using hBefore
  have hOutside (i : Fin 3) (z : Fin n) (hzx : z≠x) (hzy : z≠y) :
      z ∈ B i ↔ z ∈ A i := by
    rcases hStep i with h|⟨_,h⟩
    · rw [h]
    · rw [← h,shiftSet_preserves_outside hzx hzy]
  by_cases hSame : ∀ i, A i = B i
  · exact hG B (fun i => hSame i ▸ hA i)
  push Not at hSame
  obtain ⟨i₀,h₀⟩ := hSame
  have he₀ := ((hStep i₀).resolve_left h₀).2
  have hnew := shiftSet_new he₀ h₀
  let U := (univ : Finset (Fin 3)).biUnion B
  let V := (univ : Finset (Fin 3)).biUnion A
  have hxV : x∈V := mem_biUnion.mpr ⟨i₀,mem_univ _,hnew.1⟩
  have hyU : y∈U := mem_biUnion.mpr ⟨i₀,mem_univ _,hnew.2.2.1⟩
  have hxy : x≠y := fun e => hnew.2.1 (e ▸ hnew.1)
  have hOut (z : Fin n) (hx : z≠x) (hy : z≠y) (hU : z∈U) : z∈V := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hU
    exact mem_biUnion.mpr ⟨i,mem_univ _,(hOutside i z hx hy).mp hi⟩
  have hCount := hG A hA
  change V.card+t ≤ n at hCount
  change U.card+t ≤ n
  by_cases hxU : x∈U
  · by_cases hyV : y∈V
    · have hSub : U ⊆ V := by
        intro z hz
        by_cases e₁ : z=x
        · simpa only [e₁] using hxV
        by_cases e₂ : z=y
        · simpa only [e₂] using hyV
        · exact hOut z e₁ e₂ hz
      exact (Nat.add_le_add_right (card_le_card hSub) t).trans hCount
    · obtain ⟨i₁,_,hi₁⟩ := mem_biUnion.mp hxU
      have hi : i₁≠i₀ := fun he => hnew.2.2.2 (he ▸ hi₁)
      have hOld : A i₁ = B i₁ := by
        rcases hStep i₁ with h|⟨hn,he⟩
        · exact h
        · exact ((shiftSet_new he hn).2.2.2 hi₁).elim
      have hIn : shiftSet x y (B i₁) ∈ G i₁ := by
        rcases mem_shiftFamily.mp (hB i₁) with ⟨_,h⟩ | ⟨hn,_⟩
        · exact h
        · exact (hn (hOld ▸ hA i₁)).elim
      have hNot : y ∉ B i₁ := fun h =>
        hyV (mem_biUnion.mpr ⟨i₁,mem_univ _,hOld.symm ▸ h⟩)
      let C (i : Fin 3) := if i=i₁ then shiftSet x y (B i₁) else A i
      have hC (i : Fin 3) : C i ∈ G i := by
        by_cases h : i=i₁
        · subst i
          simpa [C] using hIn
        · simpa [C,h] using hA i
      have hSub : U ⊆ univ.biUnion C := by
        intro z hz
        by_cases e₁ : z=x
        · subst z
          exact mem_biUnion.mpr ⟨i₀,mem_univ _,by simpa [C,hi.symm] using hnew.1⟩
        by_cases e₂ : z=y
        · subst z
          refine mem_biUnion.mpr ⟨i₁,mem_univ _,?_⟩
          simp [C,shiftSet_eq,hi₁,hNot]
        · obtain ⟨i,_,hzi⟩ := mem_biUnion.mp hz
          refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
          by_cases he : i=i₁
          · subst i
            exact by simpa [C,shiftSet_preserves_outside e₁ e₂] using hzi
          · simpa [C,he] using (hOutside i z e₁ e₂).mp hzi
      exact (Nat.add_le_add_right (card_le_card hSub) t).trans (hG C hC)
  · have hSub : insert x (U.erase y) ⊆ V := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hxV
      · obtain ⟨hzy,hzU⟩ := mem_erase.mp hz
        exact hOut z (fun he => hxU (he ▸ hzU)) hzy hzU
    have hh := card_le_card hSub
    rw [card_insert_of_notMem (fun he => hxU (mem_erase.mp he).2),card_erase_of_mem hyU] at hh
    have hPos := card_pos.mpr ⟨y,hyU⟩
    omega

private def setWeight {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  ∑ a ∈ A, a.val

private def familyWeight {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ A ∈ F, setWeight A

private def chooseShift {n : ℕ} (x y : Fin n) (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) :=
  if shiftSet x y A ∈ F then A else shiftSet x y A

private theorem shift_image {n : ℕ} (x y : Fin n) (F : Finset (Finset (Fin n))) :
    F.image (chooseShift x y F) = shiftFamily x y F := by
  ext A
  rw [mem_shiftFamily]
  constructor
  · rintro h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    by_cases he : shiftSet x y B ∈ F
    · exact Or.inl (by simpa only [chooseShift,ite_eq_left he] using And.intro hB he)
    · rw [chooseShift,ite_eq_right he]
      exact Or.inr ⟨he,B,hB,rfl⟩
  · rintro (⟨hA,hB⟩|⟨hn,B,hB,he⟩)
    · exact mem_image.mpr ⟨A,hA,by simp [chooseShift,hB]⟩
    · exact mem_image.mpr ⟨B,hB,by simp [chooseShift,he,hn]⟩

private theorem shiftSet_weight {n : ℕ} {x y : Fin n} (hxy : x<y) {A : Finset (Fin n)} :
    setWeight A ≤ setWeight (shiftSet x y A) ∧
      (x∈A ∧ y∉A → setWeight A < setWeight (shiftSet x y A)) := by
  by_cases h : x∈A ∧ y∉A
  · have he := sum_erase_add A (fun a : Fin n => a.val) h.1
    rw [shiftSet_eq,ite_eq_left h,setWeight,setWeight,
      sum_insert (fun hi => h.2 (mem_erase.mp hi).2)]
    change x.val < y.val at hxy
    exact ⟨by omega,fun _ => by omega⟩
  · rw [shiftSet_eq,ite_eq_right h]
    exact ⟨le_rfl,fun c => (h c).elim⟩

private theorem shiftFamily_weight {n : ℕ} {x y : Fin n} (hxy : x<y)
    (F : Finset (Finset (Fin n))) :
    familyWeight F ≤ familyWeight (shiftFamily x y F) ∧
      ((∃ A ∈ F, x∈A ∧ y∉A ∧ insert y (A.erase x) ∉ F) →
        familyWeight F < familyWeight (shiftFamily x y F)) := by
  have hinj : Set.InjOn (chooseShift x y F) (↑F : Set (Finset (Fin n))) := by
    apply card_image_iff.mp
    rw [shift_image,shiftFamily_card]
  have hr : familyWeight (shiftFamily x y F) = ∑ A ∈ F, setWeight (chooseShift x y F A) := by
    rw [familyWeight,← shift_image, sum_image hinj]
  have hle (A : Finset (Fin n)) (_ : A ∈ F) : setWeight A ≤ setWeight (chooseShift x y F A) := by
    unfold chooseShift
    split_ifs
    · rfl
    · exact (shiftSet_weight hxy).1
  rw [hr]
  refine ⟨sum_le_sum hle,?_⟩
  rintro ⟨A,hAF,hx,hy,hn⟩
  have hs : shiftSet x y A ∉ F := by simpa [shiftSet_eq,hx,hy] using hn
  apply sum_lt_sum hle
  refine ⟨A,hAF,?_⟩
  rw [chooseShift,ite_eq_right hs]
  exact (shiftSet_weight hxy).2 ⟨hx,hy⟩

private theorem shift_weight_total {n : ℕ} {x y : Fin n} (hxy : x<y)
    (G : Fin 3 → Finset (Finset (Fin n)))
    (hbad : ∃ j : Fin 3, ∃ A ∈ G j, x∈A ∧ y∉A ∧ insert y (A.erase x) ∉ G j) :
    (∑ j : Fin 3, familyWeight (G j)) <
      ∑ j : Fin 3, familyWeight (shiftFamily x y (G j)) := by
  apply sum_lt_sum (fun j _ => (shiftFamily_weight hxy (G j)).1)
  obtain ⟨j,hj⟩ := hbad
  exact ⟨j,mem_univ _,(shiftFamily_weight hxy (G j)).2 hj⟩

private def groupWeight {n : ℕ} (G : Fin 3 → Finset (Finset (Fin n))) : ℕ :=
  ∑ j : Fin 3, familyWeight (G j)

private def groupWeightBound (n : ℕ) : ℕ :=
  ∑ _j : Fin 3, familyWeight (univ : Finset (Finset (Fin n)))

private theorem groupWeight_le {n : ℕ} (G : Fin 3 → Finset (Finset (Fin n))) :
    groupWeight G ≤ groupWeightBound n := by
  apply sum_le_sum
  intro j _
  exact sum_le_sum_of_subset (subset_univ (G j))

private theorem shift_induction {n t : ℕ} (P : (Fin 3 → Finset (Finset (Fin n))) → Prop)
    (base : ∀ G, CrossOmit t G → (∀ j, RightClosed (G j)) → P G)
    (step : ∀ G, CrossOmit t G → ∀ x y : Fin n, x < y →
      P (fun j => shiftFamily x y (G j)) → P G)
    {G : Fin 3 → Finset (Finset (Fin n))} (hG : CrossOmit t G) : P G := by
  classical
  have aux (d : ℕ) (F : Fin 3 → Finset (Finset (Fin n)))
      (hF : CrossOmit t F) (hd : groupWeightBound n-groupWeight F=d) : P F := by
    induction d using Nat.strong_induction_on generalizing F with
    | h d ih =>
      by_cases hClosed : ∀ j, RightClosed (F j)
      · exact base F hF hClosed
      unfold RightClosed at hClosed
      push Not at hClosed
      obtain ⟨j,A,hA,x,hx,y,hy,hxy,hn⟩ := hClosed
      let F' j := shiftFamily x y (F j)
      have hlt : groupWeight F < groupWeight F' := shift_weight_total hxy F ⟨j,A,hA,hx,hy,hn⟩
      have hle := groupWeight_le F'
      have hsmall : groupWeightBound n - groupWeight F' < d := by omega
      exact step F hF x y hxy (ih _ hsmall F' (shift_preserves_cross hF x y) rfl)
  exact aux _ G hG rfl

/-! ## Finite random walks -/

/-- The number of length-n walks that reach the given positive level,
with steps +1 and -2. Level zero is reached at the initial position. -/
def hitCount : ℕ → ℕ → ℕ
  | 0, gap => if gap = 0 then 1 else 0
  | n+1, 0 => 2^(n+1)
  | n+1, gap+1 => hitCount n gap + hitCount n (gap+3)

private theorem hitCount_le {q : ℝ} (hq : 0 ≤ q) (hroot : q^2+q=1) (n gap : ℕ) :
    (hitCount n gap : ℝ) ≤ 2^n*q^gap := by
  have hcubic : 1+q^3=2*q := by
    have he := congrArg (fun x : ℝ => q*x) hroot
    nlinarith only [hroot,he]
  induction n generalizing gap with
  | zero =>
    by_cases h : gap=0
    · subst gap
      norm_num [hitCount]
    · simp only [hitCount,ite_eq_right h,Nat.cast_zero]
      positivity
  | succ n ih =>
    cases gap with
    | zero => norm_num [hitCount]
    | succ gap =>
      calc
        (hitCount (n+1) (gap+1) : ℝ) = hitCount n gap + hitCount n (gap+3) := by
          simp only [hitCount,Nat.cast_add]
        _ ≤ 2^n*q^gap + 2^n*q^(gap+3) := add_le_add (ih gap) (ih (gap+3))
        _ = (2^n*q^gap)*(1+q^3) := by rw [pow_add]; ring
        _ = 2^(n+1)*q^(gap+1) := by rw [hcubic,pow_succ,pow_succ]; ring

private noncomputable def walkRoot : ℝ := (Real.sqrt 5-1)/2

private theorem walkRoot_bounds : 0 ≤ walkRoot ∧ walkRoot ≤ 5/8 ∧ walkRoot^2+walkRoot=1 := by
  have hp := Real.sqrt_nonneg (5:ℝ)
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hl : (1 : ℝ) ≤ Real.sqrt 5 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  have hu : Real.sqrt 5 ≤ (9/4 : ℝ) := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num,by norm_num⟩
  unfold walkRoot
  exact ⟨by linarith,by linarith,by nlinarith only [hs]⟩

private def reaches : (n : ℕ) → ℕ → (Fin n → Bool) → Bool
  | 0, gap, _ => decide (gap=0)
  | _+1, 0, _ => true
  | n+1, gap+1, w =>
    if w 0 then reaches n gap (Fin.tail w) else reaches n (gap+3) (Fin.tail w)

private theorem hitCount_eq_sum (n gap : ℕ) :
    hitCount n gap = ∑ w : Fin n → Bool, if reaches n gap w then 1 else 0 := by
  induction n generalizing gap with
  | zero =>
    by_cases h : gap=0
    · subst gap
      simp [hitCount,reaches]
    · simp [hitCount,reaches,h]
  | succ n ih =>
    cases gap with
    | zero =>
      simp [hitCount,reaches]
    | succ gap =>
      let e : Bool × (Fin n → Bool) ≃ (Fin (n+1) → Bool) := Fin.consEquiv (fun _ => Bool)
      have hSplit : (∑ w : Fin (n+1) → Bool, if reaches (n+1) (gap+1) w then 1 else 0) =
          ∑ h : Bool, ∑ w : Fin n → Bool, if reaches (n+1) (gap+1) (Fin.cons h w) then 1 else 0 := by
        let f : (Fin (n+1) → Bool) → ℕ := fun w => if reaches (n+1) (gap+1) w then 1 else 0
        calc
          _ = ∑ p : Bool × (Fin n → Bool), f (e p) :=
            (Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)).symm
          _ = _ := Fintype.sum_prod_type (fun p => f (e p))
      rw [hSplit,Fintype.sum_bool]
      simp only [hitCount,reaches,Fin.cons_zero,Fin.tail_cons,Bool.false_eq_true,ite_true,ite_false]
      rw [← ih gap,← ih (gap+3)]

private theorem hitCount_eq_card (n gap : ℕ) :
    hitCount n gap = ((univ : Finset (Fin n → Bool)).filter
      (fun w => reaches n gap w = true)).card := by
  rw [hitCount_eq_sum,Finset.card_filter]

private theorem words_reaching_bound {n gap : ℕ} (F : Finset (Fin n → Bool))
    (hF : ∀ w ∈ F, reaches n gap w = true) : F.card ≤ hitCount n gap := by
  rw [hitCount_eq_card]
  exact card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _,hF w hw⟩

private def prefixScore {n : ℕ} (word : Fin n → Bool) (length : ℕ) : ℤ :=
  ∑ i : Fin n, (if i.val < length then if word i then 1 else -2 else 0)

@[local simp] private theorem prefixScore_zero {n : ℕ} (word : Fin n → Bool) : prefixScore word 0 = 0 := by
  simp [prefixScore]

private theorem prefixScore_succ {n : ℕ} (word : Fin (n+1) → Bool) (k : ℕ) :
    prefixScore word (k+1) = (if word 0 then 1 else -2) + prefixScore (Fin.tail word) k := by
  unfold prefixScore
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.zero_lt_succ,ite_true,Fin.val_succ,Nat.succ_lt_succ_iff]
  rfl

private theorem reaches_iff_prefixScore {n gap : ℕ} (word : Fin n → Bool) :
    reaches n gap word = true ↔ ∃ k ≤ n, (gap:ℤ) ≤ prefixScore word k := by
  induction n generalizing gap with
  | zero =>
    constructor
    · intro h
      have hg : gap = 0 := by simpa [reaches] using h
      exact ⟨0,le_rfl,by simp [hg]⟩
    · rintro ⟨k,hk,hs⟩
      have h₁ : k=0 := by omega
      have h₂ : gap=0 := by simp [h₁] at hs; omega
      simp [reaches,h₂]
  | succ n ih =>
    cases gap with
    | zero =>
      simp only [reaches]
      exact ⟨fun _ => ⟨0,Nat.zero_le _,by simp⟩,fun _ => trivial⟩
    | succ g =>
      constructor
      · intro h
        by_cases hw : word 0 = true
        · have hg : reaches n g (Fin.tail word) = true := by simpa [reaches,hw] using h
          obtain ⟨k,hk,hs⟩ := (ih _).mp hg
          exact ⟨k+1,by omega,by rw [prefixScore_succ,ite_eq_left hw]; omega⟩
        · have hg : reaches n (g+3) (Fin.tail word) = true := by simpa [reaches,hw] using h
          obtain ⟨k,hk,hs⟩ := (ih _).mp hg
          exact ⟨k+1,by omega,by rw [prefixScore_succ,ite_eq_right hw]; omega⟩
      · rintro ⟨k,hk,hs⟩
        cases k with
        | zero => simp at hs; omega
        | succ k =>
          have hkn : k ≤ n := by omega
          rw [prefixScore_succ] at hs
          by_cases hw : word 0 = true
          · rw [ite_eq_left hw] at hs
            have hg : (g:ℤ) ≤ prefixScore (Fin.tail word) k := by omega
            simpa [reaches,hw] using (ih _).mpr ⟨k,hkn,hg⟩
          · rw [ite_eq_right hw] at hs
            have hg : ((g+3:ℕ):ℤ) ≤ prefixScore (Fin.tail word) k := by omega
            simpa [reaches,hw] using (ih _).mpr ⟨k,hkn,hg⟩

private def complementWord {n : ℕ} (B : Finset (Fin n)) (i : Fin n) : Bool :=
  decide (i ∉ B)

private theorem complementWord_injective (n : ℕ) : Function.Injective (@complementWord n) := by
  intro A B he
  ext i
  have hc := congrFun he i
  simpa [complementWord] using hc

private theorem prefixScore_complementWord {n : ℕ} (B : Finset (Fin n)) (i : Fin n) :
    prefixScore (complementWord B) (i.val+1) =
      ((i.val:ℕ):ℤ)+1-3*((B∩Iic i).card : ℤ) := by
  have hP : (univ.filter fun j : Fin n => j ≤ i) = Iic i := by ext j; simp
  have hB : (univ.filter fun j : Fin n => j ∈ B ∧ j ≤ i) = B∩Iic i := by ext j; simp
  calc
    _ = ∑ j : Fin n, ((if j ≤ i then (1:ℤ) else 0) - 3*(if j ∈ B ∧ j ≤ i then (1:ℤ) else 0)) := by
      unfold prefixScore
      apply sum_congr rfl
      intro j _
      have hj : j.val < i.val+1 ↔ j ≤ i := Nat.lt_succ_iff
      simp only [complementWord,hj,decide_eq_true_eq]
      by_cases ha : j ≤ i <;> by_cases hb : j∈B <;> norm_num [ha,hb]
    _ = _ := by
      rw [sum_sub_distrib,← mul_sum]
      have h₁ : (∑ j : Fin n, if j ≤ i then (1:ℤ) else 0) = (Iic i).card := by
        rw [← sum_filter]
        simp [hP]
      have h₂ : (∑ j : Fin n, if j ∈ B ∧ j ≤ i then (1:ℤ) else 0) = (B∩Iic i).card := by
        rw [← sum_filter]
        simp [hB]
      rw [h₁,h₂,Fin.card_Iic,Nat.cast_add,Nat.cast_one]

private noncomputable def maxPrefix {n : ℕ} (B : Finset (Fin n)) : ℕ :=
  ((range (n+1)).image fun k => (prefixScore (complementWord B) k).toNat).max'
    (by
      refine ⟨0,mem_image.mpr ⟨0,mem_range.mpr (Nat.zero_lt_succ _),?_⟩⟩
      simp)

private theorem le_maxPrefix {n : ℕ} (B : Finset (Fin n)) {k : ℕ} (hk : k ≤ n) :
    prefixScore (complementWord B) k ≤ (maxPrefix B : ℤ) := by
  have hmem : (prefixScore (complementWord B) k).toNat ∈
      (range (n+1)).image fun l => (prefixScore (complementWord B) l).toNat :=
    mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hle := le_max' _ _ hmem
  change (prefixScore (complementWord B) k).toNat ≤ maxPrefix B at hle
  omega

private theorem reaches_maxPrefix {n : ℕ} (B : Finset (Fin n)) :
    reaches n (maxPrefix B) (complementWord B) = true := by
  apply (reaches_iff_prefixScore _).mpr
  by_cases hzero : maxPrefix B = 0
  · exact ⟨0,Nat.zero_le _,by simp [hzero]⟩
  have hm : maxPrefix B ∈ (range (n+1)).image
      (fun k => (prefixScore (complementWord B) k).toNat) := max'_mem _ _
  obtain ⟨k,hk,he⟩ := mem_image.mp hm
  exact ⟨k,Nat.lt_succ_iff.mp (mem_range.mp hk),by omega⟩

private theorem rightClosed_walk_counts {n t : ℕ} (ht : 1 ≤ t)
    {G : Fin 3 → Finset (Finset (Fin n))} (hG : ∀ j, RightClosed (G j))
    (hcross : CrossOmit t G) (hnon : ∀ j, (G j).Nonempty) :
    ∃ g : Fin 3 → ℕ, (∀ j, g j ≤ n) ∧ 3*t ≤ ∑ j, g j ∧
      productCard G ≤ ∏ j, hitCount n (g j) := by
  classical
  choose B hB hmin using fun j => (G j).exists_min_image maxPrefix (hnon j)
  have htn : t ≤ n := by have hb := hcross B hB; omega
  let g (j : Fin 3) := maxPrefix (B j)
  have hc (j : Fin 3) : (G j).card ≤ hitCount n (g j) := by
    apply le_trans _ (words_reaching_bound ((G j).image complementWord) ?_)
    · rw [card_image_of_injective _ (complementWord_injective n)]
    · rintro w hw
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hw
      have hu := (reaches_iff_prefixScore _).mp (reaches_maxPrefix A)
      obtain ⟨k,hk,hscore⟩ := hu
      apply (reaches_iff_prefixScore _).mpr
      exact ⟨k,hk,le_trans (by exact_mod_cast hmin j A hA) hscore⟩
  obtain ⟨i,hi⟩ := weight_grouped_prefix ht htn hG hcross hB
  have hEach (j : Fin 3) : (((i.val+1:ℕ):ℤ)-3*((B j∩Iic i).card : ℤ)) ≤ (g j : ℤ) := by
    have h := le_maxPrefix (B j) (k := i.val+1) (by omega)
    rw [prefixScore_complementWord] at h
    simpa [g] using h
  have hInt : (3*t:ℤ) ≤ ∑ j : Fin 3, (g j : ℤ) := hi.trans (sum_le_sum (fun j _ => hEach j))
  have hNat : 3*t ≤ ∑ j : Fin 3, g j := by exact_mod_cast hInt
  have hb (j : Fin 3) : g j ≤ n := by
    obtain ⟨k,hk,hs⟩ := (reaches_iff_prefixScore _).mp (reaches_maxPrefix (B j))
    have h : prefixScore (complementWord (B j)) k ≤ (k : ℤ) := by
      have he : ∑ i : Fin n, (if i.val < k then (1 : ℤ) else 0) = k := by
        rw [← sum_filter]
        simp [Fin.card_filter_val_lt, hk]
      rw [prefixScore,← he]
      exact sum_le_sum fun i _ => by
        by_cases hi : i.val < k
        · cases hw : complementWord (B j) i <;> norm_num [hi,hw]
        · simp [hi]
    have hk' : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
    change maxPrefix (B j) ≤ n
    exact_mod_cast hs.trans (h.trans hk')
  exact ⟨g,hb,hNat,prod_le_prod fun j _ => hc j⟩

private theorem productCard_shift {n : ℕ} (G : Fin 3 → CubeFamily n) (x y : Fin n) :
    productCard (fun j => shiftFamily x y (G j)) = productCard G := by
  simp [productCard,shiftFamily_card]

private theorem exists_preimage_card_shift {n : ℕ} {F : CubeFamily n} {x y : Fin n}
    {A : Finset (Fin n)} (hA : A ∈ shiftFamily x y F) :
    ∃ B ∈ F, B.card = A.card := by
  rcases mem_shiftFamily.mp hA with ⟨hA,_⟩ | ⟨_,B,hB,hEq⟩
  · exact ⟨A,hA,rfl⟩
  · refine ⟨B,hB,?_⟩
    rw [← hEq,shiftSet,UV.card_compress (by simp)]


private theorem shiftFamily_layer_card {n : ℕ} (F : CubeFamily n) (x y : Fin n) (k : ℕ) :
    ((shiftFamily x y F).filter (fun A => A.card = k)).card =
      (F.filter (fun A => A.card = k)).card := by
  have hcard (A : Finset (Fin n)) : (chooseShift x y F A).card = A.card := by
    unfold chooseShift
    split_ifs
    · rfl
    · rw [shiftSet, UV.card_compress (by simp)]
  have hImage : (F.filter (fun A => A.card = k)).image (chooseShift x y F) =
      (shiftFamily x y F).filter (fun A => A.card = k) := by
    ext A
    rw [← shift_image]
    simp only [mem_image,mem_filter]
    constructor
    · rintro ⟨B,⟨hBF,hBk⟩,rfl⟩
      exact ⟨⟨B,hBF,rfl⟩,(hcard B).trans hBk⟩
    · rintro ⟨⟨B,hBF,rfl⟩,hBk⟩
      exact ⟨B,⟨hBF,(hcard B).symm.trans hBk⟩,rfl⟩
  have hinj : Set.InjOn (chooseShift x y F) (↑F : Set (Finset (Fin n))) := by
    apply card_image_iff.mp
    rw [shift_image,shiftFamily_card]
  rw [← hImage,card_image_of_injOn (hinj.mono (filter_subset _ _))]

/-- Right compression preserves each family's rank counts and the product.
Each compressed member has an original member of the same size. -/
theorem compress_to_rightClosed {n t : ℕ} {G : Fin 3 → CubeFamily n} (hG : CrossOmit t G) :
    ∃ C : Fin 3 → CubeFamily n, CrossOmit t C ∧ (∀ j, RightClosed (C j)) ∧
      productCard C = productCard G ∧
        (∀ j k, ((C j).filter (fun A => A.card = k)).card =
          ((G j).filter (fun A => A.card = k)).card) ∧
        ∀ j, ∀ A ∈ C j, ∃ B ∈ G j, B.card = A.card := by
  let P (F : Fin 3 → CubeFamily n) :=
    ∃ C : Fin 3 → CubeFamily n, CrossOmit t C ∧ (∀ j, RightClosed (C j)) ∧
      productCard C = productCard F ∧
        (∀ j k, ((C j).filter (fun A => A.card = k)).card =
          ((F j).filter (fun A => A.card = k)).card) ∧
        ∀ j, ∀ A ∈ C j, ∃ B ∈ F j, B.card = A.card
  apply shift_induction P ?_ ?_ hG
  · intro F hF hR
    exact ⟨F,hF,hR,rfl,fun _ _ => rfl,fun _ A hA => ⟨A,hA,rfl⟩⟩
  · intro F _ x y _ h
    obtain ⟨C,hC,hR,hcard,hlayer,hpre⟩ := h
    refine ⟨C,hC,hR,hcard.trans (productCard_shift F x y),
      fun j k => (hlayer j k).trans (shiftFamily_layer_card (F j) x y k),?_⟩
    intro j A hA
    obtain ⟨B,hB,hBA⟩ := hpre j A hA
    obtain ⟨T,hT,hTB⟩ := exists_preimage_card_shift hB
    exact ⟨T,hT,hTB.trans hBA⟩


private theorem walk_counts {n t : ℕ} {G : Fin 3 → CubeFamily n} (hG : CrossOmit t G)
    (htn : t ≤ n) : ∃ g : Fin 3 → ℕ, (∀ j, g j ≤ n) ∧ 3*t ≤ ∑ j, g j ∧
      productCard G ≤ ∏ j, hitCount n (g j) := by
  classical
  by_cases ht : t=0
  · subst t
    refine ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp,?_⟩
    have hc (j : Fin 3) : (G j).card ≤ hitCount n 0 := by
      have h : (G j).card ≤ 2^n := by simpa [Fintype.card_fin] using card_le_univ (G j)
      cases n <;> simpa [hitCount] using h
    exact prod_le_prod fun j _ => hc j
  by_cases hzero : productCard G = 0
  · exact ⟨fun _ => t,fun _ => htn,by simp [Nat.mul_comm],by simp [hzero]⟩
  obtain ⟨C,hC,hR,hcard,_,_⟩ := compress_to_rightClosed hG
  have hN (j : Fin 3) : (C j).Nonempty := by
    by_contra! hj
    have hZeroC : productCard C = 0 := prod_eq_zero (mem_univ j) (card_eq_zero.mpr hj)
    exact hzero (hcard.symm.trans hZeroC)
  rw [← hcard]
  exact rightClosed_walk_counts (by omega) hR hC hN

private theorem walk_counts_to_real {n t : ℕ} {G : Fin 3 → CubeFamily n} {g : Fin 3 → ℕ}
    (hNat : 3*t ≤ ∑ j, g j) (hc : productCard G ≤ ∏ j, hitCount n (g j)) :
    (productCard G : ℝ) ≤ (2:ℝ)^(3*n)*((Real.sqrt 5-1)/2)^(3*t) := by
  have hq := walkRoot_bounds
  calc
    _ ≤ ∏ j : Fin 3, (hitCount n (g j) : ℝ) := by exact_mod_cast hc
    _ ≤ ∏ j : Fin 3, ((2:ℝ)^n*walkRoot^(g j)) :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hitCount_le hq.1 hq.2.2 n (g j))
    _ = (2:ℝ)^(3*n)*walkRoot^(∑ j : Fin 3, g j) := by
      rw [prod_mul_distrib, prod_pow_eq_pow_sum univ g walkRoot]
      simp [pow_mul,Nat.mul_comm]
    _ ≤ (2:ℝ)^(3*n)*walkRoot^(3*t) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq.1 (hq.2.1.trans (by norm_num)) hNat) (by positivity)

private theorem productAtFullDeficit {n : ℕ} {G : Fin 3 → CubeFamily n} (hG : CrossOmit n G) :
    productCard G ≤ 1 ∧ (productCard G = 1 ↔ ∀ j, G j = {∅}) := by
  classical
  by_cases hN : ∀ j, (G j).Nonempty
  · choose T hT using hN
    have he (j : Fin 3) : G j = {∅} := by
      apply Finset.Subset.antisymm
      · intro A hA
        let S (i : Fin 3) := if i=j then A else T i
        have hS (i : Fin 3) : S i ∈ G i := by by_cases hi : i=j <;> simp_all [S]
        have hc := hG S hS
        have he : univ.biUnion S = ∅ := card_eq_zero.mp (by omega)
        apply mem_singleton.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hm : x ∈ univ.biUnion S := mem_biUnion.mpr ⟨j,mem_univ _,by simpa [S] using hx⟩
        simpa [he] using hm
      · intro A hA
        have hT' : T j = ∅ := by
          have hc := hG T hT
          have he : univ.biUnion T = ∅ := card_eq_zero.mp (by omega)
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          have hm := mem_biUnion.mpr ⟨j,mem_univ _,hx⟩
          simpa [he] using hm
        rw [mem_singleton.mp hA,←hT']
        exact hT j
    simp [productCard,he]
  · push Not at hN
    obtain ⟨j,hj⟩ := hN
    have hz : productCard G = 0 := prod_eq_zero (mem_univ j) (card_eq_zero.mpr hj)
    refine ⟨by simp [hz],?_⟩
    constructor
    · simp [hz]
    · intro he
      have hbad : (∅ : Finset (Fin n)) ∈ G j := by simp [he]
      simpa [hj] using hbad

/-- Finite walk counts and the associated exponential estimate for cross-union products. -/
theorem family_walk_product {n t : ℕ} {G : Fin 3 → CubeFamily n} (hG : CrossOmit t G) :
    (productCard G : ℝ) ≤ (2:ℝ)^(3*n)*((Real.sqrt 5-1)/2)^(3*t) ∧
      (n < t → productCard G = 0) ∧
      (t ≤ n → ∃ g : Fin 3 → ℕ, (∀ j, g j ≤ n) ∧ 3*t ≤ ∑ j, g j ∧
        productCard G ≤ ∏ j, hitCount n (g j)) ∧
      (t = n → productCard G ≤ 1 ∧ (productCard G = 1 ↔ ∀ j, G j = {∅})) := by
  classical
  have hz (ht : n<t) : productCard G = 0 := by
    have he : ∃ j, G j = ∅ := by
      by_contra! hAll
      choose T hT using hAll
      have h := hG T hT
      omega
    obtain ⟨j,hj⟩ := he
    exact prod_eq_zero (mem_univ j) (by simp [hj])
  refine ⟨?_,hz,walk_counts hG,fun h => productAtFullDeficit (h ▸ hG)⟩
  by_cases ht : t ≤ n
  · obtain ⟨g,_,hg,hc⟩ := walk_counts hG ht
    exact walk_counts_to_real hg hc
  · rw [hz (by omega),Nat.cast_zero]
    exact mul_nonneg (by positivity) (pow_nonneg walkRoot_bounds.1 _)

end D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
