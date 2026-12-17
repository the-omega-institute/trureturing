/- GID: D5/S3/Combinatorics/SetFamilies/FourWiseDeficit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamilies/FourWiseDeficit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Powerset, mathlib/module/Mathlib.Data.Fin.VecNotation, mathlib/module/Mathlib.Data.Finset.Max, mathlib/module/Mathlib.Tactic.ByContra, mathlib/module/Mathlib.Tactic.FinCases, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.Positivity, mathlib/module/Mathlib.Tactic.Push, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Tactic.Tauto]
   utility: none
   digest: Saturated trace bounds force a pair with at most three missed points in the two-point triple-deficit case. -/

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.SetFamilies.FourWiseDeficit

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def degree {n : ℕ} (F : Family n) (x : Fin n) : ℕ :=
  (F.filter fun A => x ∈ A).card

def covering {n : ℕ} (F : Family n) : Prop :=
  ∀ x : Fin n, ∃ A ∈ F, x ∈ A

def downset {n : ℕ} (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ B ⊆ A, B ∈ F

def unionDeficitAtLeast {n : ℕ} (F : Family n) (r d : ℕ) : Prop :=
  ∀ A : Fin r → Finset (Fin n), (∀ i, A i ∈ F) →
    ((Finset.univ.biUnion A).card : ℕ) + d ≤ n

private theorem crossRelative_size_and_boundary {α : Type*} [DecidableEq α]
    (P : Finset α) (G H : Finset (Finset α))
    (hneG : G.Nonempty) (hneH : H.Nonempty)
    (hG : G ⊆ P.powerset) (hH : H ⊆ P.powerset)
    (cross : ∀ A ∈ G, ∀ B ∈ H, A ∪ B ≠ P) :
    G.card + H.card ≤ 2^P.card ∧
      (G.card + H.card = 2^P.card →
        ∃ A ∈ G, ∃ B ∈ H, ∃ x ∈ P, A∪B = P.erase x) := by
  let D := G.image (fun A => P \ A)
  have hinj : Set.InjOn (fun A => P \ A) (↑G : Set (Finset α)) := by
    intro A ha B hb he
    have hh := congrArg (fun X => P \ X) he
    change P \ (P \ A) = P \ (P \ B) at hh
    simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (hG ha)),
      Finset.sdiff_sdiff_eq_self (mem_powerset.mp (hG hb))] using hh
  have hdis : Disjoint D H := by
    apply disjoint_left.mpr
    intro B hb hBH
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hb
    exact cross A hA (P \ A) hBH (union_sdiff_of_subset (mem_powerset.mp (hG hA)))
  have hsub : D∪H ⊆ P.powerset := by
    intro B hb
    rcases mem_union.mp hb with hb|hb
    · obtain ⟨A,_,rfl⟩ := mem_image.mp hb
      exact mem_powerset.mpr sdiff_subset
    · exact hH hb
  have hcard : (D∪H).card = G.card+H.card := by
    rw [card_union_of_disjoint hdis]
    change (G.image (fun A => P \ A)).card + H.card = _
    rw [card_image_of_injOn hinj]
  constructor
  · simpa only [hcard,card_powerset] using card_le_card hsub
  intro he
  have hfull : D∪H = P.powerset := by
    apply eq_of_subset_of_card_le hsub
    rw [hcard,card_powerset,he]
  have complement_mem {A : Finset α} (hAP : A ⊆ P) (hA : A ∉ G) : P \ A ∈ H := by
    have hm : P \ A ∈ D∪H := by
      rw [hfull]
      exact mem_powerset.mpr sdiff_subset
    apply (mem_union.mp hm).resolve_left
    rintro he
    obtain ⟨B,hB,hEq⟩ := mem_image.mp he
    have hh := congrArg (fun X => P \ X) hEq
    change P \ (P \ B) = P \ (P \ A) at hh
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (hG hB)),Finset.sdiff_sdiff_eq_self hAP] at hh
    exact hA (hh ▸ hB)
  have down {A B : Finset α} (hA : A ∈ G) (hBA : B ⊆ A) : B ∈ G := by
    by_contra hB
    have hAP := mem_powerset.mp (hG hA)
    have hBP := hBA.trans hAP
    apply cross A hA _ (complement_mem hBP hB)
    apply Subset.antisymm (union_subset hAP sdiff_subset)
    intro x hx
    by_cases hmem : x ∈ B
    · exact mem_union_left _ (hBA hmem)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hmem⟩)
  obtain ⟨A₀,hA₀⟩ := hneG
  obtain ⟨B₀,hB₀⟩ := hneH
  let below := G.filter fun A => A ⊆ P \ B₀
  have hbelow : below.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨down hA₀ (empty_subset _),empty_subset _⟩⟩
  obtain ⟨A,hAb,hmax⟩ := below.exists_max_image card hbelow
  obtain ⟨hA,hAc⟩ := mem_filter.mp hAb
  have hneq : A ≠ P \ B₀ := by
    intro hEq
    exact cross A hA B₀ hB₀ (by rw [hEq,union_comm,union_sdiff_of_subset (mem_powerset.mp (hH hB₀))])
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr (fun hle => hneq (Subset.antisymm hAc hle))
  have hxp := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
  have hxc := (mem_sdiff.mp hx).1
  have hxA := (mem_sdiff.mp hx).2
  have hnext : insert x A ∉ G := by
    intro hn
    have hh := hmax _ (mem_filter.mpr ⟨hn,insert_subset_iff.mpr ⟨hxc,hAc⟩⟩)
    rw [card_insert_of_notMem hxA] at hh
    omega
  have hIA : insert x A ⊆ P := insert_subset_iff.mpr ⟨hxp,mem_powerset.mp (hG hA)⟩
  refine ⟨A,hA,P \ insert x A,complement_mem hIA hnext,x,hxp,?_⟩
  have hAP := mem_powerset.mp (hG hA)
  ext y
  by_cases hy : y=x
  · subst y
    simp [hxA]
  · by_cases hya : y ∈ A
    · simp [hy,hya,hAP hya]
    · simp [hy,hya]

private def traces {α : Type*} [DecidableEq α]
    (G : Finset (Finset α)) (P : Finset α) : Finset (Finset α) :=
  G.image fun A => A ∩ P

private def traceBox {α : Type*} [DecidableEq α]
    (G : Finset (Finset α)) (P Q R : Finset α) :
    Finset (Finset α × Finset α × Finset α) :=
  traces G P ×ˢ (traces G Q ×ˢ traces G R)

private def traceTuple {α : Type*} [DecidableEq α] (P Q R A : Finset α) :
    Finset α × Finset α × Finset α :=
  (A ∩ P, A ∩ Q, A ∩ R)

private theorem trace_count {α : Type*} [DecidableEq α]
    (G : Finset (Finset α)) (P Q R : Finset α)
    (hs : ∀ A ∈ G, A ⊆ P∪Q∪R) :
    G.card ≤ (traceBox G P Q R).card ∧
      (G.card = (traceBox G P Q R).card →
        ∀ A ∈ traces G P, ∀ B ∈ traces G Q, ∀ C ∈ traces G R,
          ∃ E ∈ G, E∩P=A ∧ E∩Q=B ∧ E∩R=C) := by
  let f := traceTuple P Q R
  have reconstruct (A : Finset α) (hA : A ∈ G) :
      (f A).1 ∪ (f A).2.1 ∪ (f A).2.2 = A := by
    change A∩P ∪ (A∩Q) ∪ (A∩R) = A
    rw [← inter_union_distrib_left,← inter_union_distrib_left]
    exact inter_eq_left.mpr (hs A hA)
  have hinj : Set.InjOn f (↑G : Set (Finset α)) := by
    intro A hA B hB he
    rw [← reconstruct A hA,← reconstruct B hB,he]
  have hsub : G.image f ⊆ traceBox G P Q R := by
    rintro _ he
    obtain ⟨A,hA,rfl⟩ := mem_image.mp he
    exact mem_product.mpr
      ⟨mem_image_of_mem _ hA, mem_product.mpr ⟨mem_image_of_mem _ hA,mem_image_of_mem _ hA⟩⟩
  have hcard := card_image_of_injOn hinj
  constructor
  · simpa only [hcard] using card_le_card hsub
  intro he A hA B hB C hC
  have hfull := eq_of_subset_of_card_le hsub (by rw [hcard,he])
  have hM : (A,B,C) ∈ G.image f := by
    rw [hfull]
    exact mem_product.mpr ⟨hA,mem_product.mpr ⟨hB,hC⟩⟩
  obtain ⟨E,hE,hte⟩ := mem_image.mp hM
  have hte' : (E∩P,E∩Q,E∩R) = (A,B,C) := hte
  exact ⟨E,hE,by simpa only [Prod.mk.injEq] using hte'⟩

private theorem four_mul_le_sq_sum (a b : ℕ) : 4 * (a*b) ≤ (a+b)^2 := by
  have h : (4:ℤ)*(a*b) ≤ (a+b)^2 := by
    nlinarith only [sq_nonneg ((a:ℤ)-b)]
  exact_mod_cast h

private theorem eq_of_product_eq {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d)
    (hpa : 0 < a) (hpb : 0 < b) (he : a*b=c*d) : a=c ∧ b=d := by
  constructor
  · by_contra hne
    have hlt := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne ha hne) hpb
    have hle := Nat.mul_le_mul_left c hb
    omega
  · by_contra hne
    have hlt := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hb hne) hpa
    have hle := Nat.mul_le_mul_right d ha
    omega

private theorem tight_trace_counts {k g h a b c d e f p q r : ℕ} (hk : 0<k)
    (hkg : k ≤ g) (hkh : k ≤ h) (hg : g ≤ a*c*e) (hh : h ≤ b*d*f)
    (hp : a+b ≤ p) (hq : c+d ≤ q) (hr : e+f ≤ r) (hscale : p*q*r = 8*k) :
    g=a*c*e ∧ h=b*d*f ∧ a+b=p ∧ c+d=q ∧ e+f=r := by
  have h₁ := (four_mul_le_sq_sum a b).trans (Nat.pow_le_pow_left hp 2)
  have h₂ := (four_mul_le_sq_sum c d).trans (Nat.pow_le_pow_left hq 2)
  have h₃ := (four_mul_le_sq_sum e f).trans (Nat.pow_le_pow_left hr 2)
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
  have hL : 4*(a*b)*(4*(c*d))*(4*(e*f)) = 64*((a*c*e)*(b*d*f)) := by ring
  have hR : p^2*q^2*r^2 = 64*(k*k) := by
    calc
      _ = (p*q*r)^2 := by ring
      _ = _ := by rw [hscale]; ring
  have hba : 0<a*c*e := lt_of_lt_of_le hk (hkg.trans hg)
  have hbb : 0<b*d*f := lt_of_lt_of_le hk (hkh.trans hh)
  have hkg' : 0<g := lt_of_lt_of_le hk hkg
  have hkh' : 0<h := lt_of_lt_of_le hk hkh
  have hab := Nat.pos_of_mul_pos_right hba
  have hPe := Nat.pos_of_mul_pos_left hba
  have hde := Nat.pos_of_mul_pos_right hbb
  have hPf := Nat.pos_of_mul_pos_left hbb
  have hAa := Nat.pos_of_mul_pos_right hab
  have hPc := Nat.pos_of_mul_pos_left hab
  have hAb := Nat.pos_of_mul_pos_right hde
  have hPd := Nat.pos_of_mul_pos_left hde
  have hPa : 0 < 4*(a*b) := by positivity
  have hPb : 0 < 4*(c*d) := by positivity
  have hPc' : 0 < 4*(e*f) := by positivity
  have hlower := Nat.mul_le_mul hkg hkh
  have hupper' := Nat.mul_le_mul hg hh
  have hbound : (a*c*e)*(b*d*f) ≤ k*k := by omega
  have heq : (a*c*e)*(b*d*f) = k*k := by omega
  have hgh : g*h = (a*c*e)*(b*d*f) := by omega
  obtain ⟨hg',hh'⟩ := eq_of_product_eq hg hh hkg' hkh' hgh
  have heProd : 4*(a*b)*(4*(c*d))*(4*(e*f)) = p^2*q^2*r^2 := by omega
  obtain ⟨hef,hLast⟩ := eq_of_product_eq (Nat.mul_le_mul h₁ h₂) h₃ (by positivity) hPc' heProd
  obtain ⟨hFirst,hMid⟩ := eq_of_product_eq h₁ h₂ hPa hPb hef
  refine ⟨hg',hh',?_,?_,?_⟩
  · by_contra hne
    have hu := Nat.pow_lt_pow_left (lt_of_le_of_ne hp hne) (by decide : 2 ≠ 0)
    exact (not_lt_of_ge (hFirst.symm.le.trans (four_mul_le_sq_sum a b))) hu
  · by_contra hne
    have hu := Nat.pow_lt_pow_left (lt_of_le_of_ne hq hne) (by decide : 2 ≠ 0)
    exact (not_lt_of_ge (hMid.symm.le.trans (four_mul_le_sq_sum c d))) hu
  · by_contra hne
    have hu := Nat.pow_lt_pow_left (lt_of_le_of_ne hr hne) (by decide : 2 ≠ 0)
    exact (not_lt_of_ge (hLast.symm.le.trans (four_mul_le_sq_sum e f))) hu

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

private theorem pair_deficit {n : ℕ} {F : Family n} (h : unionDeficitAtLeast F 2 4)
    {A B : Finset (Fin n)} (hA : A ∈ F) (hB : B ∈ F) :
    4 ≤ (A∪B)ᶜ.card := by
  let E : Fin 2 → Finset (Fin n) := ![A,B]
  have hE (i : Fin 2) : E i ∈ F := by fin_cases i <;> assumption
  have hu : univ.biUnion E = A∪B := by
    ext v
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i <;> simp_all [E]
    · rintro (ha|hb)
      · exact ⟨0,ha⟩
      · exact ⟨1,hb⟩
  have hh := h E hE
  rw [hu] at hh
  rw [card_compl,Fintype.card_fin]
  omega

private theorem blocks_of_triple_deficit {n : ℕ} {F : Family n} (hd : downset F)
    (h₂ : unionDeficitAtLeast F 3 2) (h₃ : ¬unionDeficitAtLeast F 3 3) :
    ∃ x y : Fin n, x ≠ y ∧
      ∃ P ∈ F, ∃ Q ∈ F, ∃ R ∈ F,
        Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧
          P∪Q∪R = ({x,y} : Finset (Fin n))ᶜ := by
  unfold unionDeficitAtLeast at h₃
  push Not at h₃
  obtain ⟨E,hE,hn⟩ := h₃
  have h := h₂ E hE
  have hEq : univ.biUnion E = E 0 ∪ E 1 ∪ E 2 := by
    ext v
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i <;> simp_all
    · rintro ((ha|hb)|hc)
      · exact ⟨0,ha⟩
      · exact ⟨1,hb⟩
      · exact ⟨2,hc⟩
  let U := E 0 ∪ E 1 ∪ E 2
  have hU : (Uᶜ).card=2 := by
    rw [card_compl,Fintype.card_fin]
    rw [hEq] at h hn
    change U.card+2 ≤ n at h
    change n < U.card+3 at hn
    omega
  obtain ⟨x,y,hxy,hZ⟩ := card_eq_two.mp hU
  let P := E 0
  let Q := E 1 \ E 0
  let R := E 2 \ (E 0 ∪ E 1)
  refine ⟨x,y,hxy,P,hE 0,Q,hd _ (hE 1) _ sdiff_subset,R,hd _ (hE 2) _ sdiff_subset,?_,?_,?_,?_⟩
  · exact disjoint_left.mpr (fun _ hz hq => (mem_sdiff.mp hq).2 hz)
  · exact disjoint_left.mpr (fun _ hz hr => (mem_sdiff.mp hr).2 (mem_union_left _ hz))
  · exact disjoint_left.mpr (fun _ hz hr => (mem_sdiff.mp hr).2 (mem_union_right _ (mem_sdiff.mp hz).1))
  · rw [← hZ,compl_compl]
    ext v
    simp only [P,Q,R,U,mem_union,mem_sdiff]
    tauto

private theorem two_missing_is_hole {n : ℕ} {F : Family n} {x y : Fin n}
    {P Q R : Finset (Fin n)} (hu : unionDeficitAtLeast F 4 1)
    (hP : P ∈ F) (hQ : Q ∈ F) (hR : R ∈ F)
    (hU : P∪Q∪R = ({x,y} : Finset (Fin n))ᶜ) :
    ∀ A ∈ F, (A∩({x,y} : Finset (Fin n))).card ≤ 1 := by
  intro A hA
  by_contra! h
  have hsub : ({x,y} : Finset (Fin n)) ⊆ A := by
    have hs : A∩({x,y} : Finset (Fin n)) ⊆ {x,y} := inter_subset_right
    have h2 : ({x,y} : Finset (Fin n)).card ≤ 2 := by
      have := card_insert_le (a := x) (s := ({y} : Finset (Fin n)))
      simpa only [card_singleton] using this
    have he : A∩({x,y} : Finset (Fin n)) = {x,y} :=
      eq_of_subset_of_card_le hs (by omega)
    exact fun z hz => (mem_inter.mp (he.symm ▸ hz)).1
  apply prevent_four_cover hu P Q R A hP hQ hR hA
  rw [hU]
  exact eq_univ_of_forall (fun z => by
    by_cases hz : z ∈ ({x,y} : Finset (Fin n))
    · exact mem_union_right _ (hsub hz)
    · exact mem_union_left _ (mem_compl.mpr hz))

private theorem cross_link_trace_of_cover {n : ℕ} {F : Family n} {x y : Fin n}
    {P Q R : Finset (Fin n)} (hu : unionDeficitAtLeast F 4 1)
    (hQ : Q ∈ F) (hR : R ∈ F)
    (hU : P∪Q∪R = ({x,y} : Finset (Fin n))ᶜ) :
    ∀ A ∈ traces (link F x) P, ∀ B ∈ traces (link F y) P, A∪B ≠ P := by
  intro A hA B hB he
  obtain ⟨A₀,hA₀,rfl⟩ := mem_image.mp hA
  obtain ⟨B₀,hB₀,rfl⟩ := mem_image.mp hB
  apply prevent_four_cover hu (insert x A₀) (insert y B₀) Q R
    (mem_link.mp hA₀).2 (mem_link.mp hB₀).2 hQ hR
  apply eq_univ_of_forall
  intro z
  by_cases hz : z ∈ ({x,y} : Finset (Fin n))
  · simp only [mem_insert,mem_singleton] at hz
    simp only [mem_union,mem_insert]
    tauto
  · have hw : z ∈ P∪Q∪R := hU.symm ▸ mem_compl.mpr hz
    simp only [mem_union] at hw
    rcases hw with (hP|hQ')|hR'
    · have hab : z ∈ (A₀∩P)∪(B₀∩P) := he.symm ▸ hP
      simp only [mem_union,mem_inter] at hab
      simp only [mem_union,mem_insert]
      tauto
    · exact mem_union_left _ (mem_union_right _ hQ')
    · exact mem_union_right _ hR'

private theorem trace_nonempty {n : ℕ} {F : Family n} (he : F.Nonempty) (P : Finset (Fin n)) :
    (traces F P).Nonempty := by
  obtain ⟨A,hA⟩ := he
  exact ⟨A∩P,mem_image_of_mem _ hA⟩

private theorem trace_subset_powerset {n : ℕ} (F : Family n) (P : Finset (Fin n)) :
    traces F P ⊆ P.powerset := by
  rintro _ hA
  obtain ⟨A,_,rfl⟩ := mem_image.mp hA
  exact mem_powerset.mpr inter_subset_right

private theorem contradiction_of_boundary_traces {n : ℕ} {F : Family n} {x y : Fin n}
    {P Q R A B : Finset (Fin n)} {p q r : Fin n}
    (hU : P∪Q∪R = ({x,y} : Finset (Fin n))ᶜ)
    (hA : A ∈ link F x) (hB : B ∈ link F y)
    (hP : A∩P ∪ (B∩P) = P.erase p)
    (hQ : A∩Q ∪ (B∩Q) = Q.erase q)
    (hR : A∩R ∪ (B∩R) = R.erase r)
    (hPair : unionDeficitAtLeast F 2 4) : False := by
  have hd := pair_deficit hPair (mem_link.mp hA).2 (mem_link.mp hB).2
  have hs : (insert x A ∪ insert y B)ᶜ ⊆ {p,q,r} := by
    intro v hv
    have hn : v ∉ insert x A ∪ insert y B := mem_compl.mp hv
    have hvz : v ∉ ({x,y} : Finset (Fin n)) := by
      simp only [mem_union,mem_insert,mem_singleton] at hn ⊢
      tauto
    have huv : v ∈ P∪Q∪R := hU.symm ▸ mem_compl.mpr hvz
    by_contra hbad
    simp only [mem_insert,mem_singleton,not_or] at hbad
    have hV : v ∈ A ∨ v ∈ B := by
      simp only [mem_union] at huv
      rcases huv with (hvp|hvq)|hvr
      · have hm : v ∈ A∩P ∪ (B∩P) := hP.symm ▸ mem_erase.mpr ⟨hbad.1,hvp⟩
        simp only [mem_union,mem_inter] at hm
        tauto
      · have hm : v ∈ A∩Q ∪ (B∩Q) := hQ.symm ▸ mem_erase.mpr ⟨hbad.2.1,hvq⟩
        simp only [mem_union,mem_inter] at hm
        tauto
      · have hm : v ∈ A∩R ∪ (B∩R) := hR.symm ▸ mem_erase.mpr ⟨hbad.2.2,hvr⟩
        simp only [mem_union,mem_inter] at hm
        tauto
    exact hn (hV.elim (fun h => mem_union_left _ (mem_insert_of_mem h))
      (fun h => mem_union_right _ (mem_insert_of_mem h)))
  have hle := card_le_card hs
  have h₁ := card_insert_le (s := ({q,r} : Finset (Fin n))) (a := p)
  have h₂ := card_insert_le (s := ({r} : Finset (Fin n))) (a := q)
  simp only [card_singleton] at h₂
  omega

/-- Frankl and Wang's strict degree bound in the two-point triple-deficit case. -/
theorem strict_minimum_degree {n : ℕ} (F : Family n) (hc : covering F) (hd : downset F)
    (hu : unionDeficitAtLeast F 4 1) (h₂ : unionDeficitAtLeast F 3 2)
    (h₃ : ¬ unionDeficitAtLeast F 3 3) (hPair : unionDeficitAtLeast F 2 4) :
    ∃ x : Fin n, 32 * degree F x < 2 ^ n := by
  obtain ⟨x,y,hxy,P,hP,Q,hQ,R,hR,hPQ,hPR,hQR,hU⟩ := blocks_of_triple_deficit hd h₂ h₃
  obtain ⟨T,hT,hxT⟩ := hc x
  have hn : 5 ≤ n := by
    have h₁ := card_pos.mpr ⟨x,hxT⟩
    have h₄ := pair_deficit hPair hT hT
    have he : T∪T=T := union_self T
    rw [he,card_compl,Fintype.card_fin] at h₄
    omega
  let Z : Finset (Fin n) := {x,y}
  have hZ : Z.card = 2 := by simp [Z,hxy]
  have hbare : ∀ A ∈ F, (A∩Z).card ≤ 1 := two_missing_is_hole hu hP hQ hR hU
  let G := link F x
  let H := link F y
  have hx : x ∈ Z := by simp [Z]
  have hy : y ∈ Z := by simp [Z]
  have hG : ∀ A ∈ G, A ⊆ P∪Q∪R := by
    intro A hA
    rw [hU]
    exact mem_powerset.mp (link_subset_power hx hbare hA)
  have hH : ∀ A ∈ H, A ⊆ P∪Q∪R := by
    intro A hA
    rw [hU]
    exact mem_powerset.mp (link_subset_power hy hbare hA)
  have hNonG : G.Nonempty :=
    ⟨∅,mem_link.mpr ⟨notMem_empty _,by simpa using singleton_mem hc hd x⟩⟩
  have hNonH : H.Nonempty :=
    ⟨∅,mem_link.mpr ⟨notMem_empty _,by simpa using singleton_mem hc hd y⟩⟩
  have hCrossSum (D E L : Finset (Fin n)) (hE : E ∈ F) (hL : L ∈ F)
      (hDecomp : D∪E∪L = Zᶜ) :=
    crossRelative_size_and_boundary D (traces G D) (traces H D)
      (trace_nonempty hNonG D) (trace_nonempty hNonH D)
      (trace_subset_powerset G D) (trace_subset_powerset H D)
      (cross_link_trace_of_cover hu hE hL hDecomp)
  have hU' : P∪Q∪R=Zᶜ := hU
  have hSP := hCrossSum P Q R hQ hR hU'
  have hSQ := hCrossSum Q P R hP hR (by simpa only [union_comm P Q] using hU')
  have hSR := hCrossSum R P Q hP hQ (by simpa only [union_assoc,union_left_comm,union_comm] using hU')
  have hCountG := trace_count G P Q R hG
  have hCountH := trace_count H P Q R hH
  let k : ℕ := 2^(n-5)
  have hpow : 32*k=2^n := by
    have he : n=(n-5)+5 := by omega
    calc
      32*k = 2^((n-5)+5) := by dsimp [k]; rw [pow_add]; norm_num [mul_comm]
      _ = 2^n := by rw [← he]
  have hSum : P.card+Q.card+R.card = n-2 := by
    have hAll : Disjoint (P∪Q) R := disjoint_union_left.mpr ⟨hPR,hQR⟩
    rw [← card_union_of_disjoint hPQ,← card_union_of_disjoint hAll,hU,
      card_compl,Fintype.card_fin,hZ]
  have hScale : 2^P.card*2^Q.card*2^R.card = 8*k := by
    rw [← pow_add,← pow_add,hSum,show n-2=(n-5)+3 by omega,pow_add]
    dsimp [k]
    norm_num [mul_comm]
  by_contra! hmin
  have hkg : k ≤ G.card := by
    have h := hmin x
    change k ≤ (link F x).card
    rw [card_link]
    omega
  have hkh : k ≤ H.card := by
    have h := hmin y
    change k ≤ (link F y).card
    rw [card_link]
    omega
  obtain ⟨hg,hh,hp,hq,hr⟩ :=
    tight_trace_counts (by dsimp [k]; positivity) hkg hkh
      (by simpa only [traceBox,card_product,Nat.mul_assoc] using hCountG.1)
      (by simpa only [traceBox,card_product,Nat.mul_assoc] using hCountH.1)
      hSP.1 hSQ.1 hSR.1 hScale
  obtain ⟨AP,hAP,BP,hBP,p,_,hp'⟩ := hSP.2 hp
  obtain ⟨AQ,hAQ,BQ,hBQ,q,_,hq'⟩ := hSQ.2 hq
  obtain ⟨AR,hAR,BR,hBR,r,_,hr'⟩ := hSR.2 hr
  have hg' : G.card = (traceBox G P Q R).card := by simpa [traceBox,Nat.mul_assoc] using hg
  have hh' : H.card = (traceBox H P Q R).card := by simpa [traceBox,Nat.mul_assoc] using hh
  obtain ⟨A,hAG,ha₁,ha₂,ha₃⟩ := hCountG.2 hg' AP hAP AQ hAQ AR hAR
  obtain ⟨B,hBH,hb₁,hb₂,hb₃⟩ := hCountH.2 hh' BP hBP BQ hBQ BR hBR
  exact contradiction_of_boundary_traces hU hAG hBH
    (by rwa [ha₁,hb₁]) (by rwa [ha₂,hb₂]) (by rwa [ha₃,hb₃]) hPair

end D5.S3.Combinatorics.SetFamilies.FourWiseDeficit
