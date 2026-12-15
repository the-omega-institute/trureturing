/- GID: D5/S3/Combinatorics/SetFamilies/CrossTwoUnionProduct
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamilies/CrossTwoUnionProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Fin.VecNotation]
   utility: none
   digest: The product of three cross two-union families is maximized only by a common powerset. -/

import D5.S3.Combinatorics.SetFamilies.CrossUnionDensity
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct

private theorem common_powerset_of_maximal {n : ℕ} (hn : 2 ≤ n) {G : Fin 3 → CubeFamily n}
    (hG : CrossOmit 2 G) (hmax : ∀ j, ∃ A ∈ G j, A.card = n-2)
    (he : productCard G = (2^(n-2))^3) :
    ∃ Z : Finset (Fin n), Z.card = n-2 ∧ ∀ j, G j = Z.powerset := by
  classical
  choose T hT hcard using hmax
  let Z := univ.biUnion T
  have hZle : Z.card ≤ n-2 := by
    have h : Z.card+2 ≤ n := hG T hT
    omega
  have hsub (j : Fin 3) : T j ⊆ Z :=
    fun _ hx => mem_biUnion.mpr ⟨j,mem_univ _,hx⟩
  have hsame (j : Fin 3) : T j = Z := eq_of_subset_of_card_le (hsub j) (hcard j ▸ hZle)
  have hZ : Z.card = n-2 := by rw [←hsame 0,hcard]
  have hSZ (j : Fin 3) : G j ⊆ Z.powerset := by
    intro A hA
    obtain ⟨i,hi⟩ : ∃ i : Fin 3, i ≠ j := exists_ne j
    let B (k : Fin 3) := if k=j then A else T k
    have hB (k : Fin 3) : B k ∈ G k := by
      by_cases hk : k=j
      · subst k; simpa [B] using hA
      · simpa [B,hk] using hT k
    have hcontain : Z ⊆ univ.biUnion B := by
      intro x hx
      exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa [B,hi,hsame i] using hx⟩
    have hbc : (univ.biUnion B).card ≤ Z.card := by
      have h := hG B hB
      omega
    have hu := eq_of_subset_of_card_le hcontain hbc
    apply mem_powerset.mpr
    intro x hx
    rw [hu]
    exact mem_biUnion.mpr ⟨j,mem_univ _,by simpa [B] using hx⟩
  refine ⟨Z,hZ,fun j => eq_of_subset_of_card_le (hSZ j) ?_⟩
  have hb (i : Fin 3) : (G i).card ≤ 2^(n-2) := by
    calc
      _ ≤ Z.powerset.card := card_le_card (hSZ i)
      _ = _ := by rw [card_powerset,hZ]
  have hN (i : Fin 3) : 0 < (G i).card := card_pos.mpr ⟨_,hT i⟩
  rw [card_powerset,hZ]
  by_contra! hlt
  have hp := prod_lt_prod₀ (s := (univ : Finset (Fin 3)))
    (fun i _ => hN i) (fun i _ => hb i) ⟨j,mem_univ _,hlt⟩
  simp only [prod_const,card_univ,Fintype.card_fin] at hp
  change productCard G < (2^(n-2))^3 at hp
  omega


private theorem cross_two_bound_and_maximal {n : ℕ} (hn : 2 ≤ n)
    {G : Fin 3 → CubeFamily n} (hG : CrossOmit 2 G) :
    productCard G ≤ (2^(n-2))^3 ∧
      (productCard G = (2^(n-2))^3 → ∀ j, ∃ A ∈ G j, A.card = n-2) := by
  obtain ⟨C,hC,hR,hcard,hpre⟩ := compress_to_rightClosed hG
  obtain ⟨hb,he⟩ := right_closed_product_bound hn hC hR
  refine ⟨hcard ▸ hb,fun h j => ?_⟩
  obtain ⟨A,hA,hSize⟩ := he (hcard.trans h) j
  obtain ⟨B,hB,hBA⟩ := hpre j A hA
  exact ⟨B,hB,hBA.trans hSize⟩

private theorem cross_two_product {n : ℕ} (hn : 2 ≤ n) {G : Fin 3 → CubeFamily n} (hG : CrossOmit 2 G) :
    productCard G ≤ (2^(n-2))^3 ∧
      (productCard G = (2^(n-2))^3 ↔
        ∃ Z : Finset (Fin n), Z.card = n-2 ∧ ∀ j, G j = Z.powerset) := by
  obtain ⟨hb,he⟩ := cross_two_bound_and_maximal hn hG
  refine ⟨hb,fun h => common_powerset_of_maximal hn hG (he h) h,?_⟩
  rintro ⟨Z,hZ,hPower⟩
  simp [productCard,hPower,hZ]

private theorem three_union_eq {n : ℕ} (A B C : Finset (Fin n)) :
    univ.biUnion (![A,B,C] : Fin 3 → Finset (Fin n)) = A ∪ B ∪ C := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and,mem_union]
  constructor
  · rintro ⟨j,hj⟩
    fin_cases j <;> simp_all
  · rintro ((hA|hB)|hC)
    · exact ⟨0,by simpa using hA⟩
    · exact ⟨1,by simpa using hB⟩
    · exact ⟨2,by simpa using hC⟩

private theorem union_eq_biUnion {n : ℕ} (A : Fin 3 → Finset (Fin n)) :
    univ.biUnion A = A 0 ∪ A 1 ∪ A 2 := by
  have h : ![A 0,A 1,A 2] = A := by
    funext j
    fin_cases j <;> rfl
  rw [← three_union_eq,h]

theorem exact_product_bound {n : ℕ} (hn : 2 ≤ n) (F G H : CubeFamily n)
    (h : ∀ A ∈ F, ∀ B ∈ G, ∀ C ∈ H, (A ∪ B ∪ C).card+2 ≤ n) :
    (F.card*G.card*H.card ≤ (2^(n-2))^3) ∧
      (F.card*G.card*H.card = (2^(n-2))^3 ↔
        ∃ Z : Finset (Fin n), Z.card=n-2 ∧
          F=Z.powerset ∧ G=Z.powerset ∧ H=Z.powerset) := by
  let Fs : Fin 3 → CubeFamily n := ![F,G,H]
  have hCross : CrossOmit 2 Fs := by
    intro A hA
    rw [union_eq_biUnion]
    exact h (A 0) (hA 0) (A 1) (hA 1) (A 2) (hA 2)
  have hCard : productCard Fs = F.card*G.card*H.card := by
    unfold productCard
    rw [Fin.prod_univ_three]
    rfl
  obtain ⟨hb,he⟩ := cross_two_product hn hCross
  rw [hCard] at hb he
  refine ⟨hb,?_⟩
  rw [he]
  constructor
  · rintro ⟨Z,hZ,hs⟩
    exact ⟨Z,hZ,hs 0,hs 1,hs 2⟩
  · rintro ⟨Z,hZ,hF,hG,hH⟩
    refine ⟨Z,hZ,fun j => ?_⟩
    fin_cases j <;> assumption

end D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
