/- GID: D5/S3/Combinatorics/SetFamilies/SetFamilyFourier
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.SymmDiff, mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset]
   utility: none
   digest: Signed Walsh moments and Parseval bound minimum degrees for three-wise and four-wise union families. -/

import D5.S3.Combinatorics.SetFamilies.FourWiseDeficit
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators symmDiff

namespace D5.S3.Combinatorics.SetFamilies.SetFamilyFourier

open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit (Family degree unionDeficitAtLeast)

private def character {n : ℕ} (S A : Finset (Fin n)) : ℝ :=
  ∏ i ∈ S, (if i ∈ A then -1 else 1)

private def toggle {n : ℕ} (i : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if i ∈ A then A.erase i else insert i A

private theorem toggle_toggle {n : ℕ} (i : Fin n) (A : Finset (Fin n)) :
    toggle i (toggle i A) = A := by
  by_cases hi : i ∈ A
  · simp [toggle,hi,insert_erase hi]
  · simp [toggle,hi]

private theorem toggle_ne {n : ℕ} (i : Fin n) (A : Finset (Fin n)) :
    toggle i A ≠ A := by
  intro he
  by_cases hi : i ∈ A
  · have htoggle : i ∉ toggle i A := by simp [toggle,hi]
    exact htoggle (he.symm ▸ hi)
  · have hmem : i ∈ toggle i A := by simp [toggle,hi]
    exact hi (he ▸ hmem)

private theorem character_insert {n : ℕ} {i : Fin n} {S A : Finset (Fin n)}
    (hi : i ∉ S) :
    character (insert i S) A = (if i ∈ A then -1 else 1)*character S A := by
  simp [character,prod_insert hi]

private theorem character_toggle {n : ℕ} {i : Fin n} {S A : Finset (Fin n)}
    (hi : i ∈ A) : character (toggle i S) A = -character S A := by
  by_cases hs : i ∈ S
  · have he := character_insert (A := A) (notMem_erase i S)
    rw [insert_erase hs,ite_eq_left hi,neg_one_mul] at he
    rw [toggle,ite_eq_left hs,he,neg_neg]
  · rw [toggle,ite_eq_right hs,character_insert hs,ite_eq_left hi,neg_one_mul]

private theorem character_eq_pow {n : ℕ} (S A : Finset (Fin n)) :
    character S A = (-1 : ℝ)^((S∩A).card) := by
  rw [← prod_const,← filter_mem_eq_inter,prod_filter]
  rfl

private theorem character_symm {n : ℕ} (S A : Finset (Fin n)) : character S A = character A S := by
  simp [character_eq_pow,inter_comm]

private theorem character_abs {n : ℕ} (S A : Finset (Fin n)) : |character S A| = 1 := by
  simp [character_eq_pow,abs_pow]

@[local simp] private theorem character_empty {n : ℕ} (S : Finset (Fin n)) : character S ∅ = 1 := by
  simp [character]

private theorem character_mul {n : ℕ} (S A B : Finset (Fin n)) :
    character S A * character S B = character S (A ∆ B) := by
  simp only [character,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [mem_symmDiff,ha,hb]

private theorem character_sum_eq_zero {n : ℕ} {D : Finset (Fin n)}
    {E : Family n} (i : Fin n) (hi : i ∈ D)
    (hE : ∀ S ∈ E, toggle i S ∈ E) :
    ∑ S ∈ E, character S D = 0 := by
  apply Finset.sum_involution (fun S _ => toggle i S)
  · intro S _
    rw [character_toggle hi]
    exact add_neg_cancel _
  · exact fun S _ _ => toggle_ne i S
  · exact hE
  · exact fun S _ => toggle_toggle i S

private theorem character_sum_univ {n : ℕ} (D : Finset (Fin n)) :
    ∑ S : Finset (Fin n), character S D = if D=∅ then 2^n else 0 := by
  split_ifs with h
  · subst D
    simp [Fintype.card_finset]
  · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    exact character_sum_eq_zero i hi (fun _ _ => mem_univ _)

private theorem character_orthogonal {n : ℕ} (A B : Finset (Fin n)) :
    ∑ S : Finset (Fin n), character S A * character S B = if A=B then 2^n else 0 := by
  simpa only [character_mul,symmDiff_eq_empty] using character_sum_univ (A ∆ B)

private def coefficient {n : ℕ} (F : Family n) (S : Finset (Fin n)) : ℝ :=
  ∑ A ∈ F, character S A

@[local simp] private theorem coefficient_empty {n : ℕ} (F : Family n) :
    coefficient F ∅ = F.card := by
  simp [coefficient,character]

private theorem coefficient_square_sum {n : ℕ} (F : Family n) :
    ∑ S : Finset (Fin n), coefficient F S ^ 2 = 2^n * F.card := by
  calc
    _ = ∑ S : Finset (Fin n), ∑ A ∈ F, ∑ B ∈ F, character S A * character S B := by
      simp only [coefficient,pow_two,Finset.sum_mul_sum]
    _ = ∑ A ∈ F, ∑ B ∈ F, ∑ S : Finset (Fin n), character S A * character S B := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro A _
      rw [Finset.sum_comm]
    _ = _ := by
      simp [character_orthogonal,mul_comm]

private theorem character_toggle_of_notMem {n : ℕ} {i : Fin n} {S A : Finset (Fin n)}
    (hi : i ∉ A) : character (toggle i S) A = character S A := by
  by_cases hs : i ∈ S
  · have he := character_insert (A := A) (notMem_erase i S)
    rw [insert_erase hs,ite_eq_right hi,one_mul] at he
    rw [toggle,ite_eq_left hs,he]
  · rw [toggle,ite_eq_right hs,character_insert hs,ite_eq_right hi,one_mul]

private theorem signed_moment_zero {n r : ℕ} (F : Family n) (h : unionDeficitAtLeast F r 1) :
    ∑ S : Finset (Fin n), character S univ * coefficient F S ^ r = 0 := by
  classical
  simp only [coefficient,Finset.sum_pow',Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro A hA
  have hAF : ∀ j, A j ∈ F := Fintype.mem_piFinset.mp hA
  have hne : univ.biUnion A ≠ (univ : Finset (Fin n)) := by
    intro he
    have hh := h A hAF
    rw [he,card_univ,Fintype.card_fin] at hh
    omega
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr
    (show (univ.biUnion A)ᶜ ≠ ∅ from fun he =>
      hne (by simpa only [compl_compl,compl_empty] using congrArg compl he))
  have hmiss (j : Fin r) : i∉A j :=
    fun hj => (mem_compl.mp hi) (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
  apply sum_involution (fun S _ => toggle i S)
  · intro S _
    rw [character_toggle (mem_univ _)]
    simp only [character_toggle_of_notMem (hmiss _),neg_mul,add_neg_cancel]
  · exact fun S _ _ => toggle_ne i S
  · exact fun _ _ => mem_univ _
  · exact fun S _ => toggle_toggle i S

private theorem coefficient_cubic_cancel {n : ℕ} (F : Family n)
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A∪B∪C ≠ univ) :
    ∑ S : Finset (Fin n), character S univ * coefficient F S ^ 3 = 0 := by
  apply signed_moment_zero F
  intro A hA
  have he : univ.biUnion A = A 0 ∪ A 1 ∪ A 2 := by
    ext x
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨j,hj⟩
      fin_cases j <;> simp_all
    · rintro ((h₀|h₁)|h₂)
      · exact ⟨0,h₀⟩
      · exact ⟨1,h₁⟩
      · exact ⟨2,h₂⟩
  rw [he]
  have hc := (card_lt_iff_ne_univ _).mpr (h _ (hA 0) _ (hA 1) _ (hA 2))
  simpa [Fintype.card_fin] using hc

private theorem coefficient_singleton {n : ℕ} (F : Family n) (i : Fin n) :
    coefficient F {i} = F.card - 2 * (degree F i : ℝ) := by
  unfold coefficient character degree
  simp only [prod_singleton]
  rw [sum_ite]
  simp only [sum_const, nsmul_eq_mul, mul_neg, mul_one]
  have hc' : ((F.filter fun A => i ∈ A).card : ℝ) +
      ((F.filter fun A => i ∉ A).card : ℝ) = F.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (sum_filter_add_sum_filter_not F (fun A => i ∈ A) (fun _ => (1 : ℝ)))
  linarith

private theorem paired_sum_zero {n : ℕ} (F : Family n) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) :
    ∑ A ∈ F.filter (fun A => toggle i A ∈ F), character S A = 0 := by
  simp_rw [character_symm S]
  apply character_sum_eq_zero i hi
  intro A hA
  obtain ⟨hAF,hT⟩ := mem_filter.mp hA
  exact mem_filter.mpr ⟨hT,by simpa only [toggle_toggle] using hAF⟩

private theorem coefficient_abs_le_singleton {n : ℕ} {F : Family n}
    (hdown : ∀ A ∈ F, ∀ B ⊆ A, B ∈ F) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    |coefficient F S| ≤ F.card - 2*(degree F i : ℝ) := by
  let P := F.filter (fun A => toggle i A ∈ F)
  have hP : P ⊆ F := filter_subset _ _
  have hrest (A : Finset (Fin n)) (hA : A ∈ F \ P) : i ∉ A := by
    intro hiA
    obtain ⟨hAF,hAP⟩ := mem_sdiff.mp hA
    have hT : toggle i A ∈ F := by
      simpa only [toggle,ite_eq_left hiA] using hdown A hAF (A.erase i) (erase_subset _ _)
    exact hAP (mem_filter.mpr ⟨hAF,hT⟩)
  have hsplit {T : Finset (Fin n)} (hiT : i ∈ T) :
      coefficient F T = ∑ A ∈ F \ P, character T A := by
    have hs := sum_sdiff (f := character T) hP
    have hz : ∑ A ∈ P, character T A = 0 := paired_sum_zero F hiT
    rw [hz,add_zero] at hs
    exact hs.symm
  rw [← coefficient_singleton F i,hsplit hi,hsplit (mem_singleton_self i)]
  calc
    |∑ A ∈ F \ P, character S A| ≤ ∑ A ∈ F \ P, |character S A| :=
      abs_sum_le_sum_abs _ _
    _ = ∑ A ∈ F \ P, character {i} A := by
      apply sum_congr rfl
      intro A hA
      rw [character_abs]
      simp [character,hrest A hA]

private noncomputable def negativeCharacters (n : ℕ) : Family n :=
  univ.filter fun S => character S univ = -1

private theorem character_univ_cases {n : ℕ} (S : Finset (Fin n)) :
    character S univ = 1 ∨ character S univ = -1 :=
  (abs_eq (by norm_num : (0:ℝ)≤1)).mp (character_abs S univ)

private theorem twice_negative_moment {n r : ℕ} (F : Family n) (h : unionDeficitAtLeast F r 1) :
    2 * (∑ S ∈ negativeCharacters n, coefficient F S ^ r) =
      ∑ S : Finset (Fin n), coefficient F S ^ r := by
  have hsum : (∑ S : Finset (Fin n), (coefficient F S ^ r -
      2*(if character S univ = -1 then coefficient F S ^ r else 0))) = 0 := by
    calc
      _ = ∑ S : Finset (Fin n), character S univ * coefficient F S ^ r := by
        apply sum_congr rfl
        intro S _
        rcases character_univ_cases S with hS|hS
        · norm_num [hS]
        · norm_num [hS]
          ring
      _ = _ := signed_moment_zero F h
  rw [sum_sub_distrib,← mul_sum,← sum_filter] at hsum
  exact (sub_eq_zero.mp hsum).symm

private theorem weaker_deficit {n r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) {F : Family n}
    (h : unionDeficitAtLeast F r 1) : unionDeficitAtLeast F k 1 := by
  intro A hA
  let f (j : Fin r) : Fin k := if hj : j.val < k then ⟨j.val,hj⟩ else ⟨0,by omega⟩
  have hh := h (A ∘ f) (fun j => hA (f j))
  have hsub : univ.biUnion A ⊆ univ.biUnion (A ∘ f) := by
    intro i hi
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
    let l := j.castLE hkr
    have hfl : f l = j := by apply Fin.ext; simp [f,l,j.isLt]
    exact mem_biUnion.mpr ⟨l,mem_univ _,by simpa only [Function.comp_apply,hfl] using hj⟩
  exact (Nat.add_le_add_right (card_le_card hsub) 1).trans hh

theorem quartic_degree_inequality {n : ℕ} {F : Family n} {x : Fin n}
    (hdown : ∀ A ∈ F, ∀ B ⊆ A, B ∈ F)
    (hunion : unionDeficitAtLeast F 4 1)
    (hmin : ∀ i, degree F x ≤ degree F i) :
    (F.card : ℝ)^4 ≤ ((2:ℝ)^n * F.card / 2) *
      (F.card - 2*(degree F x : ℝ))^2 := by
  have h2 := twice_negative_moment F (weaker_deficit (by decide : 1≤2) (by decide) hunion)
  rw [coefficient_square_sum] at h2
  have h4 := twice_negative_moment F hunion
  have hE : (∑ S : Finset (Fin n), coefficient F S ^ 4) =
      (∑ S ∈ negativeCharacters n, coefficient F S ^ 4) +
      ∑ S ∈ univ \ negativeCharacters n, coefficient F S ^ 4 :=
    (sum_sdiff (subset_univ _) (f := fun S => coefficient F S ^ 4)).symm.trans (add_comm _ _)
  have h0E : (F.card : ℝ)^4 ≤ ∑ S ∈ univ \ negativeCharacters n, coefficient F S ^ 4 := by
    have hmem : (∅ : Finset (Fin n)) ∈ univ \ negativeCharacters n := by
      norm_num [negativeCharacters,character]
    have hsingle := single_le_sum (f := fun S : Finset (Fin n) => coefficient F S ^ 4)
      (fun S _ => by positivity) hmem
    simpa only [coefficient_empty] using hsingle
  have h4b : (F.card : ℝ)^4 ≤ ∑ S ∈ negativeCharacters n, coefficient F S ^ 4 := by
    linarith only [h4,hE,h0E]
  calc
    _ ≤ ∑ S ∈ negativeCharacters n, coefficient F S ^ 4 := h4b
    _ ≤ ∑ S ∈ negativeCharacters n,
        coefficient F S ^ 2 * (F.card - 2*(degree F x : ℝ))^2 := by
      apply sum_le_sum
      intro S hS
      have hne : S ≠ ∅ := by
        intro he
        subst S
        norm_num [negativeCharacters,character] at hS
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
      have hdx : (degree F x : ℝ) ≤ degree F i := by exact_mod_cast hmin i
      have habs := coefficient_abs_le_singleton hdown hi
      have hb : |coefficient F S| ≤ (F.card : ℝ) - 2*degree F x := by linarith
      have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hs
      rw [show (4:ℕ)=2+2 by decide,pow_add]
      exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by
      rw [← sum_mul]
      congr 1
      linarith only [h2]

private theorem cubic_degree_inequality {n : ℕ} {F : Family n} {x : Fin n}
    (hdown : ∀ A ∈ F, ∀ B ⊆ A, B ∈ F)
    (hunion : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A∪B∪C ≠ univ)
    (hmin : ∀ i, degree F x ≤ degree F i) :
    (F.card : ℝ)^3 ≤
      (F.card-2*(degree F x : ℝ)) * ((2:ℝ)^n * F.card - (F.card : ℝ)^2) := by
  let U := (univ : Family n).erase ∅
  let t := fun S : Finset (Fin n) => character S univ * coefficient F S ^ 3
  have hc := sum_erase_add (univ : Family n) t (mem_univ ∅)
  change (∑ S ∈ U, t S) + t ∅ = ∑ S : Finset (Fin n), t S at hc
  have ht : t ∅ = (F.card : ℝ)^3 := by
    simp [t,character]
  rw [ht,coefficient_cubic_cancel F hunion] at hc
  have hp := sum_erase_add (univ : Family n) (fun S => coefficient F S ^ 2) (mem_univ ∅)
  change (∑ S ∈ U, coefficient F S ^ 2) + coefficient F ∅ ^ 2 =
    ∑ S : Finset (Fin n), coefficient F S ^ 2 at hp
  rw [coefficient_empty,coefficient_square_sum] at hp
  have hadd : (F.card : ℝ)^3 = ∑ S ∈ U, -t S := by
    rw [sum_neg_distrib]
    linarith
  have hsum : (∑ S ∈ U, coefficient F S ^ 2) = (2:ℝ)^n * F.card - (F.card : ℝ)^2 :=
    eq_sub_of_add_eq hp
  rw [hadd,← hsum,mul_sum]
  apply sum_le_sum
  intro S hS
  have hn : S ≠ ∅ := (mem_erase.mp hS).1
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
  have hdi : (degree F x : ℝ) ≤ degree F i := by exact_mod_cast hmin i
  have hbi := coefficient_abs_le_singleton hdown hi
  have hbi' : |coefficient F S| ≤ F.card - 2*(degree F x : ℝ) := by linarith
  calc
    -t S ≤ |t S| := neg_le_abs _
    _ = |coefficient F S| * coefficient F S ^ 2 := by
      dsimp [t]
      rw [abs_mul,character_abs,one_mul,abs_pow,pow_succ,sq_abs,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbi' (sq_nonneg _)

private theorem scalar_degree_bound {p f d : ℝ} (hf : 0 < f) (hdensity : 32*f ≤ 9*p)
    (hc : f^3 ≤ (f-2*d)*(p*f-f^2)) : 736*d ≤ 63*p := by
  have hp : 0 < p := by linarith
  have hgap : 0 < p-f := by linarith
  have hdiv : f^2 ≤ (f-2*d)*(p-f) := by
    apply le_of_mul_le_mul_right _ hf
    nlinarith only [hc]
  have h1 : 2*d*(p-f) ≤ f*(p-2*f) := by nlinarith only [hdiv]
  have h2 : 736*(f*(p-2*f)) ≤ 126*p*(p-f) := by
    have h₂ : 0 ≤ 14*p-46*f := by linarith
    have hh := mul_nonneg (sub_nonneg.mpr hdensity) h₂
    nlinarith only [hh]
  apply le_of_mul_le_mul_right _ hgap
  have hh := (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 736)).trans h2
  nlinarith only [hh]

theorem degree_bound_of_density {n : ℕ} (hn : 1 ≤ n) (F : Family n)
    (hdown : ∀ A ∈ F, ∀ B ⊆ A, B ∈ F)
    (hunion : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A∪B∪C ≠ univ)
    (hdensity : 32*F.card ≤ 9*2^n) :
    ∃ x : Fin n, 736*degree F x ≤ 63*2^n := by
  let x₀ : Fin n := ⟨0,by omega⟩
  by_cases hF : F.Nonempty
  · obtain ⟨x,_,hmin⟩ := exists_min_image (univ : Finset (Fin n)) (degree F) ⟨x₀,mem_univ _⟩
    refine ⟨x,?_⟩
    have hc := cubic_degree_inequality hdown hunion (fun i => hmin i (mem_univ i))
    have hpos : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hF
    have hde : (32:ℝ)*F.card ≤ 9*2^n := by exact_mod_cast hdensity
    exact_mod_cast scalar_degree_bound hpos hde hc
  · have he : F=∅ := not_nonempty_iff_eq_empty.mp hF
    exact ⟨x₀,by simp [he,degree]⟩

#print axioms degree_bound_of_density
#print axioms quartic_degree_inequality

end D5.S3.Combinatorics.SetFamilies.SetFamilyFourier
