import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9EightCircuitComplement
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseOverlap

/-! Opposing supports in the normalized seven-pure branch of Hong–Wu–Xia Problem 2. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SevenPureComplement

open Finset
open BalancedCriticalSpectrum (Q)
open Q9EightCircuitComplement (orbitBanks)
open Q9IsotropicHuang (flipSign)
open Q9ModThreeRowCovariance (RowSupported huangRow)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9TransverseEigenSupport (support rowSupported_iff_eigen)
open Q9TransverseOverlap (inter_card_ne_one proportional_of_inter_pair)

set_option linter.style.longLine false
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private starWord_fixed starWord_support starWord from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9PureCircuitComplement
open private star from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9PureStarExclusion
open private evenMask completeField completeField_of_fixed from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseEigenOrbits
open private mem_support from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseEigenSupport
set_option linter.style.longLine true

local notation "𝔽₃" => ZMod 3

/-- The two seven-bank supports in the complement of the normalized pure circuit. -/
def opposingBanks (k : Fin 2) : Finset (Q 4) :=
  (![({4, 7, 8, 11, 12, 13, 15} : Finset Mask), {4, 7, 8, 11, 12, 14, 15}] k).map
    cubeMask.toEmbedding

private def complementShape (k : Fin 4) : Finset (Q 4) :=
  ![opposingBanks 0, opposingBanks 1, star (cubeMask 12), star (cubeMask 15)] k

private def fullBanks : Finset (Q 4) :=
  ({4, 7, 8, 11, 12, 13, 14, 15} : Finset Mask).map cubeMask.toEmbedding

private def evenData (a b : 𝔽₃) : Fin 8 → 𝔽₃ := ![0, 0, 0, 0, 0, 0, a, b]

private theorem complete_support : ∀ a b : 𝔽₃,
    let T := support (fun q => completeField (evenData a b) (cubeMask.symm q))
    T = ∅ ∨ ∃ k : Fin 4, T = complementShape k := by
  decide +kernel

private theorem fixed_support {f : Q 4 → 𝔽₃}
    (hf : ∀ q, huangRow f q = f q)
    (hz : ∀ p ∈ orbitBanks 2 0, f p = 0) :
    support f = ∅ ∨ ∃ k : Fin 4, support f = complementShape k := by
  have hrow := hf (cubeMask 1)
  simp only [huangRow, ← decode_flip, Fin.sum_univ_four] at hrow
  change (1 : 𝔽₃) * f (cubeMask 0) + 1 * f (cubeMask 3) +
      (-1) * f (cubeMask 5) + 1 * f (cubeMask 9) = f (cubeMask 1) at hrow
  have h0 := hz (cubeMask 0) (by decide +kernel)
  have h1 := hz (cubeMask 1) (by decide +kernel)
  have h5 := hz (cubeMask 5) (by decide +kernel)
  have h6 := hz (cubeMask 6) (by decide +kernel)
  have h9 := hz (cubeMask 9) (by decide +kernel)
  have h10 := hz (cubeMask 10) (by decide +kernel)
  have h3 : f (cubeMask 3) = 0 := by simpa [h0, h1, h5, h9] using hrow
  have hEven : (fun i => f (cubeMask (evenMask i))) = evenData (f (cubeMask 12)) (f (cubeMask 15)) := by
    funext i
    fin_cases i
    · exact h0
    · exact h3
    · exact h5
    · exact h6
    · exact h9
    · exact h10
    · rfl
    · rfl
  have hcomplete : (fun q => completeField (evenData (f (cubeMask 12)) (f (cubeMask 15)))
      (cubeMask.symm q)) = f := by
    funext q
    obtain ⟨p, rfl⟩ := cubeMask.surjective q
    rw [Equiv.symm_apply_apply, ← hEven]
    exact completeField_of_fixed f hf p
  simpa only [hcomplete] using complete_support (f (cubeMask 12)) (f (cubeMask 15))

private theorem shape_subset_full : ∀ k : Fin 4, complementShape k ⊆ fullBanks := by
  decide +kernel

private theorem shape_union : ∀ i j : Fin 4, i ≠ j → complementShape i ∪ complementShape j = fullBanks := by
  decide +kernel

private theorem rowSupported_shape_or_full {B : Finset (Q 4)} (hB : RowSupported B)
    (hBn : B.Nonempty) (hdisj : ∀ p ∈ orbitBanks 2 0, p ∉ B) :
    (∃ k : Fin 4, B = complementShape k) ∨ B = fullBanks := by
  have hcover (p : Q 4) (hp : p ∈ B) :
      ∃ k : Fin 4, p ∈ complementShape k ∧ complementShape k ⊆ B := by
    obtain ⟨f, hfp, hz, hf⟩ := (rowSupported_iff_eigen B).mp hB p hp
    have hmem : p ∈ support f := mem_support.mpr hfp
    rcases fixed_support hf (fun q hq => hz q (hdisj q hq)) with hzero | ⟨k, hk⟩
    · rw [hzero] at hmem
      simpa using hmem
    · refine ⟨k, hk ▸ hmem, ?_⟩
      intro q hq
      by_contra hqB
      exact (mem_support.mp (hk.symm ▸ hq)) (hz q hqB)
  have hsub : B ⊆ fullBanks := by
    intro p hp
    obtain ⟨k, hk, _⟩ := hcover p hp
    exact shape_subset_full k hk
  obtain ⟨p, hp⟩ := hBn
  obtain ⟨i, _, hi⟩ := hcover p hp
  by_cases heq : B = complementShape i
  · exact Or.inl ⟨i, heq⟩
  obtain ⟨q, hq, hqi⟩ := Finset.not_subset.mp (fun h => heq (le_antisymm h hi))
  obtain ⟨j, hqj, hj⟩ := hcover q hq
  have hij : i ≠ j := by
    rintro rfl
    exact hqi hqj
  exact Or.inr (le_antisymm hsub (shape_union i j hij ▸ union_subset hi hj))

private theorem full_complement :
    fullBanksᶜ = insert (cubeMask 3) (orbitBanks 2 0) := by
  decide +kernel

private theorem star_one_subset : star (cubeMask 1) ⊆ fullBanksᶜ := by
  decide +kernel

private theorem no_star_pair_ratio :
    ∀ (p q : Q 4) (a : 𝔽₃), p ≠ q → p ∈ fullBanks → q ∈ fullBanks →
      (p ∈ star (cubeMask 12) ∨ q ∈ star (cubeMask 12)) →
      (p ∈ star (cubeMask 15) ∨ q ∈ star (cubeMask 15)) →
      a ≠ 0 → starWord (cubeMask 12) p = a * starWord (cubeMask 12) q →
      starWord (cubeMask 15) p ≠ a * starWord (cubeMask 15) q := by
  decide +kernel

private theorem full_banks_impossible {A B : Finset (Q 4)} (hA : RowSupported A)
    (hB : RowSupported B) (hfull : B = fullBanks)
    (hpure : (A \ B).card + (B \ A).card = 13) (hlarge : 7 ≤ (A \ B).card)
    (hnoA : ∀ p : Q 4, ¬ star p ⊆ A \ B) (hnoB : ∀ p : Q 4, ¬ star p ⊆ B \ A) : False := by
  have hcardB : B.card = 8 := by rw [hfull]; decide +kernel
  have hcountB := card_sdiff_add_card_inter B A
  have hcountA := card_sdiff_add_card_inter A B
  have hunion := card_union_add_card_inter B A
  rw [inter_comm A B] at hcountA
  have hcap : (B ∪ A).card ≤ 16 :=
    (card_le_card (subset_univ _)).trans_eq (by decide +kernel)
  rcases (show (B ∩ A).card = 2 ∨ (B ∩ A).card = 3 by omega) with htwo | hthree
  · obtain ⟨p, q, hpq, hpair⟩ := card_eq_two.mp htwo
    have hp : p ∈ B := (mem_inter.mp (hpair.symm ▸ mem_insert_self p {q})).1
    have hq : q ∈ B := (mem_inter.mp (hpair.symm ▸ mem_insert_of_mem (mem_singleton_self q))).1
    have hstar (i : Fin 4) : complementShape i ⊆ B := hfull.symm ▸ shape_subset_full i
    have hits (c : Q 4) (hc : star c ⊆ B) : p ∈ star c ∨ q ∈ star c := by
      obtain ⟨r, hr, hrpure⟩ := Finset.not_subset.mp (hnoB c)
      have hrA : r ∈ A := by
        by_contra hn
        exact hrpure (mem_sdiff.mpr ⟨hc hr, hn⟩)
      have hrpair : r ∈ ({p, q} : Finset (Q 4)) := hpair ▸ mem_inter.mpr ⟨hc hr, hrA⟩
      rcases mem_insert.mp hrpair with rfl | h
      · exact Or.inl hr
      · exact Or.inr (mem_singleton.mp h ▸ hr)
    obtain ⟨a, ha, hratio⟩ := proportional_of_inter_pair hpq hpair hB hA
    have star_ratio (c : Q 4) (hc : star c ⊆ B) :
        starWord c p = a * starWord c q := by
      apply hratio (starWord c) _ (starWord_fixed c)
      intro r hr
      by_contra hn
      exact hr (hc ((starWord_support c r).mp hn))
    exact no_star_pair_ratio p q a hpq (hfull ▸ hp) (hfull ▸ hq)
      (hits _ (hstar 2)) (hits _ (hstar 3)) ha (star_ratio _ (hstar 2)) (star_ratio _ (hstar 3))
  · have hsub : A \ B ⊆ fullBanksᶜ := by
      intro p hp
      exact mem_compl.mpr (fun h => (mem_sdiff.mp hp).2 (hfull.symm ▸ h))
    have hcard : (fullBanksᶜ : Finset (Q 4)).card = 8 := by
      rw [full_complement]
      decide +kernel
    have heq := eq_of_subset_of_card_le hsub (by omega)
    exact hnoA _ (heq.symm ▸ star_one_subset)

/-- With thirteen pure banks and no pure star, the opposing support is one
of the two seven-bank supports with overlap, or a star. -/
theorem normalized_classification {A B : Finset (Q 4)} (hA : RowSupported A)
    (hB : RowSupported B) (hBn : B.Nonempty)
    (hS : orbitBanks 2 0 ⊆ A \ B) (hpure : (A \ B).card + (B \ A).card = 13)
    (hnoA : ∀ p : Q 4, ¬ star p ⊆ A \ B) (hnoB : ∀ p : Q 4, ¬ star p ⊆ B \ A) :
    ((B = opposingBanks 0 ∨ B = opposingBanks 1) ∧ (A ∩ B).Nonempty) ∨
      B = star (cubeMask 12) ∨ B = star (cubeMask 15) := by
  have hlarge : 7 ≤ (A \ B).card :=
    (show (orbitBanks 2 0).card = 7 by decide +kernel) ▸ card_le_card hS
  have hmixed (hcard : B.card = 7) : (A ∩ B).Nonempty := by
    have hcount := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at hcount
    exact card_pos.mp (by omega)
  have hcard : ∀ k : Fin 2, (opposingBanks k).card = 7 := by decide +kernel
  rcases rowSupported_shape_or_full hB hBn (fun _ hp => (mem_sdiff.mp (hS hp)).2) with
    ⟨k, hk⟩ | hfull
  · fin_cases k
    · exact Or.inl ⟨Or.inl hk, hmixed ((congrArg card hk).trans (hcard 0))⟩
    · exact Or.inl ⟨Or.inr hk, hmixed ((congrArg card hk).trans (hcard 1))⟩
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)
  · exact (full_banks_impossible hA hB hfull hpure hlarge hnoA hnoB).elim

#print axioms normalized_classification

end Q9SevenPureComplement
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
