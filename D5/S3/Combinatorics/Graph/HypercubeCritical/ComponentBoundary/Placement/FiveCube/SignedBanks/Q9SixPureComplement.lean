import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9EightCircuitComplement

/-! The complement of the six-bank circuit has three free ternary coordinates. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SixPureComplement

open Finset
open BalancedCriticalSpectrum (Q)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (shorten mem_shorten)
open Q9EightCircuitComplement (orbitBanks)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ModThreeRowCovariance (huangRow RowSupported)
open Q9TransverseOverlap (inter_card_ne_one)
open Q9TransverseEigenSupport (support rowSupported_iff_eigen)
open Q9TransverseSelfDual (code mem_code)
set_option linter.style.longLine false
open private evenMask completeField completeField_of_fixed from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseEigenOrbits
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private mem_support from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseEigenSupport
open private star from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9PureStarExclusion
set_option linter.style.longLine true

local notation "𝔽₃" => ZMod 3

private def evenData (x y z : 𝔽₃) : Fin 8 → 𝔽₃ :=
  ![x, 0, 0, y, 0, x + y, y - x, z]

/-- The row equations at banks 2 and 4 express the coordinates at banks 10
and 12 through the coordinates at banks 0 and 6. Bank 15 is free. -/
def complementField (x y z : 𝔽₃) (p : Q 4) : 𝔽₃ :=
  completeField (evenData x y z) (cubeMask.symm p)

private theorem cubeMask_six : ∀ p : Mask,
    cubeMask p ∈ orbitBanks 1 0 ↔ p ∈ ({2, 3, 4, 5, 8, 9} : Finset Mask) := by
  decide +kernel

open Classical in
private theorem fields_shorten : ∀ x y z : 𝔽₃,
    complementField x y z ∈ shorten code ((orbitBanks 1 0)ᶜ) := by
  have hv : ∀ (x y z : 𝔽₃) (p : Mask), huangRow (complementField x y z) (cubeMask p) =
      complementField x y z (cubeMask p) := by decide +kernel
  have hz : ∀ (x y z : 𝔽₃) (p : Mask), p ∈ ({2, 3, 4, 5, 8, 9} : Finset Mask) →
      complementField x y z (cubeMask p) = 0 := by decide +kernel
  intro x y z
  apply mem_shorten.mpr
  constructor
  · apply (mem_code _).mpr
    intro p
    obtain ⟨q, rfl⟩ := cubeMask.surjective p
    exact hv x y z q
  · intro p hp
    obtain ⟨q, rfl⟩ := cubeMask.surjective p
    exact hz x y z q ((cubeMask_six q).mp (not_not.mp (fun h => hp (mem_compl.mpr h))))

open Classical in
/-- Every vector in the shortened code has the displayed three-coordinate
parametrization, and every triple yields a vector in that shortening. -/
theorem mem_six_complement_iff (f : Q 4 → 𝔽₃) :
    f ∈ shorten code ((orbitBanks 1 0)ᶜ) ↔
      f = complementField (f (cubeMask 0)) (f (cubeMask 6)) (f (cubeMask 15)) := by
  constructor
  · intro hf
    obtain ⟨hc, hz⟩ := mem_shorten.mp hf
    have hzero (p : Mask) (hp : cubeMask p ∈ orbitBanks 1 0) :
        f (cubeMask p) = 0 := hz _ (fun h => mem_compl.mp h hp)
    have h3 := hzero 3 (by decide +kernel)
    have h5 := hzero 5 (by decide +kernel)
    have h9 := hzero 9 (by decide +kernel)
    have h2 := hzero 2 (by decide +kernel)
    have h4 := hzero 4 (by decide +kernel)
    have hrow₂ := (mem_code _).mp hc (cubeMask 2)
    have hrow₄ := (mem_code _).mp hc (cubeMask 4)
    simp only [huangRow, ← decode_flip, Fin.sum_univ_four] at hrow₂ hrow₄
    change (1 : 𝔽₃) * f (cubeMask 3) + (-1) * f (cubeMask 0) +
      (-1) * f (cubeMask 6) + 1 * f (cubeMask 10) = f (cubeMask 2) at hrow₂
    change (1 : 𝔽₃) * f (cubeMask 5) + (-1) * f (cubeMask 6) +
      1 * f (cubeMask 0) + 1 * f (cubeMask 12) = f (cubeMask 4) at hrow₄
    rw [h2, h3] at hrow₂
    rw [h4, h5] at hrow₄
    have h10 : f (cubeMask 10) = f (cubeMask 0) + f (cubeMask 6) := by
      linear_combination hrow₂
    have h12 : f (cubeMask 12) = f (cubeMask 6) - f (cubeMask 0) := by
      linear_combination hrow₄
    have hEven : (fun i => f (cubeMask (evenMask i))) =
        evenData (f (cubeMask 0)) (f (cubeMask 6)) (f (cubeMask 15)) := by
      funext i
      fin_cases i
      · rfl
      · exact h3
      · exact h5
      · rfl
      · exact h9
      · exact h10
      · exact h12
      · rfl
    funext p
    obtain ⟨q, rfl⟩ := cubeMask.surjective p
    rw [complementField, Equiv.symm_apply_apply, ← hEven]
    exact (completeField_of_fixed f ((mem_code _).mp hc) q).symm
  · intro h
    exact h.symm ▸ fields_shorten _ _ _

private def weights : List Nat :=
  (List.finRange 3).flatMap fun x => (List.finRange 3).flatMap fun y =>
    (List.finRange 3).map fun z => (support (complementField (x.val : 𝔽₃) y.val z.val)).card

/-- The 26 nonzero vectors have four weights of five, eight of six, and
fourteen of eight. Each projective line accounts for two of these vectors. -/
theorem six_complement_weight_distribution :
    weights.count 0 = 1 ∧ weights.count 5 = 4 ∧ weights.count 6 = 8 ∧ weights.count 8 = 14 := by
  decide +kernel

private def smallShape (i : Fin 6) : Finset (Q 4) :=
  (![({6, 10, 12, 14, 15} : Finset Mask), {7, 11, 13, 14, 15},
    {0, 1, 6, 7, 10, 11}, {0, 1, 6, 7, 12, 13}, {0, 1, 10, 11, 12, 13},
    {6, 7, 10, 11, 12, 13}] i).map cubeMask.toEmbedding

private theorem short_weights : ∀ a b c : 𝔽₃,
    let S := support (complementField a b c)
    S.card ≤ 7 → S = ∅ ∨ ∃ i : Fin 6, S = smallShape i := by
  decide +kernel

private theorem distinct_union_large : ∀ i j : Fin 6,
    i ≠ j → 8 ≤ (smallShape i ∪ smallShape j).card := by
  decide +kernel

open Classical in
/-- Each bank outside the six-bank circuit is detected by a word in the
three-dimensional complementary shortening. -/
theorem six_complement_rowSupported : RowSupported ((orbitBanks 1 0)ᶜ) := by
  have hd : ∀ p : Mask, cubeMask p ∉ orbitBanks 1 0 →
      ∃ a b c : 𝔽₃, complementField a b c (cubeMask p) ≠ 0 := by decide +kernel
  apply (rowSupported_iff_eigen _).mpr
  intro q hq
  obtain ⟨p, rfl⟩ := cubeMask.surjective q
  obtain ⟨a, b, c, h⟩ := hd p (mem_compl.mp hq)
  obtain ⟨hf, hz⟩ := mem_shorten.mp (fields_shorten a b c)
  exact ⟨_, h, hz, (mem_code _).mp hf⟩

open Classical in
private theorem small_opposing_shape {B : Finset (Q 4)} (hB : RowSupported B)
    (hBn : B.Nonempty) (hsub : B ⊆ (orbitBanks 1 0)ᶜ) (hcard : B.card ≤ 7) :
    ∃ i : Fin 6, B = smallShape i := by
  have hcover (p : Q 4) (hp : p ∈ B) : ∃ i, p ∈ smallShape i ∧ smallShape i ⊆ B := by
    obtain ⟨f, hfp, hfz, hfe⟩ := (rowSupported_iff_eigen B).mp hB p hp
    have hfB : support f ⊆ B := by
      intro q hq
      by_contra hn
      exact (mem_support.mp hq) (hfz q hn)
    have hshort : f ∈ shorten code ((orbitBanks 1 0)ᶜ) :=
      mem_shorten.mpr ⟨(mem_code _).mpr hfe, fun q hq => hfz q (fun h => hq (hsub h))⟩
    have hfweight := (card_le_card hfB).trans hcard
    have he := (mem_six_complement_iff _).mp hshort
    have hshape := short_weights (f (cubeMask 0)) (f (cubeMask 6)) (f (cubeMask 15))
    rw [← he] at hshape
    rcases hshape hfweight with h | ⟨i, hi⟩
    · have hmem : p ∈ support f := mem_support.mpr hfp
      simp [h] at hmem
    · exact ⟨i, hi ▸ mem_support.mpr hfp, hi ▸ hfB⟩
  obtain ⟨p, hp⟩ := hBn
  obtain ⟨i, _, hi⟩ := hcover p hp
  refine ⟨i, le_antisymm ?_ hi⟩
  intro q hq
  obtain ⟨j, hqj, hj⟩ := hcover q hq
  have heq : i = j := by
    by_contra hn
    have hbig := (distinct_union_large _ _ hn).trans (card_le_card (union_subset hi hj))
    omega
  exact heq.symm ▸ hqj

open Classical in
/-- A nonempty opposing support on at most seven banks is a star or a
six-bank circuit. In the latter case thirteen pure banks force two mixed banks. -/
theorem small_opposition_star_or_two_mixed {A B : Finset (Q 4)}
    (hA : RowSupported A) (hB : RowSupported B) (hBn : B.Nonempty)
    (hS : orbitBanks 1 0 ⊆ A \ B) (hcard : B.card ≤ 7)
    (hpure : (A \ B).card + (B \ A).card = 13)
    (hno : ∀ p : Q 4, ¬ (star p : Finset (Q 4)) ⊆ A \ B) :
    (∃ p, B = (star p : Finset (Q 4))) ∨ B.card = 6 ∧ (A ∩ B).card = 2 := by
  have hsub : B ⊆ (orbitBanks 1 0)ᶜ := by
    intro p hp
    exact mem_compl.mpr (fun hs => (mem_sdiff.mp (hS hs)).2 hp)
  obtain ⟨i, hi⟩ := small_opposing_shape hB hBn hsub hcard
  have htypes : ∀ i : Fin 6,
      (∃ p : Q 4, smallShape i = (star p : Finset (Q 4))) ∨
        (smallShape i).card = 6 ∧ ∃ p : Q 4, (star p : Finset (Q 4)) ⊆ (smallShape i)ᶜ := by
    decide +kernel
  rcases htypes i with ⟨p, hp⟩ | ⟨hsize, p, hp⟩
  · exact Or.inl ⟨p, hi.trans hp⟩
  · right
    have hsizeB : B.card = 6 := hi.symm ▸ hsize
    refine ⟨hsizeB, ?_⟩
    have hone := inter_card_ne_one hA hB
    have hsum := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at hsum
    have hunion := card_union_add_card_inter A B
    have hsumA := card_sdiff_add_card_inter A B
    have hcap : (A ∪ B).card ≤ 16 :=
      (card_le_card (subset_univ _)).trans_eq (by decide +kernel)
    have hzero : (A ∩ B).card ≠ 0 := by
      intro hz
      have hcardA : A.card = 7 := by omega
      have hsubA : orbitBanks 1 0 ⊆ A := fun q hq => (mem_sdiff.mp (hS hq)).1
      have hcount := card_sdiff_add_card_inter A (orbitBanks 1 0)
      have hinter : A ∩ orbitBanks 1 0 = orbitBanks 1 0 := inter_eq_right.mpr hsubA
      have hsizeS : (orbitBanks 1 0).card = 6 := by decide +kernel
      have he : A \ orbitBanks 1 0 = A ∩ (orbitBanks 1 0)ᶜ := by
        ext q
        simp
      exact (inter_card_ne_one hA six_complement_rowSupported) (by
        rw [← he]
        rw [hinter, hsizeS] at hcount
        omega)
    have hthree : (A ∩ B).card ≠ 3 := by
      intro ht
      have hs : A \ B ⊆ Bᶜ := fun q hq => mem_compl.mpr (mem_sdiff.mp hq).2
      have hsizeC : (Bᶜ : Finset (Q 4)).card = 10 := by
        rw [card_compl, hsizeB]
        decide +kernel
      have hEq := eq_of_subset_of_card_le hs (by omega)
      exact hno p (hEq.symm ▸ (hi.symm ▸ hp))
    omega

#print axioms small_opposition_star_or_two_mixed

#print axioms mem_six_complement_iff
#print axioms six_complement_weight_distribution

end Q9SixPureComplement
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
