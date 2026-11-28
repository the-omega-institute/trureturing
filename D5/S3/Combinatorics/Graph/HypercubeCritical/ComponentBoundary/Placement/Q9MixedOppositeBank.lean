/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9MixedOppositeBank
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.InformationTheory.Hamming]
   utility: none
   digest: The agreement-coordinate layers of a five-cube bound the opposite bank. -/

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.InformationTheory.Hamming

/-!
# The opposite bank of a mixed five-cube fibre

In both five-pure translation arguments, the majority chosen bank lies on
the distance-four shell of the singleton. The local degree bound then excludes
the antipode from the opposite bank. Agreement coordinates count the remaining
points and their neighbours on the distance-four shell.
-/

set_option autoImplicit false

namespace Q9MixedOppositeBank

open Finset
open scoped symmDiff

abbrev Q5 := Fin 5 → Bool

/-- The number of neighbours of `r` in the majority chosen bank `L`. -/
def neighborCount (L : Finset Q5) (r : Q5) : ℕ :=
  (L.filter fun z => hammingDist r z = 1).card

/-- A binary word is determined by its coordinates of agreement with `x`. -/
private def agreement (x : Q5) : Q5 ≃ Finset (Fin 5) where
  toFun y := univ.filter fun i => x i = y i
  invFun s i := if i ∈ s then x i else !x i
  left_inv y := by
    funext i
    by_cases hi : x i = y i
    · simp [hi]
    · simpa [hi] using (Bool.eq_not_of_ne (Ne.symm hi)).symm
  right_inv s := by
    ext i
    by_cases hi : i ∈ s <;> simp [hi]

@[simp] private theorem mem_agreement (x y : Q5) (i : Fin 5) :
    i ∈ agreement x y ↔ x i = y i := by
  simp [agreement]

private theorem card_agreement_add_hammingDist (x y : Q5) :
    (agreement x y).card + hammingDist x y = 5 := by
  simpa [agreement, hammingDist] using
    (card_filter_add_card_filter_not (s := (univ : Finset (Fin 5))) (fun i => x i = y i))

private theorem hammingDist_eq_card_symmDiff (x r y : Q5) :
    hammingDist r y = (agreement x r ∆ agreement x y).card := by
  unfold hammingDist
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_symmDiff, mem_agreement]
  cases x i <;> cases r i <;> cases y i <;> decide

private theorem card_symmDiff_add_twice_inter (s t : Finset (Fin 5)) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have hdisjoint : Disjoint (s \ t) (t \ s) :=
    disjoint_left.mpr fun _ hs ht => (mem_sdiff.mp hs).2 (mem_sdiff.mp ht).1
  rw [Finset.symmDiff_def, card_union_of_disjoint hdisjoint]
  have hs := card_sdiff_add_card_inter s t
  have ht := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at ht
  omega

/-- Words agreeing with `x` on exactly `k` coordinates. -/
private def agreementLayer (x : Q5) (k : ℕ) : Finset Q5 :=
  ((univ : Finset (Fin 5)).powersetCard k).map (agreement x).symm.toEmbedding

@[simp] private theorem mem_agreementLayer (x y : Q5) (k : ℕ) :
    y ∈ agreementLayer x k ↔ (agreement x y).card = k := by
  simp [agreementLayer]

private theorem card_agreementLayer (x : Q5) (k : ℕ) :
    (agreementLayer x k).card = Nat.choose 5 k := by
  simp [agreementLayer]

private theorem adj_iff_agreement_subset {x r y : Q5}
    (hr : (agreement x r).card = 2) (hy : (agreement x y).card = 1) :
    hammingDist r y = 1 ↔ agreement x y ⊆ agreement x r := by
  rw [hammingDist_eq_card_symmDiff x]
  have hcount := card_symmDiff_add_twice_inter (agreement x r) (agreement x y)
  rw [hr, hy] at hcount
  constructor
  · intro hadj
    have hinter : (agreement x r ∩ agreement x y).card = 1 := by omega
    have heq : agreement x r ∩ agreement x y = agreement x y :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    exact inter_eq_right.mp heq
  · intro hsub
    rw [inter_eq_right.mpr hsub, hy] at hcount
    omega

private theorem neighborCount_agreementLayer_one {x r : Q5}
    (hr : (agreement x r).card = 2) :
    neighborCount (agreementLayer x 1) r = 2 := by
  have hmap :
      ((agreementLayer x 1).filter fun y => hammingDist r y = 1).map
        (agreement x).toEmbedding = (agreement x r).powersetCard 1 := by
    ext s
    simp only [mem_map_equiv, mem_filter, mem_agreementLayer, Equiv.apply_symm_apply,
      mem_powersetCard]
    constructor
    · rintro ⟨hs, hadj⟩
      have hy : (agreement x ((agreement x).symm s)).card = 1 := by simpa using hs
      exact ⟨by simpa using (adj_iff_agreement_subset hr hy).mp hadj, hs⟩
    · rintro ⟨hsub, hs⟩
      have hy : (agreement x ((agreement x).symm s)).card = 1 := by simpa using hs
      exact ⟨hs, (adj_iff_agreement_subset hr hy).mpr (by simpa using hsub)⟩
  rw [neighborCount, ← card_map (agreement x).toEmbedding, hmap, card_powersetCard, hr]
  decide

/-- In a mixed five-cube fibre, four or more chosen points at distance four from
the singleton rule out the antipode from the opposite bank. Each remaining
opposite point has at most two chosen neighbours, with equality for a full
five-point chosen bank. -/
theorem mixed_opposite_bank (x : Q5) (L R : Finset Q5)
    (hLcard : 4 ≤ L.card)
    (hLdist : ∀ y ∈ L, hammingDist x y = 4)
    (hOdd : ∀ r ∈ R, Odd (hammingDist x r))
    (hSep : ∀ r ∈ R, 2 ≤ hammingDist x r)
    (hDegree : ∀ r ∈ R, neighborCount L r ≤ 3) :
    (∀ r ∈ R, hammingDist x r = 3) ∧
      R.card ≤ 10 ∧
      (∀ r ∈ R, neighborCount L r ≤ 2) ∧
      (L.card = 5 → ∀ r ∈ R, neighborCount L r = 2) := by
  have hLsub : L ⊆ agreementLayer x 1 := by
    intro y hy
    rw [mem_agreementLayer]
    have hsum := card_agreement_add_hammingDist x y
    rw [hLdist y hy] at hsum
    omega
  have hdistThree : ∀ r ∈ R, hammingDist x r = 3 := by
    intro r hr
    have hmax : hammingDist x r ≤ 5 := by
      simpa using (hammingDist_le_card_fintype (x := x) (y := r))
    have hodd := Nat.odd_iff.mp (hOdd r hr)
    have hsep := hSep r hr
    by_contra hne
    have hfive : hammingDist x r = 5 := by omega
    have hsum := card_agreement_add_hammingDist x r
    have hanti : agreement x r = ∅ := card_eq_zero.mp (by omega)
    have hall : ∀ y ∈ L, hammingDist r y = 1 := by
      intro y hy
      simpa [hammingDist_eq_card_symmDiff x, hanti, Finset.symmDiff_def] using
        (mem_agreementLayer x y 1).mp (hLsub hy)
    have hdeg := hDegree r hr
    rw [neighborCount, filter_eq_self.mpr hall] at hdeg
    omega
  have hAgreeTwo (r : Q5) (hr : r ∈ R) : (agreement x r).card = 2 := by
    have hsum := card_agreement_add_hammingDist x r
    rw [hdistThree r hr] at hsum
    omega
  refine ⟨hdistThree, ?_, ?_, ?_⟩
  · have hRsub : R ⊆ agreementLayer x 2 := fun r hr =>
      (mem_agreementLayer x r 2).mpr (hAgreeTwo r hr)
    calc
      R.card ≤ (agreementLayer x 2).card := card_le_card hRsub
      _ = 10 := by rw [card_agreementLayer]; decide
  · intro r hr
    have hfilter := filter_subset_filter (p := fun y => hammingDist r y = 1) hLsub
    exact (card_le_card hfilter).trans_eq (neighborCount_agreementLayer_one (hAgreeTwo r hr))
  · intro hcard r hr
    have hfull : L = agreementLayer x 1 := eq_of_subset_of_card_le hLsub (by
      rw [card_agreementLayer, hcard]
      decide)
    rw [hfull, neighborCount_agreementLayer_one (hAgreeTwo r hr)]

end Q9MixedOppositeBank
