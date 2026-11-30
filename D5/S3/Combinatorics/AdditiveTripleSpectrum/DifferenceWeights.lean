/- GID: D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset, mathlib/module/Mathlib.Algebra.MonoidAlgebra.Defs]
   utility: none
   digest: Ordered additive triples are counted by difference weights, whose histogram determines the fixed-cardinality spectrum. -/

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Data.Finset.Prod

/-!
# Difference weights and the fixed-cardinality spectrum

For Johnson–Ravi, *The additive triple spectrum in F₃ⁿ*, Problem 7.6, the contribution
of a shift is its number of ordered difference representations. A finite set of
shifts can be grouped into bins on which the contribution is constant.
-/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.AdditiveTripleSpectrum

section AdditiveGroup

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- The number of ordered pairs in `B × B` with second point minus first point equal to `a`. -/
def differenceWeight (B : Finset G) (a : G) : ℕ :=
  ((B ×ˢ B).filter fun p => p.2 - p.1 = a).card

/-- The number of ordered triples in `A × B × B` satisfying `a + b = b'`. -/
def tripleCount (A B : Finset G) : ℕ :=
  ((A ×ˢ (B ×ˢ B)).filter fun p => p.1 + p.2.1 = p.2.2).card

/-- Partition the ordered triples by their first entry. -/
theorem tripleCount_eq_sum_differenceWeight (A B : Finset G) :
    tripleCount A B = ∑ a ∈ A, differenceWeight B a := by
  unfold tripleCount
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
    (fun _ hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hf :
      (((A ×ˢ (B ×ˢ B)).filter fun p => p.1 + p.2.1 = p.2.2).filter
        fun p => p.1 = a) =
        (A.filter fun x => x = a) ×ˢ ((B ×ˢ B).filter fun p => p.2 - p.1 = a) := by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hyz⟩, hsum⟩, rfl⟩
      exact ⟨⟨hx, rfl⟩, hyz, eq_sub_iff_add_eq.mpr hsum |>.symm⟩
    · rintro ⟨⟨hx, rfl⟩, hyz, hd⟩
      exact ⟨⟨⟨hx, hyz⟩, eq_sub_iff_add_eq.mp hd.symm⟩, rfl⟩
  rw [hf, Finset.card_product, Finset.filter_eq']
  simp [ha, differenceWeight]

end AdditiveGroup

section Histogram

variable {α ι : Type*} [DecidableEq ι]

/-- The number of elements of `U` with label `i`. -/
def fiberCard (U : Finset α) (label : α → ι) (i : ι) : ℕ :=
  (U.filter fun x => label x = i).card

/-- Selecting a subset of given size and total weight is equivalent to choosing a bounded
number of elements from each bin. Different bins may carry the same numerical weight. -/
theorem exists_subset_card_sum_iff_fiberCounts
    (U : Finset α) (I : Finset ι) (label : α → ι) (weight : ι → ℕ)
    (hI : ∀ a ∈ U, label a ∈ I) (s k : ℕ) :
    (∃ A ⊆ U, A.card = s ∧ (∑ a ∈ A, weight (label a)) = k) ↔
      ∃ c : ι → ℕ, (∀ i ∈ I, c i ≤ fiberCard U label i) ∧
        (∑ i ∈ I, c i) = s ∧ (∑ i ∈ I, c i * weight i) = k := by
  constructor
  · rintro ⟨A, hAU, hs, hk⟩
    have hA : ∀ a ∈ A, label a ∈ I := fun a ha => hI a (hAU ha)
    refine ⟨fiberCard A label, fun i _ => Finset.card_le_card (fun a ha => ?_), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hAU (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
    · rw [← hs]
      exact (Finset.card_eq_sum_card_fiberwise hA).symm
    · rw [← hk, ← Finset.sum_fiberwise_of_maps_to' hA weight]
      simp [fiberCard, Finset.sum_const]
  · rintro ⟨c, hc, hs, hk⟩
    classical
    have hchoose (i : ι) :
        ∃ F : Finset α, F ⊆ U.filter (fun a => label a = i) ∧ (i ∈ I → F.card = c i) := by
      by_cases hi : i ∈ I
      · obtain ⟨F, hF, hcard⟩ := Finset.exists_subset_card_eq (hc i hi)
        exact ⟨F, hF, fun _ => hcard⟩
      · exact ⟨∅, Finset.empty_subset _, fun hi' => (hi hi').elim⟩
    choose F hF hcard using hchoose
    have hlabel (i : ι) {a : α} (ha : a ∈ F i) : label a = i :=
      (Finset.mem_filter.mp (hF i ha)).2
    have hdisjoint : (I : Set ι).PairwiseDisjoint F := by
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun _ hi hj => hij ((hlabel i hi).symm.trans (hlabel j hj))
    refine ⟨I.biUnion F, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨i, _, hai⟩ := Finset.mem_biUnion.mp ha
      exact (Finset.mem_filter.mp (hF i hai)).1
    · rw [Finset.card_biUnion hdisjoint, ← hs]
      exact Finset.sum_congr rfl hcard
    · rw [Finset.sum_biUnion hdisjoint]
      calc
        _ = ∑ i ∈ I, c i * weight i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          calc
            _ = ∑ _a ∈ F i, weight i :=
              Finset.sum_congr rfl fun a ha => congrArg weight (hlabel i ha)
            _ = _ := by simp [hcard i hi, Finset.sum_const]
        _ = k := hk

end Histogram

/-- The attainable ordered triple counts for fixed `B` and fixed cardinality of `A` are
determined by the multiplicities of the difference weights, including weight zero. -/
theorem exists_tripleCount_iff_fiberCounts {G : Type*} [AddGroup G] [DecidableEq G]
    [Fintype G] (B : Finset G) (s k : ℕ) :
    let I := Finset.univ.image (differenceWeight B)
    (∃ A : Finset G, A.card = s ∧ tripleCount A B = k) ↔
      ∃ c : ℕ → ℕ, (∀ i ∈ I, c i ≤ fiberCard Finset.univ (differenceWeight B) i) ∧
        (∑ i ∈ I, c i) = s ∧ (∑ i ∈ I, c i * i) = k := by
  simpa only [tripleCount_eq_sum_differenceWeight, Finset.subset_univ, true_and, id_eq]
    using exists_subset_card_sum_iff_fiberCounts (Finset.univ : Finset G)
      (Finset.univ.image (differenceWeight B)) (differenceWeight B) id
      (fun _ ha => Finset.mem_image_of_mem _ ha) s k

section Coefficients

variable {α ι : Type*}

/-- The polynomial `∏ i, (1 + X Y^(weight i))^(capacity i)`. A pair indexes
the exponents of `X` and `Y`, in that order. -/
noncomputable def weightPolynomial (I : Finset ι) (weight capacity : ι → ℕ) :
    AddMonoidAlgebra ℕ (ℕ × ℕ) :=
  ∏ i ∈ I, (1 + AddMonoidAlgebra.single (1, weight i) 1) ^ capacity i

/-- Each coefficient counts the subsets with the prescribed size and total weight. -/
theorem weightPolynomial_coeff_eq_card [DecidableEq ι]
    (U : Finset α) (I : Finset ι) (label : α → ι) (weight : ι → ℕ)
    (hI : ∀ a ∈ U, label a ∈ I) (s k : ℕ) :
    (weightPolynomial I weight (fiberCard U label)).coeff (s, k) =
      (U.powerset.filter fun A => A.card = s ∧ (∑ a ∈ A, weight (label a)) = k).card := by
  have hprod : weightPolynomial I weight (fiberCard U label) =
      ∏ a ∈ U, (1 + AddMonoidAlgebra.single (1, weight (label a)) 1) := by
    unfold weightPolynomial
    simp_rw [fiberCard, ← Finset.prod_const]
    exact Finset.prod_fiberwise_of_maps_to' hI
      (fun i => 1 + AddMonoidAlgebra.single (1, weight i) 1)
  have hexponents (A : Finset α) :
      (∑ a ∈ A, (1, weight (label a))) = (A.card, ∑ a ∈ A, weight (label a)) := by
    refine Prod.ext ?_ ?_
    · change (AddMonoidHom.fst ℕ ℕ) (∑ a ∈ A, (1, weight (label a))) = A.card
      rw [map_sum]
      simp
    · exact map_sum (AddMonoidHom.snd ℕ ℕ) (fun a => (1, weight (label a))) A
  rw [hprod, Finset.prod_one_add]
  simp_rw [AddMonoidAlgebra.prod_single, hexponents, Finset.prod_const_one,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply,
    Prod.mk.injEq, ← Finset.card_filter]

/-- For arbitrary finite bins with specified capacities, positivity of the coefficient
is equivalent to the existence of bounded counts with the given size and total weight. -/
theorem weightPolynomial_coeff_pos_iff_fiberCounts
    (I : Finset ι) (weight capacity : ι → ℕ) (s k : ℕ) :
    0 < (weightPolynomial I weight capacity).coeff (s, k) ↔
      ∃ c : ι → ℕ, (∀ i ∈ I, c i ≤ capacity i) ∧
        (∑ i ∈ I, c i) = s ∧ (∑ i ∈ I, c i * weight i) = k := by
  classical
  let U := I.biUnion fun i => {i} ×ˢ Finset.range (capacity i)
  have hU (a : ι × ℕ) : a ∈ U ↔ a.1 ∈ I ∧ a.2 < capacity a.1 := by
    simp only [U, Finset.mem_biUnion, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, heq, hm⟩
      exact ⟨heq ▸ hi, heq ▸ hm⟩
    · rintro ⟨hi, hm⟩
      exact ⟨a.1, hi, rfl, hm⟩
  have hI : ∀ a ∈ U, a.1 ∈ I := fun a ha => ((hU a).mp ha).1
  have hcapacity (i : ι) (hi : i ∈ I) : fiberCard U Prod.fst i = capacity i := by
    have hf : (U.filter fun a => a.1 = i) = {i} ×ˢ Finset.range (capacity i) := by
      ext ⟨j, m⟩
      simp only [Finset.mem_filter, hU, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hm⟩, rfl⟩
        exact ⟨rfl, hm⟩
      · rintro ⟨rfl, hm⟩
        exact ⟨⟨hi, hm⟩, rfl⟩
    simp [fiberCard, hf]
  have hpoly : weightPolynomial I weight capacity =
      weightPolynomial I weight (fiberCard U Prod.fst) := by
    exact Finset.prod_congr rfl fun i hi => by rw [hcapacity i hi]
  rw [hpoly, weightPolynomial_coeff_eq_card U I Prod.fst weight hI s k]
  have hsubset : 0 <
      (U.powerset.filter fun A => A.card = s ∧ (∑ a ∈ A, weight a.1) = k).card ↔
      ∃ A ⊆ U, A.card = s ∧ (∑ a ∈ A, weight a.1) = k := by
    simp only [Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_powerset]
  rw [hsubset, exists_subset_card_sum_iff_fiberCounts U I Prod.fst weight hI s k]
  constructor
  · rintro ⟨c, hc, hs, hk⟩
    exact ⟨c, fun i hi => hcapacity i hi ▸ hc i hi, hs, hk⟩
  · rintro ⟨c, hc, hs, hk⟩
    exact ⟨c, fun i hi => (hcapacity i hi).symm ▸ hc i hi, hs, hk⟩

end Coefficients

end D5.S3.Combinatorics.AdditiveTripleSpectrum
