/- GID: D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate, D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount, D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward]
   utility: none
   digest: The arbitrary-component additive triple spectrum is given by feasible template partitions and bounded weighted sums. -/

import D5.S3.Combinatorics.AdditiveTripleSpectrum.FlatTemplate
import D5.S3.Combinatorics.AdditiveTripleSpectrum.CollisionCount
import D5.S3.Combinatorics.AdditiveTripleSpectrum.WeightPushforward

/-!
# The additive triple spectrum of disjoint affine flats

This is the bounded-sum form of Johnson–Ravi, *The additive triple spectrum in
F₃ⁿ*, Problem 7.6. A block is a single available shift and carries the sum
of its template difference weights. The remaining shifts have weight zero.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.AdditiveTripleSpectrum

noncomputable section

private theorem exists_card_sum_iff_embedded (ι H : Type*) [Fintype ι] [Fintype H]
    (root : ι ↪ H) (w : H → ℕ) (m : ι → ℕ)
    (hm : ∀ i, w (root i) = m i) (hzero : ∀ a, a ∉ Set.range root → w a = 0)
    (s z : ℕ) :
    (∃ A : Finset H, A.card = s ∧ (∑ a ∈ A, w a) = z) ↔
      ∃ J : Finset ι, ∃ q ≤ Fintype.card H - Fintype.card ι,
        J.card + q = s ∧ (∑ C ∈ J, m C) = z := by
  classical
  let P : Finset H := Finset.univ.map root
  have hmem (a : H) : a ∈ P ↔ a ∈ Set.range root := by simp [P]
  have htotal : (Finset.univ \ P).card = Fintype.card H - Fintype.card ι := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P)]
    simp [P]
  have hweights (J : Finset ι) : ∑ a ∈ J.map root, w a = ∑ i ∈ J, m i := by
    simp only [Finset.sum_map, hm]
  have hzeros (Q : Finset H) (hQ : Q ⊆ Finset.univ \ P) : (∑ a ∈ Q, w a) = 0 :=
    Finset.sum_eq_zero fun a ha => hzero a fun hr =>
      (Finset.mem_sdiff.mp (hQ ha)).2 ((hmem a).2 hr)
  constructor
  · rintro ⟨A, hAs, hAz⟩
    let J : Finset ι := Finset.univ.filter fun i => root i ∈ A
    have hJ : J.map root = A ∩ P := by
      ext a
      simp only [J, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, hmem, Set.mem_range]
      exact ⟨fun ⟨i, hi, hEq⟩ => ⟨hEq ▸ hi, i, hEq⟩,
        fun ⟨ha, i, hEq⟩ => ⟨i, hEq ▸ ha, hEq⟩⟩
    have hrest : A \ P ⊆ Finset.univ \ P :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ A) (Finset.Subset.refl P)
    refine ⟨J, (A \ P).card, ?_, ?_, ?_⟩
    · rw [← htotal]
      exact Finset.card_le_card hrest
    · rw [← Finset.card_map (f := root), hJ, Finset.card_inter_add_card_sdiff, hAs]
    · rw [← hweights, hJ]
      rw [← Finset.sum_inter_add_sum_sdiff A P w, hzeros _ hrest, add_zero] at hAz
      exact hAz
  · rintro ⟨J, q, hq, hJs, hJz⟩
    rw [← htotal] at hq
    obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq hq
    have hJP : J.map root ⊆ P := Finset.map_subset_map.mpr (Finset.subset_univ J)
    have hd : Disjoint (J.map root) Q := Finset.disjoint_sdiff.mono hJP hQ
    refine ⟨J.map root ∪ Q, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd, Finset.card_map, hQc, hJs]
    · rw [Finset.sum_union hd, hzeros _ hQ, add_zero, hweights, hJz]

variable {ℓ n : ℕ}

/-- The point finset of the fixed coordinate template for the dimension list. -/
def flatTemplateFinset (d : Fin ℓ → ℕ) : Finset (FlatTemplateSpace d) := by
  classical
  exact Finset.univ.filter (fun x => x ∈ flatTemplate d)

private theorem coe_flatTemplateFinset (d : Fin ℓ → ℕ) :
    (↑(flatTemplateFinset d) : Set (FlatTemplateSpace d)) = flatTemplate d := by
  classical
  ext x
  simp [flatTemplateFinset]

private theorem card_flatTemplateFinset (d : Fin ℓ → ℕ) :
    (flatTemplateFinset d).card = ∑ i, 3 ^ d i := by
  rw [← Set.ncard_coe_finset, coe_flatTemplateFinset, ncard_flatTemplate]

/-- The fixed finite difference set indexed by its elements. -/
abbrev TemplateDifference (d : Fin ℓ → ℕ) :=
  {x // x ∈ differenceSupport (flatTemplateFinset d)}

/-- The zero difference is present and its partition block is a singleton. -/
def HasSingletonZero {d : Fin ℓ → ℕ} (π : Setoid (TemplateDifference d)) : Prop :=
  ∃ zero : TemplateDifference d, zero.val = 0 ∧
    ∀ x : TemplateDifference d, π.r zero x → x = zero

/-- The weight of a block is the sum of the weights of its template differences. -/
def blockWeight {d : Fin ℓ → ℕ} (π : Setoid (TemplateDifference d)) (C : Quotient π) : ℕ := by
  classical
  exact ∑ x ∈ (differenceSupport (flatTemplateFinset d)).attach with Quotient.mk π x = C,
    differenceWeight (flatTemplateFinset d) x.val

/-- An integer test using only the template partition, the rank formula and its block weights. -/
def PartitionRealizes {d : Fin ℓ → ℕ} (n s z : ℕ)
    (π : Setoid (TemplateDifference d)) : Prop :=
  HasSingletonZero π ∧
  0 < patternRankCount n (fun x : TemplateDifference d => x.val) π ∧
  ∃ J : Finset (Quotient π), ∃ q ≤ 3 ^ n - Nat.card (Quotient π),
    J.card + q = s ∧ (∑ C ∈ J, blockWeight π C) = z

private theorem singletonZero_iff_injOn {d : Fin ℓ → ℕ}
    (hT : (flatTemplateFinset d).Nonempty)
    (φ : FlatTemplateSpace d →ₗ[ZMod 3] (Fin n → ZMod 3))
    (π : Setoid (TemplateDifference d))
    (hpattern : EqualityPattern (fun x : TemplateDifference d => x.val) π φ) :
    HasSingletonZero π ↔
      Set.InjOn φ (↑(flatTemplateFinset d) : Set (FlatTemplateSpace d)) := by
  rw [show Set.InjOn φ (↑(flatTemplateFinset d) : Set (FlatTemplateSpace d)) ↔ _ from
    injOn_iff_no_nonzero_difference_sent_to_zero _ φ.toAddMonoidHom]
  constructor
  · rintro ⟨zero, hz, hπ⟩ x hx hφ
    change φ x = 0 at hφ
    have heq : φ zero.val = φ x := by
      simpa only [hz, map_zero] using hφ.symm
    exact (congrArg Subtype.val (hπ ⟨x, hx⟩ ((hpattern zero ⟨x, hx⟩).mp heq))).trans hz
  · intro hinj
    let zero : TemplateDifference d := ⟨0, zero_mem_differenceSupport hT⟩
    refine ⟨zero, rfl, fun x hx => Subtype.ext ?_⟩
    exact hinj x.val x.prop (by simpa [zero] using ((hpattern zero x).mpr hx).symm)

private theorem selections_iff {d : Fin ℓ → ℕ}
    (φ : FlatTemplateSpace d →ₗ[ZMod 3] (Fin n → ZMod 3))
    (hφ : Set.InjOn φ (↑(flatTemplateFinset d) : Set (FlatTemplateSpace d)))
    (π : Setoid (TemplateDifference d))
    (hpattern : EqualityPattern (fun x : TemplateDifference d => x.val) π φ)
    (s z : ℕ) :
    (∃ A : Finset (Fin n → ZMod 3), A.card = s ∧
      tripleCount A ((flatTemplateFinset d).image φ) = z) ↔
    ∃ J : Finset (Quotient π), ∃ q ≤ 3 ^ n - Nat.card (Quotient π),
      J.card + q = s ∧ (∑ C ∈ J, blockWeight π C) = z := by
  classical
  let _ : Fintype (Quotient π) := Fintype.ofFinite _
  let T := flatTemplateFinset d
  let D := differenceSupport T
  let label : TemplateDifference d → Quotient π := Quotient.mk π
  let rootFn : Quotient π → Fin n → ZMod 3 :=
    Quotient.lift (fun x : TemplateDifference d => φ x.val) (fun x y h => (hpattern x y).2 h)
  let root : Quotient π ↪ (Fin n → ZMod 3) :=
    ⟨rootFn, fun C C' => Quotient.inductionOn₂ C C'
      (fun x y h => Quotient.sound ((hpattern x y).1 h))⟩
  have hweight (C : Quotient π) :
      differenceWeight (T.image φ) (root C) = blockWeight π C := by
    refine (differenceWeight_image_eq_sum T φ.toAddMonoidHom hφ (root C)).trans ?_
    change (∑ x ∈ D with φ x = root C, differenceWeight T x) = blockWeight π C
    have hfilter :
        (D.attach.filter (fun x => label x = C)).map (Function.Embedding.subtype _) =
          D.filter (fun x => φ x = root C) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, congrArg root hy⟩
      · rintro ⟨hx, heq⟩
        exact ⟨⟨x, hx⟩, root.injective heq, rfl⟩
    rw [← hfilter, Finset.sum_map]
    rfl
  have hzero (a : Fin n → ZMod 3) (ha : a ∉ Set.range root) :
      differenceWeight (T.image φ) a = 0 := by
    apply differenceWeight_image_eq_zero T φ.toAddMonoidHom hφ
    intro hm
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hm
    exact ha ⟨label ⟨x, hx⟩, heq⟩
  simp only [tripleCount_eq_sum_differenceWeight]
  simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.card_eq_fintype_card] using
    (exists_card_sum_iff_embedded (Quotient π) (Fin n → ZMod 3) root
      (differenceWeight (T.image φ)) (blockWeight π) hweight hzero s z)

private theorem cardinality_and_counts_of_translated_image {d : Fin ℓ → ℕ}
    (B : Finset (Fin n → ZMod 3)) (b : Fin n → ZMod 3)
    (φ : FlatTemplateSpace d →ₗ[ZMod 3] (Fin n → ZMod 3))
    (hφ : Set.InjOn φ (flatTemplate d))
    (hB : (↑B : Set (Fin n → ZMod 3)) = (fun x => b + x) '' (φ '' flatTemplate d)) :
    B.card = (∑ i, 3 ^ d i) ∧
      ∀ A : Finset (Fin n → ZMod 3),
        tripleCount A B = tripleCount A ((flatTemplateFinset d).image φ) := by
  classical
  have hB' : B = ((flatTemplateFinset d).image φ).image (fun x => b + x) := by
    apply Finset.coe_inj.mp
    simpa only [Finset.coe_image, coe_flatTemplateFinset] using hB
  have hinj : Set.InjOn φ (↑(flatTemplateFinset d) : Set (FlatTemplateSpace d)) := by
    rwa [coe_flatTemplateFinset]
  rw [hB']
  constructor
  · rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h),
      Finset.card_image_of_injOn hinj, card_flatTemplateFinset]
  · intro A
    simp only [tripleCount_eq_sum_differenceWeight, differenceWeight_translate]

/-- Johnson–Ravi Problem 7.6 for arbitrary component bound `k`. A count is
attainable precisely when some dimension list of total order `t` has a
partition passing the rank test and admitting a selection of exactly `s`
shifts of total weight `z`. -/
theorem exists_tripleCount_iff_partitionRealizes (n s t k z : ℕ) (ht : 0 < t) :
    (∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
      (∃ (ℓ : ℕ) (_ : ℓ ≤ k) (d : Fin ℓ → ℕ), HasFlatDecomposition (n := n) d ↑B) ∧
      tripleCount A B = z) ↔
    ∃ (ℓ : ℕ) (_ : 0 < ℓ) (_ : ℓ ≤ k) (d : Fin ℓ → ℕ),
      (∀ i, d i ≤ n) ∧ (∑ i, 3 ^ d i) = t ∧
      ∃ π : Setoid (TemplateDifference d), PartitionRealizes n s z π := by
  classical
  constructor
  · rintro ⟨A, B, hA, hB, ⟨ℓ, hℓk, d, hdec⟩, hz⟩
    have hd : ∀ i, d i ≤ n := by
      obtain ⟨_, U, hrank, _, _⟩ := hdec
      intro i
      simpa only [hrank i, Module.finrank_pi, Fintype.card_fin] using (U i).finrank_le
    obtain ⟨b, φ, hφ, hImage⟩ := (hasFlatDecomposition_iff (n := n) d ↑B).mp hdec
    obtain ⟨hcard, hcount⟩ := cardinality_and_counts_of_translated_image B b φ hφ hImage
    have hsum : (∑ i, 3 ^ d i) = t := hcard.symm.trans hB
    have hℓ : 0 < ℓ := by
      by_contra! h
      have heq : ℓ = 0 := Nat.eq_zero_of_le_zero h
      subst ℓ
      simp [← hsum] at ht
    have hT : (flatTemplateFinset d).Nonempty :=
      Finset.card_pos.mp (by simpa only [card_flatTemplateFinset, hsum] using ht)
    have hφ' : Set.InjOn φ (↑(flatTemplateFinset d) : Set (FlatTemplateSpace d)) := by
      rwa [coe_flatTemplateFinset]
    let π : Setoid (TemplateDifference d) := Setoid.ker (fun x : TemplateDifference d => φ x.val)
    have hπ : EqualityPattern (fun x : TemplateDifference d => x.val) π φ := fun _ _ => Iff.rfl
    refine ⟨ℓ, hℓ, hℓk, d, hd, hsum, π, (singletonZero_iff_injOn hT φ π hπ).mpr hφ', ?_, ?_⟩
    · exact (patternRankCount_pos_iff _ _ _).mpr ⟨φ, hπ⟩
    · exact (selections_iff φ hφ' π hπ s z).mp ⟨A, hA, (hcount A).symm.trans hz⟩
  · rintro ⟨ℓ, _, hℓk, d, _, hsum, π, hzero, hrank, hselect⟩
    obtain ⟨φ, hπ⟩ := (patternRankCount_pos_iff _ _ _).mp hrank
    have hT : (flatTemplateFinset d).Nonempty :=
      Finset.card_pos.mp (by simpa only [card_flatTemplateFinset, hsum] using ht)
    have hφ := (singletonZero_iff_injOn hT φ π hπ).mp hzero
    obtain ⟨A, hA, hz⟩ := (selections_iff φ hφ π hπ s z).mpr hselect
    let B := (flatTemplateFinset d).image φ
    have hB : B.card = t := by
      rw [Finset.card_image_of_injOn hφ, card_flatTemplateFinset, hsum]
    have hφ' : Set.InjOn φ (flatTemplate d) := by
      simpa only [coe_flatTemplateFinset] using hφ
    have hdec : HasFlatDecomposition (n := n) d ↑B := by
      apply (hasFlatDecomposition_iff (n := n) d ↑B).mpr
      refine ⟨0, φ, hφ', ?_⟩
      simp [B, Finset.coe_image, coe_flatTemplateFinset]
    exact ⟨A, B, hA, hB, ⟨ℓ, hℓk, d, hdec⟩, hz⟩

end

end D5.S3.Combinatorics.AdditiveTripleSpectrum
