/- GID: D5/S3/Geometry/FiniteGeometry/LiFullCharacter/RankDescent
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/LiFullCharacter/RankDescent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One-step rank descent for masses of a spanning family of point occurrences. -/

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.BooleanAlgebra

/- proof_shape: exists_rankDescent: content
   admission_basis: escape-witness
   The rank of the sum constrains the mass of the intersection. Extending the
   span of the intersection occurrences then gives a supported subspace of
   rank one less with a controlled mass deficit. -/

namespace D5.S3.Geometry.FiniteGeometry.LiFullCharacter

open Module Submodule

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The mass of a subspace counts indices of the family whose vectors it contains. -/
noncomputable def mass [Fintype ι] (v : ι → E) (W : Submodule K E) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => v i ∈ W).card

/-- A subspace is supported if its occurrences span it. -/
def Supported (v : ι → E) (W : Submodule K E) : Prop :=
  span K (v '' {i | v i ∈ W}) = W

/-- A supported positive-rank subspace descends by one rank while its deficit
relative to the ambient cardinality minus the codimension of `F` grows by at
most twice its previous value plus two. -/
theorem exists_rankDescent [FiniteDimensional K E] [Fintype ι] (v : ι → E)
    (hv : span K (Set.range v) = ⊤) (V F : Submodule K E)
    (hV : Supported v V) (hpos : 0 < finrank K V)
    (hF : mass v F = mass v V - 1) :
    ∃ V' : Submodule K E, V' ≤ V ∧ Supported v V' ∧
      finrank K V' + 1 = finrank K V ∧
      2 * mass v V ≤ (Fintype.card ι - (finrank K E - finrank K F)) + 2 + mass v V' ∧
      (Fintype.card ι - (finrank K E - finrank K F)) - mass v V' ≤
        2 * ((Fintype.card ι - (finrank K E - finrank K F)) - mass v V) + 2 := by
  classical
  let I (W : Submodule K E) : Finset ι := Finset.univ.filter fun i => v i ∈ W
  have mem_I (W : Submodule K E) (i : ι) : i ∈ I W ↔ v i ∈ W := by simp [I]
  have mass_eq (W : Submodule K E) : mass v W = (I W).card := rfl
  have I_mono {U W : Submodule K E} (h : U ≤ W) : I U ⊆ I W := by
    intro i hi
    exact (mem_I W i).2 (h ((mem_I U i).1 hi))
  have hmass_pos : 0 < mass v V := by
    rw [mass_eq, Finset.card_pos]
    by_contra hn
    have hempty : {i | v i ∈ V} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro i hi
      exact hn ⟨i, (mem_I V i).2 hi⟩
    have hbot : V = ⊥ := by simpa [hempty] using hV.symm
    rw [hbot, finrank_bot] at hpos
    omega
  have hinf_lt : V ⊓ F < V := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    have hle : V ≤ F := heq ▸ inf_le_right
    have hcount := Finset.card_le_card (I_mono hle)
    rw [← mass_eq, ← mass_eq] at hcount
    omega
  -- In the quotient by `V ⊔ F`, the occurrences outside that sum still span.
  let S : Submodule K E := V ⊔ F
  let outside : Finset ι := (I S)ᶜ
  let w : (i : outside) → E ⧸ S := fun i => S.mkQ (v i)
  have hquot : span K (Set.range w) = ⊤ := by
    have hall : span K (Set.range (S.mkQ ∘ v)) = ⊤ := by
      rw [Set.range_comp, span_image, hv, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr S.mkQ_surjective
    rw [eq_top_iff, ← hall, span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : v i ∈ S
    · rw [Function.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero S).2 hi]
      exact zero_mem _
    · exact subset_span ⟨⟨i, by simp [outside, mem_I, hi]⟩, rfl⟩
  have hcodim := finrank_range_le_card (R := K) w
  change finrank K (span K (Set.range w)) ≤ Fintype.card outside at hcodim
  rw [hquot, finrank_top, Fintype.card_coe, Finset.card_compl, ← mass_eq] at hcodim
  have hScard : mass v S ≤ Fintype.card ι := by
    rw [mass_eq]
    exact Finset.card_le_univ _
  have houtside := S.finrank_quotient_add_finrank
  have hunion : I V ∪ I F ⊆ I S := Finset.union_subset (I_mono le_sup_left) (I_mono le_sup_right)
  have hinter : I V ∩ I F = I (V ⊓ F) := by
    ext i
    simp [mem_I]
  have hcount := Finset.card_union_add_card_inter (I V) (I F)
  rw [hinter, ← mass_eq, ← mass_eq, ← mass_eq] at hcount
  have hunion_count := Finset.card_le_card hunion
  rw [← mass_eq] at hunion_count
  have hdim := V.finrank_sup_add_finrank_inf_eq F
  change finrank K S + finrank K ↥(V ⊓ F) = _ at hdim
  have hFdim : finrank K F ≤ finrank K E := by
    rw [← finrank_top (R := K) (M := E)]
    exact Submodule.finrank_mono le_top
  -- The actual occurrence span preserves the whole intersection mass.
  let H := span K (v '' {i | v i ∈ V ⊓ F})
  have hHle : H ≤ V ⊓ F := by
    exact span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact hi)
  have hHocc : I H = I (V ⊓ F) := by
    refine Finset.Subset.antisymm (I_mono hHle) ?_
    intro i hi
    exact (mem_I H i).2 (subset_span ⟨i, (mem_I (V ⊓ F) i).1 hi, rfl⟩)
  have hHsupport : Supported v H := by
    change span K (v '' {i | v i ∈ H}) = H
    congr 2
    ext i
    exact (mem_I H i).symm.trans (hHocc ▸ mem_I (V ⊓ F) i)
  have hHmass : mass v H = mass v (V ⊓ F) := by simp only [mass_eq, hHocc]
  have hHrank := Submodule.finrank_mono hHle
  have hinf_rank := Submodule.finrank_lt_finrank_of_lt hinf_lt
  -- Each rank increase selects an occurrence in `V` outside the current span.
  have extend (t : ℕ) (hlo : finrank K H ≤ t) (hhi : t ≤ finrank K V) :
      ∃ U : Submodule K E, U ≤ V ∧ Supported v U ∧ finrank K U = t ∧
        mass v H + t ≤ mass v U + finrank K H := by
    induction t, hlo using Nat.le_induction with
    | base => exact ⟨H, hHle.trans inf_le_left, hHsupport, rfl, le_rfl⟩
    | succ t _ ih =>
      obtain ⟨U, hUV, hUsupport, hUrank, hUmass⟩ := ih (by omega)
      have hnot : ¬ V ≤ U := by
        intro hle
        have := Submodule.finrank_mono hle
        omega
      have hex : ∃ i, v i ∈ V ∧ v i ∉ U := by
        by_contra! h
        apply hnot
        rw [← hV]
        exact span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact h i hi)
      obtain ⟨i, hiV, hiU⟩ := hex
      let W := U ⊔ K ∙ v i
      have hiW : v i ∈ W := (span_singleton_le_iff_mem (v i) W).1 le_sup_right
      have hUW : U ≤ W := le_sup_left
      refine ⟨W, sup_le hUV ((span_singleton_le_iff_mem (v i) V).2 hiV), ?_, ?_, ?_⟩
      · change span K (v '' {i | v i ∈ W}) = W
        apply le_antisymm (span_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact hj))
        apply sup_le
        · calc
            U = span K (v '' {j | v j ∈ U}) := hUsupport.symm
            _ ≤ _ := span_mono (Set.image_mono (fun _ hj => hUW hj))
        · exact (span_singleton_le_iff_mem (v i) _).2 (subset_span ⟨i, hiW, rfl⟩)
      · rw [Submodule.finrank_sup_span_singleton hiU, hUrank]
      · have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.mpr
          ⟨I_mono hUW, fun heq => hiU ((mem_I U i).1 (heq.symm ▸ (mem_I W i).2 hiW))⟩)
        rw [← mass_eq, ← mass_eq] at hlt
        omega
  obtain ⟨V', hV'le, hV'support, hV'rank, hV'mass⟩ :=
    extend (finrank K V - 1) (by omega) (Nat.sub_le _ _)
  let N := Fintype.card ι - (finrank K E - finrank K F)
  have hmass' : 2 * mass v V ≤ N + 2 + mass v V' := by
    dsimp [N]
    omega
  exact ⟨V', hV'le, hV'support, by omega, hmass', by omega⟩

end D5.S3.Geometry.FiniteGeometry.LiFullCharacter
