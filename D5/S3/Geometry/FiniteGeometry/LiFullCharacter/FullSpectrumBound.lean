/- GID: D5/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A full codimension-r spectrum forces n − r + 1 < 2^(k − r + 1). -/

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.BooleanAlgebra

/-! The necessity direction of Li–Li–Luo, arXiv:2610.42006v1, Problem 5.1. -/

/- admission_basis: open-problem-resolution (#36788)
   proof_shape:
     exists_rank_descent: content
     mass_bot: bind-only (consumed by full_spectrum_bound)
     mass_mono: bind-only (consumed by full_spectrum_bound)
     mass_pos_of_supported: bind-only (consumed by full_spectrum_bound)
     supported_of_max_mass: content
     full_spectrum_bound: content
   The full spectrum supplies the maximum-mass starting flat and the comparison
   flats. Rank descent preserves supportedness and controls the deficit. -/

set_option autoImplicit false

namespace D5.S3.Geometry.FiniteGeometry.LiFullCharacter.FullSpectrumBound

open Module Submodule

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The mass of a subspace counts indices of the family whose vectors it contains. -/
noncomputable def mass [Fintype ι] (v : ι → E) (W : Submodule K E) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => v i ∈ W).card

/-- A subspace is supported if its occurrences span it. -/
def Supported (v : ι → E) (W : Submodule K E) : Prop :=
  span K (v '' {i | v i ∈ W}) = W

private theorem finite_dimensional_of_spanning [Finite ι] (v : ι → E)
    (hspan : span K (Set.range v) = ⊤) : FiniteDimensional K E := by
  have hfinite : FiniteDimensional K (span K (Set.range v)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range v)
  rw [hspan] at hfinite
  exact Module.Finite.equiv Submodule.topEquiv

/-- A supported positive-rank subspace descends by one rank and its new deficit
is at most twice its previous deficit plus two. The deficit is measured against
the size of the family minus the codimension of `F`. -/
private theorem exists_rank_descent [Fintype ι] (v : ι → E)
    (hv : span K (Set.range v) = ⊤) (V F : Submodule K E)
    (hV : Supported v V) (hpos : 0 < finrank K V)
    (hF : mass v F = mass v V - 1) :
    ∃ V' : Submodule K E, V' ≤ V ∧ Supported v V' ∧
      finrank K V' + 1 = finrank K V ∧
      2 * mass v V ≤ (Fintype.card ι - (finrank K E - finrank K F)) + 2 + mass v V' ∧
      (Fintype.card ι - (finrank K E - finrank K F)) - mass v V' ≤
        2 * ((Fintype.card ι - (finrank K E - finrank K F)) - mass v V) + 2 := by
  classical
  let : FiniteDimensional K E := finite_dimensional_of_spanning v hv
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

variable [Fintype ι]

private theorem mass_bot (v : ι → E) (hnonzero : ∀ i, v i ≠ 0) :
    mass v (⊥ : Submodule K E) = 0 := by
  classical
  unfold mass
  exact Finset.card_filter_eq_zero_iff.mpr fun i _ hi =>
    hnonzero i (by simpa using hi)

private theorem mass_mono (v : ι → E) {V W : Submodule K E} (hle : V ≤ W) :
    mass v V ≤ mass v W := by
  classical
  unfold mass
  exact Finset.card_le_card <| Finset.monotone_filter_right _ fun _ _ hi => hle hi

private theorem mass_pos_of_supported (v : ι → E) {V : Submodule K E}
    (hV : Supported v V) (hrank : 0 < finrank K V) : 0 < mass v V := by
  classical
  by_contra! h
  have hzero : mass v V = 0 := Nat.eq_zero_of_le_zero h
  have hempty : {i | v i ∈ V} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact Finset.card_filter_eq_zero_iff.mp hzero i (Finset.mem_univ i) hi
  have hbot : V = ⊥ := by simpa [Supported, hempty] using hV.symm
  rw [hbot, finrank_bot] at hrank
  exact Nat.lt_irrefl _ hrank

private theorem supported_of_max_mass [FiniteDimensional K E] (v : ι → E)
    (hspan : span K (Set.range v) = ⊤)
    (r : ℕ) (hr : r ≤ finrank K E) {W : Submodule K E}
    (hrank : finrank K W = finrank K E - r) (hmass : mass v W = Fintype.card ι - r) :
    Supported v W := by
  classical
  let H := span K (v '' {i | v i ∈ W})
  let outside : Finset ι := (Finset.univ.filter fun i => v i ∈ W)ᶜ
  let w : (i : outside) → E := fun i => v i
  let U := span K (Set.range w)
  have hHW : H ≤ W := span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact hi)
  have hsup : H ⊔ U = ⊤ := by
    rw [eq_top_iff, ← hspan, span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : v i ∈ W
    · exact (show H ≤ H ⊔ U from le_sup_left) (subset_span ⟨i, hi, rfl⟩)
    · exact (show U ≤ H ⊔ U from le_sup_right)
        (subset_span ⟨⟨i, by simp [outside, hi]⟩, rfl⟩)
  have hn : finrank K E ≤ Fintype.card ι := by
    have hcard := finrank_range_le_card (R := K) v
    change finrank K (span K (Set.range v)) ≤ Fintype.card ι at hcard
    rwa [hspan, finrank_top] at hcard
  have houtside : outside.card = r := by
    rw [show outside.card = Fintype.card ι - mass v W from Finset.card_compl _]
    rw [hmass, Nat.sub_sub_self (hr.trans hn)]
  have hUrank : finrank K U ≤ r := by
    have hcard := finrank_range_le_card (R := K) w
    change finrank K U ≤ Fintype.card outside at hcard
    simpa only [Fintype.card_coe, houtside] using hcard
  have hdim := H.finrank_sup_add_finrank_inf_eq U
  rw [hsup, finrank_top] at hdim
  have hWHrank : finrank K W ≤ finrank K H := by omega
  exact Submodule.eq_of_le_of_finrank_le hHW hWHrank

/-- A spanning projective system of `n` occurrences and rank `k` with a full
codimension-`r` character spectrum satisfies `n - r + 1 < 2 ^ (k - r + 1)`.

The zero-mass flat ensures that each vector is nonzero. Parallel vectors at
distinct indices are counted separately. The mass of a flat is the total
multiplicity inside it. The complementary characters `r, …, n` correspond to
the masses `0, …, n - r`. -/
theorem full_spectrum_bound (v : ι → E)
    (hspan : span K (Set.range v) = ⊤) (r : ℕ) (hr : r ≤ finrank K E)
    (hfull : ∀ m ≤ Fintype.card ι - r, ∃ W : Submodule K E,
      finrank K W = finrank K E - r ∧ mass v W = m) :
    Fintype.card ι - r + 1 < 2 ^ (finrank K E - r + 1) := by
  let : FiniteDimensional K E := finite_dimensional_of_spanning v hspan
  obtain ⟨W₀, _, hzero⟩ := hfull 0 (Nat.zero_le _)
  have hnonzero : ∀ i, v i ≠ 0 := by
    intro i hi
    classical
    unfold mass at hzero
    exact Finset.card_filter_eq_zero_iff.mp hzero i (Finset.mem_univ i) (hi ▸ W₀.zero_mem)
  let N := Fintype.card ι - r
  let d := finrank K E - r
  obtain ⟨W, hdim, hmass⟩ := hfull N le_rfl
  have hW := supported_of_max_mass v hspan r hr hdim hmass
  have deficit_bound (e : ℕ) (V : Submodule K E) (hle : V ≤ W)
      (hV : Supported v V) (hrank : finrank K V = e) :
      N + 2 ≤ 2 ^ e * (N - mass v V + 2) := by
    induction e generalizing V with
    | zero =>
        have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hrank
        simp [hbot, mass_bot v hnonzero]
    | succ e ih =>
        have hpos : 0 < finrank K V := by omega
        have hmpos := mass_pos_of_supported v hV hpos
        have hmle := (mass_mono v hle).trans_eq hmass
        obtain ⟨U, hUdim, hUmass⟩ := hfull (mass v V - 1) (by omega)
        have hcodim : finrank K E - finrank K U = r := by
          rw [hUdim, Nat.sub_sub_self hr]
        obtain ⟨V', hV'le, hV', hV'dim, _, hdeficit⟩ :=
          exists_rank_descent v hspan V U hV hpos hUmass
        rw [hcodim] at hdeficit
        change N - mass v V' ≤ 2 * (N - mass v V) + 2 at hdeficit
        calc
          N + 2 ≤ 2 ^ e * (N - mass v V' + 2) :=
            ih V' (hV'le.trans hle) hV' (by omega)
          _ ≤ 2 ^ e * (2 * (N - mass v V + 2)) :=
            Nat.mul_le_mul_left _ (by omega)
          _ = 2 ^ (e + 1) * (N - mass v V + 2) := by rw [pow_succ, Nat.mul_assoc]
  have hbound := deficit_bound d W le_rfl hW hdim
  rw [hmass, Nat.sub_self, Nat.zero_add, ← pow_succ] at hbound
  change N + 1 < 2 ^ (d + 1)
  omega

end D5.S3.Geometry.FiniteGeometry.LiFullCharacter.FullSpectrumBound
