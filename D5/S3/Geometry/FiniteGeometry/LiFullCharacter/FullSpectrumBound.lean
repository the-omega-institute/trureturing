/- GID: D5/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A full codimension-r spectrum forces n − r + 1 < 2^(k − r + 1). -/

import D5.S3.Geometry.FiniteGeometry.LiFullCharacter.RankDescent

/- proof_shape: fullSpectrumBound: content
   admission_basis: open-problem-resolution (#36788)
   The full spectrum supplies a maximum-mass starting flat and each
   comparison flat for rank descent. Induction on the remaining rank
   bounds the total deficit at the zero subspace. -/

/-! The necessity direction of Li–Li–Luo, arXiv:2610.42006v1, Problem 5.1. -/

set_option autoImplicit false

namespace D5.S3.Geometry.FiniteGeometry.LiFullCharacter

open Module Submodule

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E] [Fintype ι]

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

variable [FiniteDimensional K E]

private theorem supported_of_max_mass (v : ι → E) (hspan : span K (Set.range v) = ⊤)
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

Each index gives a nonzero representative of one projective occurrence. Parallel
vectors at distinct indices are counted separately. The mass of a flat is the
total multiplicity inside it. The complementary characters `r, …, n`
correspond to the masses `0, …, n - r`. -/
theorem fullSpectrumBound (v : ι → E) (hnonzero : ∀ i, v i ≠ 0)
    (hspan : span K (Set.range v) = ⊤) (r : ℕ) (hr : r ≤ finrank K E)
    (hfull : ∀ m ≤ Fintype.card ι - r, ∃ W : Submodule K E,
      finrank K W = finrank K E - r ∧ mass v W = m) :
    Fintype.card ι - r + 1 < 2 ^ (finrank K E - r + 1) := by
  let N := Fintype.card ι - r
  let d := finrank K E - r
  obtain ⟨W, hdim, hmass⟩ := hfull N le_rfl
  have hW := supported_of_max_mass v hspan r hr hdim hmass
  have deficitBound (e : ℕ) (V : Submodule K E) (hle : V ≤ W)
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
          exists_rankDescent v hspan V U hV hpos hUmass
        rw [hcodim] at hdeficit
        change N - mass v V' ≤ 2 * (N - mass v V) + 2 at hdeficit
        calc
          N + 2 ≤ 2 ^ e * (N - mass v V' + 2) :=
            ih V' (hV'le.trans hle) hV' (by omega)
          _ ≤ 2 ^ e * (2 * (N - mass v V + 2)) :=
            Nat.mul_le_mul_left _ (by omega)
          _ = 2 ^ (e + 1) * (N - mass v V + 2) := by rw [pow_succ, Nat.mul_assoc]
  have hbound := deficitBound d W le_rfl hW hdim
  rw [hmass, Nat.sub_self, Nat.zero_add, ← pow_succ] at hbound
  change N + 1 < 2 ^ (d + 1)
  omega

end D5.S3.Geometry.FiniteGeometry.LiFullCharacter
