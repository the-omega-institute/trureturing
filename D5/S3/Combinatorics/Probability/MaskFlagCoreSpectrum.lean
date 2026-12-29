/- GID: D5/S3/Combinatorics/Probability/MaskFlagCoreSpectrum
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/MaskFlagCoreSpectrum
   mirror-E: none(waiver:finite-mask-flag-fibres)
   anchors: []
   utility: none
   digest: Exact residual-hypergraph fibres and private-coordinate shattering of the literal zero-mask observation. -/
import D5.S3.Combinatorics.Probability.NonSingletonMaskParity

namespace D5.S3.Combinatorics.Probability.MaskFlagCoreSpectrum
open NonSingletonMaskParity ParityBlockObservation PathParityFourierTransport
noncomputable section
set_option autoImplicit false
variable {I : Type*} [DecidableEq I]

/-- The positive masks and their union are interchangeable representations. -/
def positive (M : Finset (Finset I)) (Z : Finset I) : Finset (Finset I) :=
  M.filter fun F => F ⊆ Z

def core (M : Finset (Finset I)) (Z : Finset I) : Finset I :=
  (positive M Z).biUnion id

theorem core_subset (M : Finset (Finset I)) (Z : Finset I) :
    core M Z ⊆ Z := by
  intro i hi
  obtain ⟨F,hF,hiF⟩ := Finset.mem_biUnion.mp hi
  exact (Finset.mem_filter.mp hF).2 hiF

theorem positive_iff_core (M : Finset (Finset I)) (Z F : Finset I)
    (hF : F ∈ M) : F ⊆ Z ↔ F ⊆ core M Z := by
  constructor
  · intro h i hi
    exact Finset.mem_biUnion.mpr ⟨F,Finset.mem_filter.mpr ⟨hF,h⟩,hi⟩
  · intro h
    exact h.trans (core_subset M Z)

theorem flags_iff_core_eq (M : Finset (Finset I)) (Z W : Finset I) :
    SameFlags M Z W ↔ core M Z = core M W := by
  constructor
  · intro h
    have H : positive M Z = positive M W := by
      ext F
      simp only [positive,Finset.mem_filter]
      exact and_congr_right fun hF => h F hF
    simp only [core,H]
  · intro h F hF
    rw [positive_iff_core M Z F hF,positive_iff_core M W F hF,h]

theorem core_idempotent (M : Finset (Finset I)) (Z : Finset I) :
    core M (core M Z) = core M Z := by
  symm
  apply (flags_iff_core_eq M Z (core M Z)).mp
  intro F hF
  exact positive_iff_core M Z F hF

/-- The residual hyperedge of a negative mask is its part outside the core. -/
def residualIndependent (M : Finset (Finset I)) (U T : Finset I) : Prop :=
  ∀ F ∈ M, ¬ F ⊆ U → ¬ F \ U ⊆ T

theorem residual_flags_iff (M : Finset (Finset I)) (U T : Finset I) :
    SameFlags M U (U ∪ T) ↔ residualIndependent M U T := by
  constructor
  · intro h F hF hneg hsub
    apply hneg
    apply (h F hF).mpr
    intro i hi
    by_cases h : i ∈ U
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (hsub (Finset.mem_sdiff.mpr ⟨hi,h⟩))
  · intro h F hF
    constructor
    · exact fun hsub => hsub.trans Finset.subset_union_left
    · intro hsub
      by_contra hn
      apply h F hF hn
      intro i hi
      rcases Finset.mem_union.mp (hsub (Finset.mem_sdiff.mp hi).1) with hu | ht
      · exact ((Finset.mem_sdiff.mp hi).2 hu).elim
      · exact ht

theorem exact_residual_fibre (M : Finset (Finset I)) (U Z : Finset I)
    (hU : core M U = U) :
    core M Z = U ↔ U ⊆ Z ∧ residualIndependent M U (Z \ U) := by
  constructor
  · intro hZ
    have hs : U ⊆ Z := hZ ▸ core_subset M Z
    have h : SameFlags M U Z := (flags_iff_core_eq M U Z).mpr (hU.trans hZ.symm)
    have he : U ∪ (Z \ U) = Z := by ext i; simp; aesop
    have h' : SameFlags M U (U ∪ (Z \ U)) := by rw [he]; exact h
    exact ⟨hs,(residual_flags_iff M U _).mp h'⟩
  · rintro ⟨hs,hr⟩
    have he : U ∪ (Z \ U) = Z := by
      ext i
      simp only [Finset.mem_union,Finset.mem_sdiff]
      constructor
      · rintro (hi | ⟨hi,_⟩)
        · exact hs hi
        · exact hi
      · intro hi
        by_cases hu : i ∈ U
        · exact Or.inl hu
        · exact Or.inr ⟨hi,hu⟩
    have h := (residual_flags_iff M U _).mpr hr
    rw [he] at h
    exact ((flags_iff_core_eq M U Z).mp h).symm.trans hU

/-- A mask's private coordinates belong to none of the other masks. -/
def privateCoords (M : Finset (Finset I)) (F : Finset I) : Finset I :=
  F \ (M.erase F).biUnion id

def realizes (M S : Finset (Finset I)) (Z : Finset I) : Prop :=
  positive M Z = S

theorem private_mem_iff (M : Finset (Finset I)) (F : Finset I) (i : I) :
    i ∈ privateCoords M F ↔ i ∈ F ∧ ∀ G ∈ M, G ≠ F → i ∉ G := by
  simp only [privateCoords,Finset.mem_sdiff,Finset.mem_biUnion,Finset.mem_erase,id_eq]
  aesop

theorem realizes_requires_private (M : Finset (Finset I)) (F : Finset I)
    (hF : F ∈ M) (Z : Finset I) (hZ : realizes M (M.erase F) Z) :
    (privateCoords M F).Nonempty := by
  have hn : ¬ F ⊆ Z := by
    intro h
    have hmem : F ∈ positive M Z := Finset.mem_filter.mpr ⟨hF,h⟩
    rw [realizes] at hZ
    rw [hZ] at hmem
    exact Finset.notMem_erase _ _ hmem
  obtain ⟨i,hi,hnZ⟩ := Finset.not_subset.mp hn
  refine ⟨i,(private_mem_iff M F i).mpr ⟨hi,?_⟩⟩
  intro G hG hne hiG
  apply hnZ
  have hm : G ∈ M.erase F := Finset.mem_erase.mpr ⟨hne,hG⟩
  rw [←hZ] at hm
  exact (Finset.mem_filter.mp hm).2 hiG

theorem private_witness_union_realizes (M S : Finset (Finset I))
    (hS : S ⊆ M) (hP : ∀ F ∈ M, (privateCoords M F).Nonempty) :
    realizes M S (S.biUnion id) := by
  ext F
  simp only [positive,Finset.mem_filter]
  constructor
  · rintro ⟨hF,hsub⟩
    by_contra hn
    obtain ⟨i,hi⟩ := hP F hF
    have hip := (private_mem_iff M F i).mp hi
    obtain ⟨G,hG,hiG⟩ := Finset.mem_biUnion.mp (hsub hip.1)
    exact (hip.2 G (hS hG) (fun h => hn (h ▸ hG))) hiG
  · intro hF
    exact ⟨hS hF,fun i hi => Finset.mem_biUnion.mpr ⟨F,hF,hi⟩⟩

variable [Fintype I]

/-- All binary flag patterns occur on the actual zero-cardinality parity fibre. -/
def shatters (M : Finset (Finset I)) : Prop :=
  ∀ S ⊆ M, ∃ Z : Finset I, Z.card % 2 = (Finset.univ : Finset I).card % 2 ∧ realizes M S Z

theorem shatters_private (M : Finset (Finset I)) (h : shatters M) :
    ∀ F ∈ M, (privateCoords M F).Nonempty := by
  intro F hF
  obtain ⟨Z,_,hz⟩ := h (M.erase F) (Finset.erase_subset F M)
  exact realizes_requires_private M F hF Z hz

omit [Fintype I] in
theorem unused_coord_insert_realizes (M S : Finset (Finset I)) (Z : Finset I)
    (i : I) (hi : i ∉ M.biUnion id) (hZ : realizes M S Z) :
    realizes M S (insert i Z) := by
  have h : positive M (insert i Z) = positive M Z := by
    ext F
    simp only [positive,Finset.mem_filter]
    constructor
    · rintro ⟨hF,hs⟩
      refine ⟨hF,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp (hs hj) with he | hz
      · subst j
        exact (hi (Finset.mem_biUnion.mpr ⟨F,hF,hj⟩)).elim
      · exact hz
    · rintro ⟨hF,hs⟩
      exact ⟨hF,hs.trans (Finset.subset_insert _ _)⟩
  exact h.trans hZ

theorem uncovered_shatters (M : Finset (Finset I))
    (hU : M.biUnion id ≠ (Finset.univ : Finset I))
    (hP : ∀ F ∈ M, (privateCoords M F).Nonempty) : shatters M := by
  intro S hS
  let Z := S.biUnion id
  have hZ : realizes M S Z := private_witness_union_realizes M S hS hP
  by_cases hp : Z.card % 2 = (Finset.univ : Finset I).card % 2
  · exact ⟨Z,hp,hZ⟩
  · have hn : ¬ (Finset.univ : Finset I) ⊆ M.biUnion id := by
      intro hs
      exact hU (Finset.Subset.antisymm (Finset.subset_univ _) hs)
    obtain ⟨i,_,hi⟩ := Finset.not_subset.mp hn
    have hiZ : i ∉ Z := by
      intro hm
      obtain ⟨F,hF,hif⟩ := Finset.mem_biUnion.mp hm
      exact hi (Finset.mem_biUnion.mpr ⟨F,hS hF,hif⟩)
    refine ⟨insert i Z,?_,unused_coord_insert_realizes M S Z i hi hZ⟩
    rw [Finset.card_insert_of_notMem hiZ]
    omega

omit [Fintype I] in
/-- Two private coordinates permit one parity repair without turning a failed
mask positive, and no other mask contains the repair coordinate. -/
theorem double_private_insert_realizes (M S : Finset (Finset I)) (Z : Finset I)
    (F : Finset I) (i j : I)
    (hij : i ≠ j) (hi : i ∈ privateCoords M F)
    (hj : j ∈ privateCoords M F) (hjZ : j ∉ Z)
    (hZ : realizes M S Z) : realizes M S (insert i Z) := by
  have hip := (private_mem_iff M F i).mp hi
  have hjp := (private_mem_iff M F j).mp hj
  have h : positive M (insert i Z) = positive M Z := by
    ext G
    simp only [positive,Finset.mem_filter]
    constructor
    · rintro ⟨hG,hs⟩
      refine ⟨hG,?_⟩
      by_cases he : G = F
      · subst G
        exact ((Finset.mem_insert.mp (hs hjp.1)).elim
          (fun he => (hij he.symm).elim) (fun hz => (hjZ hz).elim))
      · intro k hk
        rcases Finset.mem_insert.mp (hs hk) with heq | hz
        · subst k
          exact ((hip.2 G hG he) hk).elim
        · exact hz
    · rintro ⟨hG,hs⟩
      exact ⟨hG,hs.trans (Finset.subset_insert _ _)⟩
  exact h.trans hZ

theorem covered_shatters (M : Finset (Finset I))
    (hU : M.biUnion id = (Finset.univ : Finset I))
    (hP : ∀ F ∈ M, 2 ≤ (privateCoords M F).card) : shatters M := by
  intro S hS
  let Z := S.biUnion id
  have hZ : realizes M S Z := private_witness_union_realizes M S hS
    (fun F hF => Finset.card_pos.mp (by have := hP F hF; omega))
  by_cases hp : Z.card % 2 = (Finset.univ : Finset I).card % 2
  · exact ⟨Z,hp,hZ⟩
  · have hSM : S ≠ M := by
      intro h
      have he : Z = Finset.univ := by dsimp [Z]; rw [h,hU]
      exact hp (by rw [he])
    have hMS : ¬ M ⊆ S := fun h => hSM (Finset.Subset.antisymm hS h)
    obtain ⟨F,hF,hFS⟩ := Finset.not_subset.mp hMS
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (by have := hP F hF; omega : 1 < (privateCoords M F).card)
    have hnot : ∀ k ∈ privateCoords M F, k ∉ Z := by
      intro k hk hkZ
      obtain ⟨G,hG,hkG⟩ := Finset.mem_biUnion.mp hkZ
      exact ((private_mem_iff M F k).mp hk).2 G (hS hG)
        (fun he => hFS (he ▸ hG)) hkG
    refine ⟨insert i Z,?_,double_private_insert_realizes M S Z F i j hij hi hj (hnot j hj) hZ⟩
    rw [Finset.card_insert_of_notMem (hnot i hi)]
    omega

/-- If all coordinates are used, a single private coordinate prevents
the all-but-one pattern on the even-increment parity fibre. -/
theorem covered_shatters_two_private (M : Finset (Finset I))
    (hU : M.biUnion id = (Finset.univ : Finset I)) (h : shatters M) :
    ∀ F ∈ M, 2 ≤ (privateCoords M F).card := by
  intro F hF
  by_contra hn
  have hp := shatters_private M h F hF
  have hc : (privateCoords M F).card = 1 := by
    have := Finset.card_pos.mpr hp
    omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
  have hip : i ∈ privateCoords M F := by rw [hi]; simp
  obtain ⟨Z,hZp,hZ⟩ := h (M.erase F) (Finset.erase_subset F M)
  have hsub : (M.erase F).biUnion id ⊆ Z := by
    intro k hk
    obtain ⟨G,hG,hkG⟩ := Finset.mem_biUnion.mp hk
    rw [←hZ] at hG
    exact (Finset.mem_filter.mp hG).2 hkG
  have hcover : (M.erase F).biUnion id = (Finset.univ : Finset I).erase i := by
    ext k
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · intro hk he
      subst k
      exact ((Finset.mem_sdiff.mp hip).2 hk).elim
    · intro hne
      by_contra hk
      have hkm : k ∈ M.biUnion id := by rw [hU]; simp
      obtain ⟨G,hG,hkG⟩ := Finset.mem_biUnion.mp hkm
      have he : G = F := by
        by_contra hn
        exact hk (Finset.mem_biUnion.mpr ⟨G,Finset.mem_erase.mpr ⟨hn,hG⟩,hkG⟩)
      subst G
      have hkp : k ∈ privateCoords M F := Finset.mem_sdiff.mpr ⟨hkG,hk⟩
      rw [hi] at hkp
      exact hne (Finset.mem_singleton.mp hkp)
  have hnot : i ∉ Z := by
    intro hiz
    have hfull : Z = Finset.univ := by
      apply Finset.Subset.antisymm (Finset.subset_univ _)
      intro k _
      by_cases he : k = i
      · exact he.symm ▸ hiz
      · apply hsub
        rw [hcover]
        simp [he]
    have hmem : F ∈ positive M Z := Finset.mem_filter.mpr ⟨hF,by rw [hfull]; exact Finset.subset_univ _⟩
    rw [hZ] at hmem
    exact Finset.notMem_erase _ _ hmem
  have hEq : Z = (Finset.univ : Finset I).erase i := by
    apply Finset.Subset.antisymm
    · intro k hk
      simp only [Finset.mem_erase,Finset.mem_univ,and_true]
      exact fun he => hnot (he ▸ hk)
    · rwa [hcover] at hsub
  rw [hEq,Finset.card_erase_of_mem (Finset.mem_univ i)] at hZp
  have hnpos : 0 < (Finset.univ : Finset I).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_univ i⟩
  omega

theorem shatters_iff_private_coordinates (M : Finset (Finset I)) :
    shatters M ↔
      (M.biUnion id ≠ (Finset.univ : Finset I) ∧ ∀ F ∈ M, (privateCoords M F).Nonempty) ∨
      (M.biUnion id = (Finset.univ : Finset I) ∧ ∀ F ∈ M, 2 ≤ (privateCoords M F).card) := by
  constructor
  · intro h
    by_cases hU : M.biUnion id = (Finset.univ : Finset I)
    · exact Or.inr ⟨hU,covered_shatters_two_private M hU h⟩
    · exact Or.inl ⟨hU,shatters_private M h⟩
  · rintro (⟨hU,hP⟩ | ⟨hU,hP⟩)
    · exact uncovered_shatters M hU hP
    · exact covered_shatters M hU hP

omit [Fintype I] in
/-- Parity feasibility of a generated core is decided by its own parity
or a single admissible residual vertex. -/
theorem core_parity_attainable (M : Finset (Finset I)) (U : Finset I)
    (hU : core M U = U) (p : ℕ) (hp : p < 2) :
    (∃ Z : Finset I, Z.card % 2 = p ∧ core M Z = U) ↔
      U.card % 2 = p ∨ ∃ i : I, i ∉ U ∧ residualIndependent M U {i} := by
  constructor
  · rintro ⟨Z,hZp,hZ⟩
    by_cases hUp : U.card % 2 = p
    · exact Or.inl hUp
    · right
      obtain ⟨hs,hr⟩ := (exact_residual_fibre M U Z hU).mp hZ
      have hne : ¬ Z ⊆ U := by
        intro hd
        have he := Finset.Subset.antisymm hd hs
        exact hUp (he ▸ hZp)
      obtain ⟨i,hiZ,hiU⟩ := Finset.not_subset.mp hne
      refine ⟨i,hiU,?_⟩
      intro F hF hn hsub
      exact hr F hF hn (hsub.trans (Finset.singleton_subset_iff.mpr
        (Finset.mem_sdiff.mpr ⟨hiZ,hiU⟩)))
  · rintro (hUp | ⟨i,hiU,hr⟩)
    · exact ⟨U,hUp,hU⟩
    · by_cases hUp : U.card % 2 = p
      · exact ⟨U,hUp,hU⟩
      · refine ⟨insert i U,?_,?_⟩
        · rw [Finset.card_insert_of_notMem hiU]
          omega
        · have he : U ∪ {i} = insert i U := by ext k; simp
          rw [←he]
          exact ((flags_iff_core_eq M U (U ∪ {i})).mp
            ((residual_flags_iff M U {i}).mpr hr)).symm.trans hU

/-- Complete realizability of the flag vector for actual literal even cubes. -/
def actualShatters (M : Finset (Finset I)) : Prop :=
  ∀ S ⊆ M, ∃ x : Cube I, parity x = 0 ∧ ∀ F ∈ M, faceMatch F x ↔ F ∈ S

theorem actual_shatters_iff (M : Finset (Finset I)) :
    actualShatters M ↔ shatters M := by
  constructor
  · intro h S hS
    obtain ⟨x,hx,hf⟩ := h S hS
    have ex := zero_cube_roundtrip x
    refine ⟨zeroSet x,?_,?_⟩
    · rw [Finset.card_univ]
      exact (zero_cube_even_iff (zeroSet x)).mp (by rw [ex]; exact hx)
    · change positive M (zeroSet x) = S
      ext F
      simp only [positive,Finset.mem_filter]
      constructor
      · rintro ⟨hF,hs⟩
        exact (hf F hF).mp (by rw [←ex]; exact (zero_set_flag F _).mpr hs)
      · intro hs
        refine ⟨hS hs,?_⟩
        apply (zero_set_flag F _).mp
        rw [ex]
        exact (hf F (hS hs)).mpr hs
  · intro h S hS
    obtain ⟨Z,hp,hZ⟩ := h S hS
    refine ⟨zeroCube Z,?_,?_⟩
    · apply (zero_cube_even_iff Z).mpr
      simpa using hp
    · intro F hF
      rw [zero_set_flag]
      change positive M Z = S at hZ
      rw [←hZ]
      simp [positive,hF]

theorem actual_shatters_iff_private_coordinates (M : Finset (Finset I)) :
    actualShatters M ↔
      (M.biUnion id ≠ (Finset.univ : Finset I) ∧ ∀ F ∈ M, (privateCoords M F).Nonempty) ∨
      (M.biUnion id = (Finset.univ : Finset I) ∧ ∀ F ∈ M, 2 ≤ (privateCoords M F).card) :=
  (actual_shatters_iff M).trans (shatters_iff_private_coordinates M)

end
end D5.S3.Combinatorics.Probability.MaskFlagCoreSpectrum
