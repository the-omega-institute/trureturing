/- GID: D5/S3/Combinatorics/Probability/NonSingletonMaskParity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/NonSingletonMaskParity
   mirror-E: none(waiver:finite-nonsingleton-mask-parity-design)
   anchors: []
   utility: none
   digest: Exact cross-cut pair criterion for parity identification by nonsingleton zero flags. -/
import D5.S3.Combinatorics.Probability.BranchParityFourierTransport

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.NonSingletonMaskParity
open D5.S3.Combinatorics.Probability.ParityBlockObservation
open D5.S3.Combinatorics.Probability.PathParityFourierTransport

noncomputable section
set_option autoImplicit false

variable {I : Type*} [DecidableEq I]

/-- Every queried mask has at least two coordinates. -/
def NonSingleton (M : Finset (Finset I)) : Prop :=
  ∀ F ∈ M, 2 ≤ F.card

/-- Two zero sets give exactly the same retained flags. -/
def SameFlags (M : Finset (Finset I)) (Z W : Finset I) : Prop :=
  ∀ F ∈ M, F ⊆ Z ↔ F ⊆ W

/-- All pairs crossing the parity cut are queried. -/
def CrossPairs (A : Finset I) (M : Finset (Finset I)) : Prop :=
  ∀ i ∈ A, ∀ j : I, j ∉ A → {i,j} ∈ M

/-- Exact indistinguishability criterion on each fixed total zero parity fibre. -/
def Perfect (A : Finset I) (M : Finset (Finset I)) (p : ℕ) : Prop :=
  ∀ Z W : Finset I, Z.card % 2 = p → W.card % 2 = p →
    SameFlags M Z W → (Z ∩ A).card % 2 = (W ∩ A).card % 2

theorem missing_cross_pair_same_flags (M : Finset (Finset I)) (hM : NonSingleton M)
    (i j : I) (hij : i ≠ j) (h : {i,j} ∉ M) : SameFlags M ∅ {i,j} := by
  intro F hF
  have hn := hM F hF
  constructor
  · intro he
    exact he.trans (Finset.empty_subset _)
  · intro hp
    have hEq : F = {i,j} := Finset.eq_of_subset_of_card_le hp (by simpa [Finset.card_pair hij] using hn)
    exact (h (hEq ▸ hF)).elim

theorem perfect_even_requires_cross (A : Finset I) (M : Finset (Finset I))
    (hM : NonSingleton M) (h : Perfect A M 0) : CrossPairs A M := by
  intro i hi j hj
  by_contra hn
  have hij : i ≠ j := fun he => hj (he ▸ hi)
  have heq := h ∅ {i,j} (by simp) (by simp [Finset.card_pair hij])
    (missing_cross_pair_same_flags M hM i j hij hn)
  have hex : ({i,j} : Finset I) ∩ A = {i} := by
    ext k
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl,hk⟩
      · rfl
      · exact (hj hk).elim
    · intro hk
      subst k
      exact ⟨Or.inl rfl,hi⟩
  simp [hex] at heq

theorem cross_flags_recover_side (A Z W : Finset I) (M : Finset (Finset I))
    (hM : CrossPairs A M) (h : SameFlags M Z W)
    (i j : I) (hi : i ∈ A) (hj : j ∉ A) (hiZ : i ∈ Z) (hjZ : j ∈ Z) :
    Z ∩ A = W ∩ A := by
  have hjW : j ∈ W := by
    have hz : ({i,j} : Finset I) ⊆ Z := Finset.insert_subset_iff.mpr ⟨hiZ,Finset.singleton_subset_iff.mpr hjZ⟩
    exact (Finset.insert_subset_iff.mp ((h _ (hM i hi j hj)).mp hz)).2 (by simp)
  ext u
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨huZ,huA⟩
    have hz : ({u,j} : Finset I) ⊆ Z := Finset.insert_subset_iff.mpr ⟨huZ,Finset.singleton_subset_iff.mpr hjZ⟩
    have hw := (h _ (hM u huA j hj)).mp hz
    exact ⟨hw (by simp),huA⟩
  · rintro ⟨huW,huA⟩
    have hw : ({u,j} : Finset I) ⊆ W := Finset.insert_subset_iff.mpr ⟨huW,Finset.singleton_subset_iff.mpr hjW⟩
    have hz := (h _ (hM u huA j hj)).mpr hw
    exact ⟨hz (by simp),huA⟩

private theorem no_cross_zero_parity (A Z : Finset I) (hZ : Z.card % 2 = 0)
    (h : ¬ ∃ i ∈ A, ∃ j : I, j ∉ A ∧ i ∈ Z ∧ j ∈ Z) :
    (Z ∩ A).card % 2 = 0 := by
  by_cases hs : Z ⊆ A
  · rw [Finset.inter_eq_left.mpr hs]
    exact hZ
  · obtain ⟨j,hjZ,hjA⟩ := Finset.not_subset.mp hs
    have he : Z ∩ A = ∅ := by
      ext i
      simp only [Finset.mem_inter,Finset.notMem_empty,iff_false]
      rintro ⟨hiZ,hiA⟩
      exact h ⟨i,hiA,j,hjA,hiZ,hjZ⟩
    simp [he]

theorem cross_pairs_sufficient (A : Finset I) (M : Finset (Finset I))
    (hM : CrossPairs A M) : Perfect A M 0 := by
  intro Z W hZ hW h
  by_cases hz : ∃ i ∈ A, ∃ j : I, j ∉ A ∧ i ∈ Z ∧ j ∈ Z
  · obtain ⟨i,hi,j,hj,hiZ,hjZ⟩ := hz
    rw [cross_flags_recover_side A Z W M hM h i j hi hj hiZ hjZ]
  · have hw : ¬ ∃ i ∈ A, ∃ j : I, j ∉ A ∧ i ∈ W ∧ j ∈ W := by
      rintro ⟨i,hi,j,hj,hiW,hjW⟩
      have hsub : ({i,j} : Finset I) ⊆ W := Finset.insert_subset_iff.mpr ⟨hiW,Finset.singleton_subset_iff.mpr hjW⟩
      have hsubZ := (h _ (hM i hi j hj)).mpr hsub
      exact hz ⟨i,hi,j,hj,hsubZ (by simp),hsubZ (by simp)⟩
    rw [no_cross_zero_parity A Z hZ hz,no_cross_zero_parity A W hW hw]

theorem perfect_even_iff_cross_pairs (A : Finset I) (M : Finset (Finset I))
    (hM : NonSingleton M) : Perfect A M 0 ↔ CrossPairs A M :=
  ⟨perfect_even_requires_cross A M hM,cross_pairs_sufficient A M⟩

omit [DecidableEq I] in
theorem singleton_same_flags (M : Finset (Finset I)) (hM : NonSingleton M) (i j : I) :
    SameFlags M {i} {j} := by
  intro F hF
  have hn := hM F hF
  have hno : ∀ k : I, ¬ F ⊆ {k} := by
    intro k hs
    have := Finset.card_le_card hs
    simp only [Finset.card_singleton] at this
    omega
  exact iff_of_false (hno i) (hno j)

theorem odd_fibre_impossible (A : Finset I) (M : Finset (Finset I))
    (hM : NonSingleton M) (i j : I) (hi : i ∈ A) (hj : j ∉ A) : ¬ Perfect A M 1 := by
  intro h
  have hEq := h {i} {j} (by simp) (by simp) (singleton_same_flags M hM i j)
  have hiEq : ({i}:Finset I) ∩ A = {i} := by
    exact Finset.inter_eq_left.mpr (by simpa)
  have hjEq : ({j}:Finset I) ∩ A = ∅ := by
    ext k
    simp [hj]
  simp [hiEq,hjEq] at hEq

/-- A large zero set admits a queried r-subset containing any of its points. -/
theorem card_subset_containing (Z : Finset I) (i : I) (hi : i ∈ Z)
    (r : ℕ) (hr : 0 < r) (hZ : r ≤ Z.card) :
    ∃ F ⊆ Z, F.card = r ∧ i ∈ F := by
  have hn : r-1 ≤ (Z.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    omega
  obtain ⟨F,hF,hc⟩ := Finset.exists_subset_card_eq hn
  have hiF : i ∉ F := by
    intro hh
    exact (Finset.mem_erase.mp (hF hh)).1 rfl
  refine ⟨insert i F,Finset.insert_subset_iff.mpr ⟨hi,?_⟩,?_,by simp⟩
  · exact hF.trans (Finset.erase_subset _ _)
  · rw [Finset.card_insert_of_notMem hiF,hc]
    omega

/-- Complete r-mask observations identify all sufficiently large zero sets
and collapse all smaller ones to the same flag record. -/
theorem complete_arity_flags (r : ℕ) (hr : 0 < r) (Z W : Finset I) :
    (∀ F : Finset I, F.card = r → (F ⊆ Z ↔ F ⊆ W)) ↔
    Z = W ∨ (Z.card < r ∧ W.card < r) := by
  constructor
  · intro h
    by_cases hZ : r ≤ Z.card
    · left
      have hzW : Z ⊆ W := by
        intro i hi
        obtain ⟨F,hF,hc,hiF⟩ := card_subset_containing Z i hi r hr hZ
        exact ((h F hc).mp hF) hiF
      have hW : r ≤ W.card := hZ.trans (Finset.card_le_card hzW)
      have hwZ : W ⊆ Z := by
        intro i hi
        obtain ⟨F,hF,hc,hiF⟩ := card_subset_containing W i hi r hr hW
        exact ((h F hc).mpr hF) hiF
      exact Finset.Subset.antisymm hzW hwZ
    · right
      refine ⟨by omega,?_⟩
      by_contra hn
      have hW : r ≤ W.card := by omega
      obtain ⟨F,hF,hc⟩ := Finset.exists_subset_card_eq hW
      have hsub := (h F hc).mpr hF
      have hle := Finset.card_le_card hsub
      omega
  · rintro (rfl | ⟨hZ,hW⟩)
    · simp
    · intro F hF
      constructor
      · intro hs
        have hl := Finset.card_le_card hs
        omega
      · intro hs
        have hl := Finset.card_le_card hs
        omega

/-- Every flag of arity at least r is determined by the r-subset flags. -/
theorem larger_flag_from_subflags (r : ℕ) (hr : 0 < r) (F Z : Finset I)
    (hF : r ≤ F.card) :
    F ⊆ Z ↔ ∀ T ⊆ F, T.card = r → T ⊆ Z := by
  constructor
  · intro h T ht _
    exact ht.trans h
  · intro h i hi
    obtain ⟨T,hT,hc,hiT⟩ := card_subset_containing F i hi r hr hF
    exact h T hT hc hiT

variable [Fintype I]

/-- The literal binary increment whose zero coordinates are Z. -/
def zeroCube (Z : Finset I) : Cube I := fun i => if i ∈ Z then 0 else 1

/-- Every literal cube is reconstructed by its zero-coordinate set. -/
def zeroSet (x : Cube I) : Finset I := Finset.univ.filter fun i => x i = 0

theorem zero_cube_roundtrip (x : Cube I) : zeroCube (zeroSet x) = x := by
  funext i
  unfold zeroCube zeroSet
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : x i = 0
  · simp [h]
  · have hv : (x i).val < 2 := ZMod.val_lt _
    have hv0 : (x i).val ≠ 0 := by
      intro hz
      apply h
      rw [← ZMod.natCast_zmod_val (x i),hz]
      rfl
    have hv1 : (x i).val = 1 := by omega
    rw [show (if x i = 0 then (0 : ZMod 2) else 1) = 1 by simp [h],← ZMod.natCast_zmod_val (x i),hv1]
    rfl

omit [Fintype I] in
theorem zero_set_flag (F Z : Finset I) : faceMatch F (zeroCube Z) ↔ F ⊆ Z := by
  unfold faceMatch zeroCube
  simp
  rfl

omit [Fintype I] in
theorem zero_cube_cut_sum (A Z : Finset I) :
    (∑ i ∈ A, zeroCube Z i) = ((A \ Z).card : ZMod 2) := by
  unfold zeroCube
  rw [Finset.sdiff_eq_filter]
  calc
    _ = ∑ i ∈ A.filter (fun i => i ∉ Z), (1 : ZMod 2) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ Z <;> simp [hi]
    _ = _ := by simp

theorem zero_cube_even_iff (Z : Finset I) :
    parity (zeroCube Z) = 0 ↔ Z.card % 2 = Fintype.card I % 2 := by
  unfold parity
  rw [zero_cube_cut_sum]
  have hh := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z)
  rw [Finset.card_univ] at hh
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    simp only [ZMod.val_natCast,ZMod.val_zero] at hv
    omega
  · intro h
    have hh0 : (Finset.univ \ Z).card % 2 = 0 := by omega
    rw [←ZMod.natCast_zmod_val (((Finset.univ \ Z).card : ℕ) : ZMod 2),ZMod.val_natCast,hh0]
    rfl

omit [Fintype I] in
theorem zero_cube_cut_eq_iff (A Z W : Finset I) :
    (∑ i ∈ A, zeroCube Z i) = (∑ i ∈ A, zeroCube W i) ↔
      (Z ∩ A).card % 2 = (W ∩ A).card % 2 := by
  rw [zero_cube_cut_sum,zero_cube_cut_sum]
  have hZ : (A \ Z).card = A.card - (Z ∩ A).card := Finset.card_sdiff
  have hW : (A \ W).card = A.card - (W ∩ A).card := Finset.card_sdiff
  have hZle : (Z ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
  have hWle : (W ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
  rw [ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq
  omega

/-- Literal perfect recovery on the actual even-law support. -/
def ActualPerfect (A : Finset I) (M : Finset (Finset I)) : Prop :=
  ∀ x y : Cube I, parity x = 0 → parity y = 0 →
    (∀ F ∈ M, faceMatch F x ↔ faceMatch F y) →
    (∑ i ∈ A,x i) = (∑ i ∈ A,y i)

theorem actual_perfect_zero_fibre (A : Finset I) (M : Finset (Finset I)) :
    ActualPerfect A M ↔ Perfect A M (Fintype.card I % 2) := by
  constructor
  · intro h Z W hZ hW hs
    apply (zero_cube_cut_eq_iff A Z W).mp
    apply h (zeroCube Z) (zeroCube W) ((zero_cube_even_iff Z).mpr hZ)
      ((zero_cube_even_iff W).mpr hW)
    intro F hF
    simp only [zero_set_flag]
    exact hs F hF
  · intro h x y hx hy hs
    have ex := zero_cube_roundtrip x
    have ey := zero_cube_roundtrip y
    rw [←ex] at hx ⊢
    rw [←ey] at hy ⊢
    apply (zero_cube_cut_eq_iff A (zeroSet x) (zeroSet y)).mpr
    apply h (zeroSet x) (zeroSet y) ((zero_cube_even_iff _).mp hx)
      ((zero_cube_even_iff _).mp hy)
    intro F hF
    rw [←zero_set_flag F (zeroSet x),←zero_set_flag F (zeroSet y),ex,ey]
    exact hs F hF

theorem actual_even_perfect_iff (A : Finset I) (M : Finset (Finset I))
    (hM : NonSingleton M) (hb : Fintype.card I % 2 = 0) :
    ActualPerfect A M ↔ CrossPairs A M := by
  rw [actual_perfect_zero_fibre,hb]
  exact perfect_even_iff_cross_pairs A M hM

theorem actual_odd_impossible (A : Finset I) (M : Finset (Finset I))
    (hM : NonSingleton M) (hb : Fintype.card I % 2 = 1)
    (i j : I) (hi : i ∈ A) (hj : j ∉ A) : ¬ ActualPerfect A M := by
  rw [actual_perfect_zero_fibre,hb]
  exact odd_fibre_impossible A M hM i j hi hj

/-- The actual family of all distinct cross-cut pairs. -/
def crossPairFamily (A : Finset I) : Finset (Finset I) :=
  (A.product (Finset.univ \ A)).image (fun p => {p.1,p.2})

theorem cross_pair_family_card (A : Finset I) :
    (crossPairFamily A).card = A.card * (Finset.univ \ A).card := by
  unfold crossPairFamily
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_product A (Finset.univ \ A)
  · intro p hp q hq he
    change ({p.1,p.2} : Finset I) = {q.1,q.2} at he
    change p ∈ A.product (Finset.univ \ A) at hp
    change q ∈ A.product (Finset.univ \ A) at hq
    have hpA := (Finset.mem_product.mp hp).1
    have hpN := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2
    have hqA := (Finset.mem_product.mp hq).1
    have hqN := (Finset.mem_sdiff.mp (Finset.mem_product.mp hq).2).2
    have hfirst : p.1 = q.1 := by
      have hm : p.1 ∈ ({q.1,q.2} : Finset I) := by
        rw [←he]
        simp
      rcases Finset.mem_insert.mp hm with hh | hh
      · exact hh
      · exact (hqN ((Finset.mem_singleton.mp hh) ▸ hpA)).elim
    have hsecond : p.2 = q.2 := by
      have hm : p.2 ∈ ({q.1,q.2} : Finset I) := by
        rw [←he]
        simp
      rcases Finset.mem_insert.mp hm with hh | hh
      · exact (hpN (hh.symm ▸ hqA)).elim
      · exact Finset.mem_singleton.mp hh
    exact Prod.ext hfirst hsecond

theorem cross_pair_family_valid (A : Finset I) :
    NonSingleton (crossPairFamily A) ∧ CrossPairs A (crossPairFamily A) := by
  constructor
  · intro F hF
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hF
    have hpA := (Finset.mem_product.mp hp).1
    have hpN := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2
    have hn : p.1 ≠ p.2 := fun he => hpN (he ▸ hpA)
    rw [Finset.card_pair hn]
  · intro i hi j hj
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr
      ⟨hi,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩,rfl⟩

theorem actual_even_minimal_masks (A : Finset I) (M : Finset (Finset I))
    (hM : NonSingleton M) (hb : Fintype.card I % 2 = 0)
    (hp : ActualPerfect A M) : A.card * (Finset.univ \ A).card ≤ M.card := by
  rw [←cross_pair_family_card]
  apply Finset.card_le_card
  intro F hF
  obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hF
  exact (actual_even_perfect_iff A M hM hb).mp hp p.1 (Finset.mem_product.mp hp').1
    p.2 (Finset.mem_sdiff.mp (Finset.mem_product.mp hp').2).2

theorem actual_even_attaining_family (A : Finset I) (hb : Fintype.card I % 2 = 0) :
    ActualPerfect A (crossPairFamily A) ∧
      NonSingleton (crossPairFamily A) ∧
      (crossPairFamily A).card = A.card * (Finset.univ \ A).card := by
  have h := cross_pair_family_valid A
  exact ⟨(actual_even_perfect_iff A _ h.1 hb).mpr h.2,h.1,cross_pair_family_card A⟩

end
end D5.S3.Combinatorics.Probability.NonSingletonMaskParity
