/- GID: D5/S3/Combinatorics/SetFamilies/CrossUnionDensity
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Nat.Choose.Sum, mathlib/module/Mathlib.Tactic.IntervalCases]
   utility: none
   digest: First-coordinate slices give a sharp product estimate and maximal members in the equality case. -/

import D5.S3.Combinatorics.SetFamilies.CrossUnionShifts
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct

/-! ## First-coordinate slices -/

def tailSet {n : ℕ} (A : Finset (Fin (n+1))) : Finset (Fin n) :=
  univ.filter fun i => i.succ ∈ A

def liftSet {n : ℕ} (A : Finset (Fin n)) : Finset (Fin (n+1)) :=
  A.map (Fin.succEmb n)

def insertBit {n : ℕ} (b : Bool) (A : Finset (Fin n)) : Finset (Fin (n+1)) :=
  if b then insert 0 (liftSet A) else liftSet A

def slice {n : ℕ} (b : Bool) (F : CubeFamily (n+1)) : CubeFamily n :=
  (F.filter (fun A => decide (0 ∈ A)=b)).image tailSet

@[local simp] theorem tailSet_mem {n : ℕ} {A : Finset (Fin (n+1))} {i : Fin n} :
    i ∈ tailSet A ↔ i.succ ∈ A := by simp [tailSet]

@[local simp] theorem zero_mem_insertBit {n : ℕ} (b : Bool) (A : Finset (Fin n)) :
    0 ∈ insertBit b A ↔ b=true := by
  have hn : (0 : Fin (n+1)) ∉ liftSet A := by
    intro hm
    obtain ⟨i,_,hi⟩ := mem_map.mp hm
    exact Fin.succ_ne_zero i hi
  cases b <;> simp [insertBit,hn]

@[local simp] theorem succ_mem_insertBit {n : ℕ} (b : Bool) (A : Finset (Fin n)) (i : Fin n) :
    i.succ ∈ insertBit b A ↔ i ∈ A := by
  have he : i.succ ∈ liftSet A ↔ i ∈ A := by
    change Fin.succEmb n i ∈ A.map (Fin.succEmb n) ↔ i ∈ A
    exact mem_map' (Fin.succEmb n)
  cases b <;> simp [insertBit,he,Fin.succ_ne_zero]

private theorem insertBit_tailSet {n : ℕ} {A : Finset (Fin (n+1))} {b : Bool}
    (h : decide (0 ∈ A)=b) : insertBit b (tailSet A)=A := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [zero_mem_insertBit,← h,decide_eq_true_eq]
  · simp

theorem mem_slice {n : ℕ} {F : CubeFamily (n+1)} {T : Finset (Fin n)} {b : Bool} :
    T ∈ slice b F ↔ insertBit b T ∈ F := by
  constructor
  · intro h
    obtain ⟨A,hA,rfl⟩ := mem_image.mp h
    rw [insertBit_tailSet (mem_filter.mp hA).2]
    exact (mem_filter.mp hA).1
  · intro h
    refine mem_image.mpr ⟨insertBit b T,mem_filter.mpr ⟨h,?_⟩,?_⟩
    · cases b <;> simp
    · ext i
      simp

private theorem slice_card_split {n : ℕ} (F : CubeFamily (n+1)) :
    (slice false F).card + (slice true F).card = F.card := by
  have hinj (b : Bool) :
      Set.InjOn tailSet (↑(F.filter fun A => decide (0∈A)=b) : Set (Finset (Fin (n+1)))) := by
    intro A hA B hB he
    rw [← insertBit_tailSet (mem_filter.mp hA).2,← insertBit_tailSet (mem_filter.mp hB).2,he]
  unfold slice
  rw [card_image_of_injOn (hinj false),card_image_of_injOn (hinj true)]
  have h := card_filter_add_card_filter_not (s := F) (p := fun A => 0 ∈ A)
  simpa [add_comm] using h

theorem slice_rightClosed {n : ℕ} {F : CubeFamily (n+1)} (h : RightClosed F) (b : Bool) :
    RightClosed (slice b F) := by
  intro A hA x hx y hy hxy
  have h₁ : x.succ ∈ insertBit b A := (succ_mem_insertBit b A x).mpr hx
  have h₂ : y.succ ∉ insertBit b A := fun he => hy ((succ_mem_insertBit b A y).mp he)
  have h₃ : x.succ < y.succ := Fin.succ_lt_succ_iff.mpr hxy
  have hm := h (insertBit b A) (mem_slice.mp hA) x.succ h₁ y.succ h₂ h₃
  have he : insertBit b (insert y (A.erase x)) =
      insert y.succ ((insertBit b A).erase x.succ) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.succ_ne_zero,Ne.symm]
    · simp [Fin.succ_inj]
  rw [← he] at hm
  exact mem_slice.mpr hm

private theorem zero_not_liftSet {n : ℕ} (A : Finset (Fin n)) :
    (0 : Fin (n+1)) ∉ liftSet A := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  exact Fin.succ_ne_zero i hi

private theorem subset_original_union {n : ℕ} (B : Fin 3 → Finset (Fin n))
    (M : Finset (Fin 3)) :
    liftSet (univ.biUnion B) ⊆ univ.biUnion (fun j => insertBit (decide (j∈M)) (B j)) := by
  rintro z hz
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨j,mem_univ _,(succ_mem_insertBit _ _ _).mpr hj⟩

theorem slices_cross {n t : ℕ} (ht : 1 ≤ t) {G : Fin 3 → CubeFamily (n+1)}
    (hR : ∀ j, RightClosed (G j)) (hG : CrossOmit t G)
    (M : Finset (Fin 3)) :
    CrossOmit (t+M.card-1) (fun j => slice (decide (j∈M)) (G j)) := by
  classical
  intro B hB
  let U : Finset (Fin n) := univ.biUnion B
  let D := Uᶜ
  let old (j : Fin 3) := insertBit (decide (j∈M)) (B j)
  have hOld j : old j ∈ G j := mem_slice.mp (hB j)
  have hC := hG old hOld
  have hU : U.card + D.card = n := by
    simp [D,Fintype.card_fin]
  have hbase : (liftSet U).card ≤ (univ.biUnion old).card :=
    card_le_card (subset_original_union B M)
  rw [liftSet,card_map] at hbase
  by_cases hM : M.Nonempty
  · have hcM := card_pos.mpr hM
    let q := min (M.card-1) D.card
    obtain ⟨K,hKM,hKq⟩ := exists_subset_card_eq
      (show q ≤ M.card from (min_le_left _ _).trans (Nat.sub_le _ _))
    obtain ⟨L,hLD,hLq⟩ := exists_subset_card_eq (show q ≤ D.card from min_le_right _ _)
    have hKlt : K.card < M.card := by
      have hq : q ≤ M.card-1 := min_le_left _ _
      omega
    obtain ⟨z,hz⟩ := sdiff_nonempty.mpr
      (fun hML => (not_le_of_gt hKlt) (card_le_card hML))
    have hzc := mem_sdiff.mp hz
    let e : K ≃ L := Fintype.equivOfCardEq (by simp [hKq,hLq])
    let new (j : Fin 3) := if hj : j ∈ K then
      insert (e ⟨j,hj⟩).1.succ (liftSet (B j)) else old j
    have hNew j : new j ∈ G j := by
      by_cases hj : j∈K
      · let a : Fin n := (e ⟨j,hj⟩).1
        have ham : a ∈ D := hLD (e ⟨j,hj⟩).2
        have hb : a ∉ B j := fun h => (mem_compl.mp ham)
          (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)
        have hM' : j∈M := hKM hj
        have hold : old j = insert 0 (liftSet (B j)) := by simp [old,hM',insertBit]
        have hZero : 0 ∈ old j := by rw [hold]; exact mem_insert_self _ _
        have ha : a.succ ∉ old j := by simpa [old] using hb
        have hs := hR j (old j) (hOld j) 0 hZero a.succ ha (by change 0 < a.val+1; omega)
        rw [hold,erase_insert (zero_not_liftSet _)] at hs
        simpa only [new,dite_eq_left hj] using hs
      · simpa only [new,dite_eq_right hj] using hOld j
    have hZero : (0 : Fin (n+1)) ∈ univ.biUnion new := by
      refine mem_biUnion.mpr ⟨z,mem_univ _,?_⟩
      simp [new,old,hzc.1,hzc.2]
    have hCoverU : liftSet U ⊆ univ.biUnion new := by
      rintro v hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
      refine mem_biUnion.mpr ⟨j,mem_univ _,?_⟩
      by_cases hjK : j∈K
      · simp only [new,dite_eq_left hjK]
        exact mem_insert_of_mem (mem_map.mpr ⟨i,hj,rfl⟩)
      · simpa [new,old,hjK] using hj
    have hCoverL : liftSet L ⊆ univ.biUnion new := by
      rintro v hv
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
      let b := e.symm ⟨a,ha⟩
      refine mem_biUnion.mpr ⟨b.1,mem_univ _,?_⟩
      simp only [new,dite_eq_left b.2]
      have hb : e b = ⟨a,ha⟩ := e.apply_symm_apply _
      change a.succ ∈ insert (e b).1.succ _
      rw [hb]
      exact mem_insert_self _ _
    have hcover : insert 0 (liftSet (U∪L)) ⊆ univ.biUnion new := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hZero
      · obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
        rcases mem_union.mp hi with hi|hi
        · exact hCoverU (mem_map.mpr ⟨i,hi,rfl⟩)
        · exact hCoverL (mem_map.mpr ⟨i,hi,rfl⟩)
    have hdis : Disjoint U L := disjoint_left.mpr
      (fun i hi hL => (mem_compl.mp (hLD hL)) hi)
    have hLower := card_le_card hcover
    rw [card_insert_of_notMem (zero_not_liftSet _),liftSet,card_map,card_union_of_disjoint hdis,hLq]
      at hLower
    have hUpper := hG new hNew
    have hqD : q+t ≤ D.card := by omega
    have hqfull : q = M.card-1 := by
      have hn : q < D.card := by omega
      dsimp [q] at hn ⊢
      omega
    change U.card+(t+M.card-1) ≤ n
    omega
  · have hZeroM := not_nonempty_iff_eq_empty.mp hM
    have hCardM : M.card=0 := by simp [hZeroM]
    change U.card+(t+M.card-1) ≤ n
    omega

/-! ## Downward closure and supports -/

def SubsetClosed {n : ℕ} (F : CubeFamily n) : Prop :=
  ∀ A ∈ F, ∀ B ⊆ A, B ∈ F

def subsetClosure {n : ℕ} (F : CubeFamily n) : CubeFamily n :=
  F.biUnion powerset

private theorem mem_subsetClosure {n : ℕ} {F : CubeFamily n} {A : Finset (Fin n)} :
    A ∈ subsetClosure F ↔ ∃ B ∈ F, A ⊆ B := by
  simp [subsetClosure]

theorem subset_subsetClosure {n : ℕ} (F : CubeFamily n) : F ⊆ subsetClosure F :=
  fun A hA => mem_subsetClosure.mpr ⟨A,hA,Subset.refl A⟩

theorem subsetClosure_closed {n : ℕ} (F : CubeFamily n) : SubsetClosed (subsetClosure F) := by
  intro A hA B hBA
  obtain ⟨C,hC,hAC⟩ := mem_subsetClosure.mp hA
  exact mem_subsetClosure.mpr ⟨C,hC,hBA.trans hAC⟩

theorem subsetClosure_cross {n t : ℕ} {G : Fin 3 → CubeFamily n} (hG : CrossOmit t G) :
    CrossOmit t (fun i => subsetClosure (G i)) := by
  intro B hB
  choose C hC hSub using fun i => mem_subsetClosure.mp (hB i)
  have hBC : univ.biUnion B ⊆ univ.biUnion C := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,hi,hSub i hx⟩
  exact (Nat.add_le_add_right (card_le_card hBC) t).trans (hG C hC)

private theorem subsetClosure_rightClosed {n : ℕ} {F : CubeFamily n} (hF : RightClosed F) :
    RightClosed (subsetClosure F) := by
  intro A hA x hx y hy hxy
  obtain ⟨B,hB,hAB⟩ := mem_subsetClosure.mp hA
  by_cases hyB : y∈B
  · exact mem_subsetClosure.mpr ⟨B,hB,insert_subset_iff.mpr ⟨hyB,(erase_subset _ _).trans hAB⟩⟩
  have hB' := hF B hB x (hAB hx) y hyB hxy
  refine mem_subsetClosure.mpr ⟨_,hB',insert_subset_iff.mpr ⟨mem_insert_self _ _,?_⟩⟩
  intro z hz
  obtain ⟨hn,hzA⟩ := mem_erase.mp hz
  exact mem_insert_of_mem (mem_erase.mpr ⟨hn,hAB hzA⟩)

def support {n : ℕ} (F : CubeFamily n) : Finset (Fin n) := F.biUnion id

def missingSupport {n : ℕ} (F : CubeFamily n) : ℕ := (support F)ᶜ.card

private theorem into_support {n : ℕ} {F : CubeFamily n} {A : Finset (Fin n)} (hA : A ∈ F) :
    A ⊆ support F := fun _ hx => mem_biUnion.mpr ⟨A,hA,hx⟩

theorem member_of_support {n : ℕ} {F : CubeFamily n} {i : Fin n} (hi : i ∈ support F) :
    ∃ A ∈ F, i ∈ A := by
  exact mem_biUnion.mp hi

private theorem support_upward {n : ℕ} {F : CubeFamily n} (hF : RightClosed F) {x y : Fin n}
    (hx : x ∈ support F) (hxy : x < y) : y ∈ support F := by
  obtain ⟨A,hA,hxA⟩ := member_of_support hx
  by_cases hy : y∈A
  · exact into_support hA hy
  · exact into_support (hF A hA x hxA y hy hxy) (mem_insert_self _ _)

private theorem card_le_powerset_support {n : ℕ} (F : CubeFamily n) :
    F.card ≤ 2^(support F).card := by
  have h : F ⊆ (support F).powerset := fun _ hA => mem_powerset.mpr (into_support hA)
  simpa only [card_powerset] using card_le_card h

theorem slice_out_closed {n : ℕ} {F : CubeFamily (n+1)} (hF : SubsetClosed F) (b : Bool) :
    SubsetClosed (slice b F) := by
  intro A hA B hBA
  apply mem_slice.mpr
  apply hF _ (mem_slice.mp hA)
  intro j hj
  induction j using Fin.cases with
  | zero => simpa using hj
  | succ i =>
    exact (succ_mem_insertBit b A i).mpr (hBA ((succ_mem_insertBit b B i).mp hj))

private theorem omit_support {n : ℕ} {F : CubeFamily (n+1)} (hF : SubsetClosed F) :
    support (slice false F) = tailSet (support F) := by
  ext i
  rw [tailSet_mem]
  constructor
  · intro h
    obtain ⟨A,hA,hi⟩ := member_of_support h
    exact into_support (mem_slice.mp hA) ((succ_mem_insertBit _ _ _).mpr hi)
  · intro h
    obtain ⟨B,hB,hi⟩ := member_of_support h
    have hsub : insertBit false {i} ⊆ B := by
      intro z hz
      induction z using Fin.cases with
      | zero => simp at hz
      | succ j =>
        have he : j=i := by simpa using (succ_mem_insertBit false ({i}:Finset (Fin n)) j).mp hz
        exact he.symm ▸ hi
    have hm : ({i} : Finset (Fin n)) ∈ slice false F :=
      mem_slice.mpr (hF B hB _ hsub)
    exact into_support hm (mem_singleton_self i)

theorem contains_slice_empty {n : ℕ} {F : CubeFamily (n+1)} (hF : 0 ∉ support F) :
    slice true F = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro A hA
  exact hF (into_support (mem_slice.mp hA) ((zero_mem_insertBit _ _).mpr rfl))

private theorem omit_deficient {n t : ℕ} (ht : 2 ≤ t) {F : CubeFamily (n+1)}
    (hD : SubsetClosed F) (hR : RightClosed F) (hF : missingSupport F<t) :
    missingSupport (slice false F) < t-1 := by
  by_cases h0 : 0∈support F
  · have hU : support F = univ := by
      apply eq_univ_of_forall
      intro i
      induction i using Fin.cases with
      | zero => exact h0
      | succ i => exact support_upward hR h0 (by change 0 < i.val+1; omega)
    have he : support (slice false F) = univ := by
      rw [omit_support hD,hU]
      ext i
      simp
    unfold missingSupport
    rw [he,compl_univ,card_empty]
    omega
  · have hbit : insertBit false (tailSet (support F)) = support F :=
      insertBit_tailSet (by simp [h0])
    have hCard : (support F).card = (tailSet (support F)).card := by
      calc
        (support F).card = (insertBit false (tailSet (support F))).card :=
          congrArg Finset.card hbit.symm
        _ = (tailSet (support F)).card := by simp [insertBit, liftSet]
    unfold missingSupport at hF ⊢
    rw [omit_support hD]
    rw [card_compl,Fintype.card_fin]
    rw [card_compl,Fintype.card_fin,hCard] at hF
    have hm : (tailSet (support F)).card ≤ n := by
      simpa using card_le_univ (tailSet (support F))
    omega

/-! ## Normalized family sizes -/

noncomputable def density {n : ℕ} (F : CubeFamily n) : ℝ := (F.card : ℝ)/2^n

private noncomputable def productDensity {n : ℕ} (G : Fin 3 → CubeFamily n) : ℝ :=
  ∏ j, density (G j)

theorem density_nonneg {n : ℕ} (F : CubeFamily n) : 0 ≤ density F := by
  unfold density
  positivity

theorem density_le_one {n : ℕ} (F : CubeFamily n) : density F ≤ 1 := by
  have h : F.card ≤ 2^n := by simpa [Fintype.card_fin] using card_le_univ F
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast h

private theorem productDensity_eq {n : ℕ} (G : Fin 3 → CubeFamily n) :
    productDensity G = (∏ j, ((G j).card : ℝ))/2^(3*n) := by
  unfold productDensity density
  rw [prod_div_distrib]
  simp [pow_mul,Nat.mul_comm]

private theorem productDensity_eq_zero {n : ℕ} {G : Fin 3 → CubeFamily n} {j : Fin 3}
    (h : G j = ∅) : productDensity G = 0 := by
  unfold productDensity
  exact prod_eq_zero (mem_univ j) (by simp [density,h])

private theorem productDensity_of_gt_dimension {n t : ℕ} {G : Fin 3 → CubeFamily n}
    (hG : CrossOmit t G) (ht : n<t) : productDensity G = 0 := by
  classical
  by_cases h : ∀ j, (G j).Nonempty
  · choose A hA using h
    have := hG A hA
    omega
  · push Not at h
    obtain ⟨j,hj⟩ := h
    exact productDensity_eq_zero hj

private theorem density_le_missingSupport {n t : ℕ} (F : CubeFamily n) (hF : t ≤ missingSupport F) :
    density F ≤ 1/2^t := by
  have ht : (support F).card+t ≤ n := by
    unfold missingSupport at hF
    rw [card_compl,Fintype.card_fin] at hF
    have hu : (support F).card ≤ n := by simpa using card_le_univ (support F)
    omega
  have hc : F.card * 2^t ≤ 2^n := by
    calc
      _ ≤ 2^(support F).card * 2^t := Nat.mul_le_mul_right _ (card_le_powerset_support F)
      _ = 2^((support F).card+t) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) ht
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast hc

private theorem productDensity_nondeficient {n t : ℕ} {G : Fin 3 → CubeFamily n}
    (hG : ∀ j, t ≤ missingSupport (G j)) :
    productDensity G ≤ (1/2^t : ℝ)^3 := by
  calc
    _ ≤ ∏ _j : Fin 3, (1/2^t : ℝ) :=
      prod_le_prod₀ (fun j _ => density_nonneg (G j)) (fun j _ => density_le_missingSupport _ (hG j))
    _ = _ := by simp

def deficientIndices {n : ℕ} (t : ℕ) (G : Fin 3 → CubeFamily n) : Finset (Fin 3) :=
  univ.filter fun j => missingSupport (G j) < t

@[local simp] theorem mem_deficientIndices {n t : ℕ} {G : Fin 3 → CubeFamily n} {j : Fin 3} :
    j ∈ deficientIndices t G ↔ missingSupport (G j) < t := by
  simp [deficientIndices]

private theorem deficientIndices_card_le {n t : ℕ} (G : Fin 3 → CubeFamily n) :
    (deficientIndices t G).card ≤ 3 := by
  simpa using card_le_univ (deficientIndices t G)

theorem support_full_of_zero {n : ℕ} {F : CubeFamily (n+1)}
    (hR : RightClosed F) (h0 : 0 ∈ support F) : support F = univ := by
  apply eq_univ_of_forall
  intro j
  induction j using Fin.cases with
  | zero => exact h0
  | succ i => exact support_upward hR h0 (by change 0 < i.val+1; omega)

theorem zero_mem_support_iff {n : ℕ} {F : CubeFamily (n+1)} (hR : RightClosed F) :
    0 ∈ support F ↔ missingSupport F < 1 := by
  constructor
  · intro h
    simp [missingSupport, support_full_of_zero hR h]
  · intro h
    have hc : (support F)ᶜ.card = 0 := by unfold missingSupport at h; omega
    have he : (support F)ᶜ = ∅ := card_eq_zero.mp hc
    have hs : support F = univ := by simpa using congrArg (fun (s : Finset (Fin (n+1))) => sᶜ) he
    simp [hs]

def sliceFamilies {n : ℕ} (M : Finset (Fin 3)) (G : Fin 3 → CubeFamily (n+1)) :
    Fin 3 → CubeFamily n :=
  fun j => slice (decide (j∈M)) (G j)

theorem omit_preserves_full_support {n : ℕ} {F : CubeFamily (n+1)}
    (hD : SubsetClosed F) (hR : RightClosed F) (hF : missingSupport F < 1) :
    missingSupport (slice false F) = 0 := by
  have hs := support_full_of_zero hR ((zero_mem_support_iff hR).mpr hF)
  have he : tailSet (univ : Finset (Fin (n+1))) = univ := by ext i; simp
  simp [missingSupport,omit_support hD,hs,he]

private theorem deficient_omits {n t : ℕ} {G : Fin 3 → CubeFamily (n+1)}
    (hD : ∀ j, SubsetClosed (G j)) (hR : ∀ j, RightClosed (G j))
    (M : Finset (Fin 3)) (ht : 2 ≤ t ∨ (t = 1 ∧ M.Nonempty)) :
    (deficientIndices t G).card - M.card ≤
      (deficientIndices (t+M.card-1) (sliceFamilies M G)).card := by
  have hsub : deficientIndices t G \ M ⊆ deficientIndices (t+M.card-1) (sliceFamilies M G) := by
    intro j hj
    obtain ⟨hDft,hnM⟩ := mem_sdiff.mp hj
    have hf := mem_deficientIndices.mp hDft
    rw [mem_deficientIndices, sliceFamilies, decide_eq_false hnM]
    rcases ht with h | ⟨rfl,h⟩
    · have hdef := omit_deficient h (hD j) (hR j) hf
      omega
    · have hdef := omit_preserves_full_support (hD j) (hR j) hf
      have hcard := card_pos.mpr h
      omega
  exact (le_card_sdiff M (deficientIndices t G)).trans (card_le_card hsub)

theorem density_slice_add {n : ℕ} (F : CubeFamily (n+1)) :
    density F = (density (slice true F)+density (slice false F))/2 := by
  unfold density
  rw [← add_div, ← Nat.cast_add, add_comm ((slice true F).card), slice_card_split, pow_succ, div_div]

private theorem productDensity_slices {n t : ℕ} (ht : 1 ≤ t) {G : Fin 3 → CubeFamily (n+1)}
    (hR : ∀ j, RightClosed (G j)) :
    8 * productDensity G =
      ∑ M ∈ (deficientIndices t G).powerset, productDensity (sliceFamilies M G) := by
  classical
  let a (j : Fin 3) := density (slice true (G j))
  let b (j : Fin 3) := density (slice false (G j))
  have hfact : 8 * productDensity G = ∏ j, (a j+b j) := by
    unfold productDensity
    simp only [density_slice_add]
    rw [prod_div_distrib]
    norm_num [a,b]
    ring
  rw [hfact, Finset.prod_add]
  have hpoint (M : Finset (Fin 3)) :
      (∏ j ∈ M, a j) * (∏ j ∈ univ \ M, b j) = productDensity (sliceFamilies M G) := by
    symm
    unfold productDensity
    rw [← prod_filter_mul_prod_filter_not univ (fun j => j ∈ M)]
    have hleft : univ.filter (fun j => j ∈ M) = M := by ext j; simp
    have hright : univ.filter (fun j => j ∉ M) = univ \ M := by ext j; simp
    congr 1
    · apply prod_congr hleft
      intro j hj
      simp [sliceFamilies, hj, a]
    · apply prod_congr hright
      intro j hj
      simp [sliceFamilies, (mem_sdiff.mp hj).2, b]
  simp_rw [hpoint]
  symm
  apply sum_subset
  · exact powerset_mono.mpr (subset_univ _)
  · intro M _ h
    have hns : ¬ M ⊆ deficientIndices t G := fun he => h (mem_powerset.mpr he)
    rw [Finset.not_subset] at hns
    obtain ⟨j,hj,hD⟩ := hns
    have h0 : 0 ∉ support (G j) := fun he =>
      hD (mem_deficientIndices.mpr (lt_of_lt_of_le ((zero_mem_support_iff (hR j)).mp he) ht))
    exact productDensity_eq_zero (j := j) (by simp [sliceFamilies,hj,contains_slice_empty h0])

private theorem productDensity_slices_bound {n t : ℕ} (ht : 1 ≤ t) {G : Fin 3 → CubeFamily (n+1)}
    (hR : ∀ j, RightClosed (G j)) (bound : ℕ → ℝ)
    (hbound : ∀ M ⊆ deficientIndices t G, productDensity (sliceFamilies M G) ≤ bound M.card) :
    8 * productDensity G ≤
      ∑ j ∈ range ((deficientIndices t G).card+1), (deficientIndices t G).card.choose j • bound j := by
  rw [productDensity_slices ht hR, ← sum_powerset_apply_card]
  exact sum_le_sum (fun M hM => hbound M (mem_powerset.mp hM))

/-! ## Pairs in the all-omitting slice -/

private theorem omit_pair_density {n : ℕ} {G : Fin 3 → CubeFamily (n+1)}
    (hG : CrossOmit 1 G) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h0 : 0 ∈ support (G k)) :
    density (slice false (G i)) + density (slice false (G j)) ≤ 1 := by
  classical
  obtain ⟨K,hK,h0K⟩ := member_of_support h0
  let complMap : Finset (Fin n) ↪ Finset (Fin n) := ⟨compl,compl_injective⟩
  have hd : Disjoint (slice false (G i)) ((slice false (G j)).map complMap) := by
    apply disjoint_left.mpr
    intro A hA hMap
    obtain ⟨B,hB,he⟩ := mem_map.mp hMap
    change Bᶜ = A at he
    subst A
    let original (r : Fin 3) :=
      if r=i then insertBit false Bᶜ else if r=j then insertBit false B else K
    have hmem : ∀ r, original r ∈ G r := by
      intro r
      fin_cases r <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp_all [original,mem_slice]
    have hcover : univ.biUnion original = univ := by
      apply eq_univ_of_forall
      intro x
      refine Fin.cases ?_ (fun z => ?_) x
      · exact mem_biUnion.mpr ⟨k,mem_univ _,by simpa [original,hik.symm,hjk.symm] using h0K⟩
      · by_cases hz : z∈B
        · exact mem_biUnion.mpr ⟨j,mem_univ _,by simpa [original,hij.symm] using hz⟩
        · exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [original,hz]⟩
    have hc := hG original hmem
    simp [hcover] at hc
  have hc := card_le_univ (slice false (G i) ∪ (slice false (G j)).map complMap)
  rw [card_union_of_disjoint hd,card_map,Fintype.card_finset,Fintype.card_fin] at hc
  unfold density
  rw [← add_div, div_le_iff₀ (by positivity),one_mul,← Nat.cast_add]
  exact_mod_cast hc

private theorem one_pair_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a+b ≤ 1) (hc1 : c ≤ 1) : a*b*c ≤ 1/4 := by
  have h₂ : (a+b)^2 ≤ (1:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) h 2
  have hab : a*b ≤ 1/4 := by nlinarith [sq_nonneg (a-b)]
  simpa using (mul_le_mul hab hc1 hc (by norm_num : (0:ℝ) ≤ 1/4))

private theorem two_pair_bound {a b c : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (h₁ : a+c ≤ 1) (h₂ : b+c ≤ 1) :
    a*b*c ≤ 4/27 := by
  have hprod : a*b ≤ (1-c)*(1-c) := by
    apply mul_le_mul <;> linarith
  have hmult := mul_le_mul_of_nonneg_right hprod hc
  have hsq : 0 ≤ (c-1/3)^2*(4/3-c) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

private theorem three_pair_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : a+b ≤ 1) (h₂ : a+c ≤ 1) (h₃ : b+c ≤ 1) :
    a*b*c ≤ 1/8 := by
  have hsum : a+b+c ≤ 3/2 := by linarith
  have hamgm : 27*(a*b*c) ≤ (a+b+c)^3 := by
    have h₄ : 4*a*b ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
    have h₅ := mul_le_mul_of_nonneg_right h₄ hc
    have h₆ : 0 ≤ (a+b-2*c)^2*(a+b+c*4) := mul_nonneg (sq_nonneg _) (by positivity)
    nlinarith
  have hpow := pow_le_pow_left₀ (show 0 ≤ a+b+c by positivity) hsum 3
  nlinarith

private noncomputable def omitBranchBound (d : ℕ) : ℝ :=
  match d with
  | 1 => 1/4
  | 2 => 4/27
  | 3 => 1/8
  | _ => 1

private theorem omit_branch_one {n : ℕ} {G : Fin 3 → CubeFamily (n+1)}
    (hR : ∀ j, RightClosed (G j)) (hG : CrossOmit 1 G) :
    productDensity (sliceFamilies ∅ G) ≤ omitBranchBound (deficientIndices 1 G).card := by
  let a (j : Fin 3) := density (slice false (G j))
  have hnn (j : Fin 3) : 0 ≤ a j := density_nonneg _
  have hle (j : Fin 3) : a j ≤ 1 := density_le_one _
  have hp0 (h : 0 ∈ support (G 0)) : a 1+a 2 ≤ 1 :=
    omit_pair_density hG (by decide) (by decide) (by decide) h
  have hp1 (h : 0 ∈ support (G 1)) : a 0+a 2 ≤ 1 :=
    omit_pair_density hG (by decide) (by decide) (by decide) h
  have hp2 (h : 0 ∈ support (G 2)) : a 0+a 1 ≤ 1 :=
    omit_pair_density hG (by decide) (by decide) (by decide) h
  have hcard :
      (deficientIndices 1 G).card =
        (if 0 ∈ support (G 0) then 1 else 0) +
        (if 0 ∈ support (G 1) then 1 else 0) +
        (if 0 ∈ support (G 2) then 1 else 0) := by
    rw [deficientIndices,card_eq_sum_ones,sum_filter,Fin.sum_univ_three]
    simp only [← zero_mem_support_iff (hR _)]
  rw [hcard,productDensity,Fin.prod_univ_three]
  change a 0*a 1*a 2 ≤ _
  by_cases h0 : 0 ∈ support (G 0) <;>
    by_cases h1 : 0 ∈ support (G 1) <;>
    by_cases h2 : 0 ∈ support (G 2) <;>
    simp only [ite_eq_left, h0, h1, h2, omitBranchBound, Nat.reduceAdd]
  · exact three_pair_bound (hnn 0) (hnn 1) (hnn 2) (hp2 h2) (hp1 h1) (hp0 h0)
  · simpa [mul_left_comm,mul_comm,mul_assoc] using
      two_pair_bound (hnn 0) (hnn 1) (hnn 2) (hle 2) (hp1 h1) (hp0 h0)
  · simpa [mul_left_comm,mul_comm,mul_assoc] using
      two_pair_bound (hnn 0) (hnn 2) (hnn 1) (hle 1) (hp2 h2) (by simpa [add_comm] using hp0 h0)
  · simpa [mul_left_comm,mul_comm,mul_assoc] using
      one_pair_bound (hnn 1) (hnn 2) (hnn 0) (hp0 h0) (hle 0)
  · simpa [mul_left_comm,mul_comm,mul_assoc] using
      two_pair_bound (hnn 1) (hnn 2) (hnn 0) (hle 0)
        (by simpa [add_comm] using hp2 h2) (by simpa [add_comm] using hp1 h1)
  · simpa [mul_left_comm,mul_comm,mul_assoc] using
      one_pair_bound (hnn 0) (hnn 2) (hnn 1) (hp1 h1) (hle 1)
  · exact one_pair_bound (hnn 0) (hnn 1) (hnn 2) (hp2 h2) (hle 2)
  · simpa using mul_le_mul (mul_le_mul (hle 0) (hle 1) (hnn 1) (by norm_num))
      (hle 2) (hnn 2) (by norm_num : (0:ℝ) ≤ 1*1)

/-! ## Numerical induction bounds -/

private noncomputable def densityTailBound (t : ℕ) : ℝ := (1/512)/(6/25)^2*(6/25)^(t-1)

private theorem densityTailBound_nonneg (t : ℕ) : 0 ≤ densityTailBound t := by
  unfold densityTailBound
  positivity

private theorem densityTailBound_succ {t : ℕ} (ht : 1 ≤ t) :
    densityTailBound (t+1) = densityTailBound t*(6/25) := by
  unfold densityTailBound
  rw [show t+1-1=(t-1)+1 by omega,pow_succ (6/25:ℝ) (t-1),mul_assoc]

private noncomputable def densityLimit (t d : ℕ) : ℝ :=
  match t with
  | 0 => 1
  | 1 => match d with
    | 0 => 1/8
    | 1 => 3/64
    | _ => 33/1000
  | 2 => if d=0 then 1/64 else densityTailBound t
  | _ => densityTailBound t

private noncomputable def branchLimit (t d m : ℕ) : ℝ :=
  if t=1 ∧ m=0 then omitBranchBound d
  else densityLimit (t+m-1) (d-m)

private theorem densityLimit_large {t : ℕ} (ht : 3 ≤ t) (d : ℕ) :
    densityLimit t d = densityTailBound t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm 3 k]
  rfl

private theorem densityLimit_nonneg {t d : ℕ} (ht : 1 ≤ t) (hd : d ≤ 3) :
    0 ≤ densityLimit t d := by
  by_cases h : 3 ≤ t
  · rw [densityLimit_large h]
    exact densityTailBound_nonneg _
  · have ht' : t ≤ 2 := by omega
    interval_cases t <;> interval_cases d <;> norm_num [densityLimit,densityTailBound]

private theorem densityLimit_antitone {t d e : ℕ} (ht : 1 ≤ t) (hle : d ≤ e) (he : e ≤ 3) :
    densityLimit t e ≤ densityLimit t d := by
  by_cases h : 3 ≤ t
  · rw [densityLimit_large h, densityLimit_large h]
  · have ht' : t ≤ 2 := by omega
    have hd : d ≤ 3 := hle.trans he
    interval_cases t <;> interval_cases d <;> interval_cases e <;>
      norm_num [densityLimit,densityTailBound] at hle ⊢

private theorem densityTailBound_cube {t : ℕ} (ht : 3 ≤ t) : (1/2^t : ℝ)^3 ≤ densityTailBound t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => norm_num [densityTailBound]
  | succ j ih =>
    rw [Nat.add_succ,densityTailBound_succ (by omega)]
    calc
      _ = (1/2^(3+j) : ℝ)^3*(1/8) := by
        rw [pow_succ (2:ℝ) (3+j)]
        ring
      _ ≤ densityTailBound (3+j)*(1/8) := mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (densityTailBound_nonneg _)

private theorem densityLimit_no_deficient {t : ℕ} (ht : 1 ≤ t) :
    (1/2^t : ℝ)^3 ≤ densityLimit t 0 := by
  by_cases h : 3 ≤ t
  · rw [densityLimit_large h]
    exact densityTailBound_cube h
  · have ht' : t≤2 := by omega
    interval_cases t <;> norm_num [densityLimit]

private theorem weight_small {t d : ℕ} (ht : 1 ≤ t) (ht₂ : t ≤ 2)
    (hd : 1 ≤ d) (hd₃ : d ≤ 3) :
    (∑ j ∈ range (d+1), d.choose j • branchLimit t d j) ≤ 8*densityLimit t d := by
  interval_cases t <;> interval_cases d <;>
    norm_num [sum_range_succ,branchLimit,densityLimit,omitBranchBound,densityTailBound,Nat.choose,nsmul_eq_mul]

private theorem branchLimit_large {t d m : ℕ} (ht : 3 ≤ t) (hd : 1 ≤ d) :
    branchLimit t d m = densityTailBound (t+m-1) := by
  rw [branchLimit,ite_eq_right (by omega : ¬ (t = 1 ∧ m = 0))]
  by_cases h : 3≤t+m-1
  · exact densityLimit_large h _
  · have ht' : t=3 := by omega
    have hm : m=0 := by omega
    subst t
    subst m
    simp [densityLimit,show ¬ d=0 by omega]

private theorem weight_large {t d : ℕ} (ht : 3 ≤ t) (hd : 1 ≤ d) (hd₃ : d ≤ 3) :
    (∑ j ∈ range (d+1), d.choose j • branchLimit t d j) ≤ 8*densityLimit t d := by
  simp_rw [branchLimit_large ht hd]
  rw [densityLimit_large ht]
  have h₀ : densityTailBound (t+0-1) = densityTailBound (t-1) := by simp
  have h₁ : densityTailBound (t+1-1) = densityTailBound (t-1)*(6/25) := by
    rw [show t+1-1=(t-1)+1 by omega,densityTailBound_succ (by omega)]
  have h₂ : densityTailBound (t+2-1) = densityTailBound (t-1)*(6/25)^2 := by
    rw [show t+2-1=(t+1-1)+1 by omega,densityTailBound_succ (by omega),h₁]
    ring
  have h₃ : densityTailBound (t+3-1) = densityTailBound (t-1)*(6/25)^3 := by
    rw [show t+3-1=(t+2-1)+1 by omega,densityTailBound_succ (by omega),h₂]
    ring
  have ht' : densityTailBound t = densityTailBound (t-1)*(6/25) := by
    rw [← h₁, Nat.add_sub_cancel]
  have hh₂ : densityTailBound (t+1) = densityTailBound (t-1)*(6/25)^2 := by
    rw [← h₂]
    congr 1
  have hh₃ : densityTailBound (t+2) = densityTailBound (t-1)*(6/25)^3 := by
    rw [← h₃]
    congr 1
  have hnon := densityTailBound_nonneg (t-1)
  interval_cases d <;>
    norm_num [sum_range_succ,Nat.choose,nsmul_eq_mul,h₀,h₁,h₂,h₃,ht',hh₂,hh₃] <;>
    linarith only [hnon]

private theorem shifted_density_limit {n t : ℕ} (ht : 1 ≤ t) {G : Fin 3 → CubeFamily n}
    (hD : ∀ j, SubsetClosed (G j)) (hR : ∀ j, RightClosed (G j)) (hG : CrossOmit t G) :
    productDensity G ≤ densityLimit t (deficientIndices t G).card := by
  induction n generalizing t with
  | zero =>
    rw [productDensity_of_gt_dimension hG (by omega)]
    exact densityLimit_nonneg ht (deficientIndices_card_le G)
  | succ n ih =>
    let d := (deficientIndices t G).card
    have hd : d ≤ 3 := deficientIndices_card_le G
    change productDensity G ≤ densityLimit t d
    by_cases h0 : d=0
    · rw [h0]
      have hs (j : Fin 3) : t ≤ missingSupport (G j) := by
        by_contra! h
        have hmem := (mem_deficientIndices (G := G)).mpr h
        rw [card_eq_zero.mp h0] at hmem
        exact notMem_empty _ hmem
      exact (productDensity_nondeficient hs).trans (densityLimit_no_deficient ht)
    have hb (M : Finset (Fin 3)) (hM : M⊆deficientIndices t G) :
        productDensity (sliceFamilies M G) ≤ branchLimit t d M.card := by
      by_cases he : t=1 ∧ M.card=0
      · obtain ⟨rfl,hM0⟩ := he
        rw [card_eq_zero.mp hM0]
        simpa [branchLimit,d] using omit_branch_one hR hG
      · have hnon : 2 ≤ t ∨ t=1 ∧ M.Nonempty := by
          rw [←card_pos]
          omega
        have hpos : 1 ≤ t+M.card-1 := by omega
        have hl := deficient_omits hD hR M hnon
        rw [branchLimit,ite_eq_right he]
        have hpart := ih hpos (fun j => slice_out_closed (hD j) _)
          (fun j => slice_rightClosed (hR j) _) (slices_cross ht hR hG M)
        exact hpart.trans (densityLimit_antitone hpos hl (deficientIndices_card_le _))
    have hs := productDensity_slices_bound ht hR (branchLimit t d) hb
    have hd₁ : 1 ≤ d := by omega
    have hw :=
      if h : t≤2 then weight_small ht h hd₁ hd
      else weight_large (by omega) hd₁ hd
    linarith [hs.trans hw]

/-- Product-density bounds for three shifted downsets with a prescribed cross-union deficit. -/
theorem shifted_product_density_bound {n t : ℕ} (ht : 1 ≤ t) {G : Fin 3 → CubeFamily n}
    (hD : ∀ j, ∀ A ∈ G j, ∀ B ⊆ A, B ∈ G j)
    (hR : ∀ j, RightClosed (G j)) (hG : CrossOmit t G) :
    (∏ j : Fin 3, ((G j).card : ℝ) / 2^n) ≤
      (if t = 1 then 1/8 else if t = 2 then 1/64 else (1/512)*(6/25)^(t-3)) := by
  change productDensity G ≤ _
  have h := shifted_density_limit ht hD hR hG
  by_cases he : 3 ≤ t
  · rw [densityLimit_large he] at h
    have htail : densityTailBound t = (1/512 : ℝ)*(6/25)^(t-3) := by
      rw [densityTailBound,show t-1=(t-3)+2 by omega,pow_add]
      ring
    rw [ite_eq_right (by omega : t ≠ 1),ite_eq_right (by omega : t ≠ 2)]
    rwa [htail] at h
  · have hd := deficientIndices_card_le (t := t) G
    generalize (deficientIndices t G).card = d at h hd
    have hsmall : t ≤ 2 := by omega
    interval_cases t <;> interval_cases d <;>
      norm_num [densityLimit,densityTailBound] at h ⊢ <;> linarith

private theorem shifted_two_density {n : ℕ} {G : Fin 3 → CubeFamily n}
    (hD : ∀ j, SubsetClosed (G j)) (hR : ∀ j, RightClosed (G j)) (hG : CrossOmit 2 G) :
    productDensity G ≤ 1/64 ∧
      (productDensity G = 1/64 → (deficientIndices 2 G).card = 0) := by
  have h := shifted_density_limit (by decide : 1 ≤ 2) hD hR hG
  cases hh : (deficientIndices 2 G).card with
  | zero => exact ⟨by simpa [hh,densityLimit] using h,fun _ => rfl⟩
  | succ k =>
    have hb : productDensity G ≤ 11/1000 :=
      (show productDensity G ≤ densityTailBound 2 from by
        simpa [hh,densityLimit] using h).trans (by norm_num [densityTailBound])
    constructor
    · linarith
    · intro he
      linarith

private theorem productDensity_eq_card {n : ℕ} (G : Fin 3 → CubeFamily n) :
    productDensity G = (productCard G : ℝ)/2^(3*n) := by
  rw [productDensity_eq, productCard, Nat.cast_prod]

private theorem bound_from_density {n : ℕ} (hn : 2 ≤ n) {G : Fin 3 → CubeFamily n}
    (hh : productDensity G ≤ 1/64) : productCard G ≤ (2^(n-2))^3 := by
  have hp : (2:ℝ)^(3*n) = ((2:ℝ)^(n-2))^3*64 := by
    calc
      _ = (2:ℝ)^((n-2)*3+6) := by congr 1; omega
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  rw [productDensity_eq_card, div_le_iff₀ (by positivity),hp] at hh
  have he : (productCard G : ℝ) ≤ ((2:ℝ)^(n-2))^3 := by nlinarith
  exact_mod_cast he

private theorem density_of_card_eq {n : ℕ} (hn : 2 ≤ n) {G : Fin 3 → CubeFamily n}
    (h : productCard G = (2^(n-2))^3) : productDensity G = 1/64 := by
  have hp : (2:ℝ)^(3*n) = ((2:ℝ)^(n-2))^3*64 := by
    calc
      _ = (2:ℝ)^((n-2)*3+6) := by congr 1; omega
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  rw [productDensity_eq_card, div_eq_iff (by positivity), h,hp]
  push_cast
  ring

private theorem choose_maximal_of_no_deficient {n : ℕ} (hn : 2 ≤ n) {G : Fin 3 → CubeFamily n}
    (hd : (deficientIndices 2 G).card = 0) (he : productCard G = (2^(n-2))^3) :
    ∀ j, ∃ A ∈ G j, A.card = n-2 := by
  have hno (j : Fin 3) : 2 ≤ missingSupport (G j) := by
    by_contra! h
    have hm : j ∈ deficientIndices 2 G := mem_deficientIndices.mpr h
    exact notMem_empty j (card_eq_zero.mp hd ▸ hm)
  have hsize (j : Fin 3) : (support (G j)).card ≤ n-2 := by
    have h := hno j
    unfold missingSupport at h
    rw [card_compl,Fintype.card_fin] at h
    omega
  have hb (j : Fin 3) : (G j).card ≤ 2^(n-2) :=
    (card_le_powerset_support _).trans (Nat.pow_le_pow_right (by decide) (hsize j))
  have hfull (j : Fin 3) : (G j).card = 2^(n-2) := by
    apply le_antisymm (hb j)
    by_contra! hlt
    have hnon (i : Fin 3) : 0 < (G i).card := by
      by_contra! hnz
      have hz : productCard G = 0 :=
        prod_eq_zero (mem_univ i) (by omega)
      have he' : 0 < ((2:ℕ)^(n-2))^3 := by positivity
      omega
    have hp := prod_lt_prod₀ (s := (univ : Finset (Fin 3)))
      (fun i _ => hnon i) (fun i _ => hb i) ⟨j,mem_univ _,hlt⟩
    simp only [prod_const,card_univ,Fintype.card_fin] at hp
    change productCard G < (2^(n-2))^3 at hp
    omega
  intro j
  have hcard : (support (G j)).card = n-2 := by
    apply le_antisymm (hsize j)
    by_contra! hlt
    have hm := card_le_powerset_support (G j)
    rw [hfull] at hm
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide) hlt)) hm
  have hs : G j ⊆ (support (G j)).powerset := fun _ h => mem_powerset.mpr (into_support h)
  have heq : G j = (support (G j)).powerset := by
    refine eq_of_subset_of_card_le hs ?_
    rw [card_powerset,hcard,hfull]
  refine ⟨support (G j),?_ ,hcard⟩
  have hm : support (G j) ∈ (support (G j)).powerset := mem_powerset.mpr (Subset.refl _)
  exact (congrArg (fun S : CubeFamily n => support (G j) ∈ S) heq).mpr hm

private theorem shifted_maximal_or_lt {n : ℕ} (hn : 2 ≤ n) {G : Fin 3 → CubeFamily n}
    (hD : ∀ j, SubsetClosed (G j)) (hR : ∀ j, RightClosed (G j)) (hG : CrossOmit 2 G) :
    productCard G ≤ (2^(n-2))^3 ∧
      (productCard G = (2^(n-2))^3 → ∀ j, ∃ A ∈ G j, A.card = n-2) := by
  obtain ⟨hb,he⟩ := shifted_two_density hD hR hG
  exact ⟨bound_from_density hn hb, fun hc =>
    choose_maximal_of_no_deficient hn (he (density_of_card_eq hn hc)) hc⟩

private theorem right_closed_product_bound {n : ℕ} (hn : 2 ≤ n)
    {F : Fin 3 → CubeFamily n} (hF : CrossOmit 2 F) (hR : ∀ j, RightClosed (F j)) :
    productCard F ≤ (2^(n-2))^3 ∧
      (productCard F = (2^(n-2))^3 → ∀ j, ∃ A ∈ F j, A.card = n-2) := by
  let C (j : Fin 3) := subsetClosure (F j)
  have hsub : ∀ j, F j ⊆ C j := fun j => subset_subsetClosure (F j)
  have hc : productCard F ≤ productCard C := by
    unfold productCard
    exact prod_le_prod (fun j _ => card_le_card (hsub j))
  obtain ⟨hb,he⟩ := shifted_maximal_or_lt hn (fun j => subsetClosure_closed (F j))
    (fun j => subsetClosure_rightClosed (hR j)) (subsetClosure_cross hF)
  change productCard C ≤ _ at hb
  refine ⟨hc.trans hb,fun hEq j => ?_⟩
  have hce : productCard C = (2^(n-2))^3 := le_antisymm hb (hEq ▸ hc)
  obtain ⟨A,hA,hcard⟩ := he hce j
  obtain ⟨B,hB,hAB⟩ := mem_subsetClosure.mp hA
  have hnz (i : Fin 3) : (F i).Nonempty := by
    by_contra hEmpty
    have hz : productCard F = 0 :=
      prod_eq_zero (mem_univ i) (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hEmpty))
    have hp : 0 < ((2:ℕ)^(n-2))^3 := by positivity
    omega
  choose T hT using hnz
  let S (i : Fin 3) := if i=j then B else T i
  have hS (i : Fin 3) : S i ∈ F i := by by_cases hi : i=j <;> simp_all [S]
  have hcover : B ⊆ univ.biUnion S :=
    fun _ hx => mem_biUnion.mpr ⟨j,mem_univ _,by simpa [S] using hx⟩
  have hLower := card_le_card hAB
  have hUpper := card_le_card hcover
  have hDef := hF S hS
  exact ⟨B,hB,by omega⟩

/-- The largest possible product for three cross two-union families on `Fin n`. -/
def sharpProductLimit (n : ℕ) : ℕ := if 2 ≤ n then (2^(n-2))^3 else 0

/-- Equality at the positive product bound supplies a member of size
`n - 2` in each original family. -/
theorem cross_two_bound_and_maximal {n : ℕ} {G : Fin 3 → CubeFamily n} (hG : CrossOmit 2 G) :
    productCard G ≤ sharpProductLimit n ∧
      (2 ≤ n → productCard G = sharpProductLimit n →
        ∀ j, ∃ A ∈ G j, A.card = n-2) := by
  classical
  by_cases hn : 2 ≤ n
  · simp only [sharpProductLimit,ite_eq_left hn]
    obtain ⟨C,hC,hR,hcard,_,hpre⟩ := compress_to_rightClosed hG
    obtain ⟨hb,he⟩ := right_closed_product_bound hn hC hR
    refine ⟨hcard ▸ hb,fun _ h j => ?_⟩
    obtain ⟨A,hA,hSize⟩ := he (hcard.trans h) j
    obtain ⟨B,hB,hBA⟩ := hpre j A hA
    exact ⟨B,hB,hBA.trans hSize⟩
  · have h := (family_walk_product hG).2.1 (by omega)
    simp [sharpProductLimit,hn,h]

end D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
