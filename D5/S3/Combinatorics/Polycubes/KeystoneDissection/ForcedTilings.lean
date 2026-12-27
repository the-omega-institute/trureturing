/- GID: D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedTilings
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For positive dimensions other than two, scaled chairs and orthants have one tiling. -/

/-
admission_basis: escape-witness
IsHierarchicalDissection: definition.  Consumers: `isHierarchicalDissection_iff`, CongruentScales.
isHierarchicalDissection_iff: content.  escape_witness: the pieces of one level that lie in a piece
  of the next level form a tiling of a doubled chair.  Consumers: CongruentScales.
isTiling_iterate_double_notched_iff: content, by the doubling theorem.  Consumers: PlaneTilings,
  CongruentScales, ChairAddresses.
isTiling_orthant_iff: content.  escape_witness: a tiling of the orthant is a `k`-fold dissection for
  every `k`, and its first `k` scales are fixed by the corner piece.
-/

module

public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedPiece
public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.Doubling
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Tactic
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedPiece
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.Doubling

/-!
# Regions with exactly one tiling by unit chairs

* `isHierarchicalDissection_iff`: for `d ≥ 1` the step-by-step dissection of `2^k K_o`, in which
  every chair of scale `2^(j+1)` is split into chairs of scale `2^j`, is unique.
* `isTiling_iterate_double_notched_iff`, `isTiling_orthant_iff`: for `d ≥ 1`, `d ≠ 2`, the tilings
  of `2^k K_o` and of the orthant are unique. No hierarchy is assumed.

Two private lemmas are used in other modules. For `d ≥ 1`, `d ≠ 2`, the cube of side `2^k` without
one cell has one tiling; PlaneTilings adds the plane and gives the exact range. For `d ≥ 3` no box
with integer sides has a tiling by unit chairs; CongruentScales extends this to boxes with real
sides.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Set
open scoped Pointwise

namespace D5.S3.Combinatorics.Polycubes.KeystoneDissection

variable {d : ℕ}

/-! ### Iterated doubling -/

private theorem double_subset_double {F G : Set (Cell d)} : double F ⊆ double G ↔ F ⊆ G := by
  constructor
  · intro h z hz
    have h0 : (2 : ℤ) • z ∈ box ((2 : ℤ) • z) := fun i => Or.inl rfl
    obtain ⟨z', hz', hb⟩ := mem_double.1 (h (mem_double.2 ⟨z, hz, h0⟩))
    exact evenBox_unique h0 hb ▸ hz'
  · intro h x hx
    obtain ⟨z, hz, hb⟩ := mem_double.1 hx
    exact mem_double.2 ⟨z, h hz, hb⟩

private theorem double_injective : Function.Injective (double (d := d)) := fun _ _ h =>
  (double_subset_double.1 h.subset).antisymm (double_subset_double.1 h.symm.subset)

private theorem double_sUnion (S : Set (Set (Cell d))) : double (⋃₀ S) = ⋃₀ (double '' S) := by
  ext x
  simp only [mem_double, mem_sUnion, mem_image]
  constructor
  · rintro ⟨z, ⟨t, ht, hz⟩, hx⟩
    exact ⟨_, ⟨t, ht, rfl⟩, mem_double.2 ⟨z, hz, hx⟩⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩
    obtain ⟨z, hz, hx⟩ := mem_double.1 hx
    exact ⟨z, ⟨t, ht, hz⟩, hx⟩

private theorem disjoint_double {F G : Set (Cell d)} :
    Disjoint (double F) (double G) ↔ Disjoint F G := by
  simp only [Set.disjoint_left]
  constructor
  · intro h z hz hz'
    have h0 : (2 : ℤ) • z ∈ box ((2 : ℤ) • z) := fun i => Or.inl rfl
    exact h (mem_double.2 ⟨z, hz, h0⟩) (mem_double.2 ⟨z, hz', h0⟩)
  · intro h x hx hx'
    obtain ⟨z, hz, hb⟩ := mem_double.1 hx
    obtain ⟨z', hz', hb'⟩ := mem_double.1 hx'
    exact h hz (evenBox_unique hb hb' ▸ hz')

private theorem iterate_double_injective (j : ℕ) : Function.Injective (double (d := d))^[j] :=
  double_injective.iterate j

/-- Scaling by `2^j` commutes with unions. -/
private theorem iterate_double_sUnion (j : ℕ) (S : Set (Set (Cell d))) :
    double^[j] (⋃₀ S) = ⋃₀ (double^[j] '' S) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, double_sUnion, ← image_comp, ← Function.iterate_succ']

/-- Two regions are disjoint if and only if their multiples by `2^j` are. -/
private theorem disjoint_iterate_double (j : ℕ) {F G : Set (Cell d)} :
    Disjoint (double^[j] F) (double^[j] G) ↔ Disjoint F G := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', disjoint_double, ih]

/-- The `k`-fold dissection of a tiling of `F` is a tiling of `2^k F`. -/
private theorem isTiling_iterate (hd : 0 < d) {τ : Set (Set (Cell d))} {F : Set (Cell d)}
    (h : IsTiling τ F) (k : ℕ) : IsTiling (dissect^[k] τ) (double^[k] F) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact isTiling_dissect hd ih

/-! ### Step-by-step dissections -/

/-- A step-by-step dissection of `2^k K_o`. The level `T j` is a partition of `2^k K_o` into chairs
of scale `2^j`, that is, into sets `2^j t` with `t` a unit chair; the level `T k` has the single
piece `2^k K_o`; every piece of level `j + 1` is split into pieces of level `j`. -/
structure IsHierarchicalDissection (k : ℕ) (o : Cell d) (T : ℕ → Set (Set (Cell d))) : Prop where
  /-- the coarsest level is the whole chair -/
  top : T k = {double^[k] (notched o)}
  /-- the pieces of level `j` are chairs of scale `2^j` -/
  scale : ∀ j ≤ k, ∀ P ∈ T j, ∃ t, IsChair t ∧ P = double^[j] t
  /-- different pieces of one level are disjoint -/
  disjoint : ∀ j ≤ k, (T j).PairwiseDisjoint id
  /-- every level fills the whole chair -/
  cover : ∀ j ≤ k, ⋃₀ T j = double^[k] (notched o)
  /-- every piece of level `j + 1` is a union of pieces of level `j` -/
  refine : ∀ j < k, ∀ P ∈ T (j + 1), ∃ S ⊆ T j, ⋃₀ S = P

/-- **Step-by-step dissections are unique.** For all `d ≥ 1`, `k ≥ 0` and `o ∈ Q` the step-by-step
dissection of `2^k K_o` exists and is unique. Its level `j` consists of the chairs `2^j t`, where
`t` runs through the result of `k - j` steps of the rule `dissect`. -/
theorem isHierarchicalDissection_iff (hd : 0 < d) (k : ℕ) {o : Cell d} (ho : o ∈ block d)
    {T : ℕ → Set (Set (Cell d))} :
    IsHierarchicalDissection k o T ↔
      ∀ j ≤ k, T j = double^[j] '' (dissect^[k - j] {notched o}) := by
  have hK : IsChair (notched o) := zero_vadd (Cell d) (notched o) ▸ isChair_vadd_notched ho
  have hA := isTiling_iterate hd (isTiling_singleton hK)
  constructor
  · intro h
    suffices H : ∀ i ≤ k, T (k - i) = double^[k - i] '' (dissect^[i] {notched o}) by
      intro j hj
      have := H (k - j) (by omega)
      rwa [Nat.sub_sub_self hj] at this
    intro i
    induction i with
    | zero => intro _; simpa using h.top
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      obtain ⟨j, hj⟩ : ∃ j, k = i + 1 + j := ⟨k - (i + 1), by omega⟩
      have e1 : k - i = j + 1 := by omega
      have e2 : k - (i + 1) = j := by omega
      rw [e1] at ih
      rw [e2]
      let A' : Set (Set (Cell d)) := {t | IsChair t ∧ double^[j] t ∈ T j}
      have himg : T j = double^[j] '' A' := by
        ext P
        constructor
        · intro hP
          obtain ⟨t, ht, rfl⟩ := h.scale j (by omega) P hP
          exact ⟨t, ⟨ht, hP⟩, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact ht.2
      have hdisj : ∀ S ⊆ A', S.PairwiseDisjoint id := by
        intro S hS t ht t' ht' hne
        exact (disjoint_iterate_double j).1 (h.disjoint j (by omega) (hS ht).2 (hS ht').2
          ((iterate_double_injective j).ne hne))
      have hA' : IsTiling A' (double^[i + 1] (notched o)) := by
        refine ⟨fun t ht => ht.1, hdisj _ subset_rfl, iterate_double_injective j ?_⟩
        rw [iterate_double_sUnion, ← himg, h.cover j (by omega), hj, ← Function.iterate_add_apply,
          Nat.add_comm j]
      rw [himg, IsTiling.eq_of_subset hd (hA (i + 1)) hA']
      rw [Function.iterate_succ_apply']
      rintro P ⟨w, n, hn, hs, hP⟩
      obtain ⟨S, hS, hSP⟩ := h.refine j (by omega) (double^[j + 1] (w +ᵥ notched n))
        (ih ▸ mem_image_of_mem _ hs)
      have hS' : IsTiling (A' ∩ {t | double^[j] t ∈ S}) (double (w +ᵥ notched n)) := by
        refine ⟨fun t ht => ht.1.1, hdisj _ inter_subset_left, iterate_double_injective j ?_⟩
        rw [iterate_double_sUnion, ← Function.iterate_succ_apply, ← hSP]
        congr 1
        ext P
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ht.2
        · intro hP
          obtain ⟨t, ht, rfl⟩ := himg ▸ hS hP
          exact ⟨t, ⟨ht, hP⟩, rfl⟩
      rw [isTiling_double_chair_iff hd (isChair_vadd_notched hn)] at hS'
      have : P ∈ dissect {w +ᵥ notched n} := ⟨w, n, hn, rfl, hP⟩
      rw [← hS'] at this
      exact this.1
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using h k le_rfl
    · intro j hj P hP
      obtain ⟨t, ht, rfl⟩ := h j hj ▸ hP
      exact ⟨t, (hA _).chair t ht, rfl⟩
    · intro j hj P hP Q hQ hne
      obtain ⟨t, ht, rfl⟩ := h j hj ▸ hP
      obtain ⟨t', ht', rfl⟩ := h j hj ▸ hQ
      exact (disjoint_iterate_double j).2 ((hA _).disjoint ht ht' fun e => hne (by rw [e]))
    · intro j hj
      rw [h j hj, ← iterate_double_sUnion, (hA _).cover, ← Function.iterate_add_apply,
        Nat.add_sub_cancel' hj]
    · intro j hj P hP
      obtain ⟨t, ht, rfl⟩ := h (j + 1) hj ▸ hP
      refine ⟨double^[j] '' (dissect {t}), ?_, ?_⟩
      · rw [h j hj.le, show k - j = k - (j + 1) + 1 by omega, Function.iterate_succ_apply']
        exact image_mono (dissect_mono (singleton_subset_iff.2 ht))
      · rw [← iterate_double_sUnion, (isTiling_dissect hd (isTiling_singleton
          ((hA _).chair t ht))).cover, Function.iterate_succ_apply]

/-! ### Uniqueness without a hierarchy -/

/-- The chair `K_o` is bounded below in every coordinate direction. -/
private theorem halfBounded_notched (o : Cell d) (i : Fin d) :
    BddBelow ((fun z : Cell d => z i) '' notched o) ∨
      BddAbove ((fun z : Cell d => z i) '' notched o) := by
  refine Or.inl ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have := hx.1 i
  simp only
  omega

/-- **The scaled chair has one tiling.** Let `d ≥ 1`, and let `d ≠ 2` or `k ≤ 1`. The chair
`2^k K_o` has exactly one tiling by unit chairs, the result of `k` keystone dissections. No
hierarchy is assumed of the tiling. -/
theorem isTiling_iterate_double_notched_iff (hd : 0 < d) {k : ℕ} (hk : d ≠ 2 ∨ k ≤ 1) {o : Cell d}
    (ho : o ∈ block d) {τ : Set (Set (Cell d))} :
    IsTiling τ (double^[k] (notched o)) ↔ τ = dissect^[k] {notched o} := by
  have hK := isChair_notched ho
  rcases hk with hd2 | hk
  · have h := iterate_dissect_bijOn hd2 (halfBounded_notched o) k
    constructor
    · intro hτ
      obtain ⟨τ', h1, rfl⟩ := h.surjOn hτ
      rw [(isTiling_chair_iff hd hK).1 h1]
    · rintro rfl
      exact h.mapsTo (isTiling_singleton hK)
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact isTiling_chair_iff hd hK
    · exact isTiling_double_chair_iff hd hK

/-- The cube of side `2^k` with smallest corner `0`. -/
private def cubeCells (d k : ℕ) : Set (Cell d) := {x | ∀ i, 0 ≤ x i ∧ x i < 2 ^ k}

private theorem finite_cubeCells (d k : ℕ) : (cubeCells d k).Finite :=
  (Set.Finite.pi' (t := fun _ : Fin d => Ico (0 : ℤ) (2 ^ k)) fun _ =>
    finite_Ico _ _).subset fun _ hx i => hx i

private theorem cubeCells_zero_diff {y : Cell d} (hy : y ∈ cubeCells d 0) :
    cubeCells d 0 \ {y} = ∅ := by
  refine sdiff_eq_empty.2 fun x hx => funext fun i => ?_
  have h1 := hx i
  have h2 := hy i
  rw [pow_zero] at h1 h2
  omega

/-- The cube of side `2^(k+1)` is the doubled cube of side `2^k`. -/
private theorem cubeCells_succ (k : ℕ) : cubeCells d (k + 1) = double (cubeCells d k) := by
  ext x
  rw [mem_double_iff]
  refine forall_congr' fun i => ?_
  rw [pow_succ]
  generalize (2 : ℤ) ^ k = c
  dsimp only
  omega

/-- For `d ≥ 1`, `d ≠ 2`, the cube of side `2^k` without any one of its cells has exactly one
tiling by unit chairs. -/
private theorem existsUnique_isTiling_cube_diff (hd : 0 < d) (hd2 : d ≠ 2) (k : ℕ) {y : Cell d}
    (hy : y ∈ cubeCells d k) : ∃! τ, IsTiling τ (cubeCells d k \ {y}) := by
  induction k generalizing y with
  | zero =>
    rw [cubeCells_zero_diff hy]
    exact ⟨∅, (isTiling_empty_iff hd).2 rfl, fun τ h => (isTiling_empty_iff hd).1 h⟩
  | succ k ih =>
    rw [cubeCells_succ] at hy ⊢
    have hz₀ := mem_double_iff.1 hy
    have hy' : y ∈ ((2 : ℤ) • fun i => y i / 2) +ᵥ block d := by
      rw [vadd_block]
      intro i
      simp only [Pi.smul_apply, smul_eq_mul]
      omega
    have hb := insert_dissect_bijOn hd hd2 (finite_cubeCells d k) hz₀ hy'
    obtain ⟨τ, h1, h2⟩ := ih hz₀
    refine ⟨_, hb.mapsTo h1, fun τ' h' => ?_⟩
    obtain ⟨τ'', h3, rfl⟩ := hb.surjOn h'
    rw [h2 τ'' h3]

private theorem notched_one_mem_dissect {τ : Set (Set (Cell d))} {m : Cell d}
    (hm : m ∈ box (0 : Cell d)) (h0 : (0 : Cell d) ≠ m) (h : chair 0 m ∈ τ) :
    notched (1 : Cell d) ∈ dissect τ := by
  refine mem_dissect.2 ⟨0, m, hm, h, Or.inr ⟨0, ⟨fun i => Or.inl rfl, h0⟩, ?_⟩⟩
  rw [← zero_vadd (Cell d) (notched (1 : Cell d)), vadd_notched]
  simp

/-- The hierarchical tilings of `K, 2K, 4K, …` with `K = K_{(1,…,1)}` increase. -/
private theorem monotone_iterate_dissect_notched_one :
    Monotone fun k => dissect^[k] {notched (1 : Cell d)} := by
  have h0 : ({notched (1 : Cell d)} : Set (Set (Cell d))) ⊆ dissect {notched 1} := by
    rw [singleton_subset_iff]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨0, 1, one_mem_block, zero_vadd _ _, Or.inl (by
        rw [Subsingleton.elim ((2 : ℤ) • (0 : Cell 0) + 1) 0, zero_vadd])⟩
    refine notched_one_mem_dissect (m := 1) (fun i => Or.inr rfl) (fun h => ?_) ?_
    · simpa using congrFun h ⟨0, hd⟩
    · rw [← zero_vadd (Cell d) (notched (1 : Cell d)), vadd_notched, zero_add]
      rfl
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero => exact h0
  | succ k ih =>
    simp only [Function.iterate_succ_apply'] at ih ⊢
    exact dissect_mono ih

/-- For `d ≥ 1`, `d ≠ 2`, the orthant `ℕ^d` has only one tiling by unit chairs. -/
private theorem isTiling_orthant_iff_iUnion (hd : 0 < d) (hd2 : d ≠ 2) {τ : Set (Set (Cell d))} :
    IsTiling τ {x : Cell d | ∀ i, 0 ≤ x i} ↔ τ = ⋃ k, dissect^[k] {notched (1 : Cell d)} := by
  set O : Set (Cell d) := {x | ∀ i, 0 ≤ x i} with hO
  have hK := isTiling_singleton (isChair_notched (one_mem_block (d := d)))
  have hA := isTiling_iterate hd hK
  have hmono := monotone_iterate_dissect_notched_one (d := d)
  have hU : IsTiling (⋃ k, dissect^[k] {notched (1 : Cell d)}) O := by
    refine isTiling_of_forall ?_ ?_ ?_
    · intro T hT
      obtain ⟨k, hk⟩ := mem_iUnion.1 hT
      exact (hA k).chair T hk
    · intro T hT T' hT'
      obtain ⟨k, hk⟩ := mem_iUnion.1 hT
      obtain ⟨k', hk'⟩ := mem_iUnion.1 hT'
      exact (hA (max k k')).eq_of_mem T (hmono (le_max_left _ _) hk) T'
        (hmono (le_max_right _ _) hk')
    · intro x
      constructor
      · intro hx
        obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ i, x i < 2 ^ k := by
          obtain ⟨c, hc⟩ := (finite_range x).bddAbove
          refine ⟨c.toNat, fun i => ?_⟩
          have h1 := hc (mem_range_self i)
          have h2 : (c.toNat : ℤ) < 2 ^ c.toNat := by exact_mod_cast Nat.lt_two_pow_self
          have h3 := Int.self_le_toNat c
          omega
        have : x ∈ double^[k] (notched (1 : Cell d)) := by
          have hz : (fun i => x i / 2 ^ k) = (0 : Cell d) :=
            funext fun i => Int.ediv_eq_zero_of_lt (hx i) (hk i)
          rw [mem_iterate_double_iff, hz]
          exact ⟨fun i => Or.inl rfl, fun h => by simpa using congrFun h ⟨0, by omega⟩⟩
        obtain ⟨T, hT, hxT⟩ := (hA k).mem_iff.1 this
        exact ⟨T, mem_iUnion.2 ⟨k, hT⟩, hxT⟩
      · rintro ⟨T, hT, hx⟩ i
        obtain ⟨k, hk⟩ := mem_iUnion.1 hT
        have := (mem_iterate_double_iff.1 ((hA k).subset hk hx)).1 i
        dsimp only at this
        by_contra hneg
        have := Int.ediv_neg_of_neg_of_pos (not_le.1 hneg) (show (0 : ℤ) < 2 ^ k by positivity)
        omega
  rcases eq_or_ne d 1 with rfl | hd1
  · rw [isTiling_line_iff.1 hU]
    exact isTiling_line_iff
  refine ⟨fun h => ?_, by rintro rfl; exact hU⟩
  have hdouble : double O = O := by
    ext x
    rw [mem_double_iff]
    refine forall_congr' fun i => ?_
    dsimp only
    omega
  have hbij := dissect_bijOn hd2 (F := O) fun i => Or.inl ⟨0, by
    rintro _ ⟨x, hx, rfl⟩
    exact hx i⟩
  rw [hdouble] at hbij
  have hmem : ∀ σ, IsTiling σ O → notched (1 : Cell d) ∈ σ := by
    intro σ hσ
    obtain ⟨σ', h1, rfl⟩ := hbij.surjOn hσ
    have h1 : IsTiling σ' O := h1
    obtain ⟨T, hT, h0⟩ := h1.mem_iff.1 (show (0 : Cell d) ∈ O from fun i => le_rfl)
    obtain ⟨a, m, hm, rfl⟩ := isChair_iff.1 (h1.chair T hT)
    have ha : a = 0 := by
      funext i
      obtain ⟨x, hx, hxi⟩ := exists_coord (by omega) a m i _ (Or.inl rfl)
      have h2 := h1.subset hT hx i
      have h3 := h0.1 i
      simp only [Pi.zero_apply] at h3 ⊢
      omega
    subst ha
    exact notched_one_mem_dissect hm h0.2 hT
  have hchain : ∀ k : ℕ, ∀ σ, IsTiling σ O → dissect^[k] {notched (1 : Cell d)} ⊆ σ := by
    intro k
    induction k with
    | zero => exact fun σ hσ => singleton_subset_iff.2 (hmem σ hσ)
    | succ k ih =>
      intro σ hσ
      obtain ⟨σ', h1, rfl⟩ := hbij.surjOn hσ
      rw [Function.iterate_succ_apply']
      exact dissect_mono (ih σ' h1)
  exact (IsTiling.eq_of_subset (by omega) hU h (iUnion_subset fun k => hchain k τ h)).symm

/-- **The orthant has one tiling.** For `d ≥ 1`, `d ≠ 2`, the tilings of the chairs `2^k K` with
`K = K_{(1,…,1)}` increase with `k`, and their union is the only tiling of the orthant `ℕ^d` by unit
chairs. -/
theorem isTiling_orthant_iff (hd : 0 < d) (hd2 : d ≠ 2) :
    Monotone (fun k => dissect^[k] {notched (1 : Cell d)}) ∧
      ∀ τ : Set (Set (Cell d)), IsTiling τ {x : Cell d | ∀ i, 0 ≤ x i} ↔
        τ = ⋃ k, dissect^[k] {notched (1 : Cell d)} :=
  ⟨monotone_iterate_dissect_notched_one, fun _ => isTiling_orthant_iff_iUnion hd hd2⟩

/-- For `d ≥ 3` no box with positive integer sides has a tiling
by unit chairs. -/
private theorem not_isTiling_box (hd : 3 ≤ d) {n : Fin d → ℤ} (hn : ∀ i, 0 < n i)
    {τ : Set (Set (Cell d))} : ¬ IsTiling τ {x : Cell d | ∀ i, 0 ≤ x i ∧ x i < n i} := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∑ i, n i = N :=
    ⟨_, (Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => (hn i).le)).symm⟩
  induction N using Nat.strong_induction_on generalizing n τ with
  | _ N ih =>
    intro h
    have hcorner : ∀ g m, chair g m ∈ τ → ∀ r, 0 ≤ g r ∧ g r + 1 < n r := by
      intro g m hT r
      obtain ⟨x, hx, hxr⟩ := exists_coord (by omega) g m r _ (Or.inl rfl)
      obtain ⟨y, hy, hyr⟩ := exists_coord (by omega) g m r _ (Or.inr rfl)
      have h1 := h.subset hT hx r
      have h2 := h.subset hT hy r
      omega
    have hedge : ∀ i, ∀ j : ℕ, 2 * (j : ℤ) < n i →
        ∃ m, m ∈ box (Pi.single i (2 * (j : ℤ)) : Cell d) ∧
          chair (Pi.single i (2 * (j : ℤ))) m ∈ τ := by
      intro i j
      have hp : ∀ j : ℕ, ∀ r, r ≠ i → (Pi.single i (2 * (j : ℤ)) : Cell d) r = 0 := fun j r hr =>
        Pi.single_eq_of_ne hr _
      -- the corner of the chair at `2 j ε i` can only be shifted in direction `i`
      have hchair : ∀ j : ℕ, 2 * (j : ℤ) < n i → ∃ g m, m ∈ box g ∧ chair g m ∈ τ ∧
          (∀ r, r ≠ i → g r = 0) ∧ 0 ≤ g i ∧ (g i = 2 * (j : ℤ) ∨ g i = 2 * (j : ℤ) - 1) := by
        intro j hj
        obtain ⟨T, hT, hx⟩ := h.mem_iff.1 (show (Pi.single i (2 * (j : ℤ)) : Cell d) ∈
            {x : Cell d | ∀ i, 0 ≤ x i ∧ x i < n i} from fun r => by
          by_cases hr : r = i
          · subst hr; rw [Pi.single_eq_same]; omega
          · rw [hp j r hr]; exact ⟨le_rfl, hn r⟩)
        obtain ⟨g, m, hm, rfl⟩ := isChair_iff.1 (h.chair T hT)
        refine ⟨g, m, hm, hT, fun r hr => ?_, (hcorner g m hT i).1, ?_⟩
        · have h1 := hx.1 r
          have h2 := hcorner g m hT r
          rw [hp j r hr] at h1
          omega
        · have h1 := hx.1 i
          rw [Pi.single_eq_same] at h1
          omega
      have hfin : ∀ (g : Cell d) (j : ℕ), (∀ r, r ≠ i → g r = 0) → g i = 2 * (j : ℤ) →
          g = Pi.single i (2 * (j : ℤ)) := by
        intro g j h1 h2
        funext r
        by_cases hr : r = i
        · subst hr; rw [Pi.single_eq_same, h2]
        · rw [hp j r hr, h1 r hr]
      induction j with
      | zero =>
        intro hj
        obtain ⟨g, m, hm, hT, h0, h1, h2⟩ := hchair 0 hj
        obtain rfl := hfin g 0 h0 (by simp only [Nat.cast_zero] at h2 ⊢; omega)
        exact ⟨m, hm, hT⟩
      | succ j ihj =>
        intro hj
        obtain ⟨g, m, hm, hT, h0, h1, h2⟩ := hchair (j + 1) hj
        push_cast at hj h2
        rcases h2 with h2 | h2
        · obtain rfl := hfin g (j + 1) h0 (by push_cast; exact h2)
          exact ⟨m, hm, hT⟩
        exfalso
        obtain ⟨m', hm', hT'⟩ := ihj (by omega)
        obtain ⟨a, hia, -⟩ := third_index hd i i
        obtain ⟨b, hib, hab⟩ := third_index hd i a
        let q : ℤ → ℤ → Cell d := fun β γ r =>
          if r = i then 2 * (j : ℤ) + 1 else if r = a then β else if r = b then γ else 0
        have hq : ∀ β γ, (β = 0 ∨ β = 1) → (γ = 0 ∨ γ = 1) → q β γ = m ∨ q β γ = m' := by
          intro β γ hβ hγ
          by_contra hcon
          push Not at hcon
          have hq1 : q β γ ∈ box g := by
            intro r
            by_cases hr : r = i
            · subst hr
              simp only [q, ite_true]
              omega
            · simp only [q, hr, ite_false, h0 r hr]
              split_ifs <;> omega
          have hq2 : q β γ ∈ box (Pi.single i (2 * (j : ℤ)) : Cell d) := by
            intro r
            by_cases hr : r = i
            · subst hr
              rw [Pi.single_eq_same]
              exact Or.inr (by simp [q])
            · simp only [q, hr, ite_false, hp j r hr]
              split_ifs <;> omega
          have h3 := congrFun (chair_inj (by omega) hm (h.eq_of_mem _ hT _ hT' _ ⟨hq1, hcon.1⟩
            ⟨hq2, hcon.2⟩)).1 i
          rw [Pi.single_eq_same] at h3
          omega
        have e : ∀ {f m : Cell d}, f = m → f a = m a ∧ f b = m b := fun h => by simp [h]
        have h3 := hq 0 0 (by simp) (by simp)
        have h4 := hq 1 0 (by simp) (by simp)
        have h5 := hq 0 1 (by simp) (by simp)
        rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5
        all_goals
          have h3 := e h3
          have h4 := e h4
          have h5 := e h5
          simp only [q, hia.symm, hib.symm, hab.symm, ite_true, ite_false] at h3 h4 h5
          omega
    have heven : ∀ i, n i % 2 = 0 := by
      intro i
      by_contra hi
      have hni := hn i
      obtain ⟨j, hj⟩ : ∃ j : ℕ, n i = 2 * (j : ℤ) + 1 := ⟨(n i / 2).toNat, by omega⟩
      obtain ⟨m, -, hT⟩ := hedge i j (by omega)
      have := hcorner _ _ hT i
      rw [Pi.single_eq_same] at this
      omega
    have hF : {x : Cell d | ∀ i, 0 ≤ x i ∧ x i < n i} =
        double {x : Cell d | ∀ i, 0 ≤ x i ∧ x i < n i / 2} := by
      ext x
      rw [mem_double_iff]
      refine forall_congr' fun i => ?_
      have := heven i
      dsimp only
      omega
    rw [hF] at h
    obtain ⟨τ', h', -⟩ := (dissect_bijOn (by omega) fun i => Or.inl ⟨0, by
      rintro _ ⟨x, hx, rfl⟩
      exact (hx i).1⟩).surjOn h
    have hlt : ∑ i, n i / 2 < ∑ i, n i := by
      refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ => ?_
      have := hn i
      omega
    have h0 : 0 ≤ ∑ i, n i / 2 := Finset.sum_nonneg fun i _ => by
      have := hn i
      omega
    refine ih (∑ i, n i / 2).toNat (by omega) (n := fun i => n i / 2) (fun i => ?_)
      (Int.toNat_of_nonneg h0).symm h'
    have h1 := hn i
    have h2 := heven i
    omega

end D5.S3.Combinatorics.Polycubes.KeystoneDissection
