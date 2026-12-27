/- GID: D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Tilings of scaled L-trominoes grow doubly exponentially, only in the plane. -/

/-
admission_basis: escape-witness
ncard_tilings_plane: content.  escape_witness: the value 409 of the verified recursion, and the
  independent choice of tilings in the pieces of scale four.
existsUnique_isTiling_iff: content.  It joins the uniqueness theorem outside the plane with the
  count in the plane.
existsUnique_isTiling_cube_diff_singleton_iff: content.  escape_witness: outside the plane the
  induction on the side by the punctured doubling theorem; in the plane the count for the sixteen
  squares of side four, and from side eight on a scaled L-tromino with `409` tilings inside the
  square.
-/

module

public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.Doubling
public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedTilings
public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.PlaneCount
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Tactic
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.Doubling
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedTilings
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.PlaneCount

/-!
# The plane is the exceptional dimension

* `ncard_tilings_plane`: the numbers `N(k)` of tilings of `2^k K_o` by L-trominoes are `1`, `1`,
  `409` for `k = 0, 1, 2`, and `N(k) ≥ 409 ^ 4 ^ (k - 2)` for `k ≥ 2`.
* `existsUnique_isTiling_iff`: the chair `2^k K_o` of dimension `d ≥ 1` has a unique tiling if and
  only if `d ≠ 2` or `k ≤ 1`.
* `existsUnique_isTiling_cube_diff_singleton_iff`: the cube of dimension `d ≥ 1` and side `2^k`
  without one cell has a unique tiling if and only if `d ≠ 2` or `k ≤ 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Set
open scoped Pointwise

namespace D5.S3.Combinatorics.Polycubes.KeystoneDissection

variable {d : ℕ}

/-! ### Symmetries -/

private theorem isTiling_mirror {τ : Set (Set (Cell d))} {R : Set (Cell d)} (h : IsTiling τ R)
    (s : Fin d → Bool) (v : Cell d) : IsTiling (image (mirror s v) '' τ) (mirror s v '' R) := by
  refine isTiling_of_forall ?_ ?_ ?_
  · rintro _ ⟨T, hT, rfl⟩
    exact (h.chair T hT).mirror s v
  · rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ x hx hx'
    obtain ⟨x, rfl⟩ := (mirror s v).surjective x
    rw [(mirror s v).injective.mem_set_image] at hx hx'
    rw [h.eq_of_mem T hT T' hT' x hx hx']
  · intro x
    obtain ⟨x, rfl⟩ := (mirror s v).surjective x
    rw [(mirror s v).injective.mem_set_image, h.mem_iff]
    constructor
    · rintro ⟨T, hT, hx⟩
      exact ⟨_, ⟨T, hT, rfl⟩, mem_image_of_mem _ hx⟩
    · rintro ⟨_, ⟨T, hT, rfl⟩, hx⟩
      exact ⟨T, hT, (mirror s v).injective.mem_set_image.1 hx⟩

private theorem mirror_mirror (s : Fin d → Bool) (v : Cell d) (F : Set (Cell d)) :
    mirror s (fun i => if s i then v i else - v i) '' (mirror s v '' F) = F := by
  have h : mirror s (fun i => if s i then v i else - v i) ∘ mirror s v = id := by
    funext x i
    simp only [Function.comp, mirror, Equiv.coe_fn_mk, id]
    split_ifs <;> ring
  rw [← image_comp, h, image_id]

private theorem tilingCount_mirror (R : Set (Cell d)) (s : Fin d → Bool) (v : Cell d) :
    tilingCount (mirror s v '' R) = tilingCount R := by
  have hinj : Function.Injective (image (image (mirror s v))) :=
    (mirror s v).injective.image_injective.image_injective
  have : {τ | IsTiling τ (mirror s v '' R)} = image (image (mirror s v)) '' {τ | IsTiling τ R} := by
    ext τ
    constructor
    · intro h
      refine ⟨image (mirror s fun i => if s i then v i else - v i) '' τ, ?_, ?_⟩
      · have := isTiling_mirror h s (fun i => if s i then v i else - v i)
        rwa [mirror_mirror] at this
      · have h2 := mirror_mirror s (fun i => if s i then v i else - v i)
        have e : (fun i => if s i then (if s i then v i else - v i) else
            - (if s i then v i else - v i)) = v := by
          funext i; split_ifs <;> simp
        rw [e] at h2
        have h3 : image (mirror s v) ∘ image (mirror s fun i => if s i then v i else - v i) = id :=
          funext h2
        rw [← image_comp, h3, image_id]
    · rintro ⟨τ, h, rfl⟩
      exact isTiling_mirror h s v
  rw [tilingCount, this, ncard_image_of_injective _ hinj, tilingCount]

private theorem double_mirror (s : Fin d → Bool) (v : Cell d) (F : Set (Cell d)) :
    double (mirror s v '' F) =
      mirror s (fun i => if s i then 2 * v i + 1 else 2 * v i) '' double F := by
  ext x
  obtain ⟨x, rfl⟩ := (mirror s (fun i => if s i then 2 * v i + 1 else 2 * v i)).surjective x
  rw [(mirror s _).injective.mem_set_image, mem_double_iff, mem_double_iff]
  have : (fun i => (mirror s (fun i => if s i then 2 * v i + 1 else 2 * v i)) x i / 2) =
      mirror s v fun i => x i / 2 := by
    funext i
    simp only [mirror, Equiv.coe_fn_mk]
    split_ifs <;> omega
  rw [this, (mirror s v).injective.mem_set_image]

private theorem iterate_double_mirror (k : ℕ) (s : Fin d → Bool) (v : Cell d) :
    ∃ v' : Cell d, ∀ F : Set (Cell d),
      double^[k] (mirror s v '' F) = mirror s v' '' double^[k] F := by
  induction k with
  | zero => exact ⟨v, fun F => rfl⟩
  | succ k ih =>
    obtain ⟨v', h⟩ := ih
    refine ⟨fun i => if s i then 2 * v' i + 1 else 2 * v' i, fun F => ?_⟩
    rw [Function.iterate_succ_apply', h, double_mirror, Function.iterate_succ_apply']

/-- The number of tilings of `2^k t` does not depend on the unit chair `t`. -/
private theorem tilingCount_iterate_double_chair {t t' : Set (Cell d)} (ht : IsChair t)
    (ht' : IsChair t') (k : ℕ) : tilingCount (double^[k] t) = tilingCount (double^[k] t') := by
  suffices H : ∀ t : Set (Cell d), IsChair t →
      tilingCount (double^[k] t) = tilingCount (double^[k] (notched (1 : Cell d))) by
    rw [H t ht, H t' ht']
  intro t ht
  obtain ⟨s, v, h⟩ := exists_mirror_eq ht
  obtain ⟨v', hv'⟩ := iterate_double_mirror k s v
  rw [← h, hv', tilingCount_mirror]

private theorem finite_iterate_double {F : Set (Cell d)} (hF : F.Finite) (k : ℕ) :
    (double^[k] F).Finite := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ih.biUnion fun z _ => ?_
    rw [vadd_block]
    refine (Set.Finite.pi' (t := fun i : Fin d => Icc (((2 : ℤ) • z) i) (((2 : ℤ) • z) i + 1))
      fun _ => finite_Icc _ _).subset fun x hx i => ?_
    have := hx i
    exact ⟨by omega, by omega⟩

private theorem finite_notched (o : Cell d) : (notched o).Finite := by
  refine (Set.Finite.pi' (t := fun _ : Fin d => Icc (0 : ℤ) 1) fun _ =>
    finite_Icc _ _).subset fun x hx i => ?_
  have := hx.1 i
  exact ⟨by omega, by omega⟩

/-! ### Independent choices in the pieces -/

/-- Tilings of the pieces of a tiling of `F`, scaled by `2^k`, can be chosen independently. -/
private theorem prod_tilingCount_le (hd : 2 ≤ d) {μ : Set (Set (Cell d))} {F : Set (Cell d)}
    (hF : F.Finite) (hμ : IsTiling μ F) (k N : ℕ)
    (hN : ∀ t ∈ μ, tilingCount (double^[k] t) = N) :
    N ^ μ.ncard ≤ tilingCount (double^[k] F) := by
  have hμf : μ.Finite := hF.finite_subsets.subset fun T hT => hμ.subset hT
  have : Fintype μ := hμf.fintype
  have hfin : Finite {τ | IsTiling τ (double^[k] F)} := finite_tilings (finite_iterate_double hF k)
  let P : μ → Type := fun t => {τ | IsTiling τ (double^[k] t.1)}
  have hcard : Nat.card (∀ t : μ, P t) = N ^ μ.ncard := by
    rw [Nat.card_pi, Finset.prod_congr rfl (g := fun _ => N), Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    intro t _
    rw [← hN t.1 t.2, tilingCount, ← Nat.card_coe_set_eq]
  have hsub : ∀ (f : ∀ t : μ, P t) (t : μ), ∀ T ∈ (f t).1, T ⊆ double^[k] t.1 :=
    fun f t T hT => (f t).2.subset hT
  let U : (∀ t : μ, P t) → {τ | IsTiling τ (double^[k] F)} := fun f => ⟨⋃ t, (f t).1, by
    refine isTiling_of_forall ?_ ?_ ?_
    · intro T hT
      obtain ⟨t, ht⟩ := mem_iUnion.1 hT
      exact (f t).2.chair T ht
    · intro T hT T' hT' x hx hx'
      obtain ⟨t, ht⟩ := mem_iUnion.1 hT
      obtain ⟨t', ht'⟩ := mem_iUnion.1 hT'
      have h1 := mem_iterate_double_iff.1 (hsub f t T ht hx)
      have h2 := mem_iterate_double_iff.1 (hsub f t' T' ht' hx')
      obtain rfl : t = t' := Subtype.ext (hμ.eq_of_mem _ t.2 _ t'.2 _ h1 h2)
      exact (f t).2.eq_of_mem T ht T' ht' x hx hx'
    · intro x
      rw [mem_iterate_double_iff, hμ.mem_iff]
      constructor
      · rintro ⟨t, ht, hx⟩
        obtain ⟨T, hT, hxT⟩ := (f ⟨t, ht⟩).2.mem_iff.1 (mem_iterate_double_iff.2 hx)
        exact ⟨T, mem_iUnion.2 ⟨_, hT⟩, hxT⟩
      · rintro ⟨T, hT, hx⟩
        obtain ⟨t, ht⟩ := mem_iUnion.1 hT
        exact ⟨t.1, t.2, mem_iterate_double_iff.1 (hsub f t T ht hx)⟩⟩
  have hU : Function.Injective U := by
    have key : ∀ f g, U f = U g → ∀ t, (f t).1 ⊆ (g t).1 := by
      intro f g h t T hT
      have : T ∈ (U g).1 := h ▸ mem_iUnion.2 ⟨t, hT⟩
      obtain ⟨t', ht'⟩ := mem_iUnion.1 this
      obtain ⟨a, m, -, rfl⟩ := isChair_iff.1 ((f t).2.chair T hT)
      obtain ⟨x, hx⟩ := chair_nonempty hd a m
      have h1 := mem_iterate_double_iff.1 (hsub f t _ hT hx)
      have h2 := mem_iterate_double_iff.1 (hsub g t' _ ht' hx)
      obtain rfl : t = t' := Subtype.ext (hμ.eq_of_mem _ t.2 _ t'.2 _ h1 h2)
      exact ht'
    intro f g h
    funext t
    exact Subtype.ext ((key f g h t).antisymm (key g f h.symm t))
  calc N ^ μ.ncard = Nat.card (∀ t : μ, P t) := hcard.symm
    _ ≤ Nat.card {τ | IsTiling τ (double^[k] F)} := Nat.card_le_card_of_injective U hU
    _ = tilingCount (double^[k] F) := Nat.card_coe_set_eq _

private theorem ncard_block : (block d).ncard = 2 ^ d := by
  have : block d = ↑(Fintype.piFinset fun _ : Fin d => ({0, 1} : Finset ℤ)) := by
    ext x
    simp [block]
  rw [this, ncard_coe_finset, Fintype.card_piFinset_const]
  simp

private theorem finite_block : (block d).Finite := by
  refine (Set.Finite.pi' (t := fun _ : Fin d => Icc (0 : ℤ) 1) fun _ =>
    finite_Icc _ _).subset fun x hx i => ?_
  have := hx i
  exact ⟨by omega, by omega⟩

private theorem ncard_dissect_singleton (hd : 2 ≤ d) {o : Cell d} (ho : o ∈ block d) :
    (dissect {notched o}).ncard = 2 ^ d := by
  have h0 : notched o = (0 : Cell d) +ᵥ notched o := (zero_vadd _ _).symm
  have hmem : ∀ e ∈ block d, 1 - e ∈ block d := fun e he i => by
    have := he i
    simp only [Pi.sub_apply, Pi.one_apply]
    omega
  rw [h0, dissect_singleton 0 ho, ncard_insert_of_notMem _ ((finite_block.sdiff).image _),
    InjOn.ncard_image, ncard_sdiff_singleton_of_mem ho, ncard_block]
  · have : 0 < 2 ^ d := by positivity
    omega
  · rintro e he e' he' h
    simp only [vadd_notched, zero_add] at h
    have := (chair_inj hd (mem_box_add.2 (hmem e he.1)) h).1
    funext i
    have := congrFun this i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    omega
  · rintro ⟨e, he, h⟩
    simp only [vadd_notched] at h
    exact parity_ne (by omega) _ _ (chair_inj hd (mem_box_add.2 (hmem e he.1)) h).1.symm

private theorem pow_tilingCount_le (hd : 2 ≤ d) {o : Cell d} (ho : o ∈ block d) (k j : ℕ) :
    tilingCount (double^[k] (notched o)) ^ (2 ^ d) ^ j ≤
      tilingCount (double^[k + j] (notched o)) := by
  have hK := isChair_notched ho
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := prod_tilingCount_le hd (finite_iterate_double (finite_notched o) 1)
      (isTiling_dissect (by omega) (isTiling_singleton hK)) (k + j) _
      fun t ht => tilingCount_iterate_double_chair
        ((isTiling_dissect (by omega) (isTiling_singleton hK)).chair t ht) hK (k + j)
    rw [ncard_dissect_singleton hd ho, Function.iterate_one, ← Function.iterate_succ_apply] at h1
    calc _ = (tilingCount (double^[k] (notched o)) ^ (2 ^ d) ^ j) ^ 2 ^ d := by
          rw [pow_succ (2 ^ d) j, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left ih _
      _ ≤ _ := h1

/-! ### The plane -/

/-- **Dimension two.** For every notch `o` the numbers `N(k)` of tilings of the plane region
`2^k K_o` by L-trominoes satisfy `N(0) = N(1) = 1` and `N(2) = 409`, and `N(k) ≥ 409 ^ 4 ^ (k - 2)`
for `k ≥ 2`. -/
theorem ncard_tilings_plane {o : Cell 2} (ho : o ∈ block 2) :
    (∀ k ≤ 1, {τ | IsTiling τ (double^[k] (notched o))}.ncard = 1) ∧
      {τ | IsTiling τ (double^[2] (notched o))}.ncard = 409 ∧
      ∀ k, 2 ≤ k → 409 ^ 4 ^ (k - 2) ≤ {τ | IsTiling τ (double^[k] (notched o))}.ncard := by
  have h2 : tilingCount (double^[2] (notched o)) = 409 := by
    rw [tilingCount_iterate_double_chair (isChair_notched ho) (isChair_notched one_mem_block),
      tilingCount_plane_one]
  refine ⟨fun k hk => ncard_eq_one.2 ⟨dissect^[k] {notched o}, ?_⟩, h2, fun k hk => ?_⟩
  · ext τ
    exact isTiling_iterate_double_notched_iff two_pos (Or.inr hk) ho
  · have h := pow_tilingCount_le le_rfl ho 2 (k - 2)
    rwa [show 2 + (k - 2) = k by omega, h2] at h

/-- **Dimension two is the only exception.** Let `d ≥ 1` and `o ∈ Q`. The chair `2^k K_o` has
exactly one tiling by unit chairs if and only if `d ≠ 2` or `k ≤ 1`. -/
theorem existsUnique_isTiling_iff (hd : 0 < d) (k : ℕ) {o : Cell d} (ho : o ∈ block d) :
    (∃! τ, IsTiling τ (double^[k] (notched o))) ↔ d ≠ 2 ∨ k ≤ 1 := by
  constructor
  · rintro ⟨τ, h1, h2⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨rfl, hk⟩ := hcon
    have h3 := (ncard_tilings_plane ho).2.2 k hk
    rw [show {τ | IsTiling τ (double^[k] (notched o))} = {τ} from
      Set.ext fun τ' => ⟨h2 τ', by rintro rfl; exact h1⟩, ncard_singleton] at h3
    have h4 := Nat.one_lt_pow (n := 4 ^ (k - 2)) (by positivity) (show 1 < 409 by decide)
    omega
  · exact fun h => ⟨_, (isTiling_iterate_double_notched_iff hd h ho).2 rfl, fun τ hτ =>
      (isTiling_iterate_double_notched_iff hd h ho).1 hτ⟩

/-! ### Cubes without one cell -/

private theorem double_union (F G : Set (Cell d)) : double (F ∪ G) = double F ∪ double G :=
  biUnion_union F G _

/-- Tilings of two disjoint regions form a tiling of their union. -/
private theorem isTiling_union {τ σ : Set (Set (Cell d))} {F G : Set (Cell d)} (h : IsTiling τ F)
    (h' : IsTiling σ G) (hFG : Disjoint F G) : IsTiling (τ ∪ σ) (F ∪ G) := by
  refine isTiling_of_forall ?_ ?_ ?_
  · rintro T (hT | hT)
    · exact h.chair T hT
    · exact h'.chair T hT
  · rintro T (hT | hT) T' (hT' | hT') x hx hx'
    · exact h.eq_of_mem T hT T' hT' x hx hx'
    · exact absurd (h'.subset hT' hx') (Set.disjoint_left.1 hFG (h.subset hT hx))
    · exact absurd (h'.subset hT hx) (Set.disjoint_left.1 hFG (h.subset hT' hx'))
    · exact h'.eq_of_mem T hT T' hT' x hx hx'
  · intro x
    rw [mem_union, h.mem_iff, h'.mem_iff]
    constructor
    · rintro (⟨T, hT, hx⟩ | ⟨T, hT, hx⟩)
      · exact ⟨T, Or.inl hT, hx⟩
      · exact ⟨T, Or.inr hT, hx⟩
    · rintro ⟨T, hT | hT, hx⟩
      · exact Or.inl ⟨T, hT, hx⟩
      · exact Or.inr ⟨T, hT, hx⟩

/-- A region has at least as many tilings as a part of it whose complement has a tiling. -/
private theorem tilingCount_le_union (hd : 2 ≤ d) {σ : Set (Set (Cell d))} {F G : Set (Cell d)}
    (hfin : (F ∪ G).Finite) (hFG : Disjoint F G) (hσ : IsTiling σ G) :
    tilingCount F ≤ tilingCount (F ∪ G) := by
  have key : ∀ τ, IsTiling τ F → {T ∈ τ ∪ σ | T ⊆ F} = τ := by
    intro τ h
    ext T
    constructor
    · rintro ⟨hT | hT, hF⟩
      · exact hT
      · obtain ⟨a, m, -, rfl⟩ := isChair_iff.1 (hσ.chair T hT)
        obtain ⟨x, hx⟩ := chair_nonempty hd a m
        exact absurd (hσ.subset hT hx) (Set.disjoint_left.1 hFG (hF hx))
    · exact fun hT => ⟨Or.inl hT, h.subset hT⟩
  refine ncard_le_ncard_of_injOn (fun τ => τ ∪ σ) (fun τ h => isTiling_union h hσ hFG) ?_
    (finite_tilings hfin)
  intro τ h τ' h' he
  have he : τ ∪ σ = τ' ∪ σ := he
  rw [← key τ h, he, key τ' h']

/-- The cube of side `2^(k+1)` without one cell consists of the doubled cube of side `2^k` without
one cell and of a unit chair. -/
private theorem cubeCells_diff_succ (k : ℕ) {y : Cell d} (hy : y ∈ cubeCells d (k + 1)) :
    ∃ z ∈ cubeCells d k, ∃ T, IsChair T ∧ Disjoint (double (cubeCells d k \ {z})) T ∧
      cubeCells d (k + 1) \ {y} = double (cubeCells d k \ {z}) ∪ T := by
  have hc : ∀ x : Cell d, x ∈ cubeCells d (k + 1) ↔ (fun i => x i / 2) ∈ cubeCells d k :=
    fun x => by rw [cubeCells_succ, mem_double_iff]
  let z : Cell d := fun i => y i / 2
  have hyz : y ∈ box ((2 : ℤ) • z) := fun i => by
    simp only [z, Pi.smul_apply, smul_eq_mul]
    omega
  have hz : ∀ x : Cell d, x ∈ box ((2 : ℤ) • z) ↔ (fun i => x i / 2) = z := by
    intro x
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    omega
  refine ⟨z, (hc y).1 hy, _, isChair_iff.2 ⟨_, y, hyz, rfl⟩, Set.disjoint_left.2 ?_, ?_⟩
  · intro x hx hx'
    exact (mem_double_iff.1 hx).2 ((hz x).1 hx'.1)
  · ext x
    constructor
    · rintro ⟨hx, hxy⟩
      by_cases h : x ∈ box ((2 : ℤ) • z)
      · exact Or.inr ⟨h, hxy⟩
      · exact Or.inl (mem_double_iff.2 ⟨(hc x).1 hx, fun h' => h ((hz x).2 h')⟩)
    · rintro (hx | hx)
      · have h := mem_double_iff.1 hx
        refine ⟨(hc x).2 h.1, ?_⟩
        rintro rfl
        exact h.2 rfl
      · exact ⟨(hc x).2 ((hz x).1 hx.1 ▸ (hc y).1 hy), hx.2⟩

private theorem exists_isTiling_cube_diff (hd : 0 < d) (k : ℕ) {y : Cell d}
    (hy : y ∈ cubeCells d k) : ∃ τ, IsTiling τ (cubeCells d k \ {y}) := by
  induction k generalizing y with
  | zero => exact ⟨∅, cubeCells_zero_diff hy ▸ (isTiling_empty_iff hd).2 rfl⟩
  | succ k ih =>
    obtain ⟨z, hz, T, hT, hdis, he⟩ := cubeCells_diff_succ k hy
    obtain ⟨τ, h⟩ := ih hz
    exact ⟨_, he ▸ isTiling_union (isTiling_dissect hd h) (isTiling_singleton hT) hdis⟩

/-- In the plane a square of side `2^(k+3)` without one cell has at least `409` tilings. -/
private theorem le_tilingCount_square_diff (k : ℕ) {y : Cell 2} (hy : y ∈ cubeCells 2 (k + 3)) :
    409 ≤ tilingCount (cubeCells 2 (k + 3) \ {y}) := by
  have hfin : ∀ (n : ℕ) (x : Cell 2), (cubeCells 2 n \ {x}).Finite := fun n x =>
    (finite_cubeCells 2 n).subset sdiff_subset
  obtain ⟨z, hz, T, hT, hdis, he⟩ := cubeCells_diff_succ (k + 2) hy
  obtain ⟨w, hw, T', hT', hdis', he'⟩ := cubeCells_diff_succ (k + 1) hz
  obtain ⟨μ, hμ⟩ := exists_isTiling_cube_diff two_pos (k + 1) hw
  have h1 := prod_tilingCount_le le_rfl (hfin _ _) hμ 2 409 fun t ht => by
    rw [tilingCount_iterate_double_chair (hμ.chair t ht) (isChair_notched one_mem_block),
      tilingCount_plane_one]
  have h2 : tilingCount (double^[2] (cubeCells 2 (k + 1) \ {w})) ≤
      tilingCount (double (cubeCells 2 (k + 2) \ {z})) := by
    have h := finite_iterate_double (hfin (k + 2) z) 1
    rw [Function.iterate_one, he', double_union] at h
    rw [he', double_union]
    exact tilingCount_le_union le_rfl h (disjoint_double.2 hdis')
      (isTiling_dissect two_pos (isTiling_singleton hT'))
  have h3 : tilingCount (double (cubeCells 2 (k + 2) \ {z})) ≤
      tilingCount (cubeCells 2 (k + 3) \ {y}) := by
    rw [he]
    exact tilingCount_le_union le_rfl (he ▸ hfin _ _) hdis (isTiling_singleton hT)
  have h4 : 0 < μ.ncard := by
    refine (ncard_pos ((hfin _ _).finite_subsets.subset fun T hT => hμ.subset hT)).2 ?_
    have hx : (fun _ => if w 0 = 0 then 1 else 0 : Cell 2) ∈ cubeCells 2 (k + 1) \ {w} := by
      refine ⟨fun i => ?_, fun h => ?_⟩
      · have : (0 : ℤ) < 2 ^ k := by positivity
        rw [pow_succ]
        dsimp only
        split_ifs <;> omega
      · have := congrFun h 0
        split_ifs at this <;> omega
    obtain ⟨T, hT, -⟩ := hμ.mem_iff.1 hx
    exact ⟨T, hT⟩
  exact ((Nat.le_self_pow h4.ne' 409).trans h1).trans (h2.trans h3)

/-- **The cube without one cell.** Let `d ≥ 1`, and remove any one cell from the cube
`{0,…,2^k-1}^d`. The rest has exactly one tiling by unit chairs if and only if `d ≠ 2` or
`k ≤ 2`. -/
theorem existsUnique_isTiling_cube_diff_singleton_iff (hd : 0 < d) (k : ℕ) {y : Cell d}
    (hy : ∀ i, 0 ≤ y i ∧ y i < 2 ^ k) :
    (∃! τ, IsTiling τ ({x : Cell d | ∀ i, 0 ≤ x i ∧ x i < 2 ^ k} \ {y})) ↔ d ≠ 2 ∨ k ≤ 2 := by
  constructor
  · rintro ⟨τ, h1, h2⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨rfl, hk⟩ := hcon
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
    have h3 := le_tilingCount_square_diff n hy
    rw [tilingCount, show {τ | IsTiling τ (cubeCells 2 (n + 3) \ {y})} = {τ} from
      Set.ext fun τ' => ⟨h2 τ', by rintro rfl; exact h1⟩, ncard_singleton] at h3
    omega
  · intro h
    rcases eq_or_ne d 2 with rfl | hd2
    · obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      · exact ⟨∅, cubeCells_zero_diff hy ▸ (isTiling_empty_iff hd).2 rfl, fun τ h' =>
          (isTiling_empty_iff hd).1 (cubeCells_zero_diff hy ▸ h')⟩
      · obtain ⟨z, hz, T, hT, -, he⟩ := cubeCells_diff_succ 0 hy
        rw [cubeCells_zero_diff hz, show double (∅ : Set (Cell 2)) = ∅ from biUnion_empty _,
          empty_union] at he
        have h' : ∃! τ, IsTiling τ (cubeCells 2 (0 + 1) \ {y}) := by
          rw [he]
          exact ⟨{T}, isTiling_singleton hT, fun τ => (isTiling_chair_iff hd hT).1⟩
        exact h'
      · obtain ⟨τ, h⟩ := ncard_eq_one.1 (tilingCount_square_four hy)
        exact ⟨τ, (h ▸ mem_singleton τ : τ ∈ {τ | IsTiling τ (cubeCells 2 2 \ {y})}), fun τ' h' =>
          (h ▸ (show τ' ∈ {τ | IsTiling τ (cubeCells 2 2 \ {y})} from h') : τ' ∈ {τ})⟩
    · exact existsUnique_isTiling_cube_diff hd hd2 k hy

end D5.S3.Combinatorics.Polycubes.KeystoneDissection
