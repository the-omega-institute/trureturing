/- GID: D5/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/KeystoneDissection/Doubling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Outside dimension two the keystone rule is a bijection between tilings of F and of 2F. -/

/-
admission_basis: escape-witness
mem_iterate_double_iff: bind-only, the cells of an enlarged region.  Consumers: ForcedTilings,
  PlaneCount, PlaneTilings, ChairAddresses.
iterate_dissect_bijOn: content.  escape_witness: an induction over the blocks along a cone shows
  that every block of a half-bounded region contains a piece.  Consumers: ForcedTilings.
insert_dissect_bijOn: content.  escape_witness: the block with the removed cell is surrounded by
  saturated blocks and contains a piece as well.  Consumers: ForcedTilings.
-/

module

public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedPiece
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedPiece

/-!
# The doubling theorem

The region `2F` arises from a set `F` of cells when every cell is replaced by a block of side two.

* `mem_iterate_double_iff`: the cells of `2^k F`.
* `iterate_dissect_bijOn`: for `d ≠ 2` and `F` bounded on one side in every coordinate direction,
  `k` keystone steps are a bijection from the tilings of `F` to those of `2^k F`.
* `insert_dissect_bijOn`: the same for a finite region from which one cell is removed.

For `d = 1` a chair is a single cell. For `d = 2` the two bijections fail in general.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Set
open scoped Pointwise

namespace D5.S3.Combinatorics.Polycubes.KeystoneDissection

variable {d : ℕ}

/-! ### Cells of the doubled region -/

/-- A cell `x` lies in `2F` if and only if the cell `⌊x / 2⌋` lies in `F`. -/
private theorem mem_double_iff {F : Set (Cell d)} {x : Cell d} :
    x ∈ double F ↔ (fun i => x i / 2) ∈ F := by
  have h : x ∈ box ((2 : ℤ) • fun i => x i / 2) := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]; omega
  rw [mem_double]
  exact ⟨fun ⟨z, hz, hb⟩ => evenBox_unique h hb ▸ hz, fun hz => ⟨_, hz, h⟩⟩

/-- A cell `x` lies in `2^k F` if and only if the cell `⌊x / 2^k⌋` lies in `F`. -/
theorem mem_iterate_double_iff {F : Set (Cell d)} {k : ℕ} {x : Cell d} :
    x ∈ double^[k] F ↔ (fun i => x i / 2 ^ k) ∈ F := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, mem_double_iff]
    refine iff_of_eq (congrArg (· ∈ F) (funext fun i => ?_))
    rw [pow_succ, Int.ediv_ediv_of_nonneg (by positivity)]

/-! ### The doubling theorem -/

/-- Let `d ≠ 2` and let `F` be bounded on at least one side in every coordinate direction. Then the
keystone rule is a bijection from the tilings of `F` to the tilings of `2F`. -/
private theorem dissect_bijOn (hd2 : d ≠ 2) {F : Set (Cell d)}
    (hF : ∀ i, BddBelow ((fun z : Cell d => z i) '' F) ∨ BddAbove ((fun z : Cell d => z i) '' F)) :
    BijOn dissect {τ | IsTiling τ F} {τ | IsTiling τ (double F)} := by
  have hS : {τ | IsTiling τ (double F) ∧ ∀ z ∈ F, ∃ T ∈ τ, T ⊆ ((2 : ℤ) • z) +ᵥ block d} =
      {τ | IsTiling τ (double F)} := by
    refine Set.ext fun τ => and_iff_left_of_imp fun h => ?_
    have h : IsTiling τ (double F) := h
    by_cases hd : d < 2
    · exact exists_piece_of_lt_two hd h
    have hF' : ∀ i, ∃ (b : Bool) (c : ℤ), ∀ z ∈ F, if b then z i ≤ c else c ≤ z i := by
      intro i
      rcases hF i with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact ⟨false, c, fun z hz => by simpa using hc (mem_image_of_mem _ hz)⟩
      · exact ⟨true, c, fun z hz => by simpa using hc (mem_image_of_mem _ hz)⟩
    choose s c hsc using hF'
    intro z hz
    rw [vadd_block]
    exact exists_piece_of_cone (by omega) h.chair h.eq_of_mem (fun T hT => h.subset hT) s c
      (fun z hz i => hsc i z hz) z hz
      fun z' hz' _ x hx => h.mem_iff.1 (mem_double.2 ⟨z', hz', hx⟩)
  exact hS ▸ dissect_bijOn_evenBlocks F

/-- If `F` is bounded on one side in every coordinate direction, so is `2F`. -/
private theorem halfBounded_double {F : Set (Cell d)}
    (hF : ∀ i, BddBelow ((fun z : Cell d => z i) '' F) ∨ BddAbove ((fun z : Cell d => z i) '' F)) :
    ∀ i, BddBelow ((fun z : Cell d => z i) '' double F) ∨
      BddAbove ((fun z : Cell d => z i) '' double F) := by
  intro i
  refine (hF i).imp ?_ ?_
  · rintro ⟨c, hc⟩
    refine ⟨2 * c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hc (mem_image_of_mem (fun z : Cell d => z i) (mem_double_iff.1 hx))
    simp only at this ⊢
    omega
  · rintro ⟨c, hc⟩
    refine ⟨2 * c + 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hc (mem_image_of_mem (fun z : Cell d => z i) (mem_double_iff.1 hx))
    simp only at this ⊢
    omega

/-- **The doubling theorem.** Let `d ≠ 2` and let `F` be a set of cells that is bounded on at least
one side in every coordinate direction, for example a finite set or a subset of a translate of
`ℕ^d`. Then `k` steps of the keystone rule are a bijection from the tilings of `F` to the tilings of
`2^k F`. -/
theorem iterate_dissect_bijOn (hd2 : d ≠ 2) {F : Set (Cell d)}
    (hF : ∀ i, BddBelow ((fun z : Cell d => z i) '' F) ∨ BddAbove ((fun z : Cell d => z i) '' F))
    (k : ℕ) : BijOn dissect^[k] {τ | IsTiling τ F} {τ | IsTiling τ (double^[k] F)} := by
  induction k generalizing F with
  | zero => exact bijOn_id _
  | succ k ih =>
    rw [Function.iterate_succ, Function.iterate_succ_apply]
    exact (ih (halfBounded_double hF)).comp (dissect_bijOn hd2 hF)

/-! ### The doubling theorem with one removed cell -/

/-- **The doubling theorem with one removed cell.** Let `d ≥ 1`, `d ≠ 2`, let `F` be finite, `z₀ ∈
F` and `y ∈ 2z₀ + Q`. Adding the chair `(2z₀ + Q) ∖ {y}` to the keystone dissection gives a
bijection from the tilings of `F ∖ {z₀}` to the tilings of `2F ∖ {y}`. -/
theorem insert_dissect_bijOn (hd : 0 < d) (hd2 : d ≠ 2) {F : Set (Cell d)} (hF : F.Finite)
    {z₀ y : Cell d} (hz₀ : z₀ ∈ F) (hy : y ∈ ((2 : ℤ) • z₀) +ᵥ block d) :
    BijOn (fun τ => insert ((((2 : ℤ) • z₀) +ᵥ block d) \ {y}) (dissect τ))
      {τ | IsTiling τ (F \ {z₀})} {τ | IsTiling τ (double F \ {y})} := by
  rw [vadd_block] at hy ⊢
  have hA : box ((2 : ℤ) • z₀) \ {y} = chair ((2 : ℤ) • z₀) y := rfl
  rw [hA]
  have hmaps : MapsTo (fun τ => insert (chair ((2 : ℤ) • z₀) y) (dissect τ))
      {τ | IsTiling τ (F \ {z₀})} {τ | IsTiling τ (double F \ {y})} := by
    intro τ h
    have h' := isTiling_dissect hd h
    have hdis : ∀ T ∈ dissect τ, ∀ x ∈ T, x ∉ box ((2 : ℤ) • z₀) := by
      intro T hT x hx hb
      obtain ⟨z, hz, hb'⟩ := mem_double.1 (h'.subset hT hx)
      exact hz.2 (evenBox_unique hb' hb)
    refine isTiling_of_forall ?_ ?_ ?_
    · rintro T (rfl | hT)
      · exact isChair_iff.2 ⟨_, _, hy, rfl⟩
      · exact h'.chair T hT
    · rintro T (rfl | hT) T' (rfl | hT') x hx hx'
      · rfl
      · exact absurd hx.1 (hdis T' hT' x hx')
      · exact absurd hx'.1 (hdis T hT x hx)
      · exact h'.eq_of_mem T hT T' hT' x hx hx'
    · intro x
      constructor
      · rintro ⟨hx, hxy⟩
        obtain ⟨z, hz, hb⟩ := mem_double.1 hx
        by_cases hzz : z = z₀
        · subst hzz
          exact ⟨_, mem_insert _ _, hb, hxy⟩
        · obtain ⟨T, hT, hxT⟩ := h'.mem_iff.1 (mem_double.2 ⟨z, ⟨hz, hzz⟩, hb⟩)
          exact ⟨T, mem_insert_of_mem _ hT, hxT⟩
      · rintro ⟨T, rfl | hT, hx⟩
        · exact ⟨mem_double.2 ⟨z₀, hz₀, hx.1⟩, hx.2⟩
        · obtain ⟨z, hz, hb⟩ := mem_double.1 (h'.subset hT hx)
          refine ⟨mem_double.2 ⟨z, hz.1, hb⟩, ?_⟩
          rintro rfl
          exact hdis T hT _ hx hy
  rcases eq_or_ne d 1 with rfl | hd1
  · simp only [isTiling_line_iff, ofPred_eq_eq_singleton] at hmaps ⊢
    exact bijOn_singleton.2 (hmaps rfl)
  refine ⟨hmaps, dissect_injOn (by omega) rfl, fun τ h => ?_⟩
  have h : IsTiling τ (double F \ {y}) := h
  -- every even box contains a piece
  have hother : ∀ z ∈ F, z ≠ z₀ → ∃ T ∈ τ, T ⊆ box ((2 : ℤ) • z) := by
    intro z hz hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    let s : Fin d → Bool := fun j => decide (z₀ j < z j)
    have hb : ∀ i, ∃ c, ∀ z ∈ F, if s i then z i ≤ c else c ≤ z i := by
      intro i
      by_cases hs : s i
      · obtain ⟨c, hc⟩ := (hF.image fun z => z i).bddAbove
        exact ⟨c, fun z hz => by simpa [hs] using hc (mem_image_of_mem _ hz)⟩
      · obtain ⟨c, hc⟩ := (hF.image fun z => z i).bddBelow
        exact ⟨c, fun z hz => by simpa [hs] using hc (mem_image_of_mem _ hz)⟩
    choose c hc using hb
    refine exists_piece_of_cone (by omega) h.chair h.eq_of_mem
      (fun T hT => (h.subset hT).trans sdiff_subset) s c
      (fun z hz i => hc i z hz) z hz fun z' hz' hcone x hx => h.mem_iff.1
        ⟨mem_double.2 ⟨z', hz', hx⟩, ?_⟩
    rintro rfl
    obtain rfl := evenBox_unique hx hy
    have := hcone i
    simp only [s, decide_eq_true_eq] at this
    split_ifs at this <;> omega
  have hmid : ∃ T ∈ τ, T ⊆ box ((2 : ℤ) • z₀) := by
    refine exists_piece_of_hole (by omega) h.chair hy
      (fun x hx hne => h.mem_iff.1 ⟨mem_double.2 ⟨z₀, hz₀, hx⟩, hne⟩) fun z hne => ?_
    by_cases hz : z ∈ F
    · exact saturated_of_piece (by omega) h.chair h.eq_of_mem (hother z hz hne)
    · intro T hT _ _ _ _ x hx _ _ hxz _
      obtain ⟨w, hw, hxw⟩ := mem_double.1 (h.subset hT hx).1
      exact absurd (evenBox_unique hxz hxw ▸ hw) hz
  obtain ⟨T, hT, hTz⟩ := hmid
  obtain ⟨a, n, hn, rfl⟩ := isChair_iff.1 (h.chair T hT)
  obtain rfl := corner_eq_of_subset (by omega) hTz
  have hyn : y = n := by
    by_contra hne
    exact (h.subset hT ⟨hy, hne⟩).2 rfl
  subst hyn
  have h' : IsTiling (τ \ {chair ((2 : ℤ) • z₀) y}) (double (F \ {z₀})) := by
    refine isTiling_of_forall (fun T hT => h.chair T hT.1)
      (fun T hT T' hT' => h.eq_of_mem T hT.1 T' hT'.1) fun x => ?_
    constructor
    · intro hx
      obtain ⟨z, hz, hb⟩ := mem_double.1 hx
      have hxz : x ∉ box ((2 : ℤ) • z₀) := fun hb' => hz.2 (evenBox_unique hb hb')
      obtain ⟨T', hT', hx'⟩ := (h.mem_iff (x := x)).1 ⟨mem_double.2 ⟨z, hz.1, hb⟩, by
        rintro rfl; exact hxz hy⟩
      refine ⟨T', ⟨hT', ?_⟩, hx'⟩
      rintro rfl
      exact hxz hx'.1
    · rintro ⟨T', ⟨hT', hne⟩, hx⟩
      obtain ⟨h1, h2⟩ := h.subset hT' hx
      obtain ⟨z, hz, hb⟩ := mem_double.1 h1
      refine mem_double.2 ⟨z, ⟨hz, ?_⟩, hb⟩
      rintro rfl
      exact hne (h.eq_of_mem _ hT' _ hT x hx ⟨hb, h2⟩)
  obtain ⟨τ', h1, h2⟩ := exists_dissect_eq (by omega) h' fun z hz => by
    obtain ⟨T, hT, hTz⟩ := hother z hz.1 hz.2
    refine ⟨T, ⟨hT, ?_⟩, hTz⟩
    rintro rfl
    obtain ⟨x, hx⟩ := chair_nonempty (by omega) ((2 : ℤ) • z₀) y
    exact hz.2 (evenBox_unique (hTz hx) hx.1)
  refine ⟨τ', h1, ?_⟩
  simp only [h2, insert_sdiff_singleton]
  exact insert_eq_of_mem hT

/-- For `d ≥ 1` the empty region has only the empty tiling. -/
private theorem isTiling_empty_iff (hd : 0 < d) {τ : Set (Set (Cell d))} :
    IsTiling τ ∅ ↔ τ = ∅ := by
  rcases eq_or_ne d 1 with rfl | hd1
  · rw [isTiling_line_iff, image_empty]
  constructor
  · intro h
    refine eq_empty_of_forall_notMem fun T hT => ?_
    obtain ⟨a, m, -, rfl⟩ := isChair_iff.1 (h.chair T hT)
    obtain ⟨x, hx⟩ := chair_nonempty (by omega) a m
    exact h.subset hT hx
  · rintro rfl
    exact ⟨by simp, by simp, by simp⟩

end D5.S3.Combinatorics.Polycubes.KeystoneDissection
