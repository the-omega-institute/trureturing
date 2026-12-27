/- GID: D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/KeystoneDissection/UnitChairs
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A doubled notched cube has exactly one partition into notched unit cubes. -/

/-
admission_basis: escape-witness
Cell, block, notched, IsChair, IsTiling, double, dissect: definitions. Their consumers are the
  statements of all modules of this directory.
dissect_bijOn_evenBlocks: content.  escape_witness: the pieces that are not contained in a block
  have an odd corner and form a chair of blocks, so the coarser tiling can be read off.  Consumer:
  Doubling.
isTiling_double_vadd_notched_iff: content.  escape_witness: the piece at an outer corner of the
  doubled chair lies in one block.  Its form for an arbitrary chair is used by ForcedTilings.
-/

module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

/-!
# Unit chairs and the keystone dissection

A cell of `ℤ^d` stands for a closed unit cube, `Q = {0,1}^d`, and a unit chair is a translate of
`K_o = Q ∖ {o}` for some `o ∈ Q`. The rule `dissect` replaces a chair `w + K_o` of a tiling of `F`
by the `2^d` chairs that tile `2(w + K_o)`; the result is a tiling of the doubled region `2F`.

* `dissect_bijOn_evenBlocks`: the rule is a bijection onto the tilings of `2F` that have a piece in
  every block `2z + Q`, `z ∈ F`.
* `isTiling_double_vadd_notched_iff`: for `d ≥ 1` the region `2(w + K_o)` has no other tiling than
  the dissection of `w + K_o`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Set
open scoped Pointwise

namespace D5.S3.Combinatorics.Polycubes.KeystoneDissection

variable {d : ℕ}

/-- A cell of `ℤ^d`; it stands for the unit cube `x + [0,1]^d`. -/
abbrev Cell (d : ℕ) := Fin d → ℤ

/-- The block `Q = {0,1}^d`. -/
def block (d : ℕ) : Set (Cell d) := {x | ∀ i, x i = 0 ∨ x i = 1}

/-- The chair `K_o = Q ∖ {o}` with notch `o`. -/
def notched (o : Cell d) : Set (Cell d) := block d \ {o}

/-- A unit chair is a translate of some `K_o`, `o ∈ Q`, by a vector of `ℤ^d`. -/
def IsChair (T : Set (Cell d)) : Prop := ∃ w : Cell d, ∃ o ∈ block d, T = w +ᵥ notched o

/-- A tiling of `R` is a partition of `R` into unit chairs. -/
structure IsTiling (τ : Set (Set (Cell d))) (R : Set (Cell d)) : Prop where
  /-- every piece is a unit chair -/
  chair : ∀ T ∈ τ, IsChair T
  /-- different pieces are disjoint -/
  disjoint : τ.PairwiseDisjoint id
  /-- the pieces fill `R` exactly -/
  cover : ⋃₀ τ = R

/-- `2F`: every cell `z` of `F` is replaced by the block `2z + Q`. -/
def double (F : Set (Cell d)) : Set (Cell d) := ⋃ z ∈ F, ((2 : ℤ) • z) +ᵥ block d

/-- One step of the keystone dissection. A chair `w + K_o` of `τ` contributes the keystone
`2w + (1,…,1) + K_o` and, for every octant `e ≠ o`, the arm `2(w + e) + K_{1 - e}`. -/
def dissect (τ : Set (Set (Cell d))) : Set (Set (Cell d)) :=
  {T | ∃ w : Cell d, ∃ o ∈ block d, w +ᵥ notched o ∈ τ ∧
    (T = ((2 : ℤ) • w + 1) +ᵥ notched o ∨
      ∃ e ∈ block d, e ≠ o ∧ T = ((2 : ℤ) • (w + e)) +ᵥ notched (1 - e))}

/-! ### Boxes and chairs in absolute coordinates -/

/-- The block of side `2` with smallest corner `a`. -/
private def box (a : Cell d) : Set (Cell d) := {x | ∀ i, x i = a i ∨ x i = a i + 1}

/-- The box with smallest corner `a` without the cell `m`; for `m` in the box it is a unit chair. -/
private def chair (a m : Cell d) : Set (Cell d) := {x | x ∈ box a ∧ x ≠ m}

/-- The block `w + Q` is the box with smallest corner `w`. -/
private theorem vadd_block (w : Cell d) : w +ᵥ block d = box w := by
  ext x
  simp only [mem_vadd_set, block, box, mem_ofPred_eq, vadd_eq_add]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rcases hy i with h | h <;> simp [h]
  · intro h
    refine ⟨x - w, fun i => ?_, by abel⟩
    rcases h i with h | h <;> simp [h]

/-- The chair `w + K_o` is the box with smallest corner `w` without the cell `w + o`. -/
private theorem vadd_notched (w o : Cell d) : w +ᵥ notched o = chair w (w + o) := by
  ext x
  have h := Set.ext_iff.1 (vadd_block w) x
  simp only [mem_vadd_set, vadd_eq_add] at h
  simp only [notched, chair, mem_vadd_set, vadd_eq_add, mem_sdiff, mem_singleton_iff, mem_ofPred_eq,
    ← h]
  constructor
  · rintro ⟨y, ⟨hy, ho⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, fun e => ho (add_left_cancel e)⟩
  · rintro ⟨⟨y, hy, rfl⟩, ho⟩
    exact ⟨y, ⟨hy, fun e => ho (by rw [e])⟩, rfl⟩

/-- The cell `w + o` lies in the box with smallest corner `w` if and only if `o ∈ Q`. -/
private theorem mem_box_add {w o : Cell d} : w + o ∈ box w ↔ o ∈ block d := by
  simp [box, block]

/-- The unit chairs are the boxes with one cell removed. -/
private theorem isChair_iff {T : Set (Cell d)} :
    IsChair T ↔ ∃ a m, m ∈ box a ∧ T = chair a m := by
  constructor
  · rintro ⟨w, o, ho, rfl⟩
    exact ⟨w, w + o, mem_box_add.2 ho, vadd_notched w o⟩
  · rintro ⟨a, m, hm, rfl⟩
    refine ⟨a, m - a, ?_, ?_⟩
    · rw [← mem_box_add (w := a)]; simpa using hm
    · rw [vadd_notched]; simp

/-- The cells of `2F` are those of the even boxes `2z + Q`, `z ∈ F`. -/
private theorem mem_double {F : Set (Cell d)} {x : Cell d} :
    x ∈ double F ↔ ∃ z ∈ F, x ∈ box ((2 : ℤ) • z) := by
  simp only [double, mem_iUnion, vadd_block, exists_prop]

/-- The pieces of the dissection in absolute coordinates: a chair with corner `w` and missing cell
`m` gives the keystone with corner `2w + (1,…,1)` and an arm in the even box of each of its cells
`z`. -/
private theorem mem_dissect {τ : Set (Set (Cell d))} {T : Set (Cell d)} :
    T ∈ dissect τ ↔ ∃ w m, m ∈ box w ∧ chair w m ∈ τ ∧
      (T = chair ((2 : ℤ) • w + 1) (w + 1 + m) ∨
        ∃ z ∈ chair w m, T = chair ((2 : ℤ) • z) (z + w + 1)) := by
  constructor
  · rintro ⟨w, o, ho, h, hT⟩
    rw [vadd_notched] at h
    refine ⟨w, w + o, mem_box_add.2 ho, h, ?_⟩
    rcases hT with rfl | ⟨e, he, hne, rfl⟩
    · left; rw [vadd_notched]; congr 1; module
    · right
      refine ⟨w + e, ⟨mem_box_add.2 he, fun h => hne (add_left_cancel h)⟩, ?_⟩
      rw [vadd_notched]; congr 1; module
  · rintro ⟨w, m, hm, h, hT⟩
    have hmo : m = w + (m - w) := by abel
    refine ⟨w, m - w, mem_box_add.1 (hmo ▸ hm), by rw [vadd_notched, ← hmo]; exact h, ?_⟩
    rcases hT with rfl | ⟨z, ⟨hz, hzm⟩, rfl⟩
    · left; rw [vadd_notched]; congr 1; module
    · right
      have hzo : z = w + (z - w) := by abel
      refine ⟨z - w, mem_box_add.1 (hzo ▸ hz), fun e => hzm (sub_left_injective e), ?_⟩
      rw [vadd_notched]; congr 1 <;> module

/-- Two cells of a block are separated by a coordinate; even boxes with a common cell agree. -/
private theorem evenBox_unique {x z z' : Cell d} (h : x ∈ box ((2 : ℤ) • z))
    (h' : x ∈ box ((2 : ℤ) • z')) : z = z' := by
  funext i
  have h1 := h i
  have h2 := h' i
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
  omega

private theorem exists_evenBox (x : Cell d) : ∃ z : Cell d, x ∈ box ((2 : ℤ) • z) :=
  ⟨fun i => x i / 2, fun i => by simp only [Pi.smul_apply, smul_eq_mul]; omega⟩

/-- For `d ≥ 2` both values of every coordinate of the box occur in the chair. -/
private theorem exists_coord (hd : 2 ≤ d) (a m : Cell d) (i : Fin d) (c : ℤ)
    (hc : c = a i ∨ c = a i + 1) : ∃ x ∈ chair a m, x i = c := by
  obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ i := by
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
    exact exists_ne i
  let x0 : Cell d := Function.update a i c
  let x1 : Cell d := Function.update x0 j (a j + 1)
  have h0 : x0 ∈ box a := by
    intro r
    by_cases hr : r = i
    · subst hr; simpa [x0] using hc
    · simp [x0, hr]
  have h1 : x1 ∈ box a := by
    intro r
    by_cases hr : r = j
    · subst hr; simp [x1]
    · simpa [x1, hr] using h0 r
  have hne : x0 ≠ x1 := by
    intro h
    have := congrFun h j
    simp [x0, x1, hj] at this
  by_cases h : x0 = m
  · exact ⟨x1, ⟨h1, fun e => hne (h.trans e.symm)⟩, by simp [x1, x0, hj.symm]⟩
  · exact ⟨x0, ⟨h0, h⟩, by simp [x0]⟩

/-- For `d ≥ 2` a box without one cell is not empty. -/
private theorem chair_nonempty (hd : 2 ≤ d) (a m : Cell d) : (chair a m).Nonempty := by
  obtain ⟨x, hx, -⟩ := exists_coord hd a m ⟨0, by omega⟩ _ (Or.inl rfl)
  exact ⟨x, hx⟩

/-- A chair inside a box has the same box. -/
private theorem corner_eq_of_subset (hd : 2 ≤ d) {a m b : Cell d} (h : chair a m ⊆ box b) :
    a = b := by
  funext i
  obtain ⟨x, hx, hxi⟩ := exists_coord hd a m i _ (Or.inl rfl)
  obtain ⟨y, hy, hyi⟩ := exists_coord hd a m i _ (Or.inr rfl)
  have h1 := h hx i
  have h2 := h hy i
  omega

/-- For `d ≥ 2` a chair determines its corner and its missing cell. -/
private theorem chair_inj (hd : 2 ≤ d) {a m b n : Cell d} (hm : m ∈ box a)
    (h : chair a m = chair b n) : a = b ∧ m = n := by
  have hab : a = b := corner_eq_of_subset hd (h.subset.trans fun x hx => hx.1)
  subst hab
  refine ⟨rfl, ?_⟩
  by_contra hne
  have : m ∈ chair a n := ⟨hm, hne⟩
  rw [← h] at this
  exact this.2 rfl

/-- The corner `(1,…,1)` lies in the block `Q`. -/
private theorem one_mem_block : (1 : Cell d) ∈ block d := fun _ => Or.inr rfl

/-! ### The dissection of a tiling -/

/-- Two pieces of a tiling with a common cell are equal. -/
private theorem IsTiling.eq_of_mem {τ : Set (Set (Cell d))} {R : Set (Cell d)} (h : IsTiling τ R) :
    ∀ T ∈ τ, ∀ T' ∈ τ, ∀ x, x ∈ T → x ∈ T' → T = T' := fun _ hT _ hT' _ hx hx' =>
  h.disjoint.elim_set hT hT' _ hx hx'

/-- The cells of a tiled region are the cells of its pieces. -/
private theorem IsTiling.mem_iff {τ : Set (Set (Cell d))} {R : Set (Cell d)} (h : IsTiling τ R)
    {x : Cell d} : x ∈ R ↔ ∃ T ∈ τ, x ∈ T := by
  rw [← h.cover, mem_sUnion]

/-- The pieces of a tiling lie in the tiled region. -/
private theorem IsTiling.subset {τ : Set (Set (Cell d))} {R : Set (Cell d)} (h : IsTiling τ R)
    {T : Set (Cell d)} (hT : T ∈ τ) : T ⊆ R := fun _ hx => h.mem_iff.2 ⟨T, hT, hx⟩

/-- A set of unit chairs is a tiling of `R` if two of them with a common cell are equal and the
cells of the chairs are exactly those of `R`. -/
private theorem isTiling_of_forall {τ : Set (Set (Cell d))} {R : Set (Cell d)}
    (h1 : ∀ T ∈ τ, IsChair T) (h2 : ∀ T ∈ τ, ∀ T' ∈ τ, ∀ x, x ∈ T → x ∈ T' → T = T')
    (h3 : ∀ x, x ∈ R ↔ ∃ T ∈ τ, x ∈ T) : IsTiling τ R where
  chair := h1
  disjoint := fun T hT T' hT' hne =>
    Set.disjoint_left.2 fun x hx hx' => hne (h2 T hT T' hT' x hx hx')
  cover := by ext x; rw [mem_sUnion, h3]

/-- The corner `2w + (1,…,1)` of a keystone is not the corner of an even box. -/
private theorem parity_ne (hd : 0 < d) (w z : Cell d) : (2 : ℤ) • w + 1 ≠ (2 : ℤ) • z := by
  intro h
  have := congrFun h ⟨0, hd⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at this
  omega

/-- The missing cell of the keystone lies in its box if and only if that of the chair does. -/
private theorem centre_notch {w m : Cell d} : w + 1 + m ∈ box ((2 : ℤ) • w + 1) ↔ m ∈ box w := by
  refine forall_congr' fun i => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
  omega

private theorem arm_notch {w z : Cell d} (h : z ∈ box w) : z + w + 1 ∈ box ((2 : ℤ) • z) := by
  intro i
  have := h i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
  omega

/-- The cell of the keystone in the even box of `z` is `z + w + 1`. -/
private theorem mem_centre {w m x z : Cell d} (hx : x ∈ box ((2 : ℤ) • z)) :
    x ∈ chair ((2 : ℤ) • w + 1) (w + 1 + m) ↔ z ∈ chair w m ∧ x = z + w + 1 := by
  constructor
  · rintro ⟨h, hne⟩
    have hxz : x = z + w + 1 := by
      funext i
      have h1 := h i
      have h2 := hx i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at h1 h2 ⊢
      omega
    refine ⟨⟨fun i => ?_, ?_⟩, hxz⟩
    · have h1 := h i
      have h2 := hx i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at h1 h2
      omega
    · rintro rfl
      exact hne (by rw [hxz]; abel)
  · rintro ⟨⟨h, hne⟩, rfl⟩
    refine ⟨fun i => ?_, fun e => hne ?_⟩
    · have := h i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      omega
    · have : z + (w + 1) = m + (w + 1) := by rw [← add_assoc, e]; abel
      exact add_right_cancel this

/-- The piece of a dissection at a cell of the even box of `z`. -/
private theorem piece_at {τ : Set (Set (Cell d))} {T : Set (Cell d)} (hT : T ∈ dissect τ)
    {x z : Cell d} (hx : x ∈ T) (hz : x ∈ box ((2 : ℤ) • z)) :
    ∃ w m, m ∈ box w ∧ chair w m ∈ τ ∧ z ∈ chair w m ∧
      ((T = chair ((2 : ℤ) • w + 1) (w + 1 + m) ∧ x = z + w + 1) ∨
        (T = chair ((2 : ℤ) • z) (z + w + 1) ∧ x ≠ z + w + 1)) := by
  obtain ⟨w, m, hm, h, hT⟩ := mem_dissect.1 hT
  refine ⟨w, m, hm, h, ?_⟩
  rcases hT with rfl | ⟨z', hz', rfl⟩
  · obtain ⟨h1, h2⟩ := (mem_centre hz).1 hx
    exact ⟨h1, Or.inl ⟨rfl, h2⟩⟩
  · obtain rfl := evenBox_unique hx.1 hz
    exact ⟨hz', Or.inr ⟨rfl, hx.2⟩⟩

/-! ### Dimension one -/

/-- In dimension one a box without one of its cells is a single cell. -/
private theorem chair_line {a m x : Cell 1} (hm : m ∈ box a) (hx : x 0 = 2 * a 0 + 1 - m 0) :
    chair a m = {x} := by
  ext y
  have := hm 0
  simp only [chair, box, mem_ofPred_eq, Fin.forall_fin_one, mem_singleton_iff, funext_iff, ne_eq]
  omega

/-- In dimension one the unit chairs are the single cells. -/
private theorem isChair_line {T : Set (Cell 1)} : IsChair T ↔ ∃ x, T = {x} := by
  rw [isChair_iff]
  constructor
  · rintro ⟨a, m, hm, rfl⟩
    exact ⟨fun _ => 2 * a 0 + 1 - m 0, chair_line hm rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x, x + 1, fun i => Or.inr rfl, (chair_line (fun i => Or.inr rfl) ?_).symm⟩
    ring

/-- In dimension one the only tiling of a region is its partition into single cells. -/
private theorem isTiling_line_iff {τ : Set (Set (Cell 1))} {R : Set (Cell 1)} :
    IsTiling τ R ↔ τ = singleton '' R := by
  constructor
  · intro h
    ext T
    constructor
    · intro hT
      obtain ⟨x, rfl⟩ := isChair_line.1 (h.chair T hT)
      exact ⟨x, h.subset hT rfl, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨T, hT, hxT⟩ := h.mem_iff.1 hx
      obtain ⟨y, rfl⟩ := isChair_line.1 (h.chair T hT)
      rwa [← mem_singleton_iff.1 hxT] at hT
  · rintro rfl
    refine isTiling_of_forall ?_ ?_ ?_
    · rintro _ ⟨x, -, rfl⟩
      exact isChair_line.2 ⟨x, rfl⟩
    · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ z hz hz'
      rw [← mem_singleton_iff.1 hz, ← mem_singleton_iff.1 hz']
    · intro x
      simp

/-- In dimension one the dissection divides every cell into two cells. -/
private theorem dissect_line (F : Set (Cell 1)) :
    dissect (singleton '' F) = singleton '' double F := by
  ext T
  rw [mem_dissect]
  constructor
  · rintro ⟨w, m, hm, ⟨c, hc, he⟩, hT⟩
    have h0 := hm 0
    have hz : ∀ z ∈ chair w m, z = c := by
      intro z hz
      rw [← he] at hz
      exact hz
    have hc0 : c ∈ chair w m := he ▸ mem_singleton c
    have h1 := hc0.1 0
    have h2 : c 0 ≠ m 0 := fun e => hc0.2 (funext fun i => by rw [Subsingleton.elim i 0, e])
    rcases hT with rfl | ⟨z, hz', rfl⟩
    · refine ⟨fun _ => w 0 + 1 + c 0, mem_double.2 ⟨c, hc, fun i => ?_⟩,
        (chair_line (centre_notch.2 hm) ?_).symm⟩
      · simp only [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul]
        omega
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        omega
    · obtain rfl := hz z hz'
      refine ⟨fun _ => 3 * z 0 - w 0, mem_double.2 ⟨z, hc, fun i => ?_⟩,
        (chair_line (arm_notch hz'.1) ?_).symm⟩
      · simp only [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul]
        omega
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        omega
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hb⟩ := mem_double.1 hx
    have hn : z + 1 ∈ box z := fun i => Or.inr rfl
    have h1 : chair z (z + 1) = {z} := chair_line hn (by
      rw [Pi.add_apply, Pi.one_apply]
      ring)
    refine ⟨z, z + 1, hn, ⟨z, hz, h1.symm⟩, ?_⟩
    have h0 := hb 0
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    rcases h0 with h0 | h0
    · refine Or.inr ⟨z, by rw [h1]; exact mem_singleton z,
        (chair_line (arm_notch fun i => Or.inl rfl) ?_).symm⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      omega
    · refine Or.inl (chair_line (centre_notch.2 hn) ?_).symm
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      omega

/-! ### The dissection is a tiling, and tilings that come from a dissection -/

/-- The dissection of a tiling of `F` is a tiling of `2F`. -/
private theorem isTiling_dissect (hd : 0 < d) {τ : Set (Set (Cell d))} {F : Set (Cell d)}
    (h : IsTiling τ F) : IsTiling (dissect τ) (double F) := by
  rcases eq_or_ne d 1 with rfl | hd1
  · rw [isTiling_line_iff.1 h, dissect_line]
    exact isTiling_line_iff.2 rfl
  refine isTiling_of_forall ?_ ?_ ?_
  · intro T hT
    obtain ⟨w, m, hm, -, rfl | ⟨z, hz, rfl⟩⟩ := mem_dissect.1 hT
    · exact isChair_iff.2 ⟨_, _, centre_notch.2 hm, rfl⟩
    · exact isChair_iff.2 ⟨_, _, arm_notch hz.1, rfl⟩
  · intro T hT T' hT' x hx hx'
    obtain ⟨z, hz⟩ := exists_evenBox x
    obtain ⟨w, m, hm, ht, hzt, hc⟩ := piece_at hT hx hz
    obtain ⟨w', m', hm', ht', hzt', hc'⟩ := piece_at hT' hx' hz
    obtain ⟨rfl, rfl⟩ := chair_inj (by omega) hm (h.eq_of_mem _ ht _ ht' z hzt hzt')
    rcases hc with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hc' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  · intro x
    obtain ⟨z, hz⟩ := exists_evenBox x
    constructor
    · intro hx
      obtain ⟨z', hz', hxz'⟩ := mem_double.1 hx
      obtain rfl := evenBox_unique hz hxz'
      obtain ⟨t, ht, hzt⟩ := h.mem_iff.1 hz'
      obtain ⟨w, m, hm, rfl⟩ := isChair_iff.1 (h.chair t ht)
      by_cases hxw : x = z + w + 1
      · exact ⟨_, mem_dissect.2 ⟨w, m, hm, ht, Or.inl rfl⟩, (mem_centre hz).2 ⟨hzt, hxw⟩⟩
      · exact ⟨_, mem_dissect.2 ⟨w, m, hm, ht, Or.inr ⟨z, hzt, rfl⟩⟩, hz, hxw⟩
    · rintro ⟨T, hT, hx⟩
      obtain ⟨w, m, hm, ht, hzt, -⟩ := piece_at hT hx hz
      exact mem_double.2 ⟨z, h.subset ht hzt, hz⟩

/-- A chair that meets every even box in at most one cell has an odd corner. -/
private theorem odd_corner (hd : 2 ≤ d) {a n : Cell d}
    (h : ∀ z, ∀ x ∈ chair a n, ∀ x' ∈ chair a n, x ∈ box ((2 : ℤ) • z) → x' ∈ box ((2 : ℤ) • z) →
      x = x') : ∃ w : Cell d, a = (2 : ℤ) • w + 1 := by
  suffices ho : ∀ i, a i % 2 = 1 by
    refine ⟨fun i => a i / 2, funext fun i => ?_⟩
    have := ho i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    omega
  intro i
  by_contra hi
  obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ i := by
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
    exact exists_ne i
  let p : ℤ → ℤ → Cell d := fun α β r => if r = i then a i + α else if r = j then a j + β else a r
  have hp : ∀ α β, (α = 0 ∨ α = 1) → (β = 0 ∨ β = 1) → p α β ∈ box a := by
    intro α β hα hβ r
    simp only [p]
    split_ifs with h1 h2
    · subst h1; omega
    · subst h2; omega
    · exact Or.inl rfl
  have hq : ∀ β, (β = 0 ∨ β = 1) → p 0 β = n ∨ p 1 β = n := by
    intro β hβ
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz⟩ := exists_evenBox (p 0 β)
    have hz' : p 1 β ∈ box ((2 : ℤ) • z) := by
      intro r
      have := hz r
      simp only [p, Pi.smul_apply, smul_eq_mul] at this ⊢
      by_cases hr : r = i
      · subst hr
        simp only [ite_true] at this ⊢
        omega
      · simpa only [hr, ite_false] using this
    have := congrFun (h z _ ⟨hp 0 β (by simp) hβ, hcon.1⟩ _ ⟨hp 1 β (by simp) hβ, hcon.2⟩ hz hz') i
    simp [p] at this
  have e : ∀ {f : Cell d}, f = n → f j = n j := fun h => by rw [h]
  rcases hq 0 (by simp) with h0 | h0 <;> rcases hq 1 (by simp) with h1 | h1
  all_goals
    have h0 := e h0
    have h1 := e h1
    simp only [p, hj, ite_true, ite_false] at h0 h1
    omega

/-- If every even box contains a piece, the tiling is the dissection of a tiling. -/
private theorem exists_dissect_eq (hd : 2 ≤ d) {τ : Set (Set (Cell d))} {F : Set (Cell d)}
    (h : IsTiling τ (double F)) (hall : ∀ z ∈ F, ∃ T ∈ τ, T ⊆ box ((2 : ℤ) • z)) :
    ∃ τ', IsTiling τ' F ∧ dissect τ' = τ := by
  have hall' : ∀ z, ∃ n, z ∈ F → n ∈ box ((2 : ℤ) • z) ∧ chair ((2 : ℤ) • z) n ∈ τ := by
    intro z
    by_cases hz : z ∈ F
    · obtain ⟨T, hT, hsub⟩ := hall z hz
      obtain ⟨a, n, hn, rfl⟩ := isChair_iff.1 (h.chair T hT)
      obtain rfl := corner_eq_of_subset hd hsub
      exact ⟨n, fun _ => ⟨hn, hT⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose X hX using hall'
  have hF : ∀ T ∈ τ, ∀ x ∈ T, ∀ z, x ∈ box ((2 : ℤ) • z) → z ∈ F := by
    intro T hT x hx z hz
    obtain ⟨z', hz', hxz'⟩ := mem_double.1 (h.subset hT hx)
    exact evenBox_unique hz hxz' ▸ hz'
  -- a cell of a piece that is not an arm is the left-over cell
  have hleft : ∀ T ∈ τ, ∀ x ∈ T, ∀ z, x ∈ box ((2 : ℤ) • z) → T ≠ chair ((2 : ℤ) • z) (X z) →
      x = X z := by
    intro T hT x hx z hz hne
    by_contra hxX
    exact hne (h.eq_of_mem _ hT _ (hX z (hF T hT x hx z hz)).2 x hx ⟨hz, hxX⟩)
  have hcentre : ∀ w m, chair ((2 : ℤ) • w + 1) (w + 1 + m) ∈ τ → m ∈ box w →
      ∀ z ∈ chair w m, z ∈ F ∧ X z = z + w + 1 := by
    intro w m hT hm z hz
    have h1 := arm_notch hz.1
    have h2 := (mem_centre h1).2 ⟨hz, rfl⟩
    exact ⟨hF _ hT _ h2 z h1, (hleft _ hT _ h2 z h1 fun e =>
      parity_ne (by omega) w z (chair_inj hd (centre_notch.2 hm) e).1).symm⟩
  have hshape : ∀ T ∈ τ, (∃ z ∈ F, T = chair ((2 : ℤ) • z) (X z)) ∨
      ∃ w m, m ∈ box w ∧ T = chair ((2 : ℤ) • w + 1) (w + 1 + m) := by
    intro T hT
    by_cases hsm : ∃ z ∈ F, T = chair ((2 : ℤ) • z) (X z)
    · exact Or.inl hsm
    · right
      push Not at hsm
      obtain ⟨a, n, hn, rfl⟩ := isChair_iff.1 (h.chair T hT)
      obtain ⟨w, rfl⟩ := odd_corner hd (a := a) (n := n) (by
        intro z x hx x' hx' hz hz'
        have := hsm z (hF _ hT x hx z hz)
        rw [hleft _ hT x hx z hz this, hleft _ hT x' hx' z hz' this])
      have he : n = w + 1 + (n - w - 1) := by abel
      refine ⟨w, n - w - 1, centre_notch.1 (he ▸ hn), by rw [← he]⟩
  let τ' : Set (Set (Cell d)) :=
    {t | ∃ w m, m ∈ box w ∧ t = chair w m ∧ chair ((2 : ℤ) • w + 1) (w + 1 + m) ∈ τ}
  have hτ' : ∀ w m, m ∈ box w → chair w m ∈ τ' → chair ((2 : ℤ) • w + 1) (w + 1 + m) ∈ τ := by
    rintro w m hm ⟨w', m', hm', he, h'⟩
    obtain ⟨rfl, rfl⟩ := chair_inj hd hm he
    exact h'
  have ht : IsTiling τ' F := by
    refine isTiling_of_forall ?_ ?_ ?_
    · rintro _ ⟨w, m, hm, rfl, -⟩
      exact isChair_iff.2 ⟨w, m, hm, rfl⟩
    · rintro _ ⟨w, m, hm, rfl, hT⟩ _ ⟨w', m', hm', rfl, hT'⟩ z hz hz'
      have h1 := (hcentre w m hT hm z hz).2
      have h2 := (hcentre w' m' hT' hm' z hz').2
      have hw : w = w' := by
        have := h1.symm.trans h2
        exact add_left_cancel (add_right_cancel this)
      subst hw
      have hb := arm_notch hz.1
      obtain ⟨-, he⟩ := chair_inj hd (centre_notch.2 hm) (h.eq_of_mem _ hT _ hT' (z + w + 1)
        ((mem_centre hb).2 ⟨hz, rfl⟩) ((mem_centre hb).2 ⟨hz', rfl⟩))
      rw [add_left_cancel he]
    · intro z
      constructor
      · intro hz
        obtain ⟨hXb, hXT⟩ := hX z hz
        obtain ⟨T, hT, hXm⟩ := h.mem_iff.1 (mem_double.2 ⟨z, hz, hXb⟩)
        rcases hshape T hT with ⟨z', hz', rfl⟩ | ⟨w, m, hm, rfl⟩
        · obtain rfl := evenBox_unique hXm.1 hXb
          exact absurd rfl hXm.2
        · exact ⟨_, ⟨w, m, hm, rfl, hT⟩, ((mem_centre hXb).1 hXm).1⟩
      · rintro ⟨_, ⟨w, m, hm, rfl, hT⟩, hz⟩
        exact (hcentre w m hT hm z hz).1
  refine ⟨τ', ht, ?_⟩
  ext T
  constructor
  · intro hT
    obtain ⟨w, m, hm, ht, hT⟩ := mem_dissect.1 hT
    have hc := hτ' w m hm ht
    rcases hT with rfl | ⟨z, hz, rfl⟩
    · exact hc
    · obtain ⟨h1, h2⟩ := hcentre w m hc hm z hz
      rw [← h2]
      exact (hX z h1).2
  · intro hT
    rcases hshape T hT with ⟨z, hz, rfl⟩ | ⟨w, m, hm, rfl⟩
    · obtain ⟨_, ⟨w, m, hm, rfl, hc⟩, hzt⟩ := ht.mem_iff.1 hz
      rw [(hcentre w m hc hm z hzt).2]
      exact mem_dissect.2 ⟨w, m, hm, ⟨w, m, hm, rfl, hc⟩, Or.inr ⟨z, hzt, rfl⟩⟩
    · exact mem_dissect.2 ⟨w, m, hm, ⟨w, m, hm, rfl, hT⟩, Or.inl rfl⟩

/-- The keystones of a dissection determine the original chairs. -/
private theorem centre_mem_dissect (hd : 2 ≤ d) {τ : Set (Set (Cell d))} {w m : Cell d}
    (hm : m ∈ box w) : chair ((2 : ℤ) • w + 1) (w + 1 + m) ∈ dissect τ ↔ chair w m ∈ τ := by
  constructor
  · intro h
    obtain ⟨w', m', hm', ht, he | ⟨z, -, he⟩⟩ := mem_dissect.1 h
    · obtain ⟨h1, h2⟩ := chair_inj hd (centre_notch.2 hm) he
      have hw : w = w' := by
        funext i
        have := congrFun h1 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at this
        omega
      subst hw
      rwa [add_left_cancel h2]
    · exact absurd (chair_inj hd (centre_notch.2 hm) he).1 (parity_ne (by omega) w z)
  · exact fun h => mem_dissect.2 ⟨w, m, hm, h, Or.inl rfl⟩

/-- An inclusion between sets of unit chairs can be checked in absolute coordinates. -/
private theorem subset_of_forall_chair {τ τ' : Set (Set (Cell d))} (h : ∀ t ∈ τ, IsChair t)
    (hc : ∀ w m, m ∈ box w → chair w m ∈ τ → chair w m ∈ τ') : τ ⊆ τ' := by
  intro t ht
  obtain ⟨w, m, hm, rfl⟩ := isChair_iff.1 (h t ht)
  exact hc w m hm ht

/-- A tiling contained in another tiling of the same region is equal to it. -/
private theorem IsTiling.eq_of_subset (hd : 0 < d) {τ τ' : Set (Set (Cell d))} {R : Set (Cell d)}
    (h : IsTiling τ R) (h' : IsTiling τ' R) (hs : τ ⊆ τ') : τ = τ' := by
  rcases eq_or_ne d 1 with rfl | hd1
  · rw [isTiling_line_iff.1 h, isTiling_line_iff.1 h']
  refine hs.antisymm fun T hT => ?_
  obtain ⟨a, m, -, rfl⟩ := isChair_iff.1 (h'.chair T hT)
  obtain ⟨x, hx⟩ := chair_nonempty (by omega) a m
  obtain ⟨T', hT', hx'⟩ := h.mem_iff.1 (h'.subset hT hx)
  exact h'.eq_of_mem _ hT _ (hs hT') x hx hx' ▸ hT'

/-- A unit chair tiles itself. -/
private theorem isTiling_singleton {t : Set (Cell d)} (ht : IsChair t) : IsTiling {t} t :=
  ⟨by rintro _ rfl; exact ht, pairwiseDisjoint_singleton _ _, sUnion_singleton t⟩

/-- For `d ≥ 1` a unit chair has only the tiling with one piece. -/
private theorem isTiling_chair_iff (hd : 0 < d) {τ : Set (Set (Cell d))} {t : Set (Cell d)}
    (ht : IsChair t) : IsTiling τ t ↔ τ = {t} := by
  rcases eq_or_ne d 1 with rfl | hd1
  · obtain ⟨x, rfl⟩ := isChair_line.1 ht
    rw [isTiling_line_iff, image_singleton]
  refine ⟨fun h => ?_, by rintro rfl; exact isTiling_singleton ht⟩
  refine (IsTiling.eq_of_subset hd (isTiling_singleton ht) h ?_).symm
  obtain ⟨a, m, hm, rfl⟩ := isChair_iff.1 ht
  obtain ⟨x, hx⟩ := chair_nonempty (by omega) a m
  obtain ⟨T, hT, -⟩ := h.mem_iff.1 hx
  obtain ⟨b, n, hn, rfl⟩ := isChair_iff.1 (h.chair T hT)
  obtain rfl := corner_eq_of_subset (by omega) ((h.subset hT).trans fun x hx => hx.1)
  have : m = n := by
    by_contra hne
    exact (h.subset hT ⟨hm, hne⟩).2 rfl
  subst this
  rwa [singleton_subset_iff]

/-- The dissection of a larger set of chairs is larger. -/
private theorem dissect_mono {τ τ' : Set (Set (Cell d))} (h : τ ⊆ τ') : dissect τ ⊆ dissect τ' := by
  rintro T ⟨w, o, ho, hT, hc⟩
  exact ⟨w, o, ho, h hT, hc⟩

/-- For `d ≥ 1` and every unit chair `t` the region `2t` has exactly one tiling by unit chairs, the
keystone dissection of `t`. -/
private theorem isTiling_double_chair_iff (hd : 0 < d) {τ : Set (Set (Cell d))} {t : Set (Cell d)}
    (ht : IsChair t) : IsTiling τ (double t) ↔ τ = dissect {t} := by
  rcases eq_or_ne d 1 with rfl | hd1
  · obtain ⟨x, rfl⟩ := isChair_line.1 ht
    have h : ({{x}} : Set (Set (Cell 1))) = singleton '' {x} := image_singleton.symm
    rw [h, dissect_line]
    exact isTiling_line_iff
  have hd2 : 2 ≤ d := by omega
  refine ⟨fun h => ?_, by rintro rfl; exact isTiling_dissect hd (isTiling_singleton ht)⟩
  obtain ⟨a, m, hm, rfl⟩ := isChair_iff.1 ht
  obtain ⟨τ', h1, h2⟩ := exists_dissect_eq hd2 h (by
    intro z hz
    let c : Cell d := fun i => if z i = a i then 2 * a i else 2 * a i + 3
    have hc : c ∈ box ((2 : ℤ) • z) := by
      intro i
      have := hz.1 i
      simp only [c, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> omega
    obtain ⟨T, hT, hcT⟩ := h.mem_iff.1 (mem_double.2 ⟨z, hz, hc⟩)
    refine ⟨T, hT, ?_⟩
    obtain ⟨g, n, hn, rfl⟩ := isChair_iff.1 (h.chair T hT)
    suffices hg : g = (2 : ℤ) • z by subst hg; exact fun x hx => hx.1
    have hb : ∀ x ∈ chair g n, ∀ i, 2 * a i ≤ x i ∧ x i ≤ 2 * a i + 3 := by
      intro x hx i
      obtain ⟨y, hy, hxy⟩ := mem_double.1 (h.subset hT hx)
      have h1 := hy.1 i
      have h2 := hxy i
      simp only [Pi.smul_apply, smul_eq_mul] at h2
      omega
    funext i
    obtain ⟨x, hx, hxi⟩ := exists_coord hd2 g n i _ (Or.inl rfl)
    obtain ⟨y, hy, hyi⟩ := exists_coord hd2 g n i _ (Or.inr rfl)
    have h1 := hb x hx i
    have h2 := hb y hy i
    have h3 := hcT.1 i
    have h4 := hz.1 i
    simp only [c] at h3
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs at h3 <;> omega)
  rw [← h2, (isTiling_chair_iff hd ht).1 h1]

/-- The translates of `K_o` are unit chairs. -/
private theorem isChair_vadd_notched {w o : Cell d} (ho : o ∈ block d) : IsChair (w +ᵥ notched o) :=
  ⟨w, o, ho, rfl⟩

/-- The chair `K_o` is a unit chair. -/
private theorem isChair_notched {o : Cell d} (ho : o ∈ block d) : IsChair (notched o) :=
  zero_vadd (Cell d) (notched o) ▸ isChair_vadd_notched ho

/-- The rule in coordinates. The dissection of the chair with corner `w` and notch
`o` consists of the central child with notch `o` and of one child in every octant
`e ≠ o`, with notch `(1,…,1) - e`. -/
private theorem dissect_singleton (w : Cell d) {o : Cell d} (ho : o ∈ block d) :
    dissect {w +ᵥ notched o} =
      insert (((2 : ℤ) • w + 1) +ᵥ notched o)
        ((fun e => ((2 : ℤ) • (w + e)) +ᵥ notched (1 - e)) '' (block d \ {o})) := by
  ext T
  have tail : (T = ((2 : ℤ) • w + 1) +ᵥ notched o ∨
      ∃ e ∈ block d, e ≠ o ∧ T = ((2 : ℤ) • (w + e)) +ᵥ notched (1 - e)) →
      T ∈ insert (((2 : ℤ) • w + 1) +ᵥ notched o)
        ((fun e => ((2 : ℤ) • (w + e)) +ᵥ notched (1 - e)) '' (block d \ {o})) := by
    rintro (rfl | ⟨e, he, hne, rfl⟩)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨e, ⟨he, hne⟩, rfl⟩
  constructor
  · intro hT
    obtain rfl | rfl | hd : d = 0 ∨ d = 1 ∨ 2 ≤ d := by omega
    · obtain ⟨w', o', -, -, hT⟩ := hT
      obtain rfl := Subsingleton.elim w' w
      obtain rfl := Subsingleton.elim o' o
      exact tail hT
    · have h1 : ({w +ᵥ notched o} : Set (Set (Cell 1))) =
          singleton '' {fun _ => w 0 + 1 - o 0} := by
        rw [image_singleton, vadd_notched, chair_line (mem_box_add.2 ho)]
        rw [Pi.add_apply]
        ring
      rw [h1, dissect_line] at hT
      obtain ⟨y, hy, rfl⟩ := hT
      obtain ⟨z, rfl, hb⟩ := mem_double.1 hy
      have hb := hb 0
      have ho0 := ho 0
      simp only [Pi.smul_apply, smul_eq_mul] at hb
      have he : (1 - o : Cell 1) ∈ block 1 := by
        intro i
        rw [Subsingleton.elim i 0, Pi.sub_apply, Pi.one_apply]
        omega
      apply tail
      by_cases hy0 : y 0 = 2 * w 0 + 2 - o 0
      · left
        rw [vadd_notched]
        refine (chair_line (mem_box_add.2 ho) ?_).symm
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        omega
      · refine Or.inr ⟨1 - o, he, fun h => ?_, ?_⟩
        · have := congrFun h 0
          simp only [Pi.sub_apply, Pi.one_apply] at this
          omega
        · rw [vadd_notched]
          refine (chair_line (mem_box_add.2 (by rwa [sub_sub_cancel])) ?_).symm
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
          omega
    · obtain ⟨w', o', ho', he, hT⟩ := hT
      rw [mem_singleton_iff, vadd_notched, vadd_notched] at he
      obtain ⟨rfl, h2⟩ := chair_inj hd (mem_box_add.2 ho') he
      obtain rfl := add_left_cancel h2
      exact tail hT
  · rintro (rfl | ⟨e, ⟨he, hne⟩, rfl⟩)
    · exact ⟨w, o, ho, rfl, Or.inl rfl⟩
    · exact ⟨w, o, ho, rfl, Or.inr ⟨e, he, hne, rfl⟩⟩

private theorem dissect_injOn (hd : 2 ≤ d) {F : Set (Cell d)} {A : Set (Cell d)} {a m : Cell d}
    (hA : A = chair ((2 : ℤ) • a) m) :
    InjOn (fun τ => insert A (dissect τ)) {τ | IsTiling τ F} := by
  have key : ∀ τ τ' : Set (Set (Cell d)), IsTiling τ F →
      insert A (dissect τ) = insert A (dissect τ') → τ ⊆ τ' := by
    intro τ τ' h he
    refine subset_of_forall_chair h.chair fun w n hn ht => ?_
    have h1 : chair ((2 : ℤ) • w + 1) (w + 1 + n) ∈ insert A (dissect τ') :=
      he ▸ mem_insert_of_mem _ ((centre_mem_dissect hd hn).2 ht)
    refine (centre_mem_dissect hd hn).1 (h1.resolve_left fun h2 => ?_)
    exact parity_ne (by omega) w a (chair_inj hd (centre_notch.2 hn) (h2.trans hA)).1
  intro τ h τ' h' he
  exact (key τ τ' h he).antisymm (key τ' τ h' he.symm)

/-- In dimension zero the dissection does not change a tiling. -/
private theorem dissect_bijOn_zero (F : Set (Cell 0)) :
    BijOn dissect {τ | IsTiling τ F} {τ | IsTiling τ (double F)} := by
  have h0 : ∀ a m : Cell 0, chair a m = ∅ := fun a m =>
    eq_empty_of_forall_notMem fun x hx => hx.2 (Subsingleton.elim x m)
  have h1 : double F = F := by
    ext x
    rw [mem_double]
    exact ⟨fun ⟨z, hz, _⟩ => Subsingleton.elim z x ▸ hz, fun hx => ⟨x, hx, fun i => i.elim0⟩⟩
  rw [h1]
  refine (bijOn_id _).congr fun τ h => ?_
  have h : IsTiling τ F := h
  ext T
  rw [mem_dissect]
  constructor
  · intro hT
    obtain ⟨a, m, hm, rfl⟩ := isChair_iff.1 (h.chair T hT)
    exact ⟨a, m, hm, hT, Or.inl ((h0 _ _).trans (h0 _ _).symm)⟩
  · rintro ⟨w, m, -, hw, hT⟩
    have hT : T = ∅ := by
      rcases hT with rfl | ⟨z, -, rfl⟩
      · exact h0 _ _
      · exact h0 _ _
    rw [hT, ← h0 w m]
    exact hw

/-- In dimension at most one every tiling of `2F` has a piece in every block `2z + Q`, `z ∈ F`. -/
private theorem exists_piece_of_lt_two (hd : d < 2) {τ : Set (Set (Cell d))} {F : Set (Cell d)}
    (h : IsTiling τ (double F)) : ∀ z ∈ F, ∃ T ∈ τ, T ⊆ ((2 : ℤ) • z) +ᵥ block d := by
  intro z hz
  obtain ⟨T, hT, hx⟩ := h.mem_iff.1 (mem_double.2 ⟨z, hz, fun i => Or.inl rfl⟩)
  refine ⟨T, hT, ?_⟩
  rw [vadd_block]
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · exact fun x _ i => i.elim0
  · obtain ⟨y, rfl⟩ := isChair_line.1 (h.chair T hT)
    rw [← mem_singleton_iff.1 hx]
    exact singleton_subset_iff.2 fun i => Or.inl rfl

/-- **The image of the keystone rule.** For every dimension `d` and every set `F` of cells the rule
`dissect` is a bijection from the tilings of `F` to those tilings of `2F` that have a piece inside
each of the blocks `2z + Q`, `z ∈ F`. -/
theorem dissect_bijOn_evenBlocks (F : Set (Cell d)) :
    BijOn dissect {τ | IsTiling τ F}
      {τ | IsTiling τ (double F) ∧ ∀ z ∈ F, ∃ T ∈ τ, T ⊆ ((2 : ℤ) • z) +ᵥ block d} := by
  by_cases hd : d < 2
  · have hS : {τ | IsTiling τ (double F) ∧ ∀ z ∈ F, ∃ T ∈ τ, T ⊆ ((2 : ℤ) • z) +ᵥ block d} =
        {τ | IsTiling τ (double F)} :=
      Set.ext fun τ => and_iff_left_of_imp fun h => exists_piece_of_lt_two hd h
    rw [hS]
    obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · exact dissect_bijOn_zero F
    · simp only [isTiling_line_iff, ofPred_eq_eq_singleton, ← dissect_line]
      exact bijOn_singleton.2 rfl
  have hd2 : 2 ≤ d := by omega
  refine ⟨fun τ h => ⟨isTiling_dissect (by omega) h, fun z hz => ?_⟩, fun τ h τ' h' he => ?_, ?_⟩
  · have h : IsTiling τ F := h
    obtain ⟨t, ht, hzt⟩ := h.mem_iff.1 hz
    obtain ⟨w, m, hm, rfl⟩ := isChair_iff.1 (h.chair t ht)
    refine ⟨_, mem_dissect.2 ⟨w, m, hm, ht, Or.inr ⟨z, hzt, rfl⟩⟩, ?_⟩
    rw [vadd_block]
    exact fun x hx => hx.1
  · exact dissect_injOn hd2 (F := F) (a := 0) (m := 0) rfl h h' (congrArg (insert _) he)
  · rintro τ ⟨h, hall⟩
    obtain ⟨τ', h1, h2⟩ := exists_dissect_eq hd2 h fun z hz => by
      simpa only [vadd_block] using hall z hz
    exact ⟨τ', h1, h2⟩

/-- **One step is forced.** For `d ≥ 1` the doubled chair `2(w + K_o)` has exactly one tiling by
unit chairs. It is the keystone dissection of `w + K_o`: the central chair `2w + (1,…,1) + K_o`
keeps the notch `o`, and the octant `e ≠ o` contains one chair, whose notch is `(1,…,1) - e`. -/
theorem isTiling_double_vadd_notched_iff (hd : 0 < d) (w : Cell d) {o : Cell d} (ho : o ∈ block d)
    {τ : Set (Set (Cell d))} :
    (IsTiling τ (double (w +ᵥ notched o)) ↔ τ = dissect {w +ᵥ notched o}) ∧
      dissect {w +ᵥ notched o} = insert (((2 : ℤ) • w + 1) +ᵥ notched o)
        ((fun e => ((2 : ℤ) • (w + e)) +ᵥ notched (1 - e)) '' (block d \ {o})) :=
  ⟨isTiling_double_chair_iff hd (isChair_vadd_notched ho), dissect_singleton w ho⟩

end D5.S3.Combinatorics.Polycubes.KeystoneDissection
