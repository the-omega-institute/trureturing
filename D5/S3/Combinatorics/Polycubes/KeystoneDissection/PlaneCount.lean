/- GID: D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane; instance=D5/S3/Combinatorics/Polycubes/KeystoneDissection/PlaneTilings.ncard_tilings_plane
   digest: The square of side eight without one quadrant has exactly 409 tilings by L-trominoes. -/

/-
admission_basis: escape-witness
All declarations are private.  `tilingCount_plane_one` and `tilingCount_square_four` are consumed by
  PlaneTilings.  escape_witness: the recursion on binary codes is proved to count tilings before the
  kernel evaluates it.
-/

module

public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.Doubling
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Tactic
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.Doubling

/-!
# L-tromino tilings counted by a verified recursion

In the plane a unit chair is an L-tromino. The tilings of a region are counted by the piece that
covers a fixed cell: a tiling of `R` is a chair `T ⊆ R` through this cell together with a tiling of
`R ∖ T`. Regions inside the square `{0,…,7}²` are coded by natural numbers whose binary digits mark
the cells. The recursion on codes is proved to count tilings, and the kernel evaluates it on the
code of `4K`, where `K` is the L-tromino. The value is `409`. On the codes of the sixteen squares of
side four without one cell the value is `1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Set
open scoped Pointwise

namespace D5.S3.Combinatorics.Polycubes.KeystoneDissection

variable {d : ℕ}

/-! ### Tilings counted by the piece that covers a cell -/

/-- The number of tilings of a region by unit chairs. -/
private noncomputable def tilingCount (R : Set (Cell d)) : ℕ := {τ | IsTiling τ R}.ncard

/-- A finite region has finitely many tilings. -/
private theorem finite_tilings {R : Set (Cell d)} (hR : R.Finite) : {τ | IsTiling τ R}.Finite :=
  hR.finite_subsets.finite_subsets.subset fun _ hτ _ hT => hτ.subset hT

/-- Tilings are counted by the piece that covers a given cell. -/
private theorem tilingCount_eq_sum {I : Type*} {R : Set (Cell d)} (hR : R.Finite) {x : Cell d}
    (hx : x ∈ R) (s : Finset I) (f : I → Set (Cell d))
    (hf : ∀ p ∈ s, IsChair (f p) ∧ x ∈ f p ∧ f p ⊆ R) (hinj : InjOn f s)
    (hall : ∀ T, IsChair T → x ∈ T → T ⊆ R → ∃ p ∈ s, f p = T) :
    tilingCount R = ∑ p ∈ s, tilingCount (R \ f p) := by
  have hins : ∀ p ∈ s, ∀ τ, IsTiling τ (R \ f p) → IsTiling (insert (f p) τ) R := by
    intro p hp τ h
    obtain ⟨h1, -, h2⟩ := hf p hp
    refine isTiling_of_forall ?_ ?_ ?_
    · rintro T (rfl | hT)
      · exact h1
      · exact h.chair T hT
    · rintro T (rfl | hT) T' (rfl | hT') y hy hy'
      · rfl
      · exact absurd hy (h.subset hT' hy').2
      · exact absurd hy' (h.subset hT hy).2
      · exact h.eq_of_mem T hT T' hT' y hy hy'
    · intro y
      constructor
      · intro hy
        by_cases hyp : y ∈ f p
        · exact ⟨_, mem_insert _ _, hyp⟩
        · obtain ⟨T, hT, hyT⟩ := h.mem_iff.1 ⟨hy, hyp⟩
          exact ⟨T, mem_insert_of_mem _ hT, hyT⟩
      · rintro ⟨T, rfl | hT, hy⟩
        · exact h2 hy
        · exact (h.subset hT hy).1
  have hnot : ∀ p ∈ s, ∀ τ, IsTiling τ (R \ f p) → f p ∉ τ := fun p hp τ h hT =>
    (h.subset hT (hf p hp).2.1).2 (hf p hp).2.1
  have hset : {τ | IsTiling τ R} =
      ⋃ p ∈ (s : Set I), insert (f p) '' {τ | IsTiling τ (R \ f p)} := by
    ext τ
    simp only [mem_iUnion, exists_prop, Finset.mem_coe]
    constructor
    · intro h
      have h : IsTiling τ R := h
      obtain ⟨T, hT, hxT⟩ := h.mem_iff.1 hx
      obtain ⟨p, hp, rfl⟩ := hall T (h.chair T hT) hxT (h.subset hT)
      refine ⟨p, hp, τ \ {f p}, ?_, insert_sdiff_self_of_mem hT⟩
      refine isTiling_of_forall (fun T' hT' => h.chair T' hT'.1)
        (fun T' hT' T'' hT'' => h.eq_of_mem T' hT'.1 T'' hT''.1) fun y => ?_
      constructor
      · rintro ⟨hy, hyp⟩
        obtain ⟨T', hT', hy'⟩ := h.mem_iff.1 hy
        exact ⟨T', ⟨hT', by rintro rfl; exact hyp hy'⟩, hy'⟩
      · rintro ⟨T', ⟨hT', hne⟩, hy⟩
        exact ⟨h.subset hT' hy, fun hyp => hne (h.eq_of_mem _ hT' _ hT y hy hyp)⟩
    · rintro ⟨p, hp, τ', h, rfl⟩
      exact hins p hp τ' h
  have hfin : ∀ p ∈ (s : Set I), (insert (f p) '' {τ | IsTiling τ (R \ f p)}).Finite :=
    fun p _ => (finite_tilings (hR.subset sdiff_subset)).image _
  rw [tilingCount, hset, s.finite_toSet.ncard_biUnion hfin, finsum_mem_coe_finset]
  · refine Finset.sum_congr rfl fun p hp => InjOn.ncard_image ?_
    intro τ h τ' h' he
    have h1 := congrArg (· \ {f p}) he
    simpa [insert_sdiff_of_mem, sdiff_singleton_eq_self (hnot p hp τ h),
      sdiff_singleton_eq_self (hnot p hp τ' h')] using h1
  · intro p hp q hq hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨τ, h, rfl⟩ ⟨τ', h', he⟩
    refine hne (hinj hp hq ((hins p hp τ h).eq_of_mem _ (mem_insert _ _) _ ?_ x
      (hf p hp).2.1 (hf q hq).2.1))
    rw [← he]
    exact mem_insert _ _

/-! ### Regions of the square of side eight as numbers -/

/-- Sets of cells of the square `{0,…,7}²` are coded by numbers below `2^64`: the cell `(i, j)` is
the binary digit with index `8 j + i`. -/
private def cellsOf (m : ℕ) : Set (Cell 2) :=
  {x | ∃ i j : Fin 8, x 0 = (i : ℕ) ∧ x 1 = (j : ℕ) ∧ m.testBit (8 * j + i) = true}

/-- The code of the chair with corner `(a, b)` and missing cell `(a + r, b + s)`. -/
private def chairMask (a b r s : ℕ) : ℕ := (771 ^^^ 2 ^ (8 * s + r)) * 2 ^ (8 * b + a)

/-- The positions `(u, v)` of a cell in the box of a chair with missing cell `(r, s)`. -/
private def offsets : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 1, 0), (0, 1, 1, 1),
    (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0)]

/-- The code of the chair that covers the last cell of `m` at the position `p`. -/
private def maskAt (m : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  chairMask (m.log2 % 8 - p.1) (m.log2 / 8 - p.2.1) p.2.2.1 p.2.2.2

private def fits (m : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.ble p.1 (m.log2 % 8) && (Nat.ble p.2.1 (m.log2 / 8) && (Nat.ble (m.log2 % 8 - p.1) 6 &&
    (Nat.ble (m.log2 / 8 - p.2.1) 6 && Nat.beq (m &&& maskAt m p) (maskAt m p))))

/-- `f m`, written so that the kernel turns `m` into a number before it unfolds `f`. The recursion
below then meets the same region in the same form again and evaluates it once. -/
private def withValue (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | m + 1 => f (m + 1)

private theorem withValue_eq (f : ℕ → ℕ) (m : ℕ) : withValue f m = f m := by
  cases m <;> rfl

/-- The number of tilings of the coded region, by exhaustive search. -/
private def countMask : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, m => bif Nat.beq m 0 then 1 else
      (offsets.map fun p => bif fits m p then withValue (countMask n) (m ^^^ maskAt m p) else 0).sum

private theorem testBit_chairMask : ∀ (a b : Fin 7) (r s : Fin 2) (i j : Fin 8),
    (chairMask a b r s).testBit (8 * j + i) = decide
      (((i.val = a ∨ i.val = a + 1) ∧ (j.val = b ∨ j.val = b + 1)) ∧
        ¬ (i.val = a + r ∧ j.val = b + s)) := by
  decide +kernel

private theorem chairMask_lt : ∀ (a b : Fin 7) (r s : Fin 2), chairMask a b r s < 2 ^ 64 := by
  decide +kernel

private theorem mem_offsets : ∀ u v r s : Fin 2, ¬ (u = r ∧ v = s) →
    ((u : ℕ), (v : ℕ), (r : ℕ), (s : ℕ)) ∈ offsets := by
  decide

private theorem offsets_spec : ∀ p ∈ offsets, p.1 < 2 ∧ p.2.1 < 2 ∧ p.2.2.1 < 2 ∧ p.2.2.2 < 2 ∧
    ¬ (p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2) := by
  decide

private theorem cellsOf_chairMask {a b r s : ℕ} (ha : a < 7) (hb : b < 7) (hr : r < 2)
    (hs : s < 2) : cellsOf (chairMask a b r s) = chair ![(a : ℤ), b] ![(a : ℤ) + r, b + s] := by
  ext x
  have key : ∀ i j : Fin 8, x 0 = (i : ℕ) → x 1 = (j : ℕ) →
      ((chairMask a b r s).testBit (8 * j + i) = true ↔
        x ∈ chair ![(a : ℤ), b] ![(a : ℤ) + r, b + s]) := by
    intro i j hi hj
    rw [testBit_chairMask ⟨a, ha⟩ ⟨b, hb⟩ ⟨r, hr⟩ ⟨s, hs⟩ i j, decide_eq_true_iff]
    simp only [chair, box, mem_ofPred_eq, Fin.forall_fin_two, ne_eq, funext_iff, hi, hj,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  constructor
  · rintro ⟨i, j, hi, hj, h⟩
    exact (key i j hi hj).1 h
  · intro hx
    have h0 := hx.1 0
    have h1 := hx.1 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    refine ⟨⟨(x 0).toNat, by omega⟩, ⟨(x 1).toNat, by omega⟩, ?_, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · exact (key ⟨(x 0).toNat, by omega⟩ ⟨(x 1).toNat, by omega⟩ (by dsimp only; omega)
        (by dsimp only; omega)).2 hx

private theorem testBit_eq_of_mem {m : ℕ} {x : Cell 2} (hx : x ∈ cellsOf m) {i j : ℕ}
    (hi : x 0 = i) (hj : x 1 = j) : m.testBit (8 * j + i) = true := by
  obtain ⟨i', j', hi', hj', h⟩ := hx
  rwa [show i = i' by omega, show j = j' by omega]

private theorem cellsOf_subset {c m : ℕ} (hc : c < 2 ^ 64) :
    cellsOf c ⊆ cellsOf m ↔ m &&& c = c := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun b => ?_
    rw [Nat.testBit_and]
    by_cases hb : c.testBit b
    · have hb64 : b < 64 := by
        by_contra hb'
        rw [Nat.testBit_lt_two_pow (hc.trans_le (Nat.pow_le_pow_right (by omega)
          (not_lt.1 hb')))] at hb
        exact absurd hb (by decide)
      have hx : (![((b % 8 : ℕ) : ℤ), ((b / 8 : ℕ) : ℤ)] : Cell 2) ∈ cellsOf c :=
        ⟨⟨b % 8, by omega⟩, ⟨b / 8, by omega⟩, by simp, by simp, by
          rw [show 8 * (b / 8) + b % 8 = b by omega]; exact hb⟩
      have := testBit_eq_of_mem (h hx) (i := b % 8) (j := b / 8) (by simp) (by simp)
      rw [show 8 * (b / 8) + b % 8 = b by omega] at this
      rw [this, hb]; rfl
    · rw [Bool.not_eq_true] at hb
      rw [hb, Bool.and_false]
  · rintro h x ⟨i, j, hi, hj, hb⟩
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨i, j, hi, hj, hb.1⟩

private theorem cellsOf_xor {c m : ℕ} (h : m &&& c = c) :
    cellsOf (m ^^^ c) = cellsOf m \ cellsOf c := by
  ext x
  constructor
  · rintro ⟨i, j, hi, hj, hb⟩
    have h1 : c.testBit (8 * j + i) = true → m.testBit (8 * j + i) = true := by
      intro hc
      rw [← h, Nat.testBit_and, Bool.and_eq_true] at hc
      exact hc.1
    rw [Nat.testBit_xor] at hb
    refine ⟨⟨i, j, hi, hj, ?_⟩, fun hx => ?_⟩
    · cases h2 : c.testBit (8 * j + i)
      · rw [h2] at hb; simpa using hb
      · exact h1 h2
    · have h2 := testBit_eq_of_mem hx hi hj
      rw [h2, h1 h2] at hb
      exact absurd hb (by decide)
  · rintro ⟨⟨i, j, hi, hj, hb⟩, hx⟩
    refine ⟨i, j, hi, hj, ?_⟩
    rw [Nat.testBit_xor, hb]
    cases h2 : c.testBit (8 * j + i)
    · rfl
    · exact absurd ⟨i, j, hi, hj, h2⟩ hx

private theorem cellsOf_zero : cellsOf 0 = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨i, j, -, -, h⟩
  simp at h

private theorem tilingCount_empty (hd : 2 ≤ d) : tilingCount (∅ : Set (Cell d)) = 1 := by
  rw [tilingCount, ncard_eq_one]
  exact ⟨∅, by ext τ; exact isTiling_empty_iff (by omega)⟩

private theorem countMask_eq (n m : ℕ) (hm : m < 2 ^ n) (hn : n ≤ 64) :
    countMask n m = tilingCount (cellsOf m) := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := by simpa using hm
    rw [cellsOf_zero, tilingCount_empty le_rfl]
    rfl
  | succ n ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [cellsOf_zero, tilingCount_empty le_rfl]
      rfl
    have hm0 : m ≠ 0 := hpos.ne'
    obtain ⟨b, hb⟩ : ∃ b, b = m.log2 := ⟨_, rfl⟩
    have hbit : m.testBit b = true := hb ▸ Nat.testBit_log2 hm0
    have hbn : b ≤ n := by
      have := (Nat.log2_lt hm0).2 hm
      omega
    have hmb : m < 2 ^ (b + 1) := (Nat.log2_lt hm0).1 (by omega)
    let x : Cell 2 := ![((b % 8 : ℕ) : ℤ), ((b / 8 : ℕ) : ℤ)]
    have hx : x ∈ cellsOf m := ⟨⟨b % 8, by omega⟩, ⟨b / 8, by omega⟩, by simp [x], by simp [x], by
      rw [show 8 * (b / 8) + b % 8 = b by omega]; exact hbit⟩
    have hfits : ∀ p, fits m p = true ↔ p.1 ≤ b % 8 ∧ p.2.1 ≤ b / 8 ∧ b % 8 - p.1 ≤ 6 ∧
        b / 8 - p.2.1 ≤ 6 ∧ m &&& maskAt m p = maskAt m p := by
      intro p
      simp only [fits, ← hb, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    -- the chair at the position `p`
    have hchair : ∀ p ∈ offsets, fits m p = true →
        cellsOf (maskAt m p) = chair ![((b % 8 - p.1 : ℕ) : ℤ), ((b / 8 - p.2.1 : ℕ) : ℤ)]
          ![((b % 8 - p.1 : ℕ) : ℤ) + p.2.2.1, ((b / 8 - p.2.1 : ℕ) : ℤ) + p.2.2.2] ∧
        maskAt m p < 2 ^ 64 := by
      intro p hp hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := offsets_spec p hp
      obtain ⟨h6, h7, h8, h9, -⟩ := (hfits p).1 hf
      rw [maskAt, ← hb]
      exact ⟨cellsOf_chairMask (by omega) (by omega) h3 h4,
        chairMask_lt ⟨b % 8 - p.1, by omega⟩ ⟨b / 8 - p.2.1, by omega⟩ ⟨_, h3⟩ ⟨_, h4⟩⟩
    have hfin : (cellsOf m).Finite := by
      refine (Set.Finite.pi' (t := fun _ : Fin 2 => Icc (0 : ℤ) 7) fun _ =>
        finite_Icc _ _).subset ?_
      rintro y ⟨i, j, hi, hj, -⟩ r
      fin_cases r
      · simp only [Fin.zero_eta, mem_Icc]; omega
      · simp only [Fin.mk_one, mem_Icc]; omega
    have hsum := tilingCount_eq_sum hfin hx (offsets.toFinset.filter fun p => fits m p = true)
      (fun p => cellsOf (maskAt m p)) (by
        intro p hp
        rw [Finset.mem_filter, List.mem_toFinset] at hp
        obtain ⟨hp, hf⟩ := hp
        obtain ⟨h1, h2, h3, h4, h5⟩ := offsets_spec p hp
        obtain ⟨h6, h7, h8, h9, h10⟩ := (hfits p).1 hf
        obtain ⟨hc, hlt⟩ := hchair p hp hf
        refine ⟨?_, ?_, (cellsOf_subset hlt).2 h10⟩
        · rw [hc]
          refine isChair_iff.2 ⟨_, _, ?_, rfl⟩
          simp only [box, mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          omega
        · rw [hc]
          simp only [x, chair, box, mem_ofPred_eq, Fin.forall_fin_two, ne_eq, funext_iff,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          omega) (by
        intro p hp q hq he
        rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hp hq
        obtain ⟨h1, h2, h3, h4, h5⟩ := offsets_spec p hp.1
        obtain ⟨h6, h7, h8, h9, h10⟩ := (hfits p).1 hp.2
        obtain ⟨k1, k2, k3, k4, k5⟩ := offsets_spec q hq.1
        obtain ⟨k6, k7, k8, k9, k10⟩ := (hfits q).1 hq.2
        simp only [(hchair p hp.1 hp.2).1, (hchair q hq.1 hq.2).1] at he
        obtain ⟨e1, e2⟩ := chair_inj le_rfl (by
          simp only [box, mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          omega) he
        have e3 := congrFun e1 0
        have e4 := congrFun e1 1
        have e5 := congrFun e2 0
        have e6 := congrFun e2 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e3 e4 e5 e6
        exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))) (by
        intro T hT hxT hsub
        obtain ⟨a, l, hl, rfl⟩ := isChair_iff.1 hT
        have hrange : ∀ y ∈ cellsOf m, 0 ≤ y 0 ∧ y 0 < 8 ∧ 0 ≤ y 1 ∧ y 1 < 8 := by
          rintro y ⟨i, j, hi, hj, -⟩
          omega
        have ha : 0 ≤ a 0 ∧ a 0 < 7 ∧ 0 ≤ a 1 ∧ a 1 < 7 := by
          obtain ⟨y1, hy1, h1⟩ := exists_coord le_rfl a l 0 _ (Or.inl rfl)
          obtain ⟨y2, hy2, h2⟩ := exists_coord le_rfl a l 0 _ (Or.inr rfl)
          obtain ⟨y3, hy3, h3⟩ := exists_coord le_rfl a l 1 _ (Or.inl rfl)
          obtain ⟨y4, hy4, h4⟩ := exists_coord le_rfl a l 1 _ (Or.inr rfl)
          have := hrange y1 (hsub hy1)
          have := hrange y2 (hsub hy2)
          have := hrange y3 (hsub hy3)
          have := hrange y4 (hsub hy4)
          omega
        have hx0 := hxT.1 0
        have hx1 := hxT.1 1
        have hl0 := hl 0
        have hl1 := hl 1
        have hne : ¬ (x 0 = l 0 ∧ x 1 = l 1) := fun h => hxT.2 (by
          funext r; fin_cases r; exacts [h.1, h.2])
        have hxv : x 0 = (b % 8 : ℕ) ∧ x 1 = (b / 8 : ℕ) := by simp [x]
        rw [hxv.1] at hx0 hne
        rw [hxv.2] at hx1 hne
        let p : ℕ × ℕ × ℕ × ℕ := (b % 8 - (a 0).toNat, b / 8 - (a 1).toNat,
          (l 0 - a 0).toNat, (l 1 - a 1).toNat)
        have hp : p ∈ offsets := mem_offsets ⟨b % 8 - (a 0).toNat, by omega⟩
          ⟨b / 8 - (a 1).toNat, by omega⟩ ⟨(l 0 - a 0).toNat, by omega⟩
          ⟨(l 1 - a 1).toNat, by omega⟩ (by
            simp only [Fin.mk.injEq]
            omega)
        have hmask : maskAt m p = chairMask (a 0).toNat (a 1).toNat (l 0 - a 0).toNat
            (l 1 - a 1).toNat := by
          simp only [maskAt, ← hb, p]
          congr 1 <;> omega
        have hcells : cellsOf (maskAt m p) = chair a l := by
          rw [hmask, cellsOf_chairMask (by omega) (by omega) (by omega) (by omega)]
          congr 1
          · funext r
            fin_cases r
            · simp; omega
            · simp; omega
          · funext r
            fin_cases r
            · simp; omega
            · simp; omega
        have hlt : maskAt m p < 2 ^ 64 := by
          rw [hmask]
          exact chairMask_lt ⟨(a 0).toNat, by omega⟩ ⟨(a 1).toNat, by omega⟩
            ⟨(l 0 - a 0).toNat, by omega⟩ ⟨(l 1 - a 1).toNat, by omega⟩
        refine ⟨p, ?_, hcells⟩
        rw [Finset.mem_filter, List.mem_toFinset]
        refine ⟨hp, (hfits p).2 ⟨?_, ?_, ?_, ?_, (cellsOf_subset hlt).1 (hcells ▸ hsub)⟩⟩
        all_goals
          simp only [p]
          omega)
    rw [hsum, Finset.sum_filter, List.sum_toFinset _ (by decide)]
    have hbeq : Nat.beq m 0 = false := by
      rw [← Bool.not_eq_true, Nat.beq_eq]; exact hm0
    rw [countMask, hbeq, Bool.cond_false]
    simp only [withValue_eq]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    cases hf : fits m p with
    | false => rfl
    | true =>
      obtain ⟨h6, h7, h8, h9, h10⟩ := (hfits p).1 hf
      obtain ⟨hc, hlt⟩ := hchair p hp hf
      rw [Bool.cond_true, ite_eq_left rfl, ← cellsOf_xor h10]
      refine ih _ ?_ (by omega)
      refine lt_of_lt_of_le (Nat.lt_pow_two_of_testBit (n := b) _ fun k hk => ?_)
        (Nat.pow_le_pow_right (by omega) hbn)
      have hcb : (maskAt m p).testBit b = true := by
        obtain ⟨h1, h2, h3, h4, h5⟩ := offsets_spec p hp
        have hxc : x ∈ cellsOf (maskAt m p) := by
          rw [hc]
          simp only [x, chair, box, mem_ofPred_eq, Fin.forall_fin_two, ne_eq, funext_iff,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          omega
        have := testBit_eq_of_mem hxc (i := b % 8) (j := b / 8) (by simp [x]) (by simp [x])
        rwa [show 8 * (b / 8) + b % 8 = b by omega] at this
      rw [Nat.testBit_xor]
      rcases hk.eq_or_lt with rfl | hk
      · rw [hbit, hcb]; rfl
      · have h11 : m.testBit k = false :=
          Nat.testBit_lt_two_pow (hmb.trans_le (Nat.pow_le_pow_right (by omega) hk))
        have h12 : (maskAt m p).testBit k = false := by
          rw [← h10, Nat.testBit_and, h11, Bool.false_and]
        rw [h11, h12]; rfl

private theorem countMask_plane : countMask 60 1085102596613472255 = 409 := by
  decide +kernel

private theorem testBit_plane : ∀ i j : Fin 8, (1085102596613472255 : ℕ).testBit (8 * j + i) =
    decide (¬ (4 ≤ i.val ∧ 4 ≤ j.val)) := by
  decide +kernel

/-- The cells of `4K` in the plane. -/
private theorem mem_plane_iff {x : Cell 2} : x ∈ double^[2] (notched (1 : Cell 2)) ↔
    (0 ≤ x 0 ∧ x 0 < 8) ∧ (0 ≤ x 1 ∧ x 1 < 8) ∧ ¬ (4 ≤ x 0 ∧ 4 ≤ x 1) := by
  rw [mem_iterate_double_iff]
  simp only [notched, block, mem_sdiff, mem_ofPred_eq, Fin.forall_fin_two, mem_singleton_iff,
    funext_iff, Pi.one_apply]
  norm_num
  omega

/-- The region `4K` of the plane, a square of side eight without a quadrant, has `409` tilings. -/
private theorem tilingCount_plane_one :
    tilingCount (double^[2] (notched (1 : Cell 2))) = 409 := by
  have h : double^[2] (notched (1 : Cell 2)) = cellsOf 1085102596613472255 := by
    ext x
    rw [mem_plane_iff]
    constructor
    · intro hx
      refine ⟨⟨(x 0).toNat, by omega⟩, ⟨(x 1).toNat, by omega⟩, by dsimp only; omega,
        by dsimp only; omega, ?_⟩
      rw [testBit_plane, decide_eq_true_iff]
      dsimp only
      omega
    · rintro ⟨i, j, hi, hj, h⟩
      rw [testBit_plane, decide_eq_true_iff] at h
      omega
  rw [h, ← countMask_eq 60 _ (by decide) (by decide), countMask_plane]

private theorem countMask_square : ∀ a b : Fin 4,
    countMask 28 (252645135 - 2 ^ (8 * b.val + a.val)) = 1 := by
  decide +kernel

private theorem testBit_square : ∀ (a b : Fin 4) (i j : Fin 8),
    (252645135 - 2 ^ (8 * b.val + a.val)).testBit (8 * j + i) =
      decide ((i.val < 4 ∧ j.val < 4) ∧ ¬ (i.val = a.val ∧ j.val = b.val)) := by
  decide +kernel

/-- A square of side four without one cell has one tiling, for each of its sixteen cells. -/
private theorem tilingCount_square_four {y : Cell 2} (hy : ∀ i, 0 ≤ y i ∧ y i < 2 ^ 2) :
    tilingCount ({x : Cell 2 | ∀ i, 0 ≤ x i ∧ x i < 2 ^ 2} \ {y}) = 1 := by
  have h0 := hy 0
  have h1 := hy 1
  norm_num at h0 h1
  let a : Fin 4 := ⟨(y 0).toNat, by omega⟩
  let b : Fin 4 := ⟨(y 1).toNat, by omega⟩
  have hc : ∀ x : Cell 2, x ∈ {x : Cell 2 | ∀ i, 0 ≤ x i ∧ x i < 2 ^ 2} \ {y} ↔
      ((0 ≤ x 0 ∧ x 0 < 4) ∧ (0 ≤ x 1 ∧ x 1 < 4)) ∧ ¬ (x 0 = y 0 ∧ x 1 = y 1) := by
    intro x
    simp only [mem_sdiff, mem_ofPred_eq, Fin.forall_fin_two, mem_singleton_iff, funext_iff]
    norm_num
  have h : {x : Cell 2 | ∀ i, 0 ≤ x i ∧ x i < 2 ^ 2} \ {y} =
      cellsOf (252645135 - 2 ^ (8 * b.val + a.val)) := by
    ext x
    rw [hc]
    constructor
    · intro hx
      refine ⟨⟨(x 0).toNat, by omega⟩, ⟨(x 1).toNat, by omega⟩, by dsimp only; omega,
        by dsimp only; omega, ?_⟩
      rw [testBit_square, decide_eq_true_iff]
      dsimp only [a, b]
      omega
    · rintro ⟨i, j, hi, hj, h⟩
      rw [testBit_square, decide_eq_true_iff] at h
      dsimp only [a, b] at h
      omega
  rw [h, ← countMask_eq 28 _ (lt_of_le_of_lt (Nat.sub_le _ _) (by decide)) (by decide),
    countMask_square]

end D5.S3.Combinatorics.Polycubes.KeystoneDissection
