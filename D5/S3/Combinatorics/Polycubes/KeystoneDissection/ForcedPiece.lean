/- GID: D5/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/KeystoneDissection/ForcedPiece
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: In dimension three or more every block next to saturated blocks contains a chair. -/

/-
admission_basis: escape-witness
exists_piece_subset_evenBlock: content.  escape_witness: two pieces at neighbouring cells of a block
  would have to miss three cells of saturated blocks.  This needs three coordinate directions.
  Its consequences for cones of blocks and for a block with a hole are used by Doubling.
-/

module

public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs

/-!
# In dimension at least three a block next to saturated blocks contains a piece

Fix a set of pairwise disjoint unit chairs. A block `2z + Q` is saturated if the chairs that are not
contained in it cover at most one of its cells.

* `exists_piece_subset_evenBlock`: for `d ≥ 3` a covered block whose neighbours in one orthant
  direction are saturated contains a chair.

The consequences proved here are used for the doubling theorem: every block `2z + Q` of a region
that is bounded in some orthant direction contains a piece, and the same holds for a block from
which one cell was removed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Set
open scoped Pointwise

namespace D5.S3.Combinatorics.Polycubes.KeystoneDissection

variable {d : ℕ}

/-! ### Reflections and translations -/

/-- The symmetry `x ↦ v ± x` of the lattice, with sign `-` at the coordinates in `s`. -/
private def mirror (s : Fin d → Bool) (v : Cell d) : Cell d ≃ Cell d where
  toFun x i := if s i then v i - x i else x i + v i
  invFun x i := if s i then v i - x i else x i - v i
  left_inv x := by funext i; dsimp only; split_ifs <;> ring
  right_inv x := by funext i; dsimp only; split_ifs <;> ring

/-- The smallest corner of the image under `mirror s v` of the box with smallest corner `a`. -/
private def mirrorCorner (s : Fin d → Bool) (v a : Cell d) : Cell d :=
  fun i => if s i then v i - 1 - a i else a i + v i

/-- The symmetry `mirror s v` maps boxes to boxes. -/
private theorem mirror_mem_box {s : Fin d → Bool} {v a x : Cell d} :
    mirror s v x ∈ box (mirrorCorner s v a) ↔ x ∈ box a := by
  refine forall_congr' fun i => ?_
  simp only [mirror, mirrorCorner, Equiv.coe_fn_mk]
  split_ifs <;> omega

/-- The image of a box under `mirror s v`. -/
private theorem mirror_image_box (s : Fin d → Bool) (v a : Cell d) :
    mirror s v '' box a = box (mirrorCorner s v a) := by
  ext x
  obtain ⟨x, rfl⟩ := (mirror s v).surjective x
  rw [(mirror s v).injective.mem_set_image, mirror_mem_box]

private theorem mirror_image_chair (s : Fin d → Bool) (v a m : Cell d) :
    mirror s v '' chair a m = chair (mirrorCorner s v a) (mirror s v m) := by
  ext x
  obtain ⟨x, rfl⟩ := (mirror s v).surjective x
  rw [(mirror s v).injective.mem_set_image]
  simp only [chair, mem_ofPred_eq, mirror_mem_box, (mirror s v).injective.ne_iff]

/-- The symmetry `mirror s v` maps unit chairs to unit chairs. -/
private theorem IsChair.mirror {T : Set (Cell d)} (h : IsChair T) (s : Fin d → Bool) (v : Cell d) :
    IsChair (mirror s v '' T) := by
  obtain ⟨a, m, hm, rfl⟩ := isChair_iff.1 h
  exact isChair_iff.2 ⟨_, _, mirror_mem_box.2 hm, mirror_image_chair s v a m⟩

/-- The chair `K = K_{(1,…,1)}` in absolute coordinates. -/
private theorem notched_one : notched (1 : Cell d) = chair 0 1 := by
  rw [← zero_vadd (Cell d) (notched (1 : Cell d)), vadd_notched, zero_add]

/-- Every unit chair is the image of `K` under a symmetry `mirror s v` of the lattice. -/
private theorem exists_mirror_eq {t : Set (Cell d)} (ht : IsChair t) :
    ∃ s v, mirror s v '' notched (1 : Cell d) = t := by
  obtain ⟨a, m, hm, rfl⟩ := isChair_iff.1 ht
  refine ⟨fun i => decide (m i = a i), fun i => if m i = a i then a i + 1 else a i, ?_⟩
  rw [notched_one, mirror_image_chair]
  congr 1
  · funext i
    simp only [mirrorCorner, Pi.zero_apply, decide_eq_true_eq]
    split_ifs <;> omega
  · funext i
    have := hm i
    simp only [mirror, Equiv.coe_fn_mk, Pi.one_apply, decide_eq_true_eq]
    split_ifs <;> omega

/-! ### Saturated blocks -/

/-- The pieces that are not contained in the even box of `z` cover at most one of its cells. -/
private def Saturated (τ : Set (Set (Cell d))) (z : Cell d) : Prop :=
  ∀ T ∈ τ, ∀ T' ∈ τ, ¬ T ⊆ box ((2 : ℤ) • z) → ¬ T' ⊆ box ((2 : ℤ) • z) →
    ∀ x ∈ T, ∀ x' ∈ T', x ∈ box ((2 : ℤ) • z) → x' ∈ box ((2 : ℤ) • z) → x = x'

private theorem Saturated.miss {τ : Set (Set (Cell d))} {z a m a' m' x x' : Cell d}
    (h : Saturated τ z) (hT : chair a m ∈ τ) (hT' : chair a' m' ∈ τ)
    (hn : ¬ chair a m ⊆ box ((2 : ℤ) • z)) (hn' : ¬ chair a' m' ⊆ box ((2 : ℤ) • z))
    (hx : x ∈ box a) (hx' : x' ∈ box a') (hz : x ∈ box ((2 : ℤ) • z))
    (hz' : x' ∈ box ((2 : ℤ) • z)) (hne : x ≠ x') : x = m ∨ x' = m' := by
  by_contra hcon
  push Not at hcon
  exact hne (h _ hT _ hT' hn hn' x ⟨hx, hcon.1⟩ x' ⟨hx', hcon.2⟩ hz hz')

private theorem not_subset_of_meets {T : Set (Cell d)} {x z : Cell d} (hx : x ∈ T)
    (h0 : x ∈ box (0 : Cell d)) (hz : z ≠ 0) : ¬ T ⊆ box ((2 : ℤ) • z) := fun h =>
  hz (evenBox_unique (h hx) (by simpa using h0))

/-- A chair that meets the block `Q` without being contained in it cannot have a free
coordinate there: it would miss two cells in saturated neighbours. -/
private theorem no_free_coord {τ : Set (Set (Cell d))} {g m x : Cell d} (hT : chair g m ∈ τ)
    (hx : x ∈ chair g m) (hx0 : x ∈ box (0 : Cell d)) {i j l : Fin d} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (hi : g i = 0) (hj : g j ≠ 0) (hsj : Saturated τ (Pi.single j (g j)))
    (hsl : g l ≠ 0 → Saturated τ (Pi.single l (g l))) : False := by
  -- `b` is the cell of the box of the chair in `Q` with smallest free coordinates
  have hg : ∀ r, g r = -1 ∨ g r = 0 ∨ g r = 1 := by
    intro r
    have h1 := hx.1 r
    have h2 := hx0 r
    simp only [Pi.zero_apply] at h2
    omega
  let b : Cell d := fun r => if g r = 1 then 1 else 0
  let o : Cell d := fun r => if g r = 1 then 2 else -1
  have hns : ∀ r, g r ≠ 0 → ¬ chair g m ⊆ box ((2 : ℤ) • (Pi.single r (g r) : Cell d)) := by
    intro r hr
    exact not_subset_of_meets hx hx0 (by simpa using hr)
  have key : ∀ r s t : Fin d, g r ≠ 0 → Saturated τ (Pi.single r (g r)) → s ≠ r → t ≠ r →
      ∀ u v : ℤ, (g s = 0 ∧ (u = 0 ∨ u = 1) ∨ u = b s) → (g t = 0 ∧ (v = 0 ∨ v = 1) ∨ v = b t) →
      Function.update (Function.update b r (o r)) s u ≠
        Function.update (Function.update b r (o r)) t v →
      Function.update (Function.update b r (o r)) s u = m ∨
        Function.update (Function.update b r (o r)) t v = m := by
    intro r s t hr hsat hs ht u v hu hv hne
    have aux : ∀ (s : Fin d) (u : ℤ), s ≠ r → (g s = 0 ∧ (u = 0 ∨ u = 1) ∨ u = b s) →
        Function.update (Function.update b r (o r)) s u ∈ box g ∧
        Function.update (Function.update b r (o r)) s u ∈
          box ((2 : ℤ) • (Pi.single r (g r) : Cell d)) := by
      intro s u hs hu
      constructor
      · intro q
        have := hg q
        by_cases hqs : q = s
        · subst hqs
          simp only [Function.update_self]
          simp only [b] at hu
          split_ifs at hu <;> omega
        · by_cases hqr : q = r
          · subst hqr
            simp only [Function.update_of_ne hqs, Function.update_self, o]
            split_ifs <;> omega
          · simp only [Function.update_of_ne hqs, Function.update_of_ne hqr, b]
            split_ifs <;> omega
      · intro q
        have := hg q
        by_cases hqs : q = s
        · subst hqs
          simp only [Function.update_self, Pi.smul_apply, Pi.single_eq_of_ne hs, smul_eq_mul]
          simp only [b] at hu
          split_ifs at hu <;> omega
        · by_cases hqr : q = r
          · subst hqr
            simp only [Function.update_of_ne hqs, Function.update_self, o, Pi.smul_apply,
              Pi.single_eq_same, smul_eq_mul]
            split_ifs <;> omega
          · simp only [Function.update_of_ne hqs, Function.update_of_ne hqr, b, Pi.smul_apply,
              Pi.single_eq_of_ne hqr, smul_eq_mul]
            split_ifs <;> omega
    exact hsat.miss hT hT (hns r hr) (hns r hr) (aux s u hs hu).1 (aux t v ht hv).1
      (aux s u hs hu).2 (aux t v ht hv).2 hne
  by_cases hl : g l = 0
  · have h1 := key j i i hj hsj hij hij 0 1 (by simp [hi]) (by simp [hi])
      (fun h => by simpa using congrFun h i)
    have h2 := key j i l hj hsj hij hjl.symm 1 1 (by simp [hi]) (by simp [hl])
      (fun h => by simpa [hil, hij, hil.symm, b, hi] using congrFun h i)
    have h3 := key j i l hj hsj hij hjl.symm 0 1 (by simp [hi]) (by simp [hl])
      (fun h => by simpa [hil, hjl.symm, hil.symm, b, hl] using congrFun h l)
    have e : ∀ {f : Cell d}, f = m → f i = m i ∧ f l = m l := fun h => by simp [h]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals
      have h1 := e h1
      have h2 := e h2
      have h3 := e h3
      simp only [Function.update_apply, hij, hil, hil.symm, hjl.symm, ite_true, ite_false,
        b, hi, hl] at h1 h2 h3
      omega
  · have h1 := key j i i hj hsj hij hij 0 1 (by simp [hi]) (by simp [hi])
      (fun h => by simpa using congrFun h i)
    have h2 := key l i i hl (hsl hl) hil hil 0 1 (by simp [hi]) (by simp [hi])
      (fun h => by simpa using congrFun h i)
    have e : ∀ {f : Cell d}, f = m → f j = m j := fun h => by simp [h]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    all_goals
      have h1 := e h1
      have h2 := e h2
      simp only [Function.update_apply, hij.symm, hjl, ite_true, ite_false, b, o] at h1 h2
      split_ifs at h1 h2 <;> omega

/-- Two chairs whose boxes meet `Q` in one cell each, the two cells being neighbours in direction
`i`, miss three cells in the saturated neighbours in the directions `j`, `l` and `{j, l}`. -/
private theorem no_neighbour_pair {τ : Set (Set (Cell d))} {g m x g' m' x' : Cell d}
    (hT : chair g m ∈ τ) (hx : x ∈ chair g m) (hx0 : x ∈ box (0 : Cell d))
    (hT' : chair g' m' ∈ τ) (hx' : x' ∈ chair g' m') (hx0' : x' ∈ box (0 : Cell d))
    {i j l : Fin d} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hg : ∀ r, g r ≠ 0)
    (hgg : ∀ r, r ≠ i → g' r = g r) (hi : g i = -1) (hi' : g' i = 1)
    (hsj : Saturated τ (Pi.single j (g j))) (hsl : Saturated τ (Pi.single l (g l)))
    (hsjl : Saturated τ (Pi.single j (g j) + Pi.single l (g l))) : False := by
  have hgv : ∀ r, g r = -1 ∨ g r = 1 := by
    intro r
    have h1 := hx.1 r
    have h2 := hx0 r
    have h3 := hg r
    simp only [Pi.zero_apply] at h2
    omega
  -- `c z` is the cell of the box of the first chair in the even box of `z`
  let c : Cell d → Cell d := fun z r => if z r = 0 then (if g r = 1 then 1 else 0)
    else (if g r = 1 then 2 else -1)
  have key : ∀ z : Cell d, z ≠ 0 → z i = 0 → (∀ r, z r = 0 ∨ z r = g r) → Saturated τ z →
      c z = m ∨ Function.update (c z) i 1 = m' := by
    intro z hz hzi hzr hsat
    refine hsat.miss hT hT' (not_subset_of_meets hx hx0 hz) (not_subset_of_meets hx' hx0' hz)
      ?_ ?_ ?_ ?_ ?_
    · intro r
      have h1 := hzr r
      have h2 := hgv r
      simp only [c]
      split_ifs <;> omega
    · intro r
      have h1 := hzr r
      have h2 := hgv r
      by_cases hr : r = i
      · subst hr
        simp [hi']
      · rw [Function.update_of_ne hr, hgg r hr]
        simp only [c]
        split_ifs <;> omega
    · intro r
      have h1 := hzr r
      have h2 := hgv r
      simp only [c, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> omega
    · intro r
      have h1 := hzr r
      have h2 := hgv r
      by_cases hr : r = i
      · subst hr
        simp [hzi]
      · simp only [Function.update_of_ne hr, c, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> omega
    · intro h
      simpa [c, hzi, hi] using congrFun h i
  have hj := hgv j
  have hl := hgv l
  have h1 := key (Pi.single j (g j)) (by simpa using hg j) (by simp [hij]) (by
    intro r
    by_cases hr : r = j
    · subst hr; simp
    · simp [hr]) hsj
  have h2 := key (Pi.single l (g l)) (by simpa using hg l) (by simp [hil]) (by
    intro r
    by_cases hr : r = l
    · subst hr; simp
    · simp [hr]) hsl
  have h3 := key (Pi.single j (g j) + Pi.single l (g l)) (fun h => hg j (by
      simpa [hjl] using congrFun h j)) (by simp [hij, hil]) (by
    intro r
    by_cases hr : r = l
    · subst hr; simp [hjl.symm]
    · by_cases hr' : r = j
      · subst hr'; simp [hr]
      · simp [hr, hr']) hsjl
  have e : ∀ {f m : Cell d}, f = m → f j = m j ∧ f l = m l := fun h => by simp [h]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  all_goals
    have h1 := e h1
    have h2 := e h2
    have h3 := e h3
    simp only [Function.update_apply, hij.symm, hil.symm, hjl, hjl.symm, ite_false, c, Pi.add_apply,
      Pi.single_apply, ite_true, hg j, hg l, zero_add, add_zero] at h1 h2 h3
    split_ifs at h1 h2 h3 <;> omega

/-- In dimension at least three there is an index different from two given ones. -/
private theorem third_index (hd : 3 ≤ d) (i j : Fin d) : ∃ l, i ≠ l ∧ j ≠ l := by
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j})
    (t := (Finset.univ : Finset (Fin d))) (by
      have := Finset.card_le_two (a := i) (b := j)
      rw [Finset.card_univ, Fintype.card_fin]
      omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact ⟨l, Ne.symm hl.1, Ne.symm hl.2⟩

private theorem exists_piece_subset_block (hd : 3 ≤ d) {τ : Set (Set (Cell d))}
    (hch : ∀ T ∈ τ, IsChair T) (hdis : ∀ T ∈ τ, ∀ T' ∈ τ, ∀ x, x ∈ T → x ∈ T' → T = T')
    (hcov : ∀ x ∈ box (0 : Cell d), ∃ T ∈ τ, x ∈ T)
    (hsat : ∀ z : Cell d, z ≠ 0 → (∀ i, z i = 0 ∨ z i = -1) → Saturated τ z) :
    ∃ T ∈ τ, T ⊆ box (0 : Cell d) := by
  by_contra hcon
  push Not at hcon
  have third := third_index hd
  have satS : ∀ j, Saturated τ (Pi.single j (-1)) := fun j => hsat _ (by simp) (fun r => by
    by_cases hr : r = j
    · subst hr; simp
    · simp [hr])
  have satD : ∀ j l, j ≠ l → Saturated τ (Pi.single j (-1) + Pi.single l (-1)) := fun j l hjl =>
    hsat _ (fun h => by simpa [hjl] using congrFun h j) (fun r => by
      by_cases hr : r = j
      · subst hr; simp [hjl]
      · by_cases hr' : r = l
        · subst hr'; simp [hr]
        · simp [hr, hr'])
  -- the chairs that cover the cells of `Q`
  have hpiece : ∀ x ∈ box (0 : Cell d), ∃ g m, m ∈ box g ∧ chair g m ∈ τ ∧ x ∈ chair g m ∧
      g ≠ 0 := by
    intro x hx
    obtain ⟨T, hT, hxT⟩ := hcov x hx
    obtain ⟨g, m, hm, rfl⟩ := isChair_iff.1 (hch T hT)
    refine ⟨g, m, hm, hT, hxT, ?_⟩
    rintro rfl
    exact hcon _ hT fun y hy => hy.1
  -- no free coordinate if there is a coordinate `-1` and no coordinate `1` among `j`, `l`
  have hfree : ∀ (g m x : Cell d), chair g m ∈ τ → x ∈ chair g m → x ∈ box (0 : Cell d) →
      ∀ i j l, i ≠ j → i ≠ l → j ≠ l → g i = 0 → g j = -1 → (g l = 0 ∨ g l = -1) → False := by
    intro g m x hT hx hx0 i j l hij hil hjl hi hj hl
    refine no_free_coord hT hx hx0 hij hil hjl hi (by omega) (hj ▸ satS j) (fun h => ?_)
    rw [show g l = -1 by omega]
    exact satS l
  -- the chair at the cell `0` has box `-1`
  obtain ⟨u, mU, -, hU, hU0, hu0⟩ := hpiece 0 (fun i => by simp)
  have hu : ∀ r, u r = -1 := by
    have h01 : ∀ r, u r = 0 ∨ u r = -1 := by
      intro r
      have := hU0.1 r
      simp only [Pi.zero_apply] at this
      omega
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hu0
    have hj : u j = -1 := (h01 j).resolve_left hj
    intro i
    refine (h01 i).resolve_left fun hi => ?_
    have hij : i ≠ j := by rintro rfl; omega
    obtain ⟨l, hil, hjl⟩ := third i j
    exact hfree u mU 0 hU hU0 (fun i => by simp) i j l hij hil hjl hi hj (h01 l)
  -- the chair at the cell `ε i`
  have hsingle : ∀ i : Fin d, (Pi.single i 1 : Cell d) ∈ box (0 : Cell d) := by
    intro i r
    by_cases hr : r = i
    · subst hr; simp
    · simp [hr]
  choose g m hm hV hVi hg0 using fun i => hpiece _ (hsingle i)
  have h01 : ∀ i r, r ≠ i → g i r = 0 ∨ g i r = -1 := by
    intro i r hr
    have := (hVi i).1 r
    simp only [Pi.single_eq_of_ne hr] at this
    omega
  have hii : ∀ i, g i i = 1 := by
    intro i
    have h1 := (hVi i).1 i
    simp only [Pi.single_eq_same] at h1
    refine (show g i i = 1 ∨ g i i = 0 by omega).resolve_right fun hi => ?_
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (hg0 i)
    have hij : j ≠ i := by rintro rfl; exact hj hi
    obtain ⟨l, hil, hjl⟩ := third i j
    exact hfree _ _ _ (hV i) (hVi i) (hsingle i) i j l hij.symm hil hjl hi
      ((h01 i j hij).resolve_left hj) (h01 i l hil.symm)
  have hdiff : ∀ i j, i ≠ j → chair (g i) (m i) ≠ chair (g j) (m j) := by
    intro i j hij h
    have := congrFun (chair_inj (by omega) (hm i) h).1 i
    have h1 := hii i
    have h2 := h01 j i hij
    omega
  -- a coordinate `-1` of `g i` in direction `j`
  have hbad : ∀ i j, j ≠ i → g i j = -1 → mU = Pi.single j (-1) ∧ m i j = -1 ∧
      ∃ q ∈ chair (g i) (m i), q ∈ box ((2 : ℤ) • (Pi.single j (-1) : Cell d)) ∧ q i = 1 := by
    intro i j hji hj
    obtain ⟨l, hli, hl⟩ : ∃ l, l ≠ i ∧ g i l = 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨l, hil, hjl⟩ := third i j
      have hgi : ∀ r, r ≠ i → g i r = -1 := fun r hr => (h01 i r hr).resolve_left (hno r hr)
      refine no_neighbour_pair hU hU0 (fun i => by simp) (hV i) (hVi i) (hsingle i) hji.symm hil hjl
        (fun r => by rw [hu]; decide) (fun r hr => by rw [hu, hgi r hr]) (hu i) (hii i) ?_ ?_ ?_
      · rw [hu]; exact satS j
      · rw [hu]; exact satS l
      · rw [hu, hu]; exact satD j l hjl
    have hlj : l ≠ j := by rintro rfl; omega
    let p : ℤ → Cell d := fun c r => if r = i then 1 else if r = j then -1 else if r = l then c
      else 0
    have hp : ∀ c, c = 0 ∨ c = 1 → p c ∈ box (g i) ∧
        p c ∈ box ((2 : ℤ) • (Pi.single j (-1) : Cell d)) := by
      intro c hc
      constructor
      · intro r
        simp only [p]
        by_cases hri : r = i
        · subst hri; simp [hii]
        · have := h01 i r hri
          by_cases hrj : r = j
          · subst hrj; simp [hri, hj]
          · by_cases hrl : r = l
            · subst hrl; simp [hri, hrj, hl]; omega
            · simp only [hri, hrj, hrl, ite_false]; omega
      · intro r
        simp only [p, Pi.smul_apply, smul_eq_mul]
        by_cases hri : r = i
        · subst hri; simp [hji.symm]
        · by_cases hrj : r = j
          · subst hrj; simp [hri]
          · by_cases hrl : r = l
            · subst hrl; simp [hri, hrj]; omega
            · simp [hri, hrj, hrl]
    have hsj := satS j
    have hz : (Pi.single j (-1) : Cell d) ≠ 0 := by simp
    have hnV := not_subset_of_meets (hVi i) (hsingle i) hz
    have hnU := not_subset_of_meets hU0 (fun i => by simp) hz
    have hcase := hsj.miss (hV i) (hV i) hnV hnV (hp 0 (Or.inl rfl)).1 (hp 1 (Or.inr rfl)).1
      (hp 0 (Or.inl rfl)).2 (hp 1 (Or.inr rfl)).2 (fun h => by
        simpa [p, hli, hlj] using congrFun h l)
    obtain ⟨q, hq, hqz, hqi, hmj⟩ : ∃ q ∈ chair (g i) (m i),
        q ∈ box ((2 : ℤ) • (Pi.single j (-1) : Cell d)) ∧ q i = 1 ∧ m i j = -1 := by
      rcases hcase with h | h
      · refine ⟨p 1, ⟨(hp 1 (Or.inr rfl)).1, fun h' => ?_⟩, (hp 1 (Or.inr rfl)).2, by simp [p], ?_⟩
        · simpa [p, hli, hlj] using congrFun (h.trans h'.symm) l
        · rw [← h]; simp [p, hji]
      · refine ⟨p 0, ⟨(hp 0 (Or.inl rfl)).1, fun h' => ?_⟩, (hp 0 (Or.inl rfl)).2, by simp [p], ?_⟩
        · simpa [p, hli, hlj] using congrFun (h.trans h'.symm) l
        · rw [← h]; simp [p, hji]
    refine ⟨?_, hmj, q, hq, hqz, hqi⟩
    have := hsj.miss hU (hV i) hnU hnV (x := Pi.single j (-1)) (fun r => by
        rw [hu]
        by_cases hr : r = j
        · subst hr; simp
        · simp [hr]) hq.1 (fun r => by
        by_cases hr : r = j
        · subst hr; simp
        · simp [hr]) hqz (fun h => by
        have := congrFun h i
        rw [hqi] at this
        simp [hji.symm] at this)
    exact (this.resolve_right hq.2).symm
  -- a cell with coordinates `1` on `i, j, l` as prescribed and `0` elsewhere
  let c : Fin d → Fin d → Fin d → ℤ → ℤ → ℤ → Cell d := fun i j l α β γ r =>
    if r = i then α else if r = j then β else if r = l then γ else 0
  -- two different chairs miss every common cell of their boxes
  have hmiss : ∀ i j x, i ≠ j → x ∈ box (g i) → x ∈ box (g j) → x = m i ∨ x = m j := by
    intro i j x hij hi hj
    by_contra h
    push Not at h
    exact hdiff i j hij (hdis _ (hV i) _ (hV j) x ⟨hi, h.1⟩ ⟨hj, h.2⟩)
  by_cases hB : ∃ i j, j ≠ i ∧ g i j = -1
  · obtain ⟨i, j, hji, hj⟩ := hB
    obtain ⟨hmU, hmij, q, hq, hqz, hqi⟩ := hbad i j hji hj
    obtain ⟨l, hil, hjl⟩ := third i j
    have hsame : ∀ i' j', j' ≠ i' → g i' j' = -1 → j' = j := by
      intro i' j' h1 h2
      have h3 := (hbad i' j' h1 h2).1.symm.trans hmU
      by_contra h
      simpa [h] using congrFun h3 j'
    have hgj : ∀ r, r ≠ j → g j r = 0 := fun r hr =>
      (h01 j r hr).resolve_right fun h => hr (hsame j r hr h)
    have hgl : ∀ r, r ≠ l → g l r = 0 := fun r hr =>
      (h01 l r hr).resolve_right fun h => by
        have hrj := hsame l r hr h
        subst hrj
        obtain ⟨-, -, q', hq', hqz', hql'⟩ := hbad l r hr h
        have hz : (Pi.single r (-1) : Cell d) ≠ 0 := by simp
        have := satS r _ (hV i) _ (hV l) (not_subset_of_meets (hVi i) (hsingle i) hz)
          (not_subset_of_meets (hVi l) (hsingle l) hz) q hq q' hq' hqz hqz'
        subst this
        exact hdiff i l hil (hdis _ (hV i) _ (hV l) q hq hq')
    have hgi : ∀ r, r ≠ i → r ≠ j → g i r = 0 := fun r hr hrj =>
      (h01 i r hr).resolve_right fun h => hrj (hsame i r hr h)
    have hcl : ∀ α β, (α = 0 ∨ α = 1) → (β = 0 ∨ β = 1) → c i j l α β 1 ∈ box (g l) := by
      intro α β hα hβ r
      by_cases hrl : r = l
      · subst hrl; simp [c, hil.symm, hjl.symm, hii]
      · simp only [hgl r hrl, c]
        split_ifs <;> omega
    have hcj : ∀ α γ, (α = 0 ∨ α = 1) → (γ = 0 ∨ γ = 1) → c i j l α 1 γ ∈ box (g j) := by
      intro α γ hα hγ r
      by_cases hrj : r = j
      · subst hrj; simp [c, hji, hii]
      · simp only [hgj r hrj, c]
        split_ifs <;> omega
    have hci : c i j l 1 0 1 ∈ box (g i) := by
      intro r
      by_cases hri : r = i
      · subst hri; simp [c, hii]
      · by_cases hrj : r = j
        · subst hrj; simp [c, hji, hj]
        · simp only [hgi r hri hrj, c]
          split_ifs <;> omega
    have e : ∀ {f : Cell d} {r}, f = m r → f i = m r i ∧ f j = m r j ∧ f l = m r l :=
      fun h => by simp [h]
    have h1 := hmiss i l _ hil hci (hcl 1 0 (by simp) (by simp))
    have h2 := hmiss j l _ hjl (hcj 0 1 (by simp) (by simp)) (hcl 0 1 (by simp) (by simp))
    have h3 := hmiss j l _ hjl (hcj 1 1 (by simp) (by simp)) (hcl 1 1 (by simp) (by simp))
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals
      have h1 := e h1
      have h2 := e h2
      have h3 := e h3
      simp only [c, hji, hil.symm, hjl.symm, ite_true, ite_false] at h1 h2 h3
      omega
  · push Not at hB
    have hg : ∀ i r, r ≠ i → g i r = 0 := fun i r hr => (h01 i r hr).resolve_right (hB i r hr)
    obtain ⟨j, hj, -⟩ := third ⟨0, by omega⟩ ⟨0, by omega⟩
    generalize (⟨0, by omega⟩ : Fin d) = i at hj
    obtain ⟨l, hil, hjl⟩ := third i j
    have hc : ∀ α β γ, (α = 0 ∨ α = 1) → (β = 0 ∨ β = 1) → (γ = 0 ∨ γ = 1) →
        (α = 1 → c i j l α β γ ∈ box (g i)) ∧ (β = 1 → c i j l α β γ ∈ box (g j)) ∧
          (γ = 1 → c i j l α β γ ∈ box (g l)) := by
      intro α β γ hα hβ hγ
      refine ⟨fun h r => ?_, fun h r => ?_, fun h r => ?_⟩
      · by_cases hr : r = i
        · subst hr; simp [c, hii, h]
        · simp only [hg i r hr, c]; split_ifs <;> omega
      · by_cases hr : r = j
        · subst hr; simp [c, hii, h, hj.symm]
        · simp only [hg j r hr, c]; split_ifs <;> omega
      · by_cases hr : r = l
        · subst hr; simp [c, hii, h, hil.symm, hjl.symm]
        · simp only [hg l r hr, c]; split_ifs <;> omega
    have h111 := hc 1 1 1 (by simp) (by simp) (by simp)
    have h110 := hc 1 1 0 (by simp) (by simp) (by simp)
    have h101 := hc 1 0 1 (by simp) (by simp) (by simp)
    have h011 := hc 0 1 1 (by simp) (by simp) (by simp)
    have e : ∀ {f : Cell d} {r}, f = m r → f i = m r i ∧ f j = m r j ∧ f l = m r l :=
      fun h => by simp [h]
    have h1 := hmiss i j _ hj (h111.1 rfl) (h111.2.1 rfl)
    have h2 := hmiss i l _ hil (h111.1 rfl) (h111.2.2 rfl)
    have h3 := hmiss j l _ hjl (h111.2.1 rfl) (h111.2.2 rfl)
    have h4 := hmiss i j _ hj (h110.1 rfl) (h110.2.1 rfl)
    have h5 := hmiss i l _ hil (h101.1 rfl) (h101.2.2 rfl)
    have h6 := hmiss j l _ hjl (h011.2.1 rfl) (h011.2.2 rfl)
    have e' : ∀ {x r r'}, x = m r ∨ x = m r' → (x i = m r i ∧ x j = m r j ∧ x l = m r l) ∨
        (x i = m r' i ∧ x j = m r' j ∧ x l = m r' l) := fun h => h.imp e e
    have h1 := e' h1
    have h2 := e' h2
    have h3 := e' h3
    have h4 := e' h4
    have h5 := e' h5
    have h6 := e' h6
    simp only [c, hj.symm, hil.symm, hjl.symm, ite_true, ite_false] at h1 h2 h3 h4 h5 h6
    omega

/-- Let `d ≥ 3` and let the even box of `z` be covered by the pieces. If the
`2^d - 1` even boxes that lie before it in the orthant direction `s` are saturated, then it contains
a piece. -/
private theorem exists_piece_subset_evenBox (hd : 3 ≤ d) {τ : Set (Set (Cell d))}
    (hch : ∀ T ∈ τ, IsChair T)
    (hdis : ∀ T ∈ τ, ∀ T' ∈ τ, ∀ x, x ∈ T → x ∈ T' → T = T') {z : Cell d} (s : Fin d → Bool)
    (hcov : ∀ x ∈ box ((2 : ℤ) • z), ∃ T ∈ τ, x ∈ T)
    (hsat : ∀ z' : Cell d, z' ≠ z → (∀ i, z' i = z i ∨ z' i = if s i then z i + 1 else z i - 1) →
      Saturated τ z') :
    ∃ T ∈ τ, T ⊆ box ((2 : ℤ) • z) := by
  let v : Cell d := fun i => if s i then 2 * z i + 1 else -(2 * z i)
  let φ := mirror s v
  have hφ : ∀ z' : Cell d, mirrorCorner s v ((2 : ℤ) • z') =
      (2 : ℤ) • fun i => if s i then z i - z' i else z' i - z i := by
    intro z'
    funext i
    simp only [mirrorCorner, v, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hφ0 : mirrorCorner s v ((2 : ℤ) • z) = 0 := by
    rw [hφ]; funext i; simp
  have hinj : Function.Injective (image φ) := φ.injective.image_injective
  obtain ⟨-, ⟨T, hT, rfl⟩, hsub⟩ := exists_piece_subset_block hd (τ := image φ '' τ) (by
      rintro - ⟨T, hT, rfl⟩
      exact (hch T hT).mirror s v) (by
      rintro - ⟨T, hT, rfl⟩ - ⟨T', hT', rfl⟩ x hx hx'
      obtain ⟨x, rfl⟩ := φ.surjective x
      rw [φ.injective.mem_set_image] at hx hx'
      rw [hdis T hT T' hT' x hx hx']) (by
      intro x hx
      obtain ⟨x, rfl⟩ := φ.surjective x
      rw [← hφ0, mirror_mem_box] at hx
      obtain ⟨T, hT, hxT⟩ := hcov x hx
      exact ⟨_, ⟨T, hT, rfl⟩, mem_image_of_mem _ hxT⟩) (by
      intro z'' h0 hz''
      let z' : Cell d := fun i => if s i then z i - z'' i else z'' i + z i
      have hz' : mirrorCorner s v ((2 : ℤ) • z') = (2 : ℤ) • z'' := by
        rw [hφ]; congr 1; funext i; simp only [z']; split_ifs <;> ring
      have := hsat z' (fun h => h0 (by
        funext i
        have := congrFun h i
        simp only [z'] at this
        simp only [Pi.zero_apply]
        split_ifs at this <;> omega)) (fun i => by
        have := hz'' i
        simp only [z']
        split_ifs <;> omega)
      rintro - ⟨T, hT, rfl⟩ - ⟨T', hT', rfl⟩ hn hn' - ⟨x, hx, rfl⟩ - ⟨x', hx', rfl⟩ hxz hxz'
      rw [← hz', mirror_mem_box] at hxz hxz'
      rw [← hz', ← mirror_image_box, image_subset_image_iff φ.injective] at hn hn'
      rw [this T hT T' hT' hn hn' x hx x' hx' hxz hxz'])
  refine ⟨T, hT, ?_⟩
  rwa [← hφ0, ← mirror_image_box, image_subset_image_iff φ.injective] at hsub

/-- **A forced piece.** Let `d ≥ 3` and let `τ` be a set of pairwise disjoint unit chairs that cover
the block `2z + Q`. Fix one of the `2^d` orthant directions `s`. Suppose that in each of the
`2^d - 1` other blocks `2z' + Q` that touch `2z + Q` on this side at most one cell is covered by
chairs of `τ` that are not contained in `2z' + Q`. Then `τ` contains a chair inside `2z + Q`. -/
theorem exists_piece_subset_evenBlock (hd : 3 ≤ d) {τ : Set (Set (Cell d))}
    (hch : ∀ T ∈ τ, IsChair T) (hdis : τ.PairwiseDisjoint id) {z : Cell d} (s : Fin d → Bool)
    (hcov : ((2 : ℤ) • z) +ᵥ block d ⊆ ⋃₀ τ)
    (hsat : ∀ z' : Cell d, z' ≠ z → (∀ i, z' i = z i ∨ z' i = if s i then z i + 1 else z i - 1) →
      {x ∈ ((2 : ℤ) • z') +ᵥ block d |
        ∃ T ∈ τ, x ∈ T ∧ ¬ T ⊆ ((2 : ℤ) • z') +ᵥ block d}.Subsingleton) :
    ∃ T ∈ τ, T ⊆ ((2 : ℤ) • z) +ᵥ block d := by
  simp only [vadd_block] at hcov hsat ⊢
  exact exists_piece_subset_evenBox hd hch
    (fun T hT T' hT' x hx hx' => hdis.elim_set hT hT' x hx hx') s (fun x hx => hcov hx)
    fun z' hne hz' T hT T' hT' hn hn' x hx x' hx' hxz hxz' =>
      hsat z' hne hz' ⟨hxz, T, hT, hx, hn⟩ ⟨hxz', T', hT', hx', hn'⟩

/-- An even box that contains a piece is saturated. -/
private theorem saturated_of_piece (hd : 2 ≤ d) {τ : Set (Set (Cell d))} (hch : ∀ T ∈ τ, IsChair T)
    (hdis : ∀ T ∈ τ, ∀ T' ∈ τ, ∀ x, x ∈ T → x ∈ T' → T = T') {z : Cell d}
    (h : ∃ T ∈ τ, T ⊆ box ((2 : ℤ) • z)) : Saturated τ z := by
  obtain ⟨T, hT, hTz⟩ := h
  obtain ⟨a, m, hm, rfl⟩ := isChair_iff.1 (hch T hT)
  obtain rfl := corner_eq_of_subset hd hTz
  have : ∀ T' ∈ τ, ¬ T' ⊆ box ((2 : ℤ) • z) → ∀ x ∈ T', x ∈ box ((2 : ℤ) • z) → x = m := by
    intro T' hT' hn x hx hxz
    by_contra hne
    exact hn (hdis _ hT _ hT' x ⟨hxz, hne⟩ hx ▸ hTz)
  intro T' hT' T'' hT'' hn' hn'' x hx x' hx' hxz hxz'
  rw [this T' hT' hn' x hx hxz, this T'' hT'' hn'' x' hx' hxz']

/-- Induction along a cone: every even box of a region bounded in the direction `s` contains a
piece, as soon as all even boxes behind it are filled. -/
private theorem exists_piece_of_cone (hd : 3 ≤ d) {τ : Set (Set (Cell d))} {F : Set (Cell d)}
    (hch : ∀ T ∈ τ, IsChair T)
    (hdis : ∀ T ∈ τ, ∀ T' ∈ τ, ∀ x, x ∈ T → x ∈ T' → T = T')
    (hsub : ∀ T ∈ τ, T ⊆ double F) (s : Fin d → Bool) (c : Cell d)
    (hF : ∀ z ∈ F, ∀ i, if s i then z i ≤ c i else c i ≤ z i) (z : Cell d) (hz : z ∈ F)
    (hcov : ∀ z' ∈ F, (∀ i, if s i then z i ≤ z' i else z' i ≤ z i) →
      ∀ x ∈ box ((2 : ℤ) • z'), ∃ T ∈ τ, x ∈ T) :
    ∃ T ∈ τ, T ⊆ box ((2 : ℤ) • z) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (∑ i, if s i then c i - z i else z i - c i) = n := by
    refine ⟨_, (Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => ?_)).symm⟩
    have := hF z hz i
    split_ifs at this ⊢ <;> omega
  induction n using Nat.strong_induction_on generalizing z with
  | _ n ih =>
    refine exists_piece_subset_evenBox hd hch hdis s
      (hcov z hz fun i => by split_ifs <;> exact le_rfl) ?_
    intro z' hne hz'
    by_cases hF' : z' ∈ F
    · refine saturated_of_piece (by omega) hch hdis ?_
      have hlt : (∑ i, if s i then c i - z' i else z' i - c i) <
          ∑ i, if s i then c i - z i else z i - c i := by
        obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
        · have := hz' i
          split_ifs at this ⊢ <;> omega
        · have := hz' j
          split_ifs at this ⊢ <;> omega
      have h0 : 0 ≤ ∑ i, if s i then c i - z' i else z' i - c i :=
        Finset.sum_nonneg fun i _ => by
          have := hF z' hF' i
          split_ifs at this ⊢ <;> omega
      refine ih _ (by omega) z' hF' (fun z'' hz'' h => hcov z'' hz'' fun i => ?_)
        (Int.toNat_of_nonneg h0).symm
      have h1 := h i
      have h2 := hz' i
      split_ifs at h1 h2 ⊢ <;> omega
    · intro T hT T' _ _ _ x hx x' _ hxz _
      obtain ⟨w, hw, hxw⟩ := mem_double.1 (hsub T hT hx)
      exact absurd (evenBox_unique hxz hxw ▸ hw) hF'

/-- The even box with a removed cell contains a piece if all other even boxes are saturated. -/
private theorem exists_piece_of_hole_zero (hd : 3 ≤ d) {τ : Set (Set (Cell d))}
    (hch : ∀ T ∈ τ, IsChair T) {y : Cell d} (hy : y ∈ box (0 : Cell d))
    (hcov : ∀ x ∈ box (0 : Cell d), x ≠ y → ∃ T ∈ τ, x ∈ T)
    (hsat : ∀ z : Cell d, z ≠ 0 → Saturated τ z) :
    ∃ T ∈ τ, T ⊆ box (0 : Cell d) := by
  by_contra hcon
  push Not at hcon
  have third := third_index hd
  have hpiece : ∀ x ∈ box (0 : Cell d), x ≠ y → ∃ g m, chair g m ∈ τ ∧ x ∈ chair g m ∧
      ∀ r, g r ≠ 0 := by
    intro x hx hxy
    obtain ⟨T, hT, hxT⟩ := hcov x hx hxy
    obtain ⟨g, m, hm, rfl⟩ := isChair_iff.1 (hch T hT)
    refine ⟨g, m, hT, hxT, fun i hi => ?_⟩
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact hcon _ hT fun y hy => hy.1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hg0
    have hij : i ≠ j := by rintro rfl; exact hj hi
    obtain ⟨l, hil, hjl⟩ := third i j
    exact no_free_coord hT hxT hx hij hil hjl hi hj (hsat _ (by simpa using hj))
      (fun h => hsat _ (by simpa using h))
  let i : Fin d := ⟨0, by omega⟩
  obtain ⟨j, hij, -⟩ := third i i
  obtain ⟨l, hil, hjl⟩ := third i j
  let f : ℤ → Cell d := fun c r => if r = i then c else if r = j then 1 - y j else 0
  have hyj := hy j
  simp only [Pi.zero_apply] at hyj
  have hf : ∀ c, c = 0 ∨ c = 1 → f c ∈ box (0 : Cell d) := by
    intro c hc r
    simp only [f, Pi.zero_apply]
    split_ifs <;> omega
  have hfy : ∀ c, f c ≠ y := by
    intro c h
    have := congrFun h j
    simp only [f, hij.symm, ite_false, ite_true] at this
    omega
  obtain ⟨g, m, hT, hx, hg⟩ := hpiece (f 0) (hf 0 (by simp)) (hfy 0)
  obtain ⟨g', m', hT', hx', hg'⟩ := hpiece (f 1) (hf 1 (by simp)) (hfy 1)
  refine no_neighbour_pair hT hx (hf 0 (by simp)) hT' hx' (hf 1 (by simp)) hij hil hjl hg ?_ ?_ ?_
    (hsat _ (by simpa using hg j)) (hsat _ (by simpa using hg l))
    (hsat _ fun h => hg j (by simpa [hjl] using congrFun h j))
  · intro r hr
    have h1 := hx.1 r
    have h2 := hx'.1 r
    have h3 := hg r
    have h4 := hg' r
    have h5 := hf 0 (by simp) r
    simp only [f, hr, ite_false, Pi.zero_apply] at h1 h2 h5
    omega
  · have h1 := hx.1 i
    have h3 := hg i
    simp only [f, ite_true] at h1
    omega
  · have h1 := hx'.1 i
    have h3 := hg' i
    simp only [f, ite_true] at h1
    omega

/-- An even box from which one cell `y` was removed contains a piece, if all other even boxes are
saturated. -/
private theorem exists_piece_of_hole (hd : 3 ≤ d) {τ : Set (Set (Cell d))}
    (hch : ∀ T ∈ τ, IsChair T) {y z : Cell d} (hy : y ∈ box ((2 : ℤ) • z))
    (hcov : ∀ x ∈ box ((2 : ℤ) • z), x ≠ y → ∃ T ∈ τ, x ∈ T)
    (hsat : ∀ z' : Cell d, z' ≠ z → Saturated τ z') :
    ∃ T ∈ τ, T ⊆ box ((2 : ℤ) • z) := by
  let v : Cell d := -((2 : ℤ) • z)
  let s : Fin d → Bool := fun _ => false
  let φ := mirror s v
  have hφ : ∀ z' : Cell d, mirrorCorner s v ((2 : ℤ) • z') = (2 : ℤ) • (z' - z) := by
    intro z'
    funext i
    simp only [mirrorCorner, v, s, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.sub_apply]
    simp only [Bool.false_eq_true, ite_false]
    ring
  have hφ0 : mirrorCorner s v ((2 : ℤ) • z) = 0 := by
    rw [hφ]; simp
  obtain ⟨-, ⟨T, hT, rfl⟩, hsub⟩ := exists_piece_of_hole_zero hd (τ := image φ '' τ)
      (y := φ y) (by
      rintro - ⟨T, hT, rfl⟩
      exact (hch T hT).mirror s v) (by rw [← hφ0]; exact mirror_mem_box.2 hy) (by
      intro x hx hne
      obtain ⟨x, rfl⟩ := φ.surjective x
      rw [← hφ0, mirror_mem_box] at hx
      obtain ⟨T, hT, hxT⟩ := hcov x hx fun h => hne (by rw [h])
      exact ⟨_, ⟨T, hT, rfl⟩, mem_image_of_mem _ hxT⟩) (by
      intro z'' h0
      have hz' : mirrorCorner s v ((2 : ℤ) • (z'' + z)) = (2 : ℤ) • z'' := by
        rw [hφ]; simp
      have := hsat (z'' + z) (by simpa using h0)
      rintro - ⟨T, hT, rfl⟩ - ⟨T', hT', rfl⟩ hn hn' - ⟨x, hx, rfl⟩ - ⟨x', hx', rfl⟩ hxz hxz'
      rw [← hz', mirror_mem_box] at hxz hxz'
      rw [← hz', ← mirror_image_box, image_subset_image_iff φ.injective] at hn hn'
      rw [this T hT T' hT' hn hn' x hx x' hx' hxz hxz'])
  refine ⟨T, hT, ?_⟩
  rwa [← hφ0, ← mirror_image_box, image_subset_image_iff φ.injective] at hsub

end D5.S3.Combinatorics.Polycubes.KeystoneDissection
