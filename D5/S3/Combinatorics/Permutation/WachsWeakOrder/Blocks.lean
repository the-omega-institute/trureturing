/- GID: D5/S3/Combinatorics/Permutation/WachsWeakOrder/Blocks
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/WachsWeakOrder/Blocks
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Odd Wachs permutations, inverse-position distances and consecutive blocks. -/

import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Dist

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Wachs blocks in odd size

Brenti and Sentinelli, *Wachs permutations, Bruhat order and weak order*,
arXiv:2212.04932v1, §2 and §6, Problem 1. The paper's position or value
`i` is represented by `i - 1` in `Fin (2 * m + 1)`.
-/

namespace D5.S3.Combinatorics.Permutation.WachsWeakOrder

abbrev Pos (m : ℕ) := Fin (2 * m + 1)
abbrev Perm (m : ℕ) := Equiv.Perm (Pos m)

variable {m : ℕ}

/-- The value `2m+1` in the paper's numbering. -/
def last (m : ℕ) : Pos m := ⟨2 * m, by omega⟩

/-- The paper's pairing involution on values, in zero-based numbering. -/
def mate (x : Pos m) : Pos m :=
  if h : x = last m then x
  else if x.val % 2 = 0 then ⟨x.val + 1, by
    have hx := x.isLt
    have hlt : x.val ≠ 2 * m := fun e => h (Fin.ext e)
    omega⟩
  else ⟨x.val - 1, by have := x.isLt; omega⟩

/-- Adjacent positions, with either orientation. -/
def Adjacent (i j : Pos m) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The paper's Wachs condition on inverse images of paired values.
Injectivity makes distance at most one equivalent to adjacency here. -/
def IsWachs (w : Perm m) : Prop :=
  ∀ x : Pos m, x ≠ last m → Adjacent (w.symm x) (w.symm (mate x))

/-- The position occupied by the largest value. -/
def singleton (w : Perm m) : Pos m := w.symm (last m)

@[simp] theorem apply_singleton (w : Perm m) : w (singleton w) = last m :=
  w.apply_symm_apply _

theorem lt_apply_singleton (w : Perm m) {i : Pos m} (hi : i ≠ singleton w) :
    w i < w (singleton w) := by
  rw [apply_singleton]
  have hne : (w i).val ≠ 2 * m := by
    intro he
    exact hi (w.injective ((Fin.ext he).trans (apply_singleton w).symm))
  change (w i).val < 2 * m
  have := (w i).isLt
  omega

private theorem mate_ne_last {x : Pos m} (hx : x ≠ last m) : mate x ≠ last m := by
  have hlt : x.val < 2 * m := by
    have := x.isLt
    have hne : x.val ≠ 2 * m := fun e => hx (Fin.ext e)
    omega
  unfold mate
  rw [dite_eq_right hx]
  split
  all_goals
    intro he
    have hv := congrArg Fin.val he
    change _ = 2 * m at hv
    dsimp at hv
    omega

private theorem mate_val_even {x : Pos m} (hx : x ≠ last m) (hp : x.val % 2 = 0) :
    (mate x).val = x.val + 1 := by
  simp [mate, hx, hp]

private theorem mate_val_odd {x : Pos m} (hx : x ≠ last m) (hp : x.val % 2 ≠ 0) :
    (mate x).val = x.val - 1 := by
  simp [mate, hx, hp]

theorem mate_mate (x : Pos m) : mate (mate x) = x := by
  by_cases hx : x = last m
  · subst x
    simp [mate]
  have hm := mate_ne_last hx
  apply Fin.ext
  by_cases hp : x.val % 2 = 0
  · have he := mate_val_even hx hp
    rw [mate_val_odd hm (by omega), he]
    omega
  · have he := mate_val_odd hx hp
    rw [mate_val_even hm (by omega), he]
    omega

theorem mate_adjacent {x : Pos m} (hx : x ≠ last m) : Adjacent x (mate x) := by
  by_cases hp : x.val % 2 = 0
  · exact Or.inl (mate_val_even hx hp).symm
  · right
    rw [mate_val_odd hx hp]
    omega

/-- The source's inverse-position distance test in zero-based coordinates. -/
theorem isWachs_iff_inv_position_dist (w : Perm m) :
    IsWachs w ↔ ∀ x : Pos m, x < last m →
      Nat.dist (w.symm x).val (w.symm (mate x)).val ≤ 1 := by
  have compare (x : Pos m) : x ≠ last m ↔ x < last m := by
    refine ⟨fun H => ?_, ne_of_lt⟩
    have hv : x.val ≠ 2 * m := fun h => H (Fin.ext h)
    have := x.isLt
    change x.val < 2 * m
    omega
  constructor
  · intro hw x hx
    have h := hw x ((compare x).mpr hx)
    unfold Adjacent at h
    unfold Nat.dist
    rcases h with h | h <;> omega
  · intro hw x hx
    have h := hw x ((compare x).mp hx)
    have hne : (w.symm x).val ≠ (w.symm (mate x)).val := fun he => by
      have eq := w.symm.injective (Fin.ext he)
      have hp := mate_adjacent hx
      rw [← eq] at hp
      unfold Adjacent at hp
      rcases hp with hp | hp <;> omega
    unfold Nat.dist at h
    unfold Adjacent
    omega

/-- A start of a two-position block when the singleton is at `s`.
Odd positions in the paper are even here. -/
def PairStart (s i : Pos m) : Prop :=
  (i < s ∧ i.val % 2 = 0) ∨ (s < i ∧ i.val % 2 = 1)

/-- The values at `i,j` form one of the designated two-element blocks. -/
def ValuePair (w : Perm m) (i j : Pos m) : Prop :=
  w i ≠ last m ∧ mate (w i) = w j

theorem ValuePair.symm {w : Perm m} {i j : Pos m} (h : ValuePair w i j) :
    ValuePair w j i := by
  obtain ⟨hx, hxy⟩ := h
  exact ⟨hxy ▸ mate_ne_last hx, by rw [← hxy, mate_mate]⟩

theorem ValuePair.adjacent {w : Perm m} {i j : Pos m} (h : ValuePair w i j) :
    Adjacent (w i) (w j) := h.2 ▸ mate_adjacent h.1

/-- A comparison against an outside value moves across either member of a block. -/
theorem ValuePair.lt_iff {w : Perm m} {i j k : Pos m} (h : ValuePair w i j)
    (hki : k ≠ i) (hkj : k ≠ j) : w i < w k ↔ w j < w k := by
  have h₁ : (w k).val ≠ (w i).val := fun he => hki (w.injective (Fin.ext he))
  have h₂ : (w k).val ≠ (w j).val := fun he => hkj (w.injective (Fin.ext he))
  change (w i).val < (w k).val ↔ (w j).val < (w k).val
  have ha := h.adjacent
  unfold Adjacent at ha
  rcases ha with ha | ha <;> omega

theorem ValuePair.gt_iff {w : Perm m} {i j k : Pos m} (h : ValuePair w i j)
    (hki : k ≠ i) (hkj : k ≠ j) : w k < w i ↔ w k < w j := by
  have h₁ : (w k).val ≠ (w i).val := fun he => hki (w.injective (Fin.ext he))
  have h₂ : (w k).val ≠ (w j).val := fun he => hkj (w.injective (Fin.ext he))
  change (w k).val < (w i).val ↔ (w k).val < (w j).val
  have ha := h.adjacent
  unfold Adjacent at ha
  rcases ha with ha | ha <;> omega

private def partner (w : Perm m) (i : Pos m) : Pos m := w.symm (mate (w i))

private theorem partner_partner (w : Perm m) (i : Pos m) :
    partner w (partner w i) = i := by
  simp [partner, mate_mate]

private theorem partner_singleton (w : Perm m) :
    partner w (singleton w) = singleton w := by
  simp [partner, mate, singleton]

private theorem adjacent_partner {w : Perm m} (hw : IsWachs w)
    {i : Pos m} (hi : i ≠ singleton w) : Adjacent i (partner w i) := by
  have hv : w i ≠ last m := fun e => hi (w.injective (e.trans (apply_singleton w).symm))
  simpa [partner] using hw (w i) hv

-- The first available position in each segment pairs to its right. If a later
-- start paired left, it would take the partner of the preceding start.
private theorem partner_right_on_segment {w : Perm m} (hw : IsWachs w)
    (base : ℕ) (hb : base = 0 ∨ base = (singleton w).val + 1)
    (i : Pos m) (hbase : base ≤ i.val) (hpar : (i.val - base) % 2 = 0)
    (hside : base = 0 → i < singleton w) :
    (partner w i).val = i.val + 1 := by
  generalize hn : i.val = n at hbase hpar ⊢
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    have hs : i ≠ singleton w := by
      intro he
      rcases hb with hb | hb
      · exact (ne_of_lt (hside hb)) he
      · rw [he] at hn
        omega
    rcases adjacent_partner hw hs with hright | hleft
    · exact hright.symm.trans (congrArg (· + 1) hn)
    exfalso
    let j := partner w i
    have hj : j.val + 1 = n := hleft.trans hn
    have hpj : partner w j = i := partner_partner w i
    have hjne : j.val ≠ (singleton w).val := by
      intro he
      have hjEq := Fin.ext he
      rw [hjEq, partner_singleton] at hpj
      exact hs hpj.symm
    have hprev : base + 2 ≤ n := by
      rcases hb with hb | hb <;> omega
    let k : Pos m := ⟨n - 2, by have := i.isLt; omega⟩
    have hk : k.val = n - 2 := rfl
    have hkn : k.val < n := by omega
    have hks (hb0 : base = 0) : k < singleton w := by
      have h := hside hb0
      exact lt_trans (show k < i by change k.val < i.val; omega) h
    have hp := ih k.val hkn k hks rfl (by omega) (by omega)
    have he : partner w k = j := Fin.ext (by omega)
    have hinvol := partner_partner w k
    rw [he, hpj] at hinvol
    have := congrArg Fin.val hinvol
    omega

/-- Odd singleton positions in the paper become even indices in `Fin`. -/
theorem singleton_even {w : Perm m} (hw : IsWachs w) :
    (singleton w).val % 2 = 0 := by
  by_contra h
  let i : Pos m := ⟨(singleton w).val - 1, by have := (singleton w).isLt; omega⟩
  have hi : i.val = (singleton w).val - 1 := rfl
  have hright := partner_right_on_segment hw 0 (Or.inl rfl) i (by omega) (by omega)
    (fun _ => show i.val < (singleton w).val by omega)
  have he : partner w i = singleton w := Fin.ext (by omega)
  have hinvol := partner_partner w i
  rw [he, partner_singleton] at hinvol
  have := congrArg Fin.val hinvol
  omega

/-- In a source Wachs permutation, every pair start has a next position and
the two positions carry a designated value pair. -/
theorem pair_of_start {w : Perm m} (hw : IsWachs w) {i : Pos m}
    (hi : PairStart (singleton w) i) :
    ∃ j : Pos m, j.val = i.val + 1 ∧ ValuePair w i j := by
  have hright : (partner w i).val = i.val + 1 := by
    rcases hi with ⟨h, hp⟩ | ⟨h, hp⟩
    · exact partner_right_on_segment hw 0 (Or.inl rfl) i (by omega) (by omega) (fun _ => h)
    · have hs := singleton_even hw
      change (singleton w).val < i.val at h
      exact partner_right_on_segment hw ((singleton w).val + 1) (Or.inr rfl)
        i (by omega) (by omega) (by omega)
  have hne : i ≠ singleton w := by
    rcases hi with ⟨h, _⟩ | ⟨h, _⟩
    · exact ne_of_lt h
    · exact ne_of_gt h
  refine ⟨partner w i, hright, ?_, ?_⟩
  · exact fun e => hne (w.injective (e.trans (apply_singleton w).symm))
  · exact (w.apply_symm_apply _).symm

theorem valuePair_of_start {w : Perm m} (hw : IsWachs w) {i j : Pos m}
    (hi : PairStart (singleton w) i) (hj : j.val = i.val + 1) : ValuePair w i j := by
  obtain ⟨k, hk, hpair⟩ := pair_of_start hw hi
  exact (Fin.ext (hk.trans hj.symm) : k = j) ▸ hpair

/-- Every position other than the singleton lies in exactly one of the
two-position blocks specified by the parity on its side of the singleton. -/
theorem pairStart_or_previous {s i : Pos m} (hs : s.val % 2 = 0) (hi : i ≠ s) :
    PairStart s i ∨ ∃ j : Pos m, PairStart s j ∧ i.val = j.val + 1 := by
  have hne : i.val ≠ s.val := fun e => hi (Fin.ext e)
  by_cases hlt : i.val < s.val
  · by_cases he : i.val % 2 = 0
    · exact Or.inl (Or.inl ⟨hlt, he⟩)
    · let j : Pos m := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hj : j.val = i.val - 1 := rfl
      exact Or.inr ⟨j, Or.inl ⟨show j.val < s.val by omega, by omega⟩, by omega⟩
  · by_cases he : i.val % 2 = 1
    · exact Or.inl (Or.inr ⟨show s.val < i.val by omega, he⟩)
    · let j : Pos m := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hj : j.val = i.val - 1 := rfl
      exact Or.inr ⟨j, Or.inr ⟨show s.val < j.val by omega, by omega⟩, by omega⟩

/-- Equivalence between the source inverse-image criterion and the ordered
position tiling with one singleton and designated value pairs. -/
theorem isWachs_iff_blocks (w : Perm m) :
    IsWachs w ↔ (singleton w).val % 2 = 0 ∧
      ∀ i, PairStart (singleton w) i →
        ∃ j : Pos m, j.val = i.val + 1 ∧ ValuePair w i j := by
  refine ⟨fun hw => ⟨singleton_even hw, fun _ => pair_of_start hw⟩, ?_⟩
  intro ⟨he, hp⟩ x hx
  let i := w.symm x
  have hi : i ≠ singleton w := fun e => hx (w.symm.injective e)
  suffices Adjacent i (partner w i) by simpa [i, partner] using this
  rcases pairStart_or_previous he hi with hstart | ⟨j, hstart, hji⟩
  · obtain ⟨j, hj, hpair⟩ := hp i hstart
    have hpartner : partner w i = j := by simp [partner, hpair.2]
    exact Or.inl (hj.symm.trans (congrArg Fin.val hpartner).symm)
  · obtain ⟨k, hk, hpair⟩ := hp j hstart
    have hki : k = i := Fin.ext (hk.trans hji.symm)
    rw [hki] at hpair
    have hpartner : partner w i = j := by simp [partner, hpair.symm.2]
    exact Or.inr ((congrArg Fin.val hpartner).symm ▸ hji.symm)

/-- An inversion in the paper's one-line position convention. -/
def Inv {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  i < j ∧ w j < w i

/-- Inclusion of position inversion sets. The length characterization
is proved in the accompanying weak-order module. -/
def LeftWeakLE {n : ℕ} (u v : Equiv.Perm (Fin n)) : Prop :=
  ∀ ⦃i j⦄, Inv u i j → Inv v i j

end D5.S3.Combinatorics.Permutation.WachsWeakOrder
