/- GID: D5/S3/Combinatorics/MeshPattern/MeshPartialMarks
   generality: I
   mirror-B: D5/B/S3/Combinatorics/MeshPattern/MeshPartialMarks
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Translate marking cells and selected ranks along signed sums. -/

/- Four-slot audit disposition: https://github.com/the-omega-institute/trureturing/issues/39907. -/

import D5.S1.Words.Patterns.Separable.CutFactorization
import Mathlib.Data.Fin.Embedding

set_option autoImplicit false

namespace GaoMeshPartialMarks

open D5.S1.Words.Patterns.Separable.CutFactorization (blockSum)

private abbrev left {m : ℕ} (n : ℕ) : Fin m ↪ Fin (m + n) :=
  Fin.castAddEmb n

private abbrev right (m : ℕ) {n : ℕ} : Fin n ↪ Fin (m + n) :=
  Fin.natAddEmb m

/-- Join two disjoint markings using the position inclusions of a signed sum. -/
def joinMarks {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) : Finset (Fin (m + n)) :=
  A.map (left n) ∪ B.map (right m)

private theorem left_ne_right {m n : ℕ} (x : Fin m) (y : Fin n) :
    left n x ≠ right m y := by
  intro h
  have hval : x.val = m + y.val := congrArg Fin.val h
  omega

@[simp] private theorem mem_join_left {m n : ℕ} (A : Finset (Fin m))
    (B : Finset (Fin n)) (x : Fin m) : left n x ∈ joinMarks A B ↔ x ∈ A := by
  rw [joinMarks, Finset.mem_union, Finset.mem_map' (left n), Finset.mem_map]
  exact or_iff_left (by rintro ⟨y, _, h⟩; exact left_ne_right x y h.symm)

@[simp] private theorem mem_join_right {m n : ℕ} (A : Finset (Fin m))
    (B : Finset (Fin n)) (y : Fin n) : right m y ∈ joinMarks A B ↔ y ∈ B := by
  rw [joinMarks, Finset.mem_union, Finset.mem_map' (right m), Finset.mem_map]
  exact or_iff_right (by rintro ⟨x, _, h⟩; exact left_ne_right x y h)

/-- The rank cell uses the number of marked positions and values strictly below a point. -/
def cell {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (x : Fin n) : ℕ × ℕ :=
  ((A.filter (· < x)).card, (A.filter (fun a => π a < π x)).card)

/-- The mesh hull is the set of cells occupied by points outside the marking. -/
def hull {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Finset (ℕ × ℕ) :=
  (Finset.univ \ A).image (cell π A)

/-- Translate a cell by the numbers of earlier marked positions and lower marked values. -/
def shift (dx dy : ℕ) (c : ℕ × ℕ) : ℕ × ℕ := (c.1 + dx, c.2 + dy)

private theorem filtered_join_card {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n))
    (P : Fin (m + n) → Prop) [DecidablePred P] :
    ((joinMarks A B).filter P).card =
      (A.filter (fun a => P (left n a))).card + (B.filter (fun b => P (right m b))).card := by
  rw [joinMarks, Finset.filter_union, Finset.filter_map, Finset.filter_map,
    Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  · rfl
  · apply Finset.disjoint_left.mpr
    intro z hzA hzB
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hzA
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hzB
    exact left_ne_right x y (hx.trans hy.symm)

/-- The two child markings can be recovered uniquely from their joined marking. -/
def joinMarksEquiv (m n : ℕ) :
    Finset (Fin m) × Finset (Fin n) ≃ Finset (Fin (m + n)) where
  toFun p := joinMarks p.1 p.2
  invFun W := (Finset.univ.filter (fun x => left n x ∈ W),
    Finset.univ.filter (fun y => right m y ∈ W))
  left_inv p := by
    rcases p with ⟨A, B⟩
    apply Prod.ext
    · refine Finset.ext fun x => ?_
      change x ∈ Finset.univ.filter (fun a => left n a ∈ joinMarks A B) ↔ x ∈ A
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using mem_join_left A B x
    · refine Finset.ext fun y => ?_
      change y ∈ Finset.univ.filter (fun b => right m b ∈ joinMarks A B) ↔ y ∈ B
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using mem_join_right A B y
  right_inv W := by
    ext r
    refine Fin.addCases (fun x => ?_) (fun y => ?_) r
    · change left n x ∈ joinMarks _ _ ↔ left n x ∈ W
      simp only [mem_join_left, Finset.mem_filter, Finset.mem_univ, true_and]
    · change right m y ∈ joinMarks _ _ ↔ right m y ∈ W
      simp only [mem_join_right, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The marking size is additive under restriction to the two blocks. -/
theorem card_joinMarks {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) :
    (joinMarks A B).card = A.card + B.card := by
  simpa using filtered_join_card A B (fun _ => True)

/-- A nonempty block with no marks occupies the unique zero-mark cell. -/
theorem hull_empty {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n) :
    hull π ∅ = {(0, 0)} := by
  ext q
  simp only [hull, Finset.mem_image, Finset.sdiff_empty, Finset.mem_univ, true_and,
    cell, Finset.filter_empty, Finset.card_empty, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, hn⟩, h.symm⟩⟩

private theorem left_val {m n : ℕ} (s : Bool) (α : Equiv.Perm (Fin m))
    (β : Equiv.Perm (Fin n)) (x : Fin m) :
    (blockSum s α β (left n x)).val = (if s then n else 0) + (α x).val := by
  change (blockSum s α β (Fin.castAdd n x)).val = _
  cases s <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm, Nat.add_comm]

private theorem right_val {m n : ℕ} (s : Bool) (α : Equiv.Perm (Fin m))
    (β : Equiv.Perm (Fin n)) (y : Fin n) :
    (blockSum s α β (right m y)).val = (if s then 0 else m) + (β y).val := by
  change (blockSum s α β (Fin.natAdd m y)).val = _
  cases s <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm]

private theorem left_lt_right {m n : ℕ} (x : Fin m) (y : Fin n) : left n x < right m y := by
  change x.val < m + y.val
  omega

private theorem left_value_lt_right {m n : ℕ} (s : Bool) (α : Equiv.Perm (Fin m))
    (β : Equiv.Perm (Fin n)) (x : Fin m) (y : Fin n) :
    blockSum s α β (left n x) < blockSum s α β (right m y) ↔ s = false := by
  rw [Fin.lt_def, left_val, right_val]
  cases s <;> simp <;> omega

private theorem right_value_lt_left {m n : ℕ} (s : Bool) (α : Equiv.Perm (Fin m))
    (β : Equiv.Perm (Fin n)) (x : Fin m) (y : Fin n) :
    blockSum s α β (right m y) < blockSum s α β (left n x) ↔ s = true := by
  rw [Fin.lt_def, left_val, right_val]
  cases s <;> simp <;> omega

private theorem left_value_lt_left {m n : ℕ} (s : Bool) (α : Equiv.Perm (Fin m))
    (β : Equiv.Perm (Fin n)) (x y : Fin m) :
    blockSum s α β (left n x) < blockSum s α β (left n y) ↔ α x < α y := by
  simp only [Fin.lt_def, left_val, Nat.add_lt_add_iff_left]

private theorem right_value_lt_right {m n : ℕ} (s : Bool) (α : Equiv.Perm (Fin m))
    (β : Equiv.Perm (Fin n)) (x y : Fin n) :
    blockSum s α β (right m x) < blockSum s α β (right m y) ↔ β x < β y := by
  simp only [Fin.lt_def, right_val, Nat.add_lt_add_iff_left]

private theorem cell_left {m n : ℕ} (s : Bool) (α : Equiv.Perm (Fin m))
    (β : Equiv.Perm (Fin n)) (A : Finset (Fin m)) (B : Finset (Fin n)) (x : Fin m) :
    cell (blockSum s α β) (joinMarks A B) (left n x) =
      shift 0 (if s then B.card else 0) (cell α A x) := by
  have hpos (a : Fin m) : left n a < left n x ↔ a < x := Iff.rfl
  have hcross (b : Fin n) : ¬right m b < left n x := not_lt_of_ge (left_lt_right x b).le
  simp only [cell, filtered_join_card, hpos, hcross, left_value_lt_left, right_value_lt_left, shift]
  cases s <;> simp

private theorem cell_right {m n : ℕ} (s : Bool) (α : Equiv.Perm (Fin m))
    (β : Equiv.Perm (Fin n)) (A : Finset (Fin m)) (B : Finset (Fin n)) (y : Fin n) :
    cell (blockSum s α β) (joinMarks A B) (right m y) =
      shift A.card (if s then 0 else A.card) (cell β B y) := by
  have hpos (b : Fin n) : right m b < right m y ↔ b < y := by
    change m + b.val < m + y.val ↔ b.val < y.val
    exact Nat.add_lt_add_iff_left
  simp only [cell, filtered_join_card, hpos, left_lt_right, right_value_lt_right,
    left_value_lt_right, shift]
  cases s <;> simp [Nat.add_comm]

/-- Occupied cells compose by translated hull union. For a marked point, the
same rank equations give its position and value ranks in the standardized marking. -/
theorem blockSum_hull_and_order {m n : ℕ} (s : Bool)
    (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin n))
    (A : Finset (Fin m)) (B : Finset (Fin n)) :
    hull (blockSum s α β) (joinMarks A B) =
      (hull α A).image (shift 0 (if s then B.card else 0)) ∪
      (hull β B).image (shift A.card (if s then 0 else A.card)) ∧
    (∀ x : Fin m, cell (blockSum s α β) (joinMarks A B) (Fin.castAdd n x) =
      shift 0 (if s then B.card else 0) (cell α A x)) ∧
    (∀ y : Fin n, cell (blockSum s α β) (joinMarks A B) (Fin.natAdd m y) =
      shift A.card (if s then 0 else A.card) (cell β B y)) := by
  refine ⟨?_, cell_left s α β A B, cell_right s α β A B⟩
  ext q
  simp only [hull, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine Fin.addCases (fun x hx => Or.inl ?_) (fun y hy => Or.inr ?_) r hr
    · exact ⟨cell α A x, ⟨x, fun h => hx ((mem_join_left A B x).mpr h), rfl⟩, (cell_left s α β A B x).symm⟩
    · exact ⟨cell β B y, ⟨y, fun h => hy ((mem_join_right A B y).mpr h), rfl⟩, (cell_right s α β A B y).symm⟩
  · rintro (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · exact ⟨left n x, fun h => hx ((mem_join_left A B x).mp h), cell_left s α β A B x⟩
    · exact ⟨right m y, fun h => hy ((mem_join_right A B y).mp h), cell_right s α β A B y⟩

end GaoMeshPartialMarks
