/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5/GroupAndMetric
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rank-one generators and the horizontal length bound for the conjugate-elementary metric. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.Coordinates
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace IntegralU5

/-- The pivot sign of a generator. -/
def sign (positive : Bool) : ℤ := if positive then 1 else -1

/-- A rank-one rectangle in coordinates. The column ends with one at the pivot row,
and the row begins with one at the pivot column. The other three components run
down the column first, then across the row. The axis is zero-indexed. -/
def rectangle (axis : Fin 4) (s a b c : ℤ) : U5 :=
  match axis.val with
  | 0 => ⟨s, s*a, 0, s*b, 0, 0, s*c, 0, 0, 0⟩
  | 1 => ⟨0, s*a, s, s*a*b, s*b, 0, s*a*c, s*c, 0, 0⟩
  | 2 => ⟨0, 0, 0, s*a, s*b, s, s*a*c, s*b*c, s*c, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, s*a, s*b, s*c, s⟩

/-- The elementary signed transvection at the chosen first-superdiagonal entry. -/
def transvection (axis : Fin 4) (positive : Bool) : U5 :=
  rectangle axis (sign positive) 0 0 0

/-- A letter with specified axis and sign in the conjugation-invariant generating set. -/
def IsLetterOn (axis : Fin 4) (positive : Bool) (L : U5) : Prop :=
  ∃ g : U5, L = g * transvection axis positive * g⁻¹

def IsConjElem (L : U5) : Prop := ∃ axis positive, IsLetterOn axis positive L

/-- A matrix whose increment is a normalized rank-one rectangle with signed unit pivot. -/
def RankOneLetter (L : U5) : Prop :=
  ∃ axis positive a b c, L = rectangle axis (sign positive) a b c

theorem isLetterOn_iff_rectangle (i : Fin 4) (ε : Bool) (L : U5) :
    IsLetterOn i ε L ↔ ∃ a b c, L = rectangle i (sign ε) a b c := by
  constructor
  · rintro ⟨g, rfl⟩
    fin_cases i
    · refine ⟨(g⁻¹).a23, (g⁻¹).a24, (g⁻¹).a25, ?_⟩
      ext <;> simp only [transvection, rectangle, U5.mul_def, U5.product, U5.inv_def, U5.inverse] <;> ring
    · refine ⟨g.a12, (g⁻¹).a34, (g⁻¹).a35, ?_⟩
      ext <;> simp only [transvection, rectangle, U5.mul_def, U5.product, U5.inv_def, U5.inverse] <;> ring
    · refine ⟨g.a13, g.a23, (g⁻¹).a45, ?_⟩
      ext <;> simp only [transvection, rectangle, U5.mul_def, U5.product, U5.inv_def, U5.inverse] <;> ring
    · refine ⟨g.a14, g.a24, g.a34, ?_⟩
      ext <;> simp only [transvection, rectangle, U5.mul_def, U5.product, U5.inv_def, U5.inverse] <;> ring
  · rintro ⟨a, b, c, rfl⟩
    fin_cases i
    · refine ⟨⟨0, 0, -a, 0, -b, 0, 0, -c, 0, 0⟩, ?_⟩
      ext <;> simp only [transvection, rectangle, U5.mul_def, U5.product, U5.inv_def, U5.inverse] <;> ring
    · refine ⟨⟨a, 0, 0, 0, 0, -b, 0, 0, -c, 0⟩, ?_⟩
      ext <;> simp only [transvection, rectangle, U5.mul_def, U5.product, U5.inv_def, U5.inverse] <;> ring
    · refine ⟨⟨0, a, b, 0, 0, 0, 0, 0, 0, -c⟩, ?_⟩
      ext <;> simp only [transvection, rectangle, U5.mul_def, U5.product, U5.inv_def, U5.inverse] <;> ring
    · refine ⟨⟨0, 0, 0, a, b, c, 0, 0, 0, 0⟩, ?_⟩
      ext <;> simp only [transvection, rectangle, U5.mul_def, U5.product, U5.inv_def, U5.inverse] <;> ring

theorem isConjElem_iff_rankOneLetter (L : U5) :
    IsConjElem L ↔ RankOneLetter L := by
  simp only [IsConjElem, RankOneLetter, isLetterOn_iff_rectangle]

theorem rectangle_isConjElem (i : Fin 4) (ε : Bool) (a b c : ℤ) :
    IsConjElem (rectangle i (sign ε) a b c) :=
  (isConjElem_iff_rankOneLetter _).2 ⟨i, ε, a, b, c, rfl⟩

private theorem transvection_inv (i : Fin 4) (ε : Bool) :
    (transvection i ε)⁻¹ = transvection i (!ε) := by
  fin_cases i <;> cases ε <;> rfl

private theorem isConjElem_inv {L : U5} (h : IsConjElem L) : IsConjElem L⁻¹ := by
  rcases h with ⟨i, ε, g, rfl⟩
  exact ⟨i, !ε, g, by simp [mul_inv_rev, transvection_inv, mul_assoc]⟩

/-- Word length at most k for the conjugate-elementary generating set. -/
def HasWordLenLe (k : ℕ) (X : U5) : Prop :=
  ∃ w : List U5, w.length ≤ k ∧ (∀ L ∈ w, IsConjElem L) ∧ w.prod = X

/-- Word distance with difference taken in right-invariant order. -/
def WordDistLe (k : ℕ) (X Y : U5) : Prop := HasWordLenLe k (X * Y⁻¹)

theorem wordLen_one (k : ℕ) : HasWordLenLe k (1 : U5) :=
  ⟨[], Nat.zero_le _, by simp, rfl⟩

theorem wordLen_mul {k m : ℕ} {X Y : U5}
    (hX : HasWordLenLe k X) (hY : HasWordLenLe m Y) : HasWordLenLe (k + m) (X * Y) := by
  rcases hX with ⟨u, hu, hlettersU, rfl⟩
  rcases hY with ⟨v, hv, hlettersV, rfl⟩
  refine ⟨u ++ v, by simpa using Nat.add_le_add hu hv, ?_, List.prod_append⟩
  intro L hL
  exact (List.mem_append.mp hL).elim (hlettersU L) (hlettersV L)

private theorem reverse_inv_prod (w : List U5) :
    (w.reverse.map (fun x => x⁻¹)).prod = w.prod⁻¹ := by
  induction w with
  | nil => simp
  | cons x w ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih, mul_inv_rev]

theorem wordLen_inv {k : ℕ} {X : U5} (h : HasWordLenLe k X) : HasWordLenLe k X⁻¹ := by
  rcases h with ⟨w, hlen, hletters, rfl⟩
  refine ⟨w.reverse.map (fun x => x⁻¹), by simpa using hlen, ?_, reverse_inv_prod w⟩
  intro L hL
  obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hL
  exact isConjElem_inv (hletters M (List.mem_reverse.mp hM))

theorem wordDist_symm (k : ℕ) (X Y : U5) : WordDistLe k X Y ↔ WordDistLe k Y X := by
  constructor <;> intro h
  · simpa [WordDistLe, mul_inv_rev] using wordLen_inv h
  · simpa [WordDistLe, mul_inv_rev] using wordLen_inv h

theorem wordDist_triangle {k m : ℕ} {X Y Z : U5}
    (hXY : WordDistLe k X Y) (hYZ : WordDistLe m Y Z) :
    WordDistLe (k + m) X Z := by
  simpa [WordDistLe, mul_assoc] using wordLen_mul hXY hYZ

theorem wordDist_mul_right (k : ℕ) (X Y Z : U5) :
    WordDistLe k (X * Z) (Y * Z) ↔ WordDistLe k X Y := by
  simp [WordDistLe, mul_inv_rev, mul_assoc]

/-- First-superdiagonal entries with their usual additive group law. -/
def horizontal (X : U5) : Fin 4 → ℤ := ![X.a12, X.a23, X.a34, X.a45]

/-- Multiplicative notation for the additive horizontal projection. -/
def horiz : U5 →* Multiplicative (Fin 4 → ℤ) where
  toFun X := Multiplicative.ofAdd (horizontal X)
  map_one' := by
    change Multiplicative.ofAdd (horizontal 1) = Multiplicative.ofAdd 0
    congr
    funext j
    fin_cases j <;> rfl
  map_mul' X Y := by
    change Multiplicative.ofAdd (horizontal (X * Y)) =
      Multiplicative.ofAdd (horizontal X + horizontal Y)
    congr
    funext j
    fin_cases j <;> rfl

theorem horizontal_mul (X Y : U5) : horizontal (X * Y) = horizontal X + horizontal Y :=
  horiz.map_mul X Y

theorem horizontal_rectangle (i : Fin 4) (s a b c : ℤ) (j : Fin 4) :
    horizontal (rectangle i s a b c) j = if j = i then s else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

def horizontalNorm (X : U5) : ℤ := ∑ i : Fin 4, |horizontal X i|

private theorem horizontalNorm_rectangle (i : Fin 4) (ε : Bool) (a b c : ℤ) :
    horizontalNorm (rectangle i (sign ε) a b c) = 1 := by
  simp [horizontalNorm, horizontal_rectangle, apply_ite (fun t : ℤ => |t|)]
  cases ε <;> norm_num [sign]

private theorem horizontalNorm_mul_le (X Y : U5) :
    horizontalNorm (X * Y) ≤ horizontalNorm X + horizontalNorm Y := by
  simp only [horizontalNorm, horizontal_mul, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_add_le (horizontal X i) (horizontal Y i))

private theorem horizontalNorm_prod_le (w : List U5)
    (hw : ∀ L ∈ w, IsConjElem L) : horizontalNorm w.prod ≤ (w.length : ℤ) := by
  induction w with
  | nil =>
      change (∑ i : Fin 4, |horizontal 1 i|) ≤ 0
      have hzero : horizontal (1 : U5) = 0 := horiz.map_one
      simp [hzero]
  | cons L w ih =>
      have hhead := hw L List.mem_cons_self
      have htail := ih (fun M hM => hw M (List.mem_cons_of_mem L hM))
      obtain ⟨i, ε, a, b, c, rfl⟩ := (isConjElem_iff_rankOneLetter _).1 hhead
      have hsum := horizontalNorm_mul_le (rectangle i (sign ε) a b c) w.prod
      rw [horizontalNorm_rectangle] at hsum
      simp only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      omega

theorem horiz_l1_le_wordLen {k : ℕ} {X : U5} (hX : HasWordLenLe k X) :
    horizontalNorm X ≤ (k : ℤ) := by
  obtain ⟨w, hlen, hw, rfl⟩ := hX
  exact (horizontalNorm_prod_le w hw).trans (Int.ofNat_le.mpr hlen)

end IntegralU5
