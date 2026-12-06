/- GID: D5/S3/Combinatorics/Compositions/PrellbergSevenPart
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergSevenPart
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: []
   utility: none
   digest: A cut ribbon partition realizes the seven-part quotient when n >= 14 and 7 | n. -/

import D5.S3.Combinatorics.Compositions.PrellbergFourPart
import Mathlib.Data.Finset.Sort

/-! The seven-part quotient via local saturated ribbons and transport of cut ranks. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergSevenPart

open PrellbergFourPart (series series_mul_step)
open Polynomial
open scoped BigOperators
open CylindricPartition.LiUncuDefs (gauss)

private abbrev Rectangle (a b : ℕ) := Fin a → Fin (b + 1)
private abbrev Path (m a b : ℕ) := Fin m → Rectangle a b

private def digitRank {a b : ℕ} (x : Rectangle a b) : ℕ := ∑ i, (x i).val

private def RibbonAt {m a b : ℕ} [NeZero m]
    (select : Rectangle a b → Path m a b) (x : Rectangle a b) : Prop :=
  (∃ j, select x j = x) ∧
    (∀ j, Monotone (select x j) ∧ select (select x j) = select x ∧
      digitRank (select x j) = digitRank (select x 0) + j.val) ∧
    ∀ j t : Fin m, t.val = j.val + 1 → ∀ i, select x j i ≤ select x t i

private instance {m a b : ℕ} [NeZero m] (select : Rectangle a b → Path m a b)
    (x : Rectangle a b) : Decidable (RibbonAt select x) := by
  unfold RibbonAt Monotone
  infer_instance

private structure RectangleTiling (m a b : ℕ) [NeZero m] where
  select : Rectangle a b → Path m a b
  valid : ∀ x, Monotone x → RibbonAt select x

private def tableSelect {a b : ℕ} (rows : List (Path 7 a b)) (x : Rectangle a b) :
    Path 7 a b :=
  (rows.find? (fun row => (List.ofFn row).any (fun y => decide (x = y)))).getD (fun _ => x)

private def row {b : ℕ} : Path (b + 1) 1 b := fun t _ => t

private def oneRow (b : ℕ) : RectangleTiling (b + 1) 1 b where
  select _ := row
  valid x _ := by
    refine ⟨⟨x 0, ?_⟩, ?_, ?_⟩
    · funext i
      fin_cases i
      rfl
    · intro j
      refine ⟨fun _ _ _ => le_rfl, rfl, ?_⟩
      simp [digitRank, row]
    · intro j t ht i
      change j.val ≤ t.val
      omega

-- The top slice has the last coordinate fixed at the upper bound.
private def belowTop {a b : ℕ} (x : Rectangle (a + 1) (b + 1))
    (hx : ∀ i, (x i).val < b + 1) : Rectangle (a + 1) b :=
  fun i => ⟨(x i).val, hx i⟩

private def raiseBound {a b : ℕ} (x : Rectangle a b) : Rectangle a (b + 1) :=
  fun i => (x i).castSucc

private def topSlice {a b : ℕ} (x : Rectangle a b) : Rectangle (a + 1) b :=
  Fin.snoc x (Fin.last b)

private def pascalSelect {m a b : ℕ}
    (below : Rectangle (a + 1) b → Path m (a + 1) b)
    (top : Rectangle a (b + 1) → Path m a (b + 1))
    (x : Rectangle (a + 1) (b + 1)) : Path m (a + 1) (b + 1) :=
  if hx : ∀ i, (x i).val < b + 1 then fun j => raiseBound (below (belowTop x hx) j)
  else fun j => topSlice (top (Fin.init x) j)

private theorem pascal_below {m a b : ℕ}
    (below : Rectangle (a + 1) b → Path m (a + 1) b)
    (top : Rectangle a (b + 1) → Path m a (b + 1))
    (x : Rectangle (a + 1) b) :
    pascalSelect below top (raiseBound x) = fun j => raiseBound (below x j) := by
  have h : ∀ i, (raiseBound x i).val < b + 1 := fun i => (x i).isLt
  rw [pascalSelect, dite_eq_left h]
  rfl

private theorem pascal_top {m a b : ℕ}
    (below : Rectangle (a + 1) b → Path m (a + 1) b)
    (top : Rectangle a (b + 1) → Path m a (b + 1))
    (x : Rectangle a (b + 1)) :
    pascalSelect below top (topSlice x) = fun j => topSlice (top x j) := by
  have h : ¬ ∀ i, (topSlice x i).val < b + 1 := by
    intro h
    simpa [topSlice] using h (Fin.last a)
  rw [pascalSelect, dite_eq_right h]
  simp [topSlice]

private def pascalTiling {m a b : ℕ} [NeZero m]
    (below : RectangleTiling m (a + 1) b) (top : RectangleTiling m a (b + 1)) :
    RectangleTiling m (a + 1) (b + 1) where
  select := pascalSelect below.select top.select
  valid x hx := by
    by_cases h : ∀ i, (x i).val < b + 1
    · let y := belowTop x h
      have e : raiseBound y = x := rfl
      have hy : Monotone y := fun _ _ hij => hx hij
      rw [← e]
      obtain ⟨⟨j, hj⟩, hv, hs⟩ := below.valid y hy
      refine ⟨⟨j, ?_⟩, ?_, ?_⟩
      · rw [pascal_below]
        exact congrArg raiseBound hj
      · intro j
        rw [pascal_below]
        obtain ⟨hm, he, hr⟩ := hv j
        exact ⟨fun _ _ hij => hm hij, by simp only [pascal_below, he], hr⟩
      · intro j t ht i
        rw [pascal_below]
        exact hs j t ht i
    · have hlast : x (Fin.last a) = Fin.last (b + 1) := by
        obtain ⟨i, hi⟩ := not_forall.mp h
        have hi' := hx (Fin.le_last i)
        have hbound := (x (Fin.last a)).isLt
        apply Fin.ext
        change (x (Fin.last a)).val = b + 1
        change (x i).val ≤ (x (Fin.last a)).val at hi'
        omega
      let y := Fin.init x
      have e : topSlice y = x := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [topSlice, hlast]
        · simp [topSlice, y, Fin.init]
      have hy : Monotone y := fun _ _ hij => hx (Fin.castSucc_le_castSucc_iff.mpr hij)
      rw [← e]
      obtain ⟨⟨j, hj⟩, hv, hs⟩ := top.valid y hy
      refine ⟨⟨j, ?_⟩, ?_, ?_⟩
      · rw [pascal_top]
        exact congrArg topSlice hj
      · intro j
        rw [pascal_top]
        obtain ⟨hm, he, hr⟩ := hv j
        refine ⟨?_, by simp only [pascal_top, he], ?_⟩
        · intro i k hik
          revert hik
          refine Fin.lastCases ?_ (fun l => ?_) k
          · intro _
            simpa [topSlice] using Fin.le_last (topSlice (top.select y j) i)
          · refine Fin.lastCases ?_ (fun s => ?_) i
            · simp
            · intro hsl
              simpa [topSlice] using hm (Fin.castSucc_le_castSucc_iff.mp hsl)
        · simp [digitRank, topSlice, Fin.sum_univ_castSucc] at hr ⊢
          omega
      · intro j t ht i
        rw [pascal_top]
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp [topSlice]
        · simpa [topSlice] using hs j t ht k

private def rows25 : List (Path 7 2 5) := [
  ![![0, 0], ![0, 1], ![0, 2], ![0, 3], ![0, 4], ![0, 5], ![1, 5]],
  ![![1, 1], ![1, 2], ![1, 3], ![1, 4], ![2, 4], ![2, 5], ![3, 5]],
  ![![2, 2], ![2, 3], ![3, 3], ![3, 4], ![4, 4], ![4, 5], ![5, 5]]]

private def rows34 : List (Path 7 3 4) := [
  ![![0, 0, 0], ![0, 0, 1], ![0, 0, 2], ![0, 0, 3], ![0, 0, 4], ![0, 1, 4], ![0, 2, 4]],
  ![![0, 1, 1], ![0, 1, 2], ![0, 1, 3], ![0, 2, 3], ![0, 3, 3], ![0, 3, 4], ![0, 4, 4]],
  ![![1, 1, 1], ![1, 1, 2], ![1, 1, 3], ![1, 1, 4], ![1, 2, 4], ![1, 3, 4], ![1, 4, 4]],
  ![![0, 2, 2], ![1, 2, 2], ![1, 2, 3], ![1, 3, 3], ![2, 3, 3], ![3, 3, 3], ![3, 3, 4]],
  ![![2, 2, 2], ![2, 2, 3], ![2, 2, 4], ![2, 3, 4], ![2, 4, 4], ![3, 4, 4], ![4, 4, 4]]]

-- Conjugate Ferrers diagrams by counting cells at each column height.
private def conjugate {a b : ℕ} (x : Rectangle a b) : Rectangle b a :=
  fun j => ⟨(Finset.univ.filter fun i => b - j.val ≤ (x i).val).card,
    by
      have h := Finset.card_filter_le (Finset.univ : Finset (Fin a))
        (fun i => b - j.val ≤ (x i).val)
      simpa using Nat.lt_succ_of_le h⟩

private def conjugateRows {a b : ℕ} (rows : List (Path 7 a b)) : List (Path 7 b a) :=
  rows.map fun path j => conjugate (path j)

private def CertifiedTable {a b : ℕ} (rows : List (Path 7 a b)) : Prop :=
  ∀ x, Monotone x → RibbonAt (tableSelect rows) x

private instance {a b : ℕ} (rows : List (Path 7 a b)) : Decidable (CertifiedTable rows) := by
  unfold CertifiedTable Monotone
  infer_instance

private def tableTiling {a b : ℕ} (rows : List (Path 7 a b))
    (certificate : CertifiedTable rows) : RectangleTiling 7 a b :=
  ⟨tableSelect rows, certificate⟩

set_option maxHeartbeats 20000000 in
-- The kernel checks all bounded digit tuples against the base rows.
set_option maxRecDepth 4096 in
private def base25 : RectangleTiling 7 2 5 :=
  tableTiling rows25 (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- The kernel checks all bounded digit tuples against the base rows.
set_option maxRecDepth 4096 in
private def base34 : RectangleTiling 7 3 4 :=
  tableTiling rows34 (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- The kernel checks all bounded digit tuples against the base rows.
set_option maxRecDepth 4096 in
private def base43 : RectangleTiling 7 4 3 :=
  tableTiling (conjugateRows rows34) (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- The kernel checks all bounded digit tuples against the base rows.
set_option maxRecDepth 4096 in
private def base52 : RectangleTiling 7 5 2 :=
  tableTiling (conjugateRows rows25) (by decide +kernel)

set_option maxHeartbeats 20000000 in
-- The kernel checks all bounded digit tuples against the base rows.
set_option maxRecDepth 4096 in
private def base61 : RectangleTiling 7 6 1 :=
  tableTiling (conjugateRows [row]) (by decide +kernel)

private def tiling26 : RectangleTiling 7 2 6 :=
  pascalTiling base25 (oneRow 6)

private def tiling35 : RectangleTiling 7 3 5 := pascalTiling base34 base25
private def tiling36 : RectangleTiling 7 3 6 := pascalTiling tiling35 tiling26
private def tiling44 : RectangleTiling 7 4 4 := pascalTiling base43 base34
private def tiling45 : RectangleTiling 7 4 5 := pascalTiling tiling44 tiling35
private def tiling46 : RectangleTiling 7 4 6 := pascalTiling tiling45 tiling36
private def tiling53 : RectangleTiling 7 5 3 := pascalTiling base52 base43
private def tiling54 : RectangleTiling 7 5 4 := pascalTiling tiling53 tiling44
private def tiling55 : RectangleTiling 7 5 5 := pascalTiling tiling54 tiling45
private def tiling56 : RectangleTiling 7 5 6 := pascalTiling tiling55 tiling46
private def tiling62 : RectangleTiling 7 6 2 := pascalTiling base61 base52
private def tiling63 : RectangleTiling 7 6 3 := pascalTiling tiling62 tiling53
private def tiling64 : RectangleTiling 7 6 4 := pascalTiling tiling63 tiling54
private def tiling65 : RectangleTiling 7 6 5 := pascalTiling tiling64 tiling55
private def tiling66 : RectangleTiling 7 6 6 := pascalTiling tiling65 tiling56

private def sevenTiling (a : ℕ) (ha : 0 < a) (ha' : a ≤ 6) : RectangleTiling 7 a 6 :=
  match a with
  | 0 => False.elim (by omega)
  | 1 => oneRow 6
  | 2 => tiling26
  | 3 => tiling36
  | 4 => tiling46
  | 5 => tiling56
  | 6 => tiling66
  | a + 7 => False.elim (by omega)

/-- Cut coordinates, ordered from the first separating cut to the last. -/
abbrev Cut (k : ℕ) := Fin k → ℕ

private def Lattice {k : ℕ} (L : ℕ) (p : Cut k) : Prop :=
  Monotone p ∧ ∀ i, p i ≤ L

private def rank {k : ℕ} (p : Cut k) : ℕ := ∑ i, p i

-- Block zero is {0}; the other blocks have width w + 1.
private def block (w x : ℕ) : ℕ := if x = 0 then 0 else (x - 1) / (w + 1) + 1

private def blockStart (w b : ℕ) : ℕ := (b - 1) * (w + 1) + 1

private theorem block_zero {w x : ℕ} : block w x = 0 ↔ x = 0 := by
  unfold block
  split <;> simp_all

private theorem block_range {w x b : ℕ} (hb : 0 < b) :
    block w x = b ↔ blockStart w b ≤ x ∧ x ≤ b * (w + 1) := by
  have hm : b * (w + 1) = (b - 1) * (w + 1) + (w + 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  unfold block blockStart
  by_cases hx : x = 0
  · simp [hx, (Nat.ne_of_gt hb).symm]
  · rw [ite_eq_right hx, show (x - 1) / (w + 1) + 1 = b ↔ (x - 1) / (w + 1) = b - 1 by omega,
      Nat.div_eq_iff (by omega)]
    omega

private theorem block_monotone (w : ℕ) : Monotone (block w) := by
  intro x y h
  by_cases hx : x = 0
  · simp [block, hx]
  · have hy : y ≠ 0 := by omega
    simp only [block, ite_eq_right hx, ite_eq_right hy, add_le_add_iff_right]
    exact Nat.div_le_div_right (Nat.sub_le_sub_right h 1)

private theorem lt_of_block_lt {w x y : ℕ} (h : block w x < block w y) : x < y :=
  lt_of_not_ge (fun h' => (not_le_of_gt h) (block_monotone w h'))

private def occupied {k : ℕ} (w : ℕ) (p : Cut k) : Finset ℕ :=
  (Finset.univ.image (block w ∘ p)).erase 0

private def chosen {k : ℕ} (w : ℕ) (p : Cut k) : ℕ :=
  let s := occupied w p
  if h : s.Nonempty then s.min' h else 0

private theorem chosen_occurs {k w : ℕ} {p : Cut k} (h : ∃ i, p i ≠ 0) :
    0 < chosen w p ∧ ∃ i, block w (p i) = chosen w p := by
  obtain ⟨i, hi⟩ := h
  have hmem : block w (p i) ∈ occupied w p :=
    Finset.mem_erase.mpr ⟨fun h => hi (block_zero.mp h), Finset.mem_image_of_mem _ (by simp)⟩
  have hn : (occupied w p).Nonempty := ⟨_, hmem⟩
  have hm := Finset.mem_erase.mp ((occupied w p).min'_mem hn)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm.2
  exact ⟨by simp [chosen, hn, Nat.pos_of_ne_zero hm.1], j, by simpa [chosen, hn] using hj⟩

private def active {k : ℕ} (w b : ℕ) (p : Cut k) : Finset (Fin k) :=
  Finset.univ.filter fun i => block w (p i) = b

private theorem mem_active {k w b : ℕ} {p : Cut k} {i : Fin k} :
    i ∈ active w b p ↔ block w (p i) = b := by simp [active]

private def position {k : ℕ} (s : Finset (Fin k)) : Fin s.card ≃o s :=
  s.orderIsoOfFin rfl

private def digits {k : ℕ} (w b : ℕ) (s : Finset (Fin k)) (p : Cut k) :
    Rectangle s.card w := fun j => ⟨(p (position s j).val - blockStart w b) % (w + 1), by
      exact Nat.mod_lt _ (Nat.succ_pos _)⟩

private def replace {k w : ℕ} (b : ℕ) (s : Finset (Fin k)) (p : Cut k)
    (x : Rectangle s.card w) : Cut k :=
  fun i => if h : i ∈ s then blockStart w b + (x ((position s).symm ⟨i, h⟩)).val else p i

private theorem digit_value {k w b : ℕ} {p : Cut k} (hb : 0 < b)
    (j : Fin (active w b p).card) :
    (digits w b (active w b p) p j).val =
      p (position (active w b p) j).val - blockStart w b := by
  have h := (block_range hb).mp (mem_active.mp (position (active w b p) j).property)
  have he : b * (w + 1) = blockStart w b + w := by
    unfold blockStart
    conv_lhs => rw [show b = b - 1 + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  simp only [digits]
  exact Nat.mod_eq_of_lt (by omega)

private theorem digits_monotone {k w b : ℕ} {p : Cut k} (hb : 0 < b) (hp : Monotone p) :
    Monotone (digits w b (active w b p) p) := by
  intro j t hjt
  have h := hp (show (position (active w b p) j).val ≤ (position (active w b p) t).val
    from (position (active w b p)).monotone hjt)
  apply Fin.le_iff_val_le_val.mpr
  rw [digit_value hb, digit_value hb]
  exact Nat.sub_le_sub_right h _

private theorem replace_active_value {k w b : ℕ} {s : Finset (Fin k)} {p : Cut k}
    (x : Rectangle s.card w) (j : Fin s.card) :
    replace b s p x (position s j).val = blockStart w b + (x j).val := by
  simp [replace, (position s j).property]

private theorem replace_blocks {k w b : ℕ} {p : Cut k} (hb : 0 < b)
    (x : Rectangle (active w b p).card w) (i : Fin k) :
    block w (replace b (active w b p) p x i) = block w (p i) := by
  by_cases hi : i ∈ active w b p
  · have hx := (x ((position (active w b p)).symm ⟨i, hi⟩)).isLt
    have he : b * (w + 1) = blockStart w b + w := by
      unfold blockStart
      conv_lhs => rw [show b = b - 1 + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    rw [mem_active.mp hi, replace, dite_eq_left hi, block_range hb, he]
    omega
  · simp [replace, hi]

private theorem replace_self {k w b : ℕ} {p : Cut k} (hb : 0 < b) :
    replace b (active w b p) p (digits w b (active w b p) p) = p := by
  funext i
  by_cases hi : i ∈ active w b p
  · have h := (block_range hb).mp (mem_active.mp hi)
    rw [replace, dite_eq_left hi, digit_value hb]
    simpa using Nat.add_sub_of_le h.1
  · simp [replace, hi]

private theorem replace_digits {k w b : ℕ} {s : Finset (Fin k)} {p : Cut k}
    (x : Rectangle s.card w) : digits w b s (replace b s p x) = x := by
  funext j
  apply Fin.ext
  change (replace b s p x (position s j).val - blockStart w b) % (w + 1) = (x j).val
  rw [replace_active_value, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (x j).isLt]

private theorem replace_replace {k w b : ℕ} {s : Finset (Fin k)} {p : Cut k}
    (x y : Rectangle s.card w) : replace b s (replace b s p x) y = replace b s p y := by
  funext i
  by_cases hi : i ∈ s <;> simp [replace, hi]

private theorem replace_mono {k w b : ℕ} {p : Cut k} (hb : 0 < b) (hp : Monotone p)
    {x : Rectangle (active w b p).card w} (hx : Monotone x) :
    Monotone (replace b (active w b p) p x) := by
  intro i j hij
  have h := block_monotone w (hp hij)
  rcases h.eq_or_lt with he | hlt
  · by_cases hi : i ∈ active w b p
    · have hj := mem_active.mpr (he.symm.trans (mem_active.mp hi))
      have h' := hx ((position (active w b p)).symm.monotone (show
        (⟨i, hi⟩ : active w b p) ≤ ⟨j, hj⟩ from hij))
      simpa [replace, hi, hj] using Fin.le_iff_val_le_val.mp h'
    · have hj : j ∉ active w b p := fun hj => hi (mem_active.mpr (he.trans (mem_active.mp hj)))
      simpa [replace, hi, hj] using hp hij
  · apply (lt_of_block_lt (w := w) _).le
    rwa [replace_blocks hb, replace_blocks hb]

private theorem replace_bound {k w b L : ℕ} {p : Cut k}
    (hb : 0 < b) (hp : ∀ i, p i ≤ L) (hd : (w + 1) ∣ L)
    (x : Rectangle (active w b p).card w) (i : Fin k) :
    replace b (active w b p) p x i ≤ L := by
  by_cases hi : i ∈ active w b p
  · obtain ⟨q, rfl⟩ := hd
    have hq : 0 < q := by
      have h := (block_range hb).mp (mem_active.mp hi)
      by_contra! h'
      have hq : q = 0 := by omega
      specialize hp i
      rw [hq, Nat.mul_zero] at hp
      unfold blockStart at h
      omega
    have hL : block w ((w + 1) * q) = q := by
      apply (block_range hq).mpr
      have he : q * (w + 1) = (q - 1) * (w + 1) + (w + 1) := by
        conv_lhs => rw [show q = q - 1 + 1 by omega, Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_comm (w + 1) q]
      unfold blockStart
      omega
    have hblock := block_monotone w (hp i)
    rw [mem_active.mp hi, hL] at hblock
    have hx := (block_range hb).mp ((replace_blocks hb x i).trans (mem_active.mp hi))
    exact hx.2.trans (by rw [Nat.mul_comm (w + 1) q]; gcongr)
  · simpa [replace, hi] using hp i

private theorem replace_step {k w b : ℕ} {s : Finset (Fin k)} {p : Cut k}
    {x y : Rectangle s.card w} (h : ∀ j, x j ≤ y j) (i : Fin k) :
    replace b s p x i ≤ replace b s p y i := by
  by_cases hi : i ∈ s
  · simpa [replace, hi] using Fin.le_iff_val_le_val.mp (h ((position s).symm ⟨i, hi⟩))
  · simp [replace, hi]

private theorem replace_rank {k w b : ℕ} {s : Finset (Fin k)} {p : Cut k}
    (x y : Rectangle s.card w) :
    rank (replace b s p x) + digitRank y = rank (replace b s p y) + digitRank x := by
  have h (z : Rectangle s.card w) :
      rank (replace b s p z) = (∑ j : Fin s.card, (blockStart w b + (z j).val)) +
        ∑ i ∈ Finset.univ.filter (fun i => i ∉ s), p i := by
    unfold rank
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => i ∈ s)]
    congr 1
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      conv_lhs => arg 1; rw [← s.map_orderEmbOfFin_univ rfl]
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      exact replace_active_value z j
    · apply Finset.sum_congr rfl
      intro i hi
      simp [replace, (Finset.mem_filter.mp hi).2]
  simp only [h, Finset.sum_add_distrib, digitRank]
  ac_rfl

private abbrev LocalTilings (w k : ℕ) :=
  ∀ a, 0 < a → a ≤ k → RectangleTiling (w + 1) a w

private theorem active_card_le {k : ℕ} (s : Finset (Fin k)) : s.card ≤ k := by
  simpa using s.card_le_univ

private def selectWithin {w k : ℕ} (tiles : LocalTilings w k)
    (p : Cut k) (b : ℕ) (s : Finset (Fin k)) : Fin (w + 1) → Cut k :=
  if hs : 0 < s.card then
    fun j => replace b s p ((tiles s.card hs (active_card_le s)).select (digits w b s p) j)
  else fun _ => p

private def blockSelect {w k : ℕ} (tiles : LocalTilings w k) (p : Cut k) :
    Fin (w + 1) → Cut k :=
  selectWithin tiles p (chosen w p) (active w (chosen w p) p)

private structure BlockRibbon {w k : ℕ} (L : ℕ) (tiles : LocalTilings w k) (p : Cut k) : Prop where
  contains : ∃ j, blockSelect tiles p j = p
  lattice : ∀ j, Lattice L (blockSelect tiles p j)
  blocks : ∀ j i, block w (blockSelect tiles p j i) = block w (p i)
  reselect : ∀ j, blockSelect tiles (blockSelect tiles p j) = blockSelect tiles p
  ranks : ∀ j, rank (blockSelect tiles p j) = rank (blockSelect tiles p 0) + j.val
  steps : ∀ j t : Fin (w + 1), t.val = j.val + 1 →
    ∀ i, blockSelect tiles p j i ≤ blockSelect tiles p t i

private theorem block_ribbon {w k L : ℕ} (tiles : LocalTilings w k) {p : Cut k}
    (hp : Lattice L p) (hd : (w + 1) ∣ L) (hn : ∃ i, p i ≠ 0) :
    BlockRibbon L tiles p := by
  let b := chosen w p
  let s := active w b p
  have ⟨hb, i, hi⟩ := chosen_occurs (w := w) hn
  have hs : 0 < s.card := Finset.card_pos.mpr ⟨i, mem_active.mpr hi⟩
  let tile := tiles s.card hs (active_card_le s)
  let x := digits w b s p
  have hsel : blockSelect tiles p = fun j => replace b s p (tile.select x j) := by
    unfold blockSelect selectWithin
    exact dite_eq_left hs
  have ⟨⟨j, hj⟩, hv, hstep⟩ := tile.valid x (digits_monotone hb hp.1)
  have hblocks (j : Fin (w + 1)) (i : Fin k) :
      block w (blockSelect tiles p j i) = block w (p i) := by
    rw [hsel]
    exact replace_blocks hb (tile.select x j) i
  refine ⟨⟨j, ?_⟩, ?_, hblocks, ?_, ?_, ?_⟩
  · rw [hsel]
    exact (congrArg (replace b s p) hj).trans (replace_self hb)
  · intro j
    rw [hsel]
    exact ⟨replace_mono hb hp.1 (hv j).1, replace_bound hb hp.2 hd _⟩
  · intro j
    let q := blockSelect tiles p j
    have hc : chosen w q = b := by
      unfold chosen occupied
      rw [show block w ∘ q = block w ∘ p from funext (hblocks j)]
      rfl
    have ha : active w b q = s := by
      ext i
      change i ∈ active w b (blockSelect tiles p j) ↔ i ∈ active w b p
      simp only [mem_active, hblocks j i]
    have hq : q = replace b s p (tile.select x j) := congrFun hsel j
    have hdx : digits w b s q = tile.select x j := hq ▸ replace_digits _
    change blockSelect tiles q = _
    rw [blockSelect, hc, ha, selectWithin, dite_eq_left hs, hsel]
    funext t
    change replace b s q (tile.select (digits w b s q) t) = replace b s p (tile.select x t)
    rw [hdx, (hv j).2.1, hq, replace_replace]
  · intro j
    simp only [hsel]
    have hr := replace_rank (p := p) (b := b) (tile.select x j) (tile.select x 0)
    have hr' := (hv j).2.2
    omega
  · intro j t ht i
    simp only [hsel]
    exact replace_step (hstep j t ht) i

/-- The increasing cut tuples bounded by the available slack. -/
def Point (k L : ℕ) := {p : Cut k // Lattice L p}

private noncomputable instance (k L : ℕ) : Fintype (Point k L) :=
  Fintype.ofInjective (fun p : Point k L => fun i : Fin k =>
    (⟨p.val i, Nat.lt_succ_of_le (p.property.2 i)⟩ : Fin (L + 1))) (by
      intro x y h
      exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

/-- Ordered positive compositions with one more part than cut. -/
def Composition (k n : ℕ) :=
  {p : Fin (k + 1) → ℕ // (∀ i, 0 < p i) ∧ ∑ i, p i = n}

noncomputable instance (k n : ℕ) : Fintype (Composition k n) :=
  Fintype.ofInjective (fun p : Composition k n => fun i : Fin (k + 1) =>
    (⟨p.val i, Nat.lt_succ_of_le (by
      exact (Finset.single_le_sum (f := p.val) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans_eq p.property.2)⟩ :
      Fin (n + 1))) (by
      intro x y h
      exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

private theorem partialSum_last {k : ℕ} (f : Fin k → ℕ) :
    Fin.partialSum f (Fin.last k) = ∑ i, f i := by
  unfold Fin.partialSum
  rw [Fin.val_last, List.take_of_length_le (by simp), List.sum_ofFn]

private theorem partialSum_monotone {k : ℕ} (f : Fin k → ℕ) :
    Monotone (Fin.partialSum f) :=
  Fin.monotone_iff_le_succ.mpr (fun i => by rw [Fin.partialSum_succ]; omega)

private def slack {k n : ℕ} (p : Composition k n) : Fin (k + 1) → ℕ :=
  fun i => p.val i - 1

private theorem slack_sum {k n : ℕ} (p : Composition k n) :
    (∑ i, slack p i) + (k + 1) = n := by
  have h (i : Fin (k + 1)) : slack p i + 1 = p.val i := by
    have hi := p.property.1 i
    unfold slack
    omega
  calc
    _ = ∑ i, (slack p i + 1) := by simp [Finset.sum_add_distrib]
    _ = n := by simp only [h, p.property.2]

private def cuts {k n : ℕ} (p : Composition k n) : Cut k :=
  fun i => Fin.partialSum (slack p) i.castSucc.succ

private def endpoints {k L : ℕ} (p : Point k L) : Fin (k + 2) → ℕ :=
  Fin.cons 0 (Fin.snoc p.val L)

private theorem endpoints_mono {k L : ℕ} (p : Point k L) : Monotone (endpoints p) := by
  have hs : Monotone (Fin.snoc p.val L) := by
    intro i j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · intro _
      simpa [Fin.snoc_last] using (Fin.lastCases (motive := fun i => Fin.snoc (α := fun _ => ℕ) p.val L i ≤ L)
        (by simp) (fun j => by simpa using p.property.2 j) i)
    · refine Fin.lastCases ?_ (fun t => ?_) i
      · simp
      · intro h
        simpa using p.property.1 (Fin.castSucc_le_castSucc_iff.mp h)
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i
  · intro _
    simp [endpoints]
  · refine Fin.cases ?_ (fun b => ?_) j
    · simp
    · intro h
      simpa [endpoints] using hs (Fin.succ_le_succ_iff.mp h)

private def parts {k L : ℕ} (p : Point k L) : Fin (k + 1) → ℕ :=
  fun i => endpoints p i.succ - endpoints p i.castSucc + 1

private theorem partialSum_parts {k L : ℕ} (p : Point k L) (i : Fin (k + 2)) :
    Fin.partialSum (fun j => parts p j - 1) i = endpoints p i := by
  refine Fin.inductionOn i (by simp [endpoints]) fun j h => ?_
  rw [Fin.partialSum_succ, h]
  have hj := endpoints_mono p (Fin.castSucc_le_succ j)
  unfold parts
  omega

private def toPoint {k n : ℕ} (p : Composition k n) : Point k (n - (k + 1)) :=
  ⟨cuts p, ⟨fun _ _ h => partialSum_monotone _ (by simpa using h), fun i => by
    have h := partialSum_monotone (slack p) (Fin.le_last i.castSucc.succ)
    rw [partialSum_last] at h
    have hs := slack_sum p
    unfold cuts
    omega⟩⟩

private theorem endpoints_cuts {k n : ℕ} (p : Composition k n) (i : Fin (k + 2)) :
    endpoints (toPoint p) i = Fin.partialSum (slack p) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [endpoints]
  · refine Fin.lastCases ?_ (fun t => ?_) j
    · rw [Fin.succ_last, partialSum_last]
      have he : endpoints (toPoint p) (Fin.last (k + 1)) = n - (k + 1) := by simp [endpoints]
      rw [he]
      have hs := slack_sum p
      omega
    · simp [endpoints, toPoint, cuts]

/-- The partial sums of the positive parts minus the cut indices, with inverse
given by consecutive differences after adjoining the endpoints. -/
def compositionEquiv {k n : ℕ} (hn : k + 1 ≤ n) :
    Composition k n ≃ Point k (n - (k + 1)) where
  toFun := toPoint
  invFun p := ⟨parts p, fun i => Nat.succ_pos _, by
    have h := partialSum_parts p (Fin.last (k + 1))
    rw [partialSum_last, show endpoints p (Fin.last (k + 1)) = n - (k + 1) by simp [endpoints]] at h
    have h' (i : Fin (k + 1)) : parts p i = (parts p i - 1) + 1 := by
      unfold parts
      omega
    calc
      _ = ∑ i, ((parts p i - 1) + 1) := Finset.sum_congr rfl (fun i _ => h' i)
      _ = n := by simp [Finset.sum_add_distrib, h, Nat.sub_add_cancel hn]⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    change parts _ i = p.val i
    unfold parts
    rw [endpoints_cuts, endpoints_cuts, Fin.partialSum_succ]
    have hi := p.property.1 i
    unfold slack
    omega
  right_inv p := by
    apply Subtype.ext
    funext i
    change Fin.partialSum (fun j => parts p j - 1) i.castSucc.succ = p.val i
    rw [partialSum_parts]
    simp [endpoints]

private def rectangleEquiv (k L : ℕ) :
    Point k L ≃ {v : Fin k → Fin (L + 1) // Antitone v} where
  toFun p := ⟨fun i => ⟨p.val i.rev, Nat.lt_succ_of_le (p.property.2 i.rev)⟩,
    fun _ _ hij => Fin.le_iff_val_le_val.mpr (p.property.1 (Fin.rev_le_rev.mpr hij))⟩
  invFun v := ⟨fun i => (v.val i.rev).val, ⟨
    fun _ _ hij => Fin.le_iff_val_le_val.mp (v.property (Fin.rev_le_rev.mpr hij)),
    fun i => Nat.le_of_lt_succ (v.val i.rev).isLt⟩⟩
  left_inv p := Subtype.ext (funext fun i => by simp)
  right_inv v := Subtype.ext (funext fun i => Fin.ext (by simp))

private theorem gauss_lattice (k L : ℕ) :
    gauss (L + k) k = ∑ p : Point k L, X ^ rank p.val := by
  rw [CylindricPartition.LiUncu.gauss_rectangle]
  rw [← (rectangleEquiv k L).sum_comp (fun v : {v : Fin k → Fin (L + 1) // Antitone v} =>
    (X : ℤ[X]) ^ (∑ j, (v.val j).val))]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  exact Equiv.sum_comp Fin.revPerm p.val

private abbrev select (p : Cut 6) : Fin 7 → Cut 6 := blockSelect sevenTiling p

private def Correction (L : ℕ) (p : Cut 6) : Prop :=
  (∀ i : Fin 4, p i.castSucc.castSucc = 0) ∧ (p 4 = 0 ∨ p 5 = L ∧ p 4 ≤ 7)

private instance (L : ℕ) (p : Cut 6) : Decidable (Correction L p) := by
  unfold Correction
  infer_instance

private def correctionPoint (L j : ℕ) : Cut 6 :=
  if j ≤ L then ![0, 0, 0, 0, 0, j] else ![0, 0, 0, 0, j - L, L]

private theorem correction_at {L j : ℕ} (hmin : 7 ≤ L) (hj : j < L + 8) :
    Lattice L (correctionPoint L j) ∧ Correction L (correctionPoint L j) ∧
      rank (correctionPoint L j) = j ∧
      ∀ i, correctionPoint L j i ≤ correctionPoint L (j + 1) i := by
  have hstep : ∀ i, correctionPoint L j i ≤ correctionPoint L (j + 1) i := by
    intro i
    unfold correctionPoint
    split <;> split <;> fin_cases i <;> (simp_all; try omega)
  refine ⟨?_, ?_, ?_, hstep⟩
  · unfold correctionPoint
    split <;> rename_i h
    all_goals
      refine ⟨Fin.monotone_iff_le_succ.mpr ?_, ?_⟩
      · intro i
        fin_cases i <;> (simp_all; try omega)
      · intro i
        fin_cases i <;> (simp_all; try omega)
  · unfold correctionPoint
    split <;> rename_i h
    · refine ⟨?_, Or.inl rfl⟩
      intro i
      fin_cases i <;> rfl
    · refine ⟨?_, Or.inr ⟨rfl, ?_⟩⟩
      · intro i
        fin_cases i <;> rfl
      · change j - L ≤ 7
        omega
  · unfold correctionPoint rank
    split <;> simp [Fin.sum_univ_succ]

private theorem correction_inverse {L : ℕ} {p : Cut 6} (hp : Lattice L p)
    (hc : Correction L p) :
    rank p < L + 8 ∧ correctionPoint L (rank p) = p := by
  obtain ⟨hf, hz | ⟨ht, hz⟩⟩ := hc
  · have hr : rank p = p 5 := by
      simp [rank, Fin.sum_univ_succ, (show p 0 = 0 from hf 0), (show p 1 = 0 from hf 1),
        (show p 2 = 0 from hf 2), (show p 3 = 0 from hf 3), hz]
    have hL := hp.2 5
    refine ⟨by omega, ?_⟩
    rw [hr, correctionPoint, ite_eq_left hL]
    funext i
    fin_cases i
    · exact (hf 0).symm
    · exact (hf 1).symm
    · exact (hf 2).symm
    · exact (hf 3).symm
    · exact hz.symm
    · rfl
  · have hr : rank p = p 4 + L := by
      simp [rank, Fin.sum_univ_succ, (show p 0 = 0 from hf 0), (show p 1 = 0 from hf 1),
        (show p 2 = 0 from hf 2), (show p 3 = 0 from hf 3), ht]
    refine ⟨by omega, ?_⟩
    by_cases h : p 4 = 0
    · rw [hr, h, zero_add, correctionPoint, ite_eq_left le_rfl]
      funext i
      fin_cases i
      · exact (hf 0).symm
      · exact (hf 1).symm
      · exact (hf 2).symm
      · exact (hf 3).symm
      · exact h.symm
      · exact ht.symm
    · rw [hr, correctionPoint, ite_eq_right (by omega : ¬ p 4 + L ≤ L), Nat.add_sub_cancel]
      funext i
      fin_cases i
      · exact (hf 0).symm
      · exact (hf 1).symm
      · exact (hf 2).symm
      · exact (hf 3).symm
      · rfl
      · exact ht.symm

private theorem chosen_one {p : Cut 6} (i : Fin 6) (hi : block 6 (p i) = 1) :
    chosen 6 p = 1 := by
  have hm : 1 ∈ occupied 6 p :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_image.mpr ⟨i, by simp, hi⟩⟩
  have hn : (occupied 6 p).Nonempty := ⟨1, hm⟩
  have hle : chosen 6 p ≤ 1 := by
    simpa [chosen, hn] using (occupied 6 p).min'_le 1 hm
  have hpos := (chosen_occurs (w := 6) (p := p) ⟨i, by
    intro hz
    rw [hz, show block 6 0 = 0 by decide] at hi
    omega⟩).1
  omega

private theorem select_inactive {p : Cut 6} (i : Fin 6) (j : Fin 7)
    (hi : block 6 (p i) ≠ chosen 6 p) : select p j i = p i := by
  have h : i ∉ active 6 (chosen 6 p) p := mt mem_active.mp hi
  unfold select blockSelect selectWithin
  split <;> simp [replace, h]

private abbrev lastTwo : Finset (Fin 6) := {4, 5}

private theorem topColumn {p : Cut 6} (ha : active 6 1 p = lastTwo)
    (hc : chosen 6 p = 1) (ht : p 5 = 7) (j : Fin 7) : select p j 5 = 7 := by
  have hs : 0 < lastTwo.card := by decide
  let last : Fin lastTwo.card := Fin.last 1
  have hpos : (position lastTwo last).val = 5 := by
    apply le_antisymm (Fin.le_last _)
    let five : lastTwo := ⟨5, by decide⟩
    have h := (position lastTwo).monotone (Fin.le_last ((position lastTwo).symm five))
    rw [OrderIso.apply_symm_apply] at h
    exact h
  have hd : digits 6 1 lastTwo p last = 6 := by
    apply Fin.ext
    change (p (position lastTwo last).val - blockStart 6 1) % 7 = 6
    rw [hpos, ht]
    decide
  -- The last active digit is maximal, so Pascal selects the top one-row slice.
  change (blockSelect sevenTiling p j) 5 = 7
  rw [blockSelect, hc, ha, selectWithin, dite_eq_left hs]
  change replace 1 lastTwo p (tiling26.select (digits 6 1 lastTwo p) j) 5 = 7
  let x : Rectangle 2 6 := digits 6 1 lastTwo p
  have hx : topSlice (Fin.init x) = x := by
    funext i
    fin_cases i
    · rfl
    · exact hd.symm
  change replace 1 lastTwo p (tiling26.select x j) 5 = 7
  calc
    replace 1 lastTwo p (tiling26.select x j) 5 =
        blockStart 6 1 + ((tiling26.select x j) last).val := by
      rw [← hpos]
      exact replace_active_value (s := lastTwo) (p := p) (tiling26.select x j) last
    _ = 7 := ?_
  rw [← hx]
  change blockStart 6 1 +
    ((pascalSelect base25.select (oneRow 6).select (topSlice (Fin.init x))) j 1).val = 7
  rw [pascal_top]
  rfl

private theorem correction_closed {L : ℕ} {p : Cut 6} (hmin : 7 ≤ L)
    (hg : BlockRibbon L sevenTiling p) (hc : Correction L p) (j : Fin 7) :
    Correction L (select p j) := by
  obtain ⟨hf, hz | ⟨ht, hz⟩⟩ := hc
  · exact ⟨fun i => block_zero.mp ((hg.blocks j _).trans (block_zero.mpr (hf i))),
      Or.inl (block_zero.mp ((hg.blocks j 4).trans (block_zero.mpr hz)))⟩
  · refine ⟨fun i => block_zero.mp ((hg.blocks j _).trans (block_zero.mpr (hf i))), ?_⟩
    by_cases h0 : p 4 = 0
    · exact Or.inl (block_zero.mp ((hg.blocks j 4).trans (block_zero.mpr h0)))
    · have h4 : block 6 (p 4) = 1 :=
        (block_range (by decide : 0 < 1)).mpr (by change 1 ≤ p 4 ∧ p 4 ≤ 7; omega)
      have hchoice := chosen_one 4 h4
      have h4' : select p j 4 ≤ 7 :=
        ((block_range (by decide : 0 < 1)).mp ((hg.blocks j 4).trans h4)).2
      refine Or.inr ⟨?_, h4'⟩
      by_cases hL : L = 7
      · have ht' : p 5 = 7 := ht.trans hL
        have h5 : block 6 (p 5) = 1 := by rw [ht']; decide
        have ha : active 6 1 p = lastTwo := by
          ext i
          rw [mem_active]
          fin_cases i
          · simp [lastTwo, (show p 0 = 0 from hf 0), block]
          · simp [lastTwo, (show p 1 = 0 from hf 1), block]
          · simp [lastTwo, (show p 2 = 0 from hf 2), block]
          · simp [lastTwo, (show p 3 = 0 from hf 3), block]
          · simp [lastTwo, h4]
          · simp [lastTwo, h5]
        exact (topColumn ha hchoice ht' j).trans hL.symm
      · have hn : block 6 (p 5) ≠ chosen 6 p := by
          rw [hchoice]
          intro hb
          have hb' := ((block_range (by decide : 0 < 1)).mp hb).2
          change p 5 ≤ 7 at hb'
          omega
        exact (select_inactive 5 j hn).trans ht

private theorem residual_path {L : ℕ} {p : Cut 6} (hp : Lattice L p)
    (hmin : 7 ≤ L) (hd : 7 ∣ L) (hc : ¬ Correction L p) :
    BlockRibbon L sevenTiling p ∧ ∀ j, ¬ Correction L (select p j) := by
  have hn : ∃ i, p i ≠ 0 := by
    by_contra! h
    exact hc ⟨fun i => h _, Or.inl (h 4)⟩
  have hg := block_ribbon sevenTiling hp hd hn
  refine ⟨hg, ?_⟩
  intro j hj
  obtain ⟨k, hk⟩ := hg.contains
  obtain ⟨i, hi⟩ := hn
  have hq : ∃ i, select p j i ≠ 0 :=
    ⟨i, fun hz => hi (block_zero.mp ((hg.blocks j i).symm.trans (block_zero.mpr hz)))⟩
  have h := correction_closed hmin (block_ribbon sevenTiling (hg.lattice j) hd hq) hj k
  change Correction L (blockSelect sevenTiling (blockSelect sevenTiling p j) k) at h
  rw [hg.reselect, hk] at h
  exact hc h


private def pointStatistic (L : ℕ) (p : Cut 6) : ℕ :=
  if Correction L p then rank p * 7
  else
    let r := rank (select p 0)
    r + (rank p - r) * (L + 8)

/-- The exponent on an original ordered positive seven-part composition. -/
def statistic {n : ℕ} (p : Composition 6 n) : ℕ := pointStatistic (n - 7) (cuts p)

/-- Initial vertices of the lifted ribbons outside the correction chain. -/
def Anchor (L : ℕ) :=
  {p : Point 6 L // ¬ Correction L p.val ∧ select p.val 0 = p.val}

private noncomputable instance (L : ℕ) : Fintype (Anchor L) := by
  classical
  unfold Anchor
  infer_instance

private theorem anchor_path {L : ℕ} (hmin : 7 ≤ L) (hd : 7 ∣ L)
    (a : Anchor L) :
    BlockRibbon L sevenTiling a.val.val ∧ ∀ j, ¬ Correction L (select a.val.val j) :=
  residual_path a.val.property hmin hd a.property.1

private def partitionMap {L : ℕ} (hmin : 7 ≤ L) (hd : 7 ∣ L) :
    Fin (L + 8) ⊕ (Anchor L × Fin 7) → Point 6 L
  | .inl j => ⟨correctionPoint L j.val, (correction_at hmin j.isLt).1⟩
  | .inr (a,j) => ⟨select a.val.val j, (anchor_path hmin hd a).1.lattice j⟩

private theorem partition_injective {L : ℕ} (hmin : 7 ≤ L) (hd : 7 ∣ L) :
    Function.Injective (partitionMap hmin hd) := by
  have hc (j : Fin (L + 8)) :
      Correction L (partitionMap hmin hd (.inl j)).val :=
    (correction_at hmin j.isLt).2.1
  have hcr (j : Fin (L + 8)) :
      rank (partitionMap hmin hd (.inl j)).val = j.val :=
    (correction_at hmin j.isLt).2.2.1
  have hr (a : Anchor L) (j : Fin 7) :
      ¬ Correction L (partitionMap hmin hd (.inr (a,j))).val :=
    (anchor_path hmin hd a).2 j
  have ha (a : Anchor L) (j : Fin 7) :
      select (partitionMap hmin hd (.inr (a,j))).val 0 = a.val.val := by
    change select (select a.val.val j) 0 = a.val.val
    have hs : select (select a.val.val j) = select a.val.val :=
      (anchor_path hmin hd a).1.reselect j
    rw [hs, a.property.2]
  have hj (a : Anchor L) (j : Fin 7) :
      rank (partitionMap hmin hd (.inr (a,j))).val = rank a.val.val + j.val := by
    change rank (select a.val.val j) = _
    have hs : rank (select a.val.val j) = rank (select a.val.val 0) + j.val :=
      (anchor_path hmin hd a).1.ranks j
    rw [hs, a.property.2]
  rintro (j | ⟨a,j⟩) (j' | ⟨a',j'⟩) h
  · have e := congrArg (fun p : Point 6 L => rank p.val) h
    rw [hcr, hcr] at e
    exact congrArg Sum.inl (Fin.ext e)
  · exact (hr a' j' (h ▸ hc j)).elim
  · exact (hr a j (h.symm ▸ hc j')).elim
  · have ea := congrArg (fun p : Point 6 L => select p.val 0) h
    rw [ha, ha] at ea
    have eaa : a = a' := Subtype.ext (Subtype.ext ea)
    subst a'
    have ej := congrArg (fun p : Point 6 L => rank p.val) h
    rw [hj, hj] at ej
    exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (Nat.add_left_cancel ej)))

private theorem partition_surjective {L : ℕ} (hmin : 7 ≤ L) (hd : 7 ∣ L) :
    Function.Surjective (partitionMap hmin hd) := by
  intro p
  by_cases hc : Correction L p.val
  · obtain ⟨hj, hr⟩ := correction_inverse p.property hc
    exact ⟨.inl ⟨rank p.val, hj⟩, Subtype.ext hr⟩
  · obtain ⟨hg, hr⟩ := residual_path p.property hmin hd hc
    obtain ⟨j, hj⟩ := hg.contains
    let a : Anchor L := ⟨⟨select p.val 0, hg.lattice 0⟩, hr 0, congrFun (hg.reselect 0) 0⟩
    refine ⟨.inr (a,j), Subtype.ext ?_⟩
    change select (select p.val 0) j = p.val
    change blockSelect sevenTiling (blockSelect sevenTiling p.val 0) j = p.val
    rw [hg.reselect 0, hj]

/-- Partition into the correction chain and seven consecutive vertices for every residual anchor. -/
noncomputable def partitionEquiv {L : ℕ} (hmin : 7 ≤ L) (hd : 7 ∣ L) :
    Fin (L + 8) ⊕ (Anchor L × Fin 7) ≃ Point 6 L :=
  Equiv.ofBijective (partitionMap hmin hd)
    ⟨partition_injective hmin hd, partition_surjective hmin hd⟩

private theorem sum_partition {L : ℕ} (hmin : 7 ≤ L) (hd : 7 ∣ L)
    (f : Cut 6 → ℤ[X]) :
    ∑ p : Point 6 L, f p.val =
      (∑ j : Fin (L + 8), f (correctionPoint L j.val)) +
        ∑ a : Anchor L, ∑ j : Fin 7, f (select a.val.val j) := by
  rw [← (partitionEquiv hmin hd).sum_comp (fun p : Point 6 L => f p.val)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

private theorem correction_weights {L : ℕ} (hmin : 7 ≤ L) (j : Fin (L + 8)) :
    rank (correctionPoint L j.val) = j.val ∧
      pointStatistic L (correctionPoint L j.val) = j.val * 7 := by
  obtain ⟨_, hc, hr, _⟩ := correction_at hmin j.isLt
  exact ⟨hr, by simp [pointStatistic, hc, hr]⟩

private theorem residual_weights {L : ℕ} (hmin : 7 ≤ L) (hd : 7 ∣ L)
    (a : Anchor L) (j : Fin 7) :
    rank (select a.val.val j) = rank a.val.val + j.val ∧
      pointStatistic L (select a.val.val j) = rank a.val.val + j.val * (L + 8) := by
  have h := (anchor_path hmin hd a).1
  have hr : rank (select a.val.val j) = rank (select a.val.val 0) + j.val := h.ranks j
  have hs : select (select a.val.val j) = select a.val.val := h.reselect j
  rw [a.property.2] at hr
  refine ⟨hr, ?_⟩
  simp only [pointStatistic, ite_eq_right ((anchor_path hmin hd a).2 j),
    hs, a.property.2, hr, Nat.add_sub_cancel_left]

private theorem chainSeries (C : ℕ) :
    series 7 1 * series C 7 = series C 1 * series 7 C := by
  have hX : (X : ℤ[X]) ≠ 1 := by simpa only [C_1] using X_ne_C (1 : ℤ)
  apply mul_right_cancel₀ (sub_ne_zero.mpr hX)
  calc
    _ = series C 7 * (series 7 1 * (X ^ 1 - 1)) := by rw [pow_one]; ac_rfl
    _ = X ^ (C * 7) - 1 := by rw [series_mul_step, Nat.mul_one, series_mul_step]
    _ = series 7 C * (series C 1 * (X ^ 1 - 1)) := by
      rw [series_mul_step, Nat.mul_one, series_mul_step, Nat.mul_comm C]
    _ = _ := by rw [pow_one]; ac_rfl

private theorem partition_identity {L : ℕ} (hmin : 7 ≤ L) (hd : 7 ∣ L) :
    series 7 1 * (∑ p : Point 6 L, X ^ pointStatistic L p.val) =
      (∑ p : Point 6 L, X ^ rank p.val) * series 7 (L + 8) := by
  have stretch (r w d : ℕ) :
      (∑ j : Fin r, (X : ℤ[X]) ^ (w + j.val * d)) = X ^ w * series r d := by
    simp only [series, Finset.mul_sum, pow_add]
  have oldWeights :
      (∑ p : Point 6 L, (X : ℤ[X]) ^ rank p.val) =
        series (L + 8) 1 + ∑ a : Anchor L, X ^ rank a.val.val * series 7 1 := by
    rw [sum_partition hmin hd (fun p => X ^ rank p)]
    apply congrArg₂ (· + ·)
    · unfold series
      apply Finset.sum_congr rfl
      intro j _
      rw [(correction_weights hmin j).1, Nat.mul_one]
    · apply Finset.sum_congr rfl
      intro a _
      rw [← stretch]
      apply Finset.sum_congr rfl
      intro j _
      rw [(residual_weights hmin hd a j).1, Nat.mul_one]
  have newWeights :
      (∑ p : Point 6 L, (X : ℤ[X]) ^ pointStatistic L p.val) =
        series (L + 8) 7 + ∑ a : Anchor L, X ^ rank a.val.val * series 7 (L + 8) := by
    rw [sum_partition hmin hd (fun p => X ^ pointStatistic L p)]
    apply congrArg₂ (· + ·)
    · unfold series
      apply Finset.sum_congr rfl
      intro j _
      rw [(correction_weights hmin j).2]
    · apply Finset.sum_congr rfl
      intro a _
      rw [← stretch]
      apply Finset.sum_congr rfl
      intro j _
      rw [(residual_weights hmin hd a j).2]
  have hres :
      series 7 1 * (∑ a : Anchor L, X ^ rank a.val.val * series 7 (L + 8)) =
        (∑ a : Anchor L, X ^ rank a.val.val * series 7 1) * series 7 (L + 8) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ac_rfl
  rw [oldWeights, newWeights, mul_add, add_mul, chainSeries, hres]


/-- Generating polynomial of the seven-part statistic. -/
noncomputable def compositionPolynomial (n : ℕ) : ℤ[X] :=
  ∑ p : Composition 6 n, X ^ statistic p

/-- Prellberg's Problem 2 for ordered positive seven-part compositions of every total
at least fourteen divisible by seven. The denominator is the nonzero polynomial
`series 7 1 = 1 + X + X^2 + X^3 + X^4 + X^5 + X^6`. -/
theorem composition_identity (n : ℕ) (hn : 14 ≤ n) (hdiv : 7 ∣ n) :
    (series 7 1 * compositionPolynomial n = gauss (n - 1) 6 * series 7 (n + 1)) ∧
      series 7 1 ≠ 0 := by
  have hmin : 7 ≤ n - 7 := by omega
  have hd : 7 ∣ n - 7 := Nat.dvd_sub hdiv (dvd_refl 7)
  have hindex : n - 7 + 6 = n - 1 := by omega
  have hstep : n - 7 + 8 = n + 1 := by omega
  refine ⟨?_, ?_⟩
  · have h := partition_identity hmin hd
    rw [← gauss_lattice, hindex, hstep] at h
    rw [← (compositionEquiv (k := 6) (by omega : 7 ≤ n)).sum_comp
      (fun p : Point 6 (n - 7) => (X : ℤ[X]) ^ pointStatistic (n - 7) p.val)] at h
    exact h
  · intro h
    have he := congrArg (fun p : ℤ[X] => p.eval 1) h
    simp [series, eval_finsetSum] at he

end D5.S3.Combinatorics.Compositions.PrellbergSevenPart
