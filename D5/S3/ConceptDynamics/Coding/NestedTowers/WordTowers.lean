/- GID: D5/S3/ConceptDynamics/Coding/NestedTowers/WordTowers
   generality: I
   mirror-B: D5/B/S3/ConceptDynamics/Coding/NestedTowers/WordTowers
   mirror-E: none(waiver:no external mirror)
   anchors: []
   utility: none
   digest: AND towers of 64-bit words with 2 x 2 x 2 octants: corner bit 63, 56 L + 8 free bits. -/

import D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts
import Batteries.Data.BitVec.Lemmas
import Mathlib.Data.Fin.VecNotation

/-!
# The tower of 64-bit words

A 64-bit word codes a `4 × 4 × 4` tile of voxels by bit `x + 4 y + 16 z`. Its eight `2 × 2 × 2`
octants give eight rows of eight voxels, and the octant of the top corner holds the window bits
`42, 43, 46, 47, 58, 59, 62, 63`. A word tower reads the occupancy of the octants of one layer into
the window of the next.

* `word_towers`: words and tiles correspond bijectively, word towers are exactly the towers of the
  universal readout AND with eight rows, bit 63 of a layer records whether the word two layers
  below is all ones, the two towers whose 56 bits outside the window are all ones are the constants
  `0xFFFFFFFFFFFFFFFF` and `0x7FFFFFFFFFFFFFFF`, `L` consecutive layers carry exactly `56 L + 8`
  free bits, and `2^{56 n} + 1` word towers have period `n`.
-/

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Coding.NestedTowers.WordTowers

open Set
open D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
open D5.S3.ConceptDynamics.Coding.NestedTowers.LayerStacks
open D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts

-- The trace identities cited in `EdgeShift` come with a library that makes classical decidability a
-- global instance. This module uses the computing instances.
attribute [local instance 1] Classical.decEq Classical.propDecidable

/-- Bit offsets of the eight voxels of the lowest `2 × 2 × 2` block of a `4 × 4 × 4` tile coded in
64 bits by `x + 4 y + 16 z`. -/
def octOffset : Fin 8 → ℕ := ![0, 1, 4, 5, 16, 17, 20, 21]

/-- The mask of octant `j`. -/
def octMask (j : Fin 8) : BitVec 64 := 0x330033#64 <<< (2 * octOffset j)

/-- The two-sided tower of 64-bit words: bit `42 + octOffset j` of the word at layer `k + 1`
says whether octant `j` of the word at layer `k` is completely occupied. -/
def IsWordTower (w : ℤ → BitVec 64) : Prop :=
  ∀ (k : ℤ) (j : Fin 8),
    (w (k + 1)).getLsbD (42 + octOffset j) = decide (w k &&& octMask j = octMask j)

/-- The bit that codes voxel `v` of octant `j`. -/
def cellBit (j v : Fin 8) : ℕ := 2 * octOffset j + octOffset v

private theorem cellBit_lt : ∀ j v : Fin 8, cellBit j v < 64 := by decide

private theorem exists_cellBit : ∀ n : Fin 64, ∃ j v : Fin 8, cellBit j v = n := by decide

private theorem cellBit_inj :
    ∀ j v j' v' : Fin 8, cellBit j v = cellBit j' v' → j = j' ∧ v = v' := by
  decide

private theorem octMask_bit : ∀ (j : Fin 8) (n : Fin 64),
    (octMask j).getLsbD n = decide (∃ v, cellBit j v = n) := by decide

private theorem mask_iff (x : BitVec 64) (j : Fin 8) :
    x &&& octMask j = octMask j ↔ ∀ v, x.getLsbD (cellBit j v) = true := by
  constructor
  · intro h v
    have h1 := congrArg (fun y : BitVec 64 => y.getLsbD (cellBit j v)) h
    have h2 : (octMask j).getLsbD (cellBit j v) = true := by
      rw [octMask_bit j ⟨_, cellBit_lt j v⟩]
      exact decide_eq_true ⟨v, rfl⟩
    simpa [h2] using h1
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro n hn
    rw [BitVec.getLsbD_and, octMask_bit j ⟨n, hn⟩]
    by_cases hv : ∃ v, cellBit j v = n
    · obtain ⟨v, rfl⟩ := hv
      simp [h v]
    · simp [hv]

/-- The tile coded by a 64-bit word: row `j` lists the eight voxels of octant `j`. -/
def wordTile (x : BitVec 64) : Fin 8 → Fin 8 → Bool := fun j v => x.getLsbD (cellBit j v)

/-- Tiles and 64-bit words correspond bijectively. -/
private theorem wordTile_bijective : Function.Bijective wordTile := by
  constructor
  · intro x x' h
    apply BitVec.eq_of_getLsbD_eq
    intro n hn
    obtain ⟨j, v, hjv⟩ := exists_cellBit ⟨n, hn⟩
    have := congrFun (congrFun h j) v
    simp only [wordTile, hjv] at this
    exact this
  · intro t
    choose J V hJV using exists_cellBit
    refine ⟨BitVec.ofFnLE fun n => t (J n) (V n), ?_⟩
    funext j v
    have h1 := cellBit_inj _ _ _ _ (hJV ⟨cellBit j v, cellBit_lt j v⟩)
    simp only [wordTile]
    rw [BitVec.getLsbD_eq_getElem (cellBit_lt j v), BitVec.getElem_ofFnLE]
    rw [h1.1, h1.2]

/-- **Word towers are AND towers.** A sequence of 64-bit words is a word tower exactly when the
coded tiles form a tower of the universal readout with eight rows and distinguished index `7`. -/
private theorem isWordTower_iff (w : ℤ → BitVec 64) :
    IsWordTower w ↔ IsTower (7 : Fin 8) (allEq true) fun k => wordTile (w k) := by
  refine forall_congr' fun k => forall_congr' fun j => ?_
  have h : decide (w k &&& octMask j = octMask j) = allEq true (wordTile (w k) j) := by
    have h1 : w k &&& octMask j = octMask j ↔ ∀ v, wordTile (w k) j v = true := mask_iff _ _
    by_cases h2 : ∀ v, wordTile (w k) j v = true <;> simp [allEq, h1, h2]
  rw [h]
  rfl

/-- The tile of an occupied word is full. -/
private theorem tileFull_wordTile (x : BitVec 64) :
    TileFull true (wordTile x) ↔ x = 0xFFFFFFFFFFFFFFFF#64 := by
  constructor
  · intro h
    apply wordTile_bijective.1
    funext j v
    rw [h j v]
    revert j v
    decide
  · rintro rfl
    unfold TileFull
    decide

/-- **The corner bit.** Bit 63 of a layer says whether the word two layers below is completely
occupied. -/
private theorem getLsbD_63_eq {w : ℤ → BitVec 64} (hw : IsWordTower w) (k : ℤ) :
    (w k).getLsbD 63 = decide (w (k - 2) = 0xFFFFFFFFFFFFFFFF#64) := by
  have h := (fibre_allEq true (7 : Fin 8)).2.2.1 _ ((isWordTower_iff w).1 hw) k
  rw [tileFull_wordTile] at h
  have h1 : wordTile (w k) 7 7 = (w k).getLsbD 63 := rfl
  rw [← h1, Bool.eq_iff_iff, h, decide_eq_true_iff]

/-- **The two towers over the full bodies.** The mask `0x33FF33FFFFFFFFFF` selects the 56 bits
outside the window. Exactly two towers have all these bits equal to one in every layer, the two
constant ones below. -/
private theorem word_towers_full_body :
    {w | IsWordTower w ∧ ∀ k, w k &&& 0x33FF33FFFFFFFFFF#64 = 0x33FF33FFFFFFFFFF#64} =
      {(fun _ => 0xFFFFFFFFFFFFFFFF#64 : ℤ → BitVec 64), fun _ => 0x7FFFFFFFFFFFFFFF#64} := by
  classical
  have hbits : ∀ n : Fin 64, (0x33FF33FFFFFFFFFF#64).getLsbD n =
      decide (∃ j v : Fin 8, j ≠ 7 ∧ cellBit j v = n) := by decide
  have hbody : ∀ x : BitVec 64, x &&& 0x33FF33FFFFFFFFFF#64 = 0x33FF33FFFFFFFFFF#64 →
      body (7 : Fin 8) (wordTile x) = fun _ _ => true := by
    intro x h
    funext j v
    have h1 := congrArg (fun y : BitVec 64 => y.getLsbD (cellBit j v)) h
    have h2 : (0x33FF33FFFFFFFFFF#64).getLsbD (cellBit j v) = true := by
      rw [hbits ⟨_, cellBit_lt j v⟩]
      exact decide_eq_true ⟨j, v, j.2, rfl⟩
    simpa [h2, body, wordTile] using h1
  have hfib := (((fibre_allEq true (7 : Fin 8)).1 fun _ _ _ => true).1).2 ⟨0, fun _ _ _ _ => rfl⟩
  have hinj : Function.Injective fun (w : ℤ → BitVec 64) k => wordTile (w k) := fun w w' h =>
    funext fun k => wordTile_bijective.1 (congrFun h k)
  have hmaps : ∀ w ∈ {w | IsWordTower w ∧
      ∀ k, w k &&& 0x33FF33FFFFFFFFFF#64 = 0x33FF33FFFFFFFFFF#64},
      (fun k => wordTile (w k)) ∈ bodyFibre (7 : Fin 8) (allEq true) fun _ _ _ => true :=
    fun w hw => ⟨(isWordTower_iff w).1 hw.1, fun k => hbody _ (hw.2 k)⟩
  have hfin : (bodyFibre (7 : Fin 8) (allEq true) fun _ _ _ => true).Finite :=
    finite_of_ncard_ne_zero (by rw [hfib]; norm_num)
  have h₁ : IsWordTower fun _ => 0xFFFFFFFFFFFFFFFF#64 := by
    intro _
    change ∀ j, (0xFFFFFFFFFFFFFFFF#64).getLsbD (42 + octOffset j) =
      decide (0xFFFFFFFFFFFFFFFF#64 &&& octMask j = octMask j)
    decide
  have h₂ : IsWordTower fun _ => 0x7FFFFFFFFFFFFFFF#64 := by
    intro _
    change ∀ j, (0x7FFFFFFFFFFFFFFF#64).getLsbD (42 + octOffset j) =
      decide (0x7FFFFFFFFFFFFFFF#64 &&& octMask j = octMask j)
    decide
  symm
  refine eq_of_subset_of_ncard_le ?_ ?_ (Finite.of_injOn hmaps hinj.injOn hfin)
  · rintro w (rfl | rfl)
    · exact ⟨h₁, fun _ => (by decide :
        0xFFFFFFFFFFFFFFFF#64 &&& 0x33FF33FFFFFFFFFF#64 = 0x33FF33FFFFFFFFFF#64)⟩
    · exact ⟨h₂, fun _ => (by decide :
        0x7FFFFFFFFFFFFFFF#64 &&& 0x33FF33FFFFFFFFFF#64 = 0x33FF33FFFFFFFFFF#64)⟩
  · rw [ncard_pair fun h => absurd (congrFun h 0) (by decide), ← hfib]
    exact ncard_le_ncard_of_injOn _ hmaps hinj.injOn hfin

/-- **Free bits.** `L ≥ 1` consecutive layers of 64-bit words carry exactly `56 L + 8` free bits. -/
private theorem ncard_word_stacks {L : ℕ} (hL : 1 ≤ L) :
    {v : Fin L → BitVec 64 |
      ∃ w, IsWordTower w ∧ ∃ k : ℤ, ∀ i : Fin L, v i = w (k + (i : ℕ))}.ncard =
      2 ^ (56 * L + 8) := by
  have h1 := (periodic_towers_allEq true (7 : Fin 8)).2.2.1 L hL
  have h2 : (fun (v : Fin L → BitVec 64) i => wordTile (v i)) ''
      {v | ∃ w, IsWordTower w ∧ ∃ k : ℤ, ∀ i : Fin L, v i = w (k + (i : ℕ))} =
      layerStacks 7 (allEq true) L := by
    apply Subset.antisymm
    · rintro _ ⟨v, ⟨w, hw, k, hv⟩, rfl⟩
      exact ⟨_, (isWordTower_iff w).1 hw, k, fun i => congrArg wordTile (hv i)⟩
    · rintro t ⟨u, hu, k, ht⟩
      choose f hf using wordTile_bijective.2
      refine ⟨fun i => f (t i), ⟨fun k => f (u k),
        (isWordTower_iff _).2 (by simpa only [hf] using hu), k,
        fun i => congrArg f (ht i)⟩, funext fun i => hf (t i)⟩
  rw [← h2, ncard_image_of_injective _ fun v v' h => funext fun i =>
    wordTile_bijective.1 (congrFun h i)] at h1
  rw [h1]
  simp only [Fintype.card_fin]
  rw [← pow_mul, ← pow_add]
  congr 1
  ring

/-- For every `n ≥ 1` exactly `2^{56 n} + 1` towers of 64-bit words have period `n`. -/
private theorem encard_periodic_word_towers {n : ℕ} (hn : 1 ≤ n) :
    {w : ℤ → BitVec 64 | IsWordTower w ∧ ∀ k, w (k + n) = w k}.encard = (2 ^ (56 * n) + 1 : ℕ) := by
  have h1 := (periodic_towers_allEq true (7 : Fin 8)).1 n hn
  have h2 : (fun (w : ℤ → BitVec 64) k => wordTile (w k)) ''
      {w | IsWordTower w ∧ ∀ k, w (k + n) = w k} =
      {w | IsTower 7 (allEq true) w ∧ ∀ k, w (k + n) = w k} := by
    apply Subset.antisymm
    · rintro _ ⟨w, ⟨hw, hn⟩, rfl⟩
      exact ⟨(isWordTower_iff w).1 hw, fun k => congrArg wordTile (hn k)⟩
    · rintro u ⟨hu, hn⟩
      choose f hf using wordTile_bijective.2
      have hu' : (fun k => wordTile (f (u k))) = u := funext fun k => hf (u k)
      exact ⟨fun k => f (u k), ⟨(isWordTower_iff _).2 (by simpa only [hf] using hu),
        fun k => congrArg f (hn k)⟩, hu'⟩
  have hinj : Function.Injective fun (w : ℤ → BitVec 64) k => wordTile (w k) := fun w w' h =>
    funext fun k => wordTile_bijective.1 (congrFun h k)
  rw [← h2, hinj.encard_image] at h1
  rw [h1, Fintype.card_fin, ← pow_mul]

/-- **The tower of 64-bit words.** Words and tiles with eight rows of eight voxels correspond
bijectively. A sequence of words is a word tower exactly when the coded tiles form a tower of the
universal readout with distinguished index `7`. Bit 63 of a layer says whether the word two layers
below is all ones. Exactly two word towers have all 56 bits outside the window equal to one in
every layer, the constants `0xFFFFFFFFFFFFFFFF` and `0x7FFFFFFFFFFFFFFF`. For `L ≥ 1` the stacks of
`L` consecutive layers number `2^{56 L + 8}`, and for `n ≥ 1` exactly `2^{56 n} + 1` word towers
have period `n`. -/
theorem word_towers :
    Function.Bijective wordTile ∧
    (∀ w : ℤ → BitVec 64,
      IsWordTower w ↔ IsTower (7 : Fin 8) (allEq true) fun k => wordTile (w k)) ∧
    (∀ w : ℤ → BitVec 64, IsWordTower w → ∀ k : ℤ,
      (w k).getLsbD 63 = decide (w (k - 2) = 0xFFFFFFFFFFFFFFFF#64)) ∧
    {w | IsWordTower w ∧ ∀ k, w k &&& 0x33FF33FFFFFFFFFF#64 = 0x33FF33FFFFFFFFFF#64} =
      {(fun _ => 0xFFFFFFFFFFFFFFFF#64 : ℤ → BitVec 64), fun _ => 0x7FFFFFFFFFFFFFFF#64} ∧
    (∀ L : ℕ, 1 ≤ L → {v : Fin L → BitVec 64 |
      ∃ w, IsWordTower w ∧ ∃ k : ℤ, ∀ i : Fin L, v i = w (k + (i : ℕ))}.ncard = 2 ^ (56 * L + 8)) ∧
    ∀ n : ℕ, 1 ≤ n →
      {w : ℤ → BitVec 64 | IsWordTower w ∧ ∀ k, w (k + n) = w k}.encard = (2 ^ (56 * n) + 1 : ℕ) :=
  ⟨wordTile_bijective, isWordTower_iff, fun _ hw k => getLsbD_63_eq hw k, word_towers_full_body,
    fun _ hL => ncard_word_stacks hL, fun _ hn => encard_periodic_word_towers hn⟩

end D5.S3.ConceptDynamics.Coding.NestedTowers.WordTowers
