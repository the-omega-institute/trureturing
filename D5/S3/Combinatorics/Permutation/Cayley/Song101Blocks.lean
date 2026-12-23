/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song101Blocks
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song101Blocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Graded minimum-block deletion for bounded blocks and the resulting 1111 recurrence. -/

module

public import D5.S3.Combinatorics.Permutation.Cayley.Song1011111
public import D5.S3.Combinatorics.Permutation.Cayley.Song1015
import Mathlib.Data.Set.PowersetCard

namespace D5.S3.Combinatorics.Permutation.Cayley.Song101Blocks

open MaximumAvoidanceRefutation Song1011111 Finset
open Song1015 (assemble assemble_min assemble_kept keptPos keptPos_not_mem exists_keptPos
  minimumPositions minimumPositions_assemble mem_minimumPositions readKept assemble_readKept readKept_assemble
  assemble_surj_iff)

set_option autoImplicit false

@[expose] public def blockPositions {n k : ℕ} (w : Fin n → Fin k) (a : Fin k) : Finset (Fin n) :=
  univ.filter (fun i => w i = a)

@[simp] private theorem mem_blockPositions {n k : ℕ} {w : Fin n → Fin k} {a : Fin k}
    {i : Fin n} : i ∈ blockPositions w a ↔ w i = a := by
  simp [blockPositions]

/-- Surjective words whose blocks have at most `b` positions. -/
public abbrev BoundedWord (b n k : ℕ) :=
  {w : RankedWord n k // ∀ a, (blockPositions w.val a).card ≤ b}

private theorem blockPositions_assemble_succ {p s k : ℕ}
    (mask : Set.powersetCard (Fin (p+s)) s) (v : Fin p → Fin k) (a : Fin k) :
    blockPositions (assemble mask v) a.succ =
      (blockPositions v a).map (keptPos mask).toEmbedding := by
  ext i
  simp only [mem_blockPositions, mem_map]
  by_cases hi : i ∈ mask.val
  · rw [assemble_min mask v hi]
    refine iff_of_false (Fin.succ_ne_zero a).symm ?_
    rintro ⟨j, _, rfl⟩
    exact keptPos_not_mem mask j hi
  · obtain ⟨j, rfl⟩ := exists_keptPos mask hi
    rw [assemble_kept]
    constructor
    · intro h
      exact ⟨j, Fin.succ_injective _ h, rfl⟩
    · rintro ⟨i, hi, he⟩
      have h := (keptPos mask).injective he
      subst i
      exact congrArg Fin.succ hi

private theorem assemble_bounded_iff {b p s k : ℕ}
    (mask : Set.powersetCard (Fin (p+s)) s) (v : Fin p → Fin k) :
    (∀ a, (blockPositions (assemble mask v) a).card ≤ b) ↔
      s ≤ b ∧ ∀ a, (blockPositions v a).card ≤ b := by
  have hzero : (blockPositions (assemble mask v) 0).card = s :=
    (congrArg Finset.card (minimumPositions_assemble mask v)).trans mask.prop
  have hsucc (a : Fin k) :
      (blockPositions (assemble mask v) a.succ).card = (blockPositions v a).card := by
    rw [blockPositions_assemble_succ, card_map]
  constructor
  · intro h
    exact ⟨hzero ▸ h 0, fun a => hsucc a ▸ h a.succ⟩
  · rintro ⟨hs, h⟩ a
    refine Fin.cases (hzero.symm ▸ hs) (fun c => ?_) a
    exact hsucc c |>.symm ▸ h c

public abbrev MinimumFiber (b n k s : ℕ) :=
  {w : BoundedWord b n (k+1) // (minimumPositions w.val.val).card = s}

/-- Removing the minimum block leaves a bounded word and the set of deleted positions. -/
public noncomputable def removeMinimum {b n p s k : ℕ} (hs : 0 < s) (hb : s ≤ b)
    (hlen : p+s = n) :
    MinimumFiber b n k s ≃ Set.powersetCard (Fin n) s × BoundedWord b p k := by
  subst n
  let join (x : Set.powersetCard (Fin (p+s)) s × BoundedWord b p k) :
      MinimumFiber b (p+s) k s := by
    let w := assemble x.1 x.2.val.val
    refine ⟨⟨⟨w, (assemble_surj_iff hs _ _).2 x.2.val.prop⟩,
      (assemble_bounded_iff _ _).2 ⟨hb, x.2.prop⟩⟩, ?_⟩
    exact (congrArg Finset.card (minimumPositions_assemble _ _)).trans x.1.prop
  have join_injective : Function.Injective join := by
    rintro ⟨S, v⟩ ⟨T, u⟩ he
    have hw : assemble S v.val.val = assemble T u.val.val :=
      congrArg (fun w : MinimumFiber b (p+s) k s => w.val.val.val) he
    have hS : S = T := Subtype.ext
      ((minimumPositions_assemble S _).symm.trans
        ((congrArg minimumPositions hw).trans (minimumPositions_assemble T _)))
    subst T
    have huv : v.val.val = u.val.val := by
      rw [← readKept_assemble S v.val.val, ← readKept_assemble S u.val.val]
      congr
    exact Prod.ext rfl (Subtype.ext (Subtype.ext huv))
  let split (x : MinimumFiber b (p+s) k s) :
      Set.powersetCard (Fin (p+s)) s × BoundedWord b p k := by
    let w := x.val.val.val
    let mask : Set.powersetCard (Fin (p+s)) s := ⟨minimumPositions w, x.prop⟩
    let v := readKept mask w rfl
    have hw : assemble mask v = w := assemble_readKept mask w rfl
    have hsurj : Function.Surjective w := x.val.val.prop
    have hblocks : ∀ a, (blockPositions w a).card ≤ b := x.val.prop
    have hv := (assemble_surj_iff hs mask v).1 (hw.symm ▸ hsurj)
    have hbound := ((assemble_bounded_iff mask v).1 (hw.symm ▸ hblocks)).2
    exact ⟨mask, ⟨⟨v, hv⟩, hbound⟩⟩
  have join_split : Function.LeftInverse join split := by
    intro x
    exact Subtype.ext (Subtype.ext (Subtype.ext (assemble_readKept _ _ rfl)))
  exact
    { toFun := split
      invFun := join
      left_inv := join_split
      right_inv := fun x => join_injective (join_split (join x)) }

private theorem minimum_card_pos {b n k : ℕ} (w : BoundedWord b n (k+1)) :
    0 < (minimumPositions w.val.val).card := by
  obtain ⟨i, hi⟩ := w.val.prop 0
  exact card_pos.mpr ⟨i, (mem_minimumPositions _ _).2 hi⟩

private def minimumIndex {b n k : ℕ} (w : BoundedWord b n (k+1)) : Fin (min n b) :=
  ⟨(minimumPositions w.val.val).card - 1, by
    have hpos := minimum_card_pos w
    have hb := w.prop 0
    change (minimumPositions w.val.val).card ≤ b at hb
    have hn : (minimumPositions w.val.val).card ≤ n := by
      simpa using card_le_univ (minimumPositions w.val.val)
    omega⟩

private theorem minimumIndex_iff {b n k : ℕ} (w : BoundedWord b n (k+1))
    (s : Fin (min n b)) :
    minimumIndex w = s ↔ (minimumPositions w.val.val).card = s.val+1 := by
  rw [Fin.ext_iff]
  change (minimumPositions w.val.val).card - 1 = s.val ↔ _
  have h := minimum_card_pos w
  omega

/-- At each positive alphabet size, choose the minimum block and count the remaining blocks. -/
public theorem card_boundedWord_succ (b n k : ℕ) :
    Nat.card (BoundedWord b n (k+1)) =
      ∑ s : Fin (min n b), n.choose (s.val+1) * Nat.card (BoundedWord b (n-(s.val+1)) k) := by
  classical
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (@minimumIndex b n k))]
  rw [Nat.card_sigma]
  apply sum_congr rfl
  intro s _
  have hs : s.val < min n b := s.isLt
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun w => minimumIndex_iff w s)),
    Nat.card_congr (removeMinimum (p := n-(s.val+1)) (by omega) (by omega) (by omega)),
    Nat.card_prod, Set.powersetCard.card, Nat.card_fin]

/-- Bounded blocks with bound three are exactly the native `1111` avoiders. -/
theorem card_boundedWord_three (n k : ℕ) :
    Nat.card (BoundedWord 3 n k) = rankAvoiderCount n k pattern1111 := by
  classical
  rw [rankAvoiderCount, ← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  refine
    { toFun := fun w => ⟨w.val.val, mem_filter.mpr ⟨mem_univ _, w.val.prop,
        (avoids_1111_iff_block_card_le_three _).2 w.prop⟩⟩
      invFun := fun w => ⟨⟨w.val, (mem_filter.mp w.prop).2.1⟩,
        (avoids_1111_iff_block_card_le_three _).1 (mem_filter.mp w.prop).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Graded recurrence for `1111` at every length, including the empty word. -/
public theorem rankAvoiderCount_1111_succ (n k : ℕ) :
    rankAvoiderCount n (k+1) pattern1111 =
      ∑ s : Fin (min n 3), n.choose (s.val+1) *
        rankAvoiderCount (n-(s.val+1)) k pattern1111 := by
  simpa only [card_boundedWord_three] using card_boundedWord_succ 3 n k

/-- The empty word is the only `1111` avoider of exact maximum zero. -/
public theorem rankAvoiderCount_1111_zero (n : ℕ) :
    rankAvoiderCount n 0 pattern1111 = if n = 0 then 1 else 0 := by
  rw [← card_boundedWord_three]
  cases n with
  | zero =>
    let w : BoundedWord 3 0 0 := ⟨⟨Fin.elim0, (fun a => a.elim0)⟩, (fun a => a.elim0)⟩
    let : Unique (BoundedWord 3 0 0) :=
      ⟨⟨w⟩, fun v => Subtype.ext (Subtype.ext (funext fun a => a.elim0))⟩
    simp
  | succ n =>
    let : IsEmpty (BoundedWord 3 (n+1) 0) := ⟨fun w => (w.val.val 0).elim0⟩
    simp

end D5.S3.Combinatorics.Permutation.Cayley.Song101Blocks
