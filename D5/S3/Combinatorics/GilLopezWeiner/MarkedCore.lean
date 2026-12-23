/- GID: D5/S3/Combinatorics/GilLopezWeiner/MarkedCore
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Marked decorations of separated 1324-avoiders. -/

import D5.S3.Combinatorics.GilLopezWeiner.PermutationCounts
import D5.S3.Combinatorics.GilLopezWeiner.PrimitiveFactorization

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset PowerSeries

namespace GilLopezWeiner

def framePrefix (p : Frame) : List ℕ :=
  p.left ++ p.lo :: (p.middle ++ [p.hi])

theorem frame_word (p : Frame) : p.word = framePrefix p ++ p.suffix := by
  simp [Frame.word, framePrefix, List.append_assoc]

def blockValues (b : MarkedSuffix.Block) : List ℕ := b.map Prod.snd

/-- Recover the underlying suffix from its blocks, retaining empty primitive slots. -/
theorem oldSuffix_eq (bs : List MarkedSuffix.Block) :
    MarkedSuffix.oldSuffix bs = (bs.map blockValues).flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [MarkedSuffix.oldSuffix, blockValues] at ih ⊢
    rw [ih]

/-- A positive-distance word, with the original absolute-valued factors and an
insertion word attached to each old suffix entry, plus a final insertion word. -/
structure Decoration (a n : ℕ) (w : List ℕ) where
  factors : List Frame
  blocks : List MarkedSuffix.Block
  trail : List ℕ
  validFactors : Frame.Factors a n factors
  nonempty : factors ≠ []
  blockAlignment : blocks.map blockValues = Frame.suffixBlocks factors
  validBlocks : ∀ b ∈ blocks, MarkedSuffix.Valid a b
  validTrail : ∀ x ∈ trail, x < a
  rendered : w = framePrefix (Frame.compose factors) ++ (MarkedSuffix.word blocks ++ trail)

def allMarked (bs : List MarkedSuffix.Block) : Prop :=
  ∀ b ∈ bs, MarkedSuffix.marked b = true

/-- The core records exactly the objects with every primitive slot marked. -/
noncomputable def coreWords (a j n : ℕ) : Finset (List ℕ) := by
  classical
  exact (separatedWords a j n).filter fun w =>
    ∃ d : Decoration a n w, d.factors.length = j ∧ allMarked d.blocks

noncomputable def HCount (a j n : ℕ) : ℕ :=
  if j = 0 then TCount a 0 n else (coreWords a j n).card

noncomputable def H (a j : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (HCount a j n : ℤ))

private theorem suffixBlocks_length (ps : List Frame) :
    (Frame.suffixBlocks ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [Frame.suffixBlocks, ih]

theorem Decoration.numBlocks {a n w} (d : Decoration a n w) :
    d.blocks.length = d.factors.length := by
  simpa [suffixBlocks_length] using congrArg List.length d.blockAlignment

private def low (cut : ℕ) (x : ℕ) : Bool := decide (x < cut)

private theorem marked_has_low {cut : ℕ} {b : MarkedSuffix.Block}
    (hv : MarkedSuffix.Valid cut b) (hm : MarkedSuffix.marked b = true) :
    1 ≤ ((MarkedSuffix.render b).filter (low cut)).length := by
  obtain ⟨p, hp, hnonempty⟩ := List.any_eq_true.mp hm
  cases h : p.1 with
  | nil => simp [h] at hnonempty
  | cons x xs =>
    have hx : x ∈ p.1 := by simp [h]
    have hlt := (hv p hp).2 x hx
    have hx' : x ∈ MarkedSuffix.render b :=
      List.mem_flatMap.mpr ⟨p, hp, List.mem_append_left _ hx⟩
    have hf : x ∈ (MarkedSuffix.render b).filter (low cut) :=
      List.mem_filter.mpr ⟨hx', by simp [low, hlt]⟩
    cases hl : (MarkedSuffix.render b).filter (low cut) with
    | nil => simp [hl] at hf
    | cons y ys => simp

private theorem allMarked_le_low {cut : ℕ} {bs : List MarkedSuffix.Block}
    (hv : ∀ b ∈ bs, MarkedSuffix.Valid cut b) (hm : allMarked bs) :
    bs.length ≤ ((MarkedSuffix.word bs).filter (low cut)).length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb := marked_has_low (hv b (by simp)) (hm b (by simp))
    have hbs := ih (fun b hb => hv b (by simp [hb])) (fun b hb => hm b (by simp [hb]))
    simp only [List.length_cons, MarkedSuffix.word, List.flatMap_cons, List.filter_append,
      List.length_append] at *
    omega

theorem Decoration.marked_bound {a n w} (d : Decoration a n w)
    (hp : w ∈ permutationWords n) (hm : allMarked d.blocks) :
    d.factors.length ≤ a - 1 := by
  have hp' := (mem_permutationWords n w).mp hp
  have hnodup := hp'.nodup_iff.mpr List.nodup_range'
  have hl : ((w.filter (low a)).length) ≤ a - 1 := by
    rw [← List.length_range' (s := 1) (n := a - 1) (step := 1)]
    apply (List.filter_sublist.nodup hnodup).length_le_of_subset
    intro x hx
    obtain ⟨hxw, hxa⟩ := List.mem_filter.mp hx
    have hxpos := List.mem_range'.mp (hp'.mem_iff.mp hxw)
    have hl : x < a := by simpa [low] using hxa
    refine List.mem_range'.mpr ⟨x - 1, ?_, ?_⟩
    · omega
    · simp only [Nat.one_mul]
      omega
  rw [d.rendered, List.filter_append, List.filter_append, List.length_append,
    List.length_append] at hl
  have h := allMarked_le_low d.validBlocks hm
  rw [d.numBlocks] at h
  omega

theorem H_support {a j : ℕ} (ha : 1 ≤ a) (hj : a ≤ j) : H a j = 0 := by
  have hj' : j ≠ 0 := by omega
  ext n
  rw [H, coeff_mk, map_zero, HCount, ite_eq_right hj']
  have h : coreWords a j n = ∅ := by
    classical
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    simp only [coreWords, mem_filter, separatedWords, avoidingWords] at hw
    obtain ⟨⟨⟨hp, _⟩, _⟩, d, hd, hm⟩ := hw
    have := d.marked_bound hp hm
    omega
  simp [h]

/-- Only the forward enumeration remains in the algebraic reduction. -/
theorem conjectureOne_of_core_count
    (hcount : ∀ a, 1 ≤ a → ∀ k, T a k = weightedBinomial f (H a) k) :
    ConjectureOne :=
  conjectureOne_of_forward_count H hcount (fun _ _ => H_support)


end GilLopezWeiner
