/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherDecreasingCutoff
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherDecreasingCutoff
   mirror-E: none(waiver:decreasing-pattern-cutoff)
   anchors: [mathlib/module/Mathlib.Logic.Equiv.Fin.Rotate]
   utility: none
   digest: Circular 1432 avoidance rules out one-line decreasing subsequences of length at least five. -/

import D5.S3.Combinatorics.RotationAvoidance.ArcherAvoiderClassification
import Mathlib.Tactic.SplitIfs

/-! Decreasing subsequences of a circular 1432-avoiding cycle have length at most four. -/

set_option autoImplicit false

namespace ArcherCircular1432

private theorem avoidsDecreasing_of_edgeLabels {n k : ℕ} [NeZero n]
    {π : Equiv.Perm (Fin n)} (hπ : IsSingleCycle π) (hk : 5 ≤ k)
    (label : Fin n → Fin 4)
    (hlabel : ∀ ⦃a b : Fin n⦄, cycleWord π 0 a < cycleWord π 0 b →
      cycleWord π 0 (finRotate n b) < cycleWord π 0 (finRotate n a) →
      label a ≠ label b) : AvoidsDecreasing π k := by
  rintro ⟨i, hi, hd⟩
  let w := cycleWordEquiv π hπ 0
  let p (j : Fin k) : Fin n := w.symm (i j)
  have source (j : Fin k) : cycleWord π 0 (p j) = i j := by
    change w (p j) = i j
    exact w.apply_symm_apply (i j)
  have target (j : Fin k) : cycleWord π 0 (finRotate n (p j)) = π (i j) := by
    rw [← cycleWord_step hπ 0 (p j), source j]
  have separate {a b : Fin k} (hab : a < b) : label (p a) ≠ label (p b) :=
    hlabel (a := p a) (b := p b)
      (by simpa only [source] using hi hab) (by simpa only [target] using hd hab)
  have hinj : Function.Injective (fun j => label (p j)) := by
    intro a b he
    rcases lt_trichotomy a b with hab | hab | hab
    · exact (separate hab he).elim
    · exact hab
    · exact (separate hab he.symm).elim
  have hcard : k ≤ 4 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  omega

private theorem ordinarySuccessor_lt {m : ℕ} {a b : Fin (m + 1)}
    (ha : a ≠ Fin.last m) (hb : b ≠ Fin.last m) (hab : a < b) :
    finRotate (m + 1) a < finRotate (m + 1) b := by
  rw [Fin.lt_def, coe_finRotate_of_ne_last ha, coe_finRotate_of_ne_last hb]
  exact Nat.add_lt_add_right (Fin.lt_def.mp hab) 1

private theorem avoidsDecreasing_of_positionBlocks {m k : ℕ}
    {π : Equiv.Perm (Fin (m + 1))} (hπ : IsSingleCycle π) (hk : 5 ≤ k)
    (hblocks : TwoIncreasingPositionBlocks (cycleWord π 0)) : AvoidsDecreasing π k := by
  obtain ⟨cut, _, hleft, hright⟩ := hblocks
  let w := cycleWord π 0
  -- The labels distinguish the two interiors, the edge crossing the cut, and the wrap.
  let bucket (a : Fin (m + 1)) : ℕ :=
    if a = Fin.last m then 3 else if a.val + 1 < cut then 0 else if a.val < cut then 2 else 1
  let label (a : Fin (m + 1)) : Fin 4 := ⟨bucket a, by
    dsimp only [bucket]
    split_ifs <;> decide⟩
  apply avoidsDecreasing_of_edgeLabels hπ hk label
  intro a b hsrc hdst he
  change w a < w b at hsrc
  change w (finRotate (m + 1) b) < w (finRotate (m + 1) a) at hdst
  have firstBlock (ha : a ≠ Fin.last m) (hb : b ≠ Fin.last m)
      (ha' : a.val + 1 < cut) (hb' : b.val + 1 < cut) : False := by
    have ha0 : a.val < cut := by omega
    have hb0 : b.val < cut := by omega
    have hab := (hleft.lt_iff_lt (a := a) (b := b) ha0 hb0).mp hsrc
    rw [← coe_finRotate_of_ne_last ha] at ha'
    rw [← coe_finRotate_of_ne_last hb] at hb'
    exact hdst.not_gt (hleft ha' hb' (ordinarySuccessor_lt ha hb hab))
  have secondBlock (ha : a ≠ Fin.last m) (hb : b ≠ Fin.last m)
      (ha' : ¬ a.val < cut) (hb' : ¬ b.val < cut) : False := by
    have ha0 := Nat.le_of_not_gt ha'
    have hb0 := Nat.le_of_not_gt hb'
    have hab := (hright.lt_iff_lt (a := a) (b := b) ha0 hb0).mp hsrc
    have ha1 : cut ≤ (finRotate (m + 1) a).val := by
      rw [coe_finRotate_of_ne_last ha]
      omega
    have hb1 : cut ≤ (finRotate (m + 1) b).val := by
      rw [coe_finRotate_of_ne_last hb]
      omega
    exact hdst.not_gt (hright ha1 hb1 (ordinarySuccessor_lt ha hb hab))
  have crossing (ha : a.val < cut) (ha' : ¬ a.val + 1 < cut)
      (hb : b.val < cut) (hb' : ¬ b.val + 1 < cut) : False := by
    have hab : a = b := Fin.ext (by omega)
    exact hsrc.ne (congrArg w hab)
  have wrap (ha : a = Fin.last m) (hb : b = Fin.last m) : False :=
    hsrc.ne (congrArg w (ha.trans hb.symm))
  have he' : bucket a = bucket b := congrArg Fin.val he
  dsimp only [bucket] at he'
  split_ifs at he' <;> first
    | exact wrap (by assumption) (by assumption)
    | exact firstBlock (by assumption) (by assumption) (by assumption) (by assumption)
    | exact secondBlock (by assumption) (by assumption) (by assumption) (by assumption)
    | exact crossing (by assumption) (by assumption) (by assumption) (by assumption)
    | omega

private theorem avoidsDecreasing_of_valueShuffle {m k : ℕ}
    {π : Equiv.Perm (Fin (m + 1))} (hπ : IsSingleCycle π) (hk : 5 ≤ k)
    (hshuffle : ShufflesIncreasingValueIntervals (cycleWord π 0)) : AvoidsDecreasing π k := by
  obtain ⟨cut, _, hlow, hhigh⟩ := hshuffle
  let w := cycleWord π 0
  let side (a : Fin (m + 1)) : ℕ := if (w a).val < cut then 0 else 1
  have side_bound (a : Fin (m + 1)) : side a ≤ 1 := by
    dsimp only [side]
    split_ifs <;> decide
  have side_mono {a b : Fin (m + 1)} (hab : w a < w b) : side a ≤ side b := by
    have hval := Fin.lt_def.mp hab
    dsimp only [side]
    split_ifs <;> omega
  have position_lt {a b : Fin (m + 1)} (hs : side a = side b) (hab : w a < w b) :
      a < b := by
    by_cases ha : (w a).val < cut <;> by_cases hb : (w b).val < cut
    · exact (hlow.lt_iff_lt (a := a) (b := b) ha hb).mp hab
    · simp [side, ha, hb] at hs
    · simp [side, ha, hb] at hs
    · exact (hhigh.lt_iff_lt (a := a) (b := b)
        (Nat.le_of_not_gt ha) (Nat.le_of_not_gt hb)).mp hab
  -- Ordinary edges are ranked by the high source flag plus the low destination flag.
  let rank (a : Fin (m + 1)) : ℕ :=
    if a = Fin.last m then 3 else side a + (1 - side (finRotate (m + 1) a))
  let label (a : Fin (m + 1)) : Fin 4 := ⟨rank a, by
    have hs := side_bound a
    dsimp only [rank]
    split_ifs <;> omega⟩
  apply avoidsDecreasing_of_edgeLabels hπ hk label
  intro a b hsrc hdst
  change w a < w b at hsrc
  change w (finRotate (m + 1) b) < w (finRotate (m + 1) a) at hdst
  have ha : a ≠ Fin.last m := by
    intro he
    rw [he, finRotate_last, show w 0 = 0 from cycleWord_zero π 0] at hdst
    exact Fin.not_lt_zero _ hdst
  have hlt : rank a < rank b := by
    by_cases hb : b = Fin.last m
    · have hs := side_bound a
      simp only [rank, if_neg ha, if_pos hb]
      omega
    · have hs := side_mono hsrc
      have ht := side_mono hdst
      have hta := side_bound (finRotate (m + 1) a)
      have htb := side_bound (finRotate (m + 1) b)
      simp only [rank, if_neg ha, if_neg hb]
      by_contra hsum
      have hs' : side a = side b := by omega
      have ht' : side (finRotate (m + 1) b) = side (finRotate (m + 1) a) := by omega
      -- With both sides fixed, source and destination order agree with position order.
      have hab := position_lt hs' hsrc
      exact (ordinarySuccessor_lt ha hb hab).not_gt (position_lt ht' hdst)
  exact fun he => hlt.ne (congrArg Fin.val he)

/-- A single cycle avoiding circular 1432 avoids every decreasing pattern of length ≥ 5. -/
theorem avoidsDecreasing_ge_five {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsSingleCycle π) (havoid : Avoids1432InEveryRotation π)
    {k : ℕ} (hk : 5 ≤ k) : AvoidsDecreasing π k := by
  cases n with
  | zero =>
    rintro ⟨i, _, _⟩
    exact (i ⟨0, by omega⟩).elim0
  | succ m =>
    rcases (avoids1432_iff_minimum_rooted_positionBlocks_or_valueShuffle hπ).mp havoid with
      hblocks | hshuffle
    · exact avoidsDecreasing_of_positionBlocks hπ hk hblocks
    · exact avoidsDecreasing_of_valueShuffle hπ hk hshuffle

end ArcherCircular1432
