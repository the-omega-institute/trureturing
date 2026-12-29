/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs
   mirror-E: none(waiver:position-block-successor-conditions)
   anchors: [mathlib/module/Mathlib.Logic.Equiv.Fin.Rotate, mathlib/module/Mathlib.Data.Fin.VecNotation]
   utility: none
   digest: Color runs and the block boundary determine decreasing successor patterns in two position blocks. -/

import D5.S3.Combinatorics.RotationAvoidance.ArcherAvoiderClassification
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FinCases

/-! Ordinary edges and the exact successor cutoffs for the positional two-block class. -/

set_option autoImplicit false

namespace ArcherCircular1432

/-- An ordinary edge joins two labels of the same color with no intervening label of that color. -/
def OrdinaryEdge {n : ℕ} (color : Fin n → Bool) (x y : Fin n) : Prop :=
  x < y ∧ color x = color y ∧ ∀ z, x < z → z < y → color z ≠ color x

/-- A long internal run is flanked by equal colors and has at least two labels between its
flanks, all of the opposite color. -/
def HasLongInternalRun {n : ℕ} (color : Fin n → Bool) : Prop :=
  ∃ a c : Fin n, a.val + 2 < c.val ∧ color a = color c ∧
    ∀ z, a < z → z < c → color z ≠ color a

/-- Two ordinary edges are inverted exactly when the label-color string has a long internal run. -/
theorem ordinaryEdge_inversion_iff_longInternalRun {n : ℕ} (color : Fin n → Bool) :
    (∃ a b c d : Fin n, OrdinaryEdge color a c ∧ OrdinaryEdge color b d ∧ a < b ∧ d < c) ↔
      HasLongInternalRun color := by
  constructor
  · rintro ⟨a, b, c, d, hac, hbd, hab, hdc⟩
    refine ⟨a, c, ?_, hac.2.1, hac.2.2⟩
    have hab' := Fin.lt_def.mp hab
    have hbd' := Fin.lt_def.mp hbd.1
    have hdc' := Fin.lt_def.mp hdc
    omega
  · rintro ⟨a, c, hgap, hcolor, hinterior⟩
    let b : Fin n := ⟨a.val + 1, by have := c.isLt; omega⟩
    let d : Fin n := ⟨a.val + 2, by have := c.isLt; omega⟩
    have hab : a < b := Fin.lt_def.mpr (by dsimp [b]; omega)
    have hbd : b < d := Fin.lt_def.mpr (by dsimp [b, d]; omega)
    have hdc : d < c := Fin.lt_def.mpr hgap
    have hbColor := hinterior b hab (hbd.trans hdc)
    have hdColor := hinterior d (hab.trans hbd) hdc
    have hsame : color b = color d :=
      (Bool.eq_not_of_ne hbColor).trans (Bool.eq_not_of_ne hdColor).symm
    refine ⟨a, b, c, d, ⟨hab.trans (hbd.trans hdc), hcolor, hinterior⟩,
      ⟨hbd, hsame, ?_⟩, hab, hdc⟩
    intro z hbz hzd
    have hbz' := Fin.lt_def.mp hbz
    have hzd' := Fin.lt_def.mp hzd
    dsimp [b, d] at hbz' hzd'
    omega

/-- The two-block color of a label is the color of its position in the word. -/
def positionColor {n : ℕ} (w : Equiv.Perm (Fin n)) (cut : ℕ) (x : Fin n) : Bool :=
  decide ((w.symm x).val < cut)

private theorem positionColor_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (cut : ℕ) (i : Fin n) :
    positionColor w cut (w i) = decide (i.val < cut) := by
  simp only [positionColor, Equiv.symm_apply_apply]

private theorem position_lt_iff_of_eq_color {n cut : ℕ} {w : Equiv.Perm (Fin n)}
    (hleft : StrictMonoOn w {i | i.val < cut})
    (hright : StrictMonoOn w {i | cut ≤ i.val})
    {i j : Fin n} (hcolor : positionColor w cut (w i) = positionColor w cut (w j)) :
    w i < w j ↔ i < j := by
  simp only [positionColor_apply] at hcolor
  by_cases hi : i.val < cut <;> by_cases hj : j.val < cut
  · exact hleft.lt_iff_lt hi hj
  · simp [hi, hj] at hcolor
  · simp [hi, hj] at hcolor
  · exact hright.lt_iff_lt (Nat.le_of_not_gt hi) (Nat.le_of_not_gt hj)

/-- In a positional two-block word, an ordinary edge is exactly an adjacent position edge that
stays in one block. -/
theorem ordinaryEdge_position_iff {n cut : ℕ} {w : Equiv.Perm (Fin n)}
    (hleft : StrictMonoOn w {i | i.val < cut})
    (hright : StrictMonoOn w {i | cut ≤ i.val}) (i j : Fin n) :
    OrdinaryEdge (positionColor w cut) (w i) (w j) ↔
      i.val + 1 = j.val ∧ positionColor w cut (w i) = positionColor w cut (w j) := by
  constructor
  · rintro ⟨hij, hcolor, hnext⟩
    have hpos := (position_lt_iff_of_eq_color hleft hright hcolor).mp hij
    have hpos' := Fin.lt_def.mp hpos
    refine ⟨?_, hcolor⟩
    by_contra hstep
    let t : Fin n := ⟨i.val + 1, by have := j.isLt; omega⟩
    have hit : i < t := Fin.lt_def.mpr (by dsimp [t]; omega)
    have htj : t < j := Fin.lt_def.mpr (by dsimp [t]; omega)
    have htColor : positionColor w cut (w t) = positionColor w cut (w i) := by
      simp only [positionColor_apply]
      by_cases hi : i.val < cut <;> by_cases hj : j.val < cut
      · simp [hi, show t.val < cut by
          have := Fin.lt_def.mp htj
          omega]
      · simp [positionColor_apply, hi, hj] at hcolor
      · simp [positionColor_apply, hi, hj] at hcolor
      · simp [hi, show ¬ t.val < cut by
          dsimp [t]
          omega]
    exact hnext (w t)
      ((position_lt_iff_of_eq_color hleft hright htColor.symm).mpr hit)
      ((position_lt_iff_of_eq_color hleft hright (htColor.trans hcolor)).mpr htj) htColor
  · rintro ⟨hstep, hcolor⟩
    refine ⟨(position_lt_iff_of_eq_color hleft hright hcolor).mpr
        (Fin.lt_def.mpr (by omega)), hcolor, ?_⟩
    intro z hiz hzj hzcolor
    obtain ⟨t, rfl⟩ := w.surjective z
    have hit : i < t :=
      (position_lt_iff_of_eq_color hleft hright hzcolor.symm).mp hiz
    have htj : t < j :=
      (position_lt_iff_of_eq_color hleft hright (hzcolor.trans hcolor)).mp hzj
    have hit' := Fin.lt_def.mp hit
    have htj' := Fin.lt_def.mp htj
    omega

private theorem successorOfWord_apply_label {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    successorOfWord w (w i) = w (finRotate n i) := by
  simp only [successorOfWord, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- The ordinary edges above are the successor edges of the word permutation. -/
theorem ordinaryEdge_position_successor {m cut : ℕ} {w : Equiv.Perm (Fin (m + 1))}
    (hleft : StrictMonoOn w {i | i.val < cut})
    (hright : StrictMonoOn w {i | cut ≤ i.val}) {x y : Fin (m + 1)}
    (hxy : OrdinaryEdge (positionColor w cut) x y) : successorOfWord w x = y := by
  obtain ⟨i, rfl⟩ := w.surjective x
  obtain ⟨j, rfl⟩ := w.surjective y
  have hstep := (ordinaryEdge_position_iff hleft hright i j).mp hxy
  have hi : i ≠ Fin.last m := by
    intro he
    rw [he, Fin.val_last] at hstep
    exact (Nat.ne_of_lt j.isLt) hstep.1.symm
  rw [successorOfWord_apply_label]
  exact congrArg w (Fin.ext ((coe_finRotate_of_ne_last hi).trans hstep.1))

/-- For a positional two-block word, inversion between ordinary successor edges is exactly a
long internal run in the label-color string. -/
theorem successorEdge_inversion_iff_longInternalRun {m cut : ℕ}
    {w : Equiv.Perm (Fin (m + 1))}
    (hleft : StrictMonoOn w {i | i.val < cut})
    (hright : StrictMonoOn w {i | cut ≤ i.val}) :
    (∃ a b : Fin (m + 1),
      OrdinaryEdge (positionColor w cut) a (successorOfWord w a) ∧
      OrdinaryEdge (positionColor w cut) b (successorOfWord w b) ∧
      a < b ∧ successorOfWord w b < successorOfWord w a) ↔
      HasLongInternalRun (positionColor w cut) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, hba⟩
    apply (ordinaryEdge_inversion_iff_longInternalRun _).mp
    exact ⟨a, b, successorOfWord w a, successorOfWord w b, ha, hb, hab, hba⟩
  · intro hrun
    obtain ⟨a, b, c, d, hac, hbd, hab, hdc⟩ :=
      (ordinaryEdge_inversion_iff_longInternalRun _).mpr hrun
    have hc := ordinaryEdge_position_successor hleft hright hac
    have hd := ordinaryEdge_position_successor hleft hright hbd
    exact ⟨a, b, by rwa [hc], by rwa [hd], hab, by rwa [hc, hd]⟩

/-- A right-block label occurs before a left-block label in increasing label order.
With `positionColor`, `true` is the left block. -/
def PositionColorCrosses {n : ℕ} (color : Fin n → Bool) : Prop :=
  ∃ a b : Fin n, a < b ∧ color a = false ∧ color b = true

private theorem containsDecreasingThree {n : ℕ} {σ : Equiv.Perm (Fin n)} {a b c : Fin n}
    (hab : WordInversion σ a b) (hbc : WordInversion σ b c) : ¬ AvoidsDecreasing σ 3 := by
  intro h
  let indices : Fin 3 → Fin n := ![a, b, c]
  refine h ⟨indices, Fin.strictMono_iff_lt_succ.mpr ?_, Fin.strictAnti_iff_succ_lt.mpr ?_⟩
  · intro i
    fin_cases i
    · exact hab.1
    · exact hbc.1
  · intro i
    fin_cases i
    · exact hab.2
    · exact hbc.2

private theorem containsDecreasingFour {n : ℕ} {σ : Equiv.Perm (Fin n)} {a b c d : Fin n}
    (hab : WordInversion σ a b) (hbc : WordInversion σ b c) (hcd : WordInversion σ c d) :
    ¬ AvoidsDecreasing σ 4 := by
  intro h
  let indices : Fin 4 → Fin n := ![a, b, c, d]
  refine h ⟨indices, Fin.strictMono_iff_lt_succ.mpr ?_, Fin.strictAnti_iff_succ_lt.mpr ?_⟩
  · intro i
    fin_cases i
    · exact hab.1
    · exact hbc.1
    · exact hcd.1
  · intro i
    fin_cases i
    · exact hab.2
    · exact hbc.2
    · exact hcd.2

private theorem avoidsDecreasing_identityWord {m k : ℕ} (hk : 3 ≤ k) :
    AvoidsDecreasing (successorOfWord (Equiv.refl (Fin (m + 1)))) k := by
  rw [avoidsDecreasing_successorOfWord_iff]
  rintro ⟨i, hi, hd⟩
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  let c : Fin k := ⟨2, by omega⟩
  have hab : a < b := Fin.lt_def.mpr (by decide : (0 : ℕ) < 1)
  have hbc : b < c := Fin.lt_def.mpr (by decide : (1 : ℕ) < 2)
  have h₁ : i a < i b := hi hab
  have h₂ : i b < i c := hi hbc
  have haLast := (h₁.trans_le (i b).le_last).ne
  have hbLast := (h₂.trans_le (i c).le_last).ne
  have hs : finRotate (m + 1) (i a) < finRotate (m + 1) (i b) := by
    rw [Fin.lt_def, coe_finRotate_of_ne_last haLast, coe_finRotate_of_ne_last hbLast]
    exact Nat.add_lt_add_right (Fin.lt_def.mp h₁) 1
  exact hs.not_gt (hd hab)

/-- In a minimum-rooted two-block word, a decreasing triple comes from an inverted ordinary
pair or from the cut and wrap in that order with a descent at the cut. A decreasing quadruple
requires both the inverted ordinary pair and the maximum label in the right block. The cut
may have an empty block, and the criteria also cover a singleton word. -/
theorem positionBlock_successor_cutoffs {m cut : ℕ} {w : Equiv.Perm (Fin (m + 1))}
    (hroot : w 0 = 0)
    (hleft : StrictMonoOn w {i | i.val < cut})
    (hright : StrictMonoOn w {i | cut ≤ i.val}) :
    let color := positionColor w cut
    (AvoidsDecreasing (successorOfWord w) 3 ↔
      ¬ HasLongInternalRun color ∧ ¬ (color (Fin.last m) = false ∧ PositionColorCrosses color)) ∧
    (AvoidsDecreasing (successorOfWord w) 4 ↔
      ¬ (HasLongInternalRun color ∧ color (Fin.last m) = false)) := by
  let color := positionColor w cut
  let σ := successorOfWord w
  change (AvoidsDecreasing σ 3 ↔ ¬ HasLongInternalRun color ∧
      ¬ (color (Fin.last m) = false ∧ PositionColorCrosses color)) ∧
    (AvoidsDecreasing σ 4 ↔ ¬ (HasLongInternalRun color ∧ color (Fin.last m) = false))
  have leftColor (i : Fin (m + 1)) : color (w i) = true ↔ i.val < cut := by
    simp only [color, positionColor_apply, decide_eq_true_eq]
  have rightColor (i : Fin (m + 1)) : color (w i) = false ↔ cut ≤ i.val := by
    simp only [color, positionColor_apply, decide_eq_false_iff_not, not_lt]
  -- Without a cross-block inversion the whole word is increasing.
  by_cases hnoCross : ¬ PositionColorCrosses color
  · have hw : StrictMono w := by
      intro i j hij
      have hij' := Fin.lt_def.mp hij
      by_cases hj : j.val < cut
      · exact hleft (hij'.trans hj) hj hij
      by_cases hi : cut ≤ i.val
      · exact hright hi (hi.trans hij'.le) hij
      exact lt_of_le_of_ne (le_of_not_gt fun hji =>
        hnoCross ⟨w j, w i, hji, (rightColor j).mpr (le_of_not_gt hj),
          (leftColor i).mpr (lt_of_not_ge hi)⟩) (fun he => hij.ne (w.injective he))
    have hid : w = Equiv.refl (Fin (m + 1)) := Equiv.ext fun i => hw.apply_eq (x := i)
    have avoids (k : ℕ) (hk : 3 ≤ k) : AvoidsDecreasing σ k := by
      change AvoidsDecreasing (successorOfWord w) k
      rw [hid]
      exact avoidsDecreasing_identityWord hk
    have hrun : ¬ HasLongInternalRun color := by
      intro hr
      obtain ⟨a, b, c, d, hac, hbd, hab, hdc⟩ :=
        (ordinaryEdge_inversion_iff_longInternalRun color).mpr hr
      have hbColor := hac.2.2 b hab (hbd.1.trans hdc)
      cases ha : color a with
      | false =>
        have hb : color b = true := Bool.eq_true_of_ne_false (by simpa only [ha] using hbColor)
        exact hnoCross ⟨a, b, hab, ha, hb⟩
      | true =>
        have hb : color b = false := Bool.eq_false_of_ne_true (by simpa only [ha] using hbColor)
        exact hnoCross ⟨b, c, hbd.1.trans hdc, hb, hac.2.1.symm.trans ha⟩
    exact ⟨⟨fun _ => ⟨hrun, fun h => hnoCross h.2⟩, fun _ => avoids 3 le_rfl⟩,
      ⟨fun _ h => hrun h.1, fun _ => avoids 4 (by decide)⟩⟩
  have hcross : PositionColorCrosses color := by
    by_contra h
    exact hnoCross h
  have hcut : 0 < cut ∧ cut < m + 1 := by
    obtain ⟨a, b, _, ha, hb⟩ := hcross
    obtain ⟨i, rfl⟩ := w.surjective a
    obtain ⟨j, rfl⟩ := w.surjective b
    exact ⟨(Nat.zero_le j.val).trans_lt ((leftColor j).mp hb),
      ((rightColor i).mp ha).trans_lt i.isLt⟩
  let p : Fin (m + 1) := ⟨cut - 1, by have := hcut.2; omega⟩
  let q : Fin (m + 1) := ⟨cut, hcut.2⟩
  let cutSource := w p
  let cutTarget := w q
  let wrapSource := w (Fin.last m)
  -- The two exceptional edges are the only ones that leave their block.
  have hpStep : p.val + 1 = cut := by
    change cut - 1 + 1 = cut
    exact Nat.sub_add_cancel hcut.1
  have hpLeft : p.val < cut := by omega
  have hqRight : cut ≤ q.val := le_rfl
  have hlastRight : cut ≤ (Fin.last m).val := by
    rw [Fin.val_last]
    have := hcut.2
    omega
  have hpLast : p ≠ Fin.last m := by
    intro he
    rw [he] at hpLeft
    exact hpLeft.not_ge hlastRight
  have cutEdge : σ cutSource = cutTarget := by
    change successorOfWord w (w p) = w q
    rw [successorOfWord_apply_label]
    exact congrArg w (Fin.ext ((coe_finRotate_of_ne_last hpLast).trans hpStep))
  have wrapEdge : σ wrapSource = 0 := by
    change successorOfWord w (w (Fin.last m)) = 0
    rw [successorOfWord_apply_label, finRotate_last, hroot]
  have cutTargetPos : 0 < cutTarget := Fin.pos_iff_ne_zero.mpr (fun he => by
    have heq : q = 0 := w.injective (he.trans hroot.symm)
    have hv := congrArg Fin.val heq
    change cut = 0 at hv
    exact (Nat.ne_of_gt hcut.1) hv)
  have leftMax {a : Fin (m + 1)} (ha : color a = true) : a ≤ cutSource := by
    obtain ⟨i, rfl⟩ := w.surjective a
    have hi := (leftColor i).mp ha
    exact hleft.monotoneOn hi hpLeft (Fin.le_def.mpr (by omega))
  have rightBounds {a : Fin (m + 1)} (ha : color a = false) : cutTarget ≤ a ∧ a ≤ wrapSource := by
    obtain ⟨i, rfl⟩ := w.surjective a
    have hi := (rightColor i).mp ha
    exact ⟨hright.monotoneOn hqRight hi (Fin.le_def.mpr hi),
      hright.monotoneOn hi hlastRight i.le_last⟩
  have cutFalls : cutTarget < cutSource := by
    obtain ⟨a, b, hab, ha, hb⟩ := hcross
    exact ((rightBounds ha).1.trans_lt hab).trans_le (leftMax hb)
  have maxRight : color (Fin.last m) = false ↔ cutSource < wrapSource := by
    constructor
    · intro h
      exact lt_of_le_of_ne (cutSource.le_last.trans (rightBounds h).2)
        (fun he => hpLast (w.injective he))
    · intro h
      apply Bool.eq_false_of_ne_true
      intro hl
      exact h.not_ge (wrapSource.le_last.trans (leftMax hl))
  let ordinary (a : Fin (m + 1)) := OrdinaryEdge color a (σ a)
  have sourceCases (a : Fin (m + 1)) : a = cutSource ∨ a = wrapSource ∨ ordinary a := by
    obtain ⟨i, rfl⟩ := w.surjective a
    by_cases hp : i = p
    · exact Or.inl (congrArg w hp)
    by_cases hz : i = Fin.last m
    · exact Or.inr (Or.inl (congrArg w hz))
    refine Or.inr (Or.inr ?_)
    change OrdinaryEdge (positionColor w cut) (w i) (successorOfWord w (w i))
    rw [successorOfWord_apply_label]
    apply (ordinaryEdge_position_iff hleft hright i (finRotate (m + 1) i)).mpr
    have hs := coe_finRotate_of_ne_last hz
    refine ⟨hs.symm, ?_⟩
    simp only [positionColor_apply, hs]
    by_cases hi : i.val < cut
    · have hne : i.val ≠ p.val := fun he => hp (Fin.ext he)
      simp [hi, show i.val + 1 < cut by omega]
    · simp [hi, show ¬ i.val + 1 < cut by omega]
  have run : (∃ a b : Fin (m + 1), ordinary a ∧ ordinary b ∧ WordInversion σ a b) ↔
      HasLongInternalRun color := successorEdge_inversion_iff_longInternalRun hleft hright
  have opposite {a b : Fin (m + 1)} (ha : ordinary a) (hb : ordinary b)
      (hab : WordInversion σ a b) : color b ≠ color a := ha.2.2 b hab.1 (hb.1.trans hab.2)
  have extendPair {a b : Fin (m + 1)} (ha : ordinary a) (hb : ordinary b)
      (hab : WordInversion σ a b) : WordInversion σ b cutSource ∧ WordInversion σ b wrapSource := by
    have hne := opposite ha hb hab
    have hpositive : σ wrapSource < σ b := by
      rw [wrapEdge]
      exact (Fin.zero_le b).trans_lt hb.1
    cases hbColor : color b with
    | false =>
      have haColor : color a = true := Bool.eq_true_of_ne_false
        (fun he => hne (hbColor.trans he.symm))
      have haMax := leftMax (ha.2.1.symm.trans haColor)
      have hbMax := (rightBounds (hb.2.1.symm.trans hbColor)).2
      have htarget : σ cutSource < σ b := by
        rw [cutEdge]
        exact (rightBounds hbColor).1.trans_lt hb.1
      exact ⟨⟨(hb.1.trans hab.2).trans_le haMax, htarget⟩,
        ⟨hb.1.trans_le hbMax, hpositive⟩⟩
    | true =>
      have haColor : color a = false := Bool.eq_false_of_ne_true
        (fun he => hne (hbColor.trans he.symm))
      have haMax := (rightBounds (ha.2.1.symm.trans haColor)).2
      have hbMax := leftMax (hb.2.1.symm.trans hbColor)
      have htarget : σ cutSource < σ b := by
        rw [cutEdge]
        exact (rightBounds haColor).1.trans_lt (hab.1.trans hb.1)
      exact ⟨⟨hb.1.trans_le hbMax, htarget⟩,
        ⟨(hb.1.trans hab.2).trans_le haMax, hpositive⟩⟩
  have sourceNotWrap {a b : Fin (m + 1)} (hab : WordInversion σ a b) : a ≠ wrapSource := by
    intro he
    have h := hab.2
    rw [he, wrapEdge] at h
    exact Fin.not_lt_zero _ h
  have afterCut {b : Fin (m + 1)} (hab : WordInversion σ cutSource b) : b = wrapSource := by
    rcases sourceCases b with he | he | hb
    · exact (hab.1.ne he.symm).elim
    · exact he
    · cases hc : color b with
      | true => exact (hab.1.not_ge (leftMax hc)).elim
      | false =>
        have h := hab.2
        rw [cutEdge] at h
        exact (h.not_ge (rightBounds (hb.2.1.symm.trans hc)).1).elim
  have ordinaryBefore {a b : Fin (m + 1)} (hab : WordInversion σ a b) (hb : b ≠ wrapSource) :
      ordinary a := by
    rcases sourceCases a with he | he | ha
    · rw [he] at hab
      exact (hb (afterCut hab)).elim
    · exact (sourceNotWrap hab he).elim
    · exact ha
  have noThreeOrdinary {a b c : Fin (m + 1)} (ha : ordinary a) (hb : ordinary b)
      (hc : ordinary c) (hab : WordInversion σ a b) (hbc : WordInversion σ b c) : False := by
    have hba := opposite ha hb hab
    have hcb := opposite hb hc hbc
    have hca := opposite ha hc ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩
    exact hba ((Bool.eq_not_of_ne hcb.symm).trans (Bool.eq_not_of_ne hca.symm).symm)
  have cutThenWrap (h : color (Fin.last m) = false) : WordInversion σ cutSource wrapSource := by
    refine ⟨maxRight.mp h, ?_⟩
    rw [cutEdge, wrapEdge]
    exact cutTargetPos
  constructor
  · constructor
    · intro h
      constructor
      · intro hr
        obtain ⟨a, b, ha, hb, hab⟩ := run.mpr hr
        exact containsDecreasingThree (σ := σ) hab (extendPair ha hb hab).2 h
      · rintro ⟨hend, _⟩
        have hp0 : p ≠ 0 := by
          intro he
          have hx : cutSource = 0 := (congrArg w he).trans hroot
          have hfall := cutFalls
          rw [hx] at hfall
          exact Fin.not_lt_zero _ hfall
        let prev := (finRotate (m + 1)).symm p
        have hprev : prev < p := (finRotate_symm_lt_iff_ne_zero p).mpr hp0
        have hprevEdge : σ (w prev) = cutSource := (successorOfWord_apply_label w prev).trans
          (congrArg w ((finRotate (m + 1)).apply_symm_apply p))
        have hfirst : WordInversion σ (w prev) cutSource := by
          refine ⟨hleft ((Fin.lt_def.mp hprev).trans hpLeft) hpLeft hprev, ?_⟩
          rw [cutEdge, hprevEdge]
          exact cutFalls
        exact containsDecreasingThree (σ := σ) hfirst (cutThenWrap hend) h
    · rintro ⟨hnorun, hnoends⟩ ⟨i, hi, hd⟩
      have h01 : (0 : Fin 3) < 1 := by decide
      have h12 : (1 : Fin 3) < 2 := by decide
      have hfirst : WordInversion σ (i 0) (i 1) := ⟨hi h01, hd h01⟩
      have hsecond : WordInversion σ (i 1) (i 2) := ⟨hi h12, hd h12⟩
      have h0 := ordinaryBefore hfirst (sourceNotWrap hsecond)
      rcases sourceCases (i 1) with hx | hz | h1
      · have hsecond' := hsecond
        rw [hx] at hsecond'
        have hz' := afterCut hsecond'
        have horder := hsecond'.1
        rw [hz'] at horder
        exact hnoends ⟨maxRight.mpr horder, hcross⟩
      · exact sourceNotWrap hsecond hz
      · exact hnorun (run.mp ⟨_, _, h0, h1, hfirst⟩)
  · constructor
    · rintro h ⟨hr, hend⟩
      obtain ⟨a, b, ha, hb, hab⟩ := run.mpr hr
      exact containsDecreasingFour (σ := σ) hab (extendPair ha hb hab).1 (cutThenWrap hend) h
    · rintro hno ⟨i, hi, hd⟩
      have h01 : (0 : Fin 4) < 1 := by decide
      have h12 : (1 : Fin 4) < 2 := by decide
      have h23 : (2 : Fin 4) < 3 := by decide
      have hfirst : WordInversion σ (i 0) (i 1) := ⟨hi h01, hd h01⟩
      have hsecond : WordInversion σ (i 1) (i 2) := ⟨hi h12, hd h12⟩
      have hthird : WordInversion σ (i 2) (i 3) := ⟨hi h23, hd h23⟩
      have h0 := ordinaryBefore hfirst (sourceNotWrap hsecond)
      have h1 := ordinaryBefore hsecond (sourceNotWrap hthird)
      have hr := run.mp ⟨_, _, h0, h1, hfirst⟩
      rcases sourceCases (i 2) with hx | hz | h2
      · have hthird' := hthird
        rw [hx] at hthird'
        have hz' := afterCut hthird'
        have horder := hthird'.1
        rw [hz'] at horder
        exact hno ⟨hr, maxRight.mpr horder⟩
      · exact sourceNotWrap hthird hz
      · exact noThreeOrdinary h0 h1 h2 hfirst hsecond

end ArcherCircular1432
