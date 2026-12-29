/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding
   mirror-E: none(waiver:binary-side-bijections)
   anchors: [mathlib/module/Mathlib.Data.Finset.Sort, mathlib/module/Mathlib.Order.Prod.Lex.Basic]
   utility: none
   digest: Binary encodings of the two increasing decompositions of rooted words. -/

import D5.S3.Combinatorics.RotationAvoidance.ArcherPositionCutoffs
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Order.Prod.Lex.Basic

/-! The positional encoding orders labels by color and then by label. Inverting the resulting
word gives the value-interval encoding, where the same colors are read by position. -/

set_option autoImplicit false

namespace ArcherCircular1432

variable {m : ℕ}
variable {color other : Fin (m + 1) → Bool}
variable {w v : Equiv.Perm (Fin (m + 1))}

/-- Reading the word lists the false labels increasingly, followed by the true labels
increasingly. The colors are assigned to values, and the inverse word gives their positions. -/
def POrder (color : Fin (m + 1) → Bool) (w : Equiv.Perm (Fin (m + 1))) : Prop :=
  ∀ x y, w.symm x < w.symm y ↔
    (color x = false ∧ color y = true) ∨ (color x = color y ∧ x < y)

/-- A true label precedes a false label in the natural order of the labels. -/
def Crosses (color : Fin (m + 1) → Bool) : Prop :=
  ∃ x y, x < y ∧ color x = true ∧ color y = false

private theorem pOrder_at_positions (h : POrder color w) (i j : Fin (m + 1)) :
    i < j ↔ (color (w i) = false ∧ color (w j) = true) ∨
      (color (w i) = color (w j) ∧ w i < w j) := by
  simpa only [Equiv.symm_apply_apply] using h (w i) (w j)

private noncomputable def orderedWord (color : Fin (m + 1) → Bool) :
    {w : Equiv.Perm (Fin (m + 1)) // POrder color w} := by
  let key : Fin (m + 1) ↪ Bool ×ₗ Fin (m + 1) :=
    ⟨fun x => toLex (color x, x), fun _ _ h =>
      congrArg (fun p : Bool ×ₗ Fin (m + 1) => (ofLex p).2) h⟩
  let labels : Finset (Fin (m + 1)) := Finset.univ
  let keys := labels.map key
  have hcard : keys.card = m + 1 := by
    simp only [keys, labels, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let inLabels : Fin (m + 1) ≃ ↥labels :=
    (Equiv.subtypeUnivEquiv (p := fun x => x ∈ labels) (fun x => Finset.mem_univ x)).symm
  let labelKey : Fin (m + 1) ≃ ↥keys := inLabels.trans (Finset.equivMap key labels)
  let sorted := keys.orderIsoOfFin hcard
  refine ⟨sorted.toEquiv.trans labelKey.symm, ?_⟩
  intro x y
  change sorted.symm (labelKey x) < sorted.symm (labelKey y) ↔ _
  rw [sorted.symm.lt_iff_lt]
  change toLex (color x, x) < toLex (color y, y) ↔ _
  rw [Prod.Lex.toLex_lt_toLex, Bool.lt_iff]

private theorem word_eq_of_pOrder (hw : POrder color w) (hv : POrder color v) : w = v := by
  have hmono : StrictMono (fun i => v.symm (w i)) := by
    intro i j hij
    exact (hv _ _).mpr ((pOrder_at_positions hw i j).mp hij)
  apply Equiv.ext
  intro i
  have hi := congrArg (fun j => v j) (hmono.apply_eq (x := i))
  simpa only [Equiv.apply_symm_apply] using hi

private theorem pOrder_root (hzero : color 0 = false) (h : POrder color w) : w 0 = 0 := by
  have hpos : w.symm 0 = 0 := by
    apply le_antisymm _ (Fin.zero_le _)
    apply le_of_not_gt
    intro hgt
    have hbefore : w.symm (w 0) < w.symm 0 := by
      simpa only [Equiv.symm_apply_apply] using hgt
    rcases (h (w 0) 0).mp hbefore with hdiff | hsame
    · exact Bool.false_ne_true (hzero.symm.trans hdiff.2)
    · exact Fin.not_lt_zero _ hsame.2
  exact w.eq_symm_apply.mp hpos.symm

private theorem exists_adjacentDescent (hne : w ≠ Equiv.refl (Fin (m + 1))) :
    ∃ i : Fin m, w i.succ < w i.castSucc := by
  by_contra h
  have hmono : StrictMono w := Fin.strictMono_iff_lt_succ.mpr (fun i =>
    lt_of_le_of_ne (le_of_not_gt (fun hd => h ⟨i, hd⟩))
      (fun he => i.castSucc_lt_succ.ne (w.injective he)))
  exact hne (Equiv.ext fun i => hmono.apply_eq (x := i))

/-- A color crossing is exactly the obstruction to the ordered word being the identity. -/
theorem pOrder_ne_identity_iff_crosses (h : POrder color w) :
    w ≠ Equiv.refl (Fin (m + 1)) ↔ Crosses color := by
  constructor
  · intro hne
    obtain ⟨i, hd⟩ := exists_adjacentDescent hne
    rcases (pOrder_at_positions h i.castSucc i.succ).mp i.castSucc_lt_succ with hdiff | hsame
    · exact ⟨w i.succ, w i.castSucc, hd, hdiff.2, hdiff.1⟩
    · exact (hd.not_gt hsame.2).elim
  · rintro ⟨x, y, hxy, hx, hy⟩ he
    have hyx := (h y x).mpr (Or.inl ⟨hy, hx⟩)
    exact hxy.not_gt (by simpa only [he, Equiv.refl_symm, Equiv.refl_apply] using hyx)

/-- The adjacent descent forces the cut to be the index of its right endpoint. -/
theorem positionBlock_cut_eq_of_adjacentDescent {cut : ℕ} {i : Fin m}
    (hleft : StrictMonoOn w {p | p.val < cut})
    (hright : StrictMonoOn w {p | cut ≤ p.val})
    (hd : w i.succ < w i.castSucc) :
    cut = i.val + 1 := by
  have hi : i.castSucc.val < cut := by
    apply lt_of_not_ge
    intro hl
    exact hd.not_gt
      (hright (a := i.castSucc) (b := i.succ) hl
        (hl.trans (Fin.le_def.mp i.castSucc_lt_succ.le)) i.castSucc_lt_succ)
  have hj : cut ≤ i.succ.val := by
    apply le_of_not_gt
    intro hr
    exact hd.not_gt
      (hleft (a := i.castSucc) (b := i.succ) ((Fin.lt_def.mp i.castSucc_lt_succ).trans hr) hr
        i.castSucc_lt_succ)
  change i.val < cut at hi
  change cut ≤ i.val + 1 at hj
  omega

/-- A nonidentity two-block word has exactly one adjacent descent. -/
theorem existsUnique_adjacentDescent_of_positionBlocks
    (hne : w ≠ Equiv.refl (Fin (m + 1))) (h : TwoIncreasingPositionBlocks w) :
    ∃! i : Fin m, w i.succ < w i.castSucc := by
  obtain ⟨cut, _, hleft, hright⟩ := h
  obtain ⟨i, hi⟩ := exists_adjacentDescent hne
  refine ⟨i, hi, fun j hj => Fin.ext ?_⟩
  have hcuti := positionBlock_cut_eq_of_adjacentDescent hleft hright hi
  have hcutj := positionBlock_cut_eq_of_adjacentDescent hleft hright hj
  omega

private theorem pOrder_of_cut {cut : ℕ}
    (hleft : StrictMonoOn w {i | i.val < cut})
    (hright : StrictMonoOn w {i | cut ≤ i.val}) :
    POrder (fun x => !positionColor w cut x) w := by
  intro x y
  have leftColor {z : Fin (m + 1)} (hz : (w.symm z).val < cut) :
      (!positionColor w cut z) = false := by simp [positionColor, hz]
  have rightColor {z : Fin (m + 1)} (hz : ¬ (w.symm z).val < cut) :
      (!positionColor w cut z) = true := by simp [positionColor, hz]
  by_cases hx : (w.symm x).val < cut <;> by_cases hy : (w.symm y).val < cut
  · have hxy : x < y ↔ w.symm x < w.symm y := by
      simpa only [Equiv.apply_symm_apply] using
        hleft.lt_iff_lt (a := w.symm x) (b := w.symm y) hx hy
    simp [leftColor hx, leftColor hy, hxy]
  · have hxy : w.symm x < w.symm y :=
      Fin.lt_def.mpr (hx.trans_le (le_of_not_gt hy))
    simp [leftColor hx, rightColor hy, hxy]
  · have hyx : w.symm y < w.symm x :=
      Fin.lt_def.mpr (hy.trans_le (le_of_not_gt hx))
    simp [rightColor hx, leftColor hy, not_lt_of_ge hyx.le]
  · have hxy : x < y ↔ w.symm x < w.symm y := by
      simpa only [Equiv.apply_symm_apply] using
        hright.lt_iff_lt (a := w.symm x) (b := w.symm y) (le_of_not_gt hx) (le_of_not_gt hy)
    simp [rightColor hx, rightColor hy, hxy]

/-- A positional ordering is realized by a two-block cut. Its labels carry the complement
of `positionColor`, which marks the first block `true`. -/
theorem pOrder_iff_cut :
    POrder color w ↔
      ∃ cut : ℕ, cut ≤ m + 1 ∧
        StrictMonoOn w {i | i.val < cut} ∧ StrictMonoOn w {i | cut ≤ i.val} ∧
        color = fun x => !positionColor w cut x := by
  constructor
  · intro h
    classical
    -- The first true position is the cut. Use the word length if every position is false.
    have hex : ∃ k : ℕ, k = m + 1 ∨ ∃ i : Fin (m + 1), i.val = k ∧ color (w i) = true :=
      ⟨m + 1, Or.inl rfl⟩
    let cut := Nat.find hex
    have hbound : cut ≤ m + 1 := Nat.find_min' hex (Or.inl rfl)
    have hfalse (i : Fin (m + 1)) : color (w i) = false ↔ i.val < cut := by
      constructor
      · intro hi
        apply lt_of_not_ge
        intro hcut
        rcases Nat.find_spec hex with he | ⟨j, hj, hcj⟩
        · have he' : cut = m + 1 := he
          exact i.isLt.not_ge (he'.symm.trans_le hcut)
        · have hj' : j.val = cut := hj
          have hjle : j ≤ i := Fin.le_def.mpr (hj'.trans_le hcut)
          exact (not_lt_of_ge hjle) ((pOrder_at_positions h i j).mpr (Or.inl ⟨hi, hcj⟩))
      · intro hi
        apply Bool.eq_false_of_ne_true
        intro ht
        exact hi.not_ge (Nat.find_min' hex (Or.inr ⟨i, rfl, ht⟩))
    have htrue (i : Fin (m + 1)) (hi : cut ≤ i.val) : color (w i) = true :=
      Bool.eq_true_of_ne_false (fun hc => ((hfalse i).mp hc).not_ge hi)
    have hmono {i j : Fin (m + 1)} (hij : i < j) (hc : color (w i) = color (w j)) :
        w i < w j := by
      rcases (pOrder_at_positions h i j).mp hij with hdiff | hsame
      · exact (Bool.false_ne_true (hdiff.1.symm.trans (hc.trans hdiff.2))).elim
      · exact hsame.2
    refine ⟨cut, hbound, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      exact hmono hij (((hfalse i).mpr hi).trans ((hfalse j).mpr hj).symm)
    · intro i hi j hj hij
      exact hmono hij ((htrue i hi).trans (htrue j hj).symm)
    · funext x
      by_cases hx : (w.symm x).val < cut
      · have hc := (hfalse (w.symm x)).mpr hx
        rw [Equiv.apply_symm_apply] at hc
        exact hc.trans (by simp [positionColor, hx])
      · have hc := htrue (w.symm x) (le_of_not_gt hx)
        rw [Equiv.apply_symm_apply] at hc
        exact hc.trans (by simp [positionColor, hx])
  · rintro ⟨cut, _, hleft, hright, rfl⟩
    exact pOrder_of_cut hleft hright

/-- The cut at the unique descent determines every bit of a nonidentity ordered word. -/
theorem pOrder_color_unique (hne : w ≠ Equiv.refl (Fin (m + 1)))
    (h : POrder color w) (hother : POrder other w) : color = other := by
  obtain ⟨i, hd⟩ := exists_adjacentDescent hne
  obtain ⟨cut, _, hleft, hright, hc⟩ := pOrder_iff_cut.mp h
  obtain ⟨cut', _, hleft', hright', hc'⟩ := pOrder_iff_cut.mp hother
  rw [hc, hc', positionBlock_cut_eq_of_adjacentDescent hleft hright hd,
    positionBlock_cut_eq_of_adjacentDescent hleft' hright' hd]

private theorem pOrder_positionBlocks (h : POrder color w) : TwoIncreasingPositionBlocks w := by
  obtain ⟨cut, hcut, hleft, hright, _⟩ := pOrder_iff_cut.mp h
  exact ⟨cut, hcut, hleft, hright⟩

private noncomputable def colorAtDescent (hroot : w 0 = 0)
    (hne : w ≠ Equiv.refl (Fin (m + 1))) (hblocks : TwoIncreasingPositionBlocks w) :
    {color : Fin (m + 1) → Bool // color 0 = false ∧ Crosses color ∧ POrder color w} := by
  have hdescent := (existsUnique_adjacentDescent_of_positionBlocks hne hblocks).exists
  let i := Classical.choose hdescent
  have hd : w i.succ < w i.castSucc := Classical.choose_spec hdescent
  let color := fun x => !positionColor w (i.val + 1) x
  have horder : POrder color w := by
    obtain ⟨cut, _, hleft, hright⟩ := hblocks
    have hcut := positionBlock_cut_eq_of_adjacentDescent hleft hright hd
    simpa only [hcut] using pOrder_of_cut hleft hright
  have hinv : w.symm 0 = 0 := w.symm_apply_eq.mpr hroot.symm
  have hzero : (w.symm 0).val < i.val + 1 := by
    rw [hinv]
    exact Nat.zero_lt_succ i.val
  have hcolorZero : color 0 = false := by
    simpa only [color, positionColor, Bool.not_eq_false_eq_eq_true, decide_eq_true_eq] using hzero
  exact ⟨color, hcolorZero, (pOrder_ne_identity_iff_crosses horder).mp hne, horder⟩

/-- Crossing labelings starting at zero decode bijectively to rooted nonidentity words
with two increasing position blocks. The inverse reads each value's block at the descent. -/
noncomputable def positionSideEquiv (m : ℕ) :
    {color : Fin (m + 1) → Bool // color 0 = false ∧ Crosses color} ≃
      {w : Equiv.Perm (Fin (m + 1)) //
        w 0 = 0 ∧ w ≠ Equiv.refl (Fin (m + 1)) ∧ TwoIncreasingPositionBlocks w} where
  toFun b :=
    let word := orderedWord b.val
    ⟨word.val, pOrder_root b.prop.1 word.prop,
      (pOrder_ne_identity_iff_crosses word.prop).mpr b.prop.2, pOrder_positionBlocks word.prop⟩
  invFun word :=
    let color := colorAtDescent word.prop.1 word.prop.2.1 word.prop.2.2
    ⟨color.val, color.prop.1, color.prop.2.1⟩
  left_inv b := by
    apply Subtype.ext
    let word := orderedWord b.val
    have hroot := pOrder_root b.prop.1 word.prop
    have hne := (pOrder_ne_identity_iff_crosses word.prop).mpr b.prop.2
    have hblocks := pOrder_positionBlocks word.prop
    exact pOrder_color_unique hne (colorAtDescent hroot hne hblocks).prop.2.2 word.prop
  right_inv word := by
    apply Subtype.ext
    let color := colorAtDescent word.prop.1 word.prop.2.1 word.prop.2.2
    exact word_eq_of_pOrder (orderedWord color.val).prop color.prop.2.2

/-- The position decoder actually reads the labels in `POrder`. -/
theorem pOrder_positionSideEquiv (m : ℕ)
    (b : {color : Fin (m + 1) → Bool // color 0 = false ∧ Crosses color}) :
    POrder b.val ((positionSideEquiv m) b).val :=
  (orderedWord b.val).prop

/-- The positional successor cutoff criteria in the label colors of `POrder`. -/
theorem pOrder_successor_cutoffs (hzero : color 0 = false) (h : POrder color w) :
    (AvoidsDecreasing (successorOfWord w) 3 ↔
      ¬ HasLongInternalRun color ∧ ¬ (color (Fin.last m) = true ∧ Crosses color)) ∧
    (AvoidsDecreasing (successorOfWord w) 4 ↔
      ¬ (HasLongInternalRun color ∧ color (Fin.last m) = true)) := by
  obtain ⟨cut, _, hleft, hright, hc⟩ := pOrder_iff_cut.mp h
  have heq (a b : Fin (m + 1)) :
      positionColor w cut a = positionColor w cut b ↔ color a = color b := by
    rw [hc, Bool.not_inj_iff]
  have htrue (x : Fin (m + 1)) : positionColor w cut x = false ↔ color x = true := by
    rw [hc, Bool.not_eq_true_eq_eq_false]
  have hfalse (x : Fin (m + 1)) : positionColor w cut x = true ↔ color x = false := by
    rw [hc, Bool.not_eq_false_eq_eq_true]
  have hrun : HasLongInternalRun (positionColor w cut) ↔ HasLongInternalRun color := by
    simp only [HasLongInternalRun, ne_eq, heq]
  have hcross : PositionColorCrosses (positionColor w cut) ↔ Crosses color := by
    simp only [PositionColorCrosses, Crosses, htrue, hfalse]
  simpa only [hrun, htrue, hcross] using
    positionBlock_successor_cutoffs (pOrder_root hzero h) hleft hright

/-- Value-interval shuffles are exactly the inverses of position-block words. -/
theorem shufflesIncreasingValueIntervals_iff_symm_positionBlocks {n : ℕ}
    (w : Equiv.Perm (Fin n)) :
    ShufflesIncreasingValueIntervals w ↔ TwoIncreasingPositionBlocks w.symm := by
  rw [shufflesIncreasingValueIntervals_iff_inversion_cut w.injective,
    twoIncreasingPositionBlocks_iff_inversion_cut w.symm.injective]
  constructor
  · rintro ⟨cut, hcut, h⟩
    refine ⟨cut, hcut, ?_⟩
    intro a b hab
    have hinv : WordInversion w (w.symm b) (w.symm a) :=
      ⟨hab.2, by simpa only [Equiv.apply_symm_apply] using hab.1⟩
    simpa only [Equiv.apply_symm_apply] using h hinv
  · rintro ⟨cut, hcut, h⟩
    refine ⟨cut, hcut, ?_⟩
    intro a b hab
    have hinv : WordInversion w.symm (w b) (w a) :=
      ⟨hab.2, by simpa only [Equiv.symm_apply_apply] using hab.1⟩
    exact h hinv

private def positionToValue (m : ℕ) :
    {w : Equiv.Perm (Fin (m + 1)) //
        w 0 = 0 ∧ w ≠ Equiv.refl (Fin (m + 1)) ∧ TwoIncreasingPositionBlocks w} ≃
      {w : Equiv.Perm (Fin (m + 1)) //
        w 0 = 0 ∧ w ≠ Equiv.refl (Fin (m + 1)) ∧ ShufflesIncreasingValueIntervals w} :=
  (Equiv.symmEquiv (Fin (m + 1)) (Fin (m + 1))).subtypeEquiv (fun w => by
    change (w 0 = 0 ∧ w ≠ Equiv.refl (Fin (m + 1)) ∧ TwoIncreasingPositionBlocks w) ↔
      w.symm 0 = 0 ∧ w.symm ≠ Equiv.refl (Fin (m + 1)) ∧ ShufflesIncreasingValueIntervals w.symm
    have hroot : w 0 = 0 ↔ w.symm 0 = 0 :=
      ⟨fun h => w.symm_apply_eq.mpr h.symm, fun h => w.eq_symm_apply.mp h.symm⟩
    have hne : w ≠ Equiv.refl (Fin (m + 1)) ↔ w.symm ≠ Equiv.refl (Fin (m + 1)) := by
      constructor
      · intro h he
        exact h (by
          simpa only [Equiv.symm_symm, Equiv.refl_symm] using
            congrArg (fun e : Equiv.Perm (Fin (m + 1)) => e.symm) he)
      · intro h he
        exact h (by rw [he, Equiv.refl_symm])
    rw [← hroot, ← hne, shufflesIncreasingValueIntervals_iff_symm_positionBlocks, Equiv.symm_symm])

/-- Inverting the position decoder gives the bijection for rooted nonidentity value-interval
shuffles. Here each bit describes the value interval of a position in the decoded word. -/
noncomputable def valueSideEquiv (m : ℕ) :
    {color : Fin (m + 1) → Bool // color 0 = false ∧ Crosses color} ≃
      {w : Equiv.Perm (Fin (m + 1)) //
        w 0 = 0 ∧ w ≠ Equiv.refl (Fin (m + 1)) ∧ ShufflesIncreasingValueIntervals w} :=
  (positionSideEquiv m).trans (positionToValue m)

/-- The value decoder is ordered by the input bits after inversion. Equivalently,
`pOrder_iff_cut` reads the bit at position `x` from the value of the decoded word at `x`. -/
theorem pOrder_symm_valueSideEquiv (m : ℕ)
    (b : {color : Fin (m + 1) → Bool // color 0 = false ∧ Crosses color}) :
    POrder b.val ((valueSideEquiv m) b).val.symm :=
  pOrder_positionSideEquiv m b

end ArcherCircular1432
