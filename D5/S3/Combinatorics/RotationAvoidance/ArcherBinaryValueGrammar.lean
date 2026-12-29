/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryValueGrammar
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherBinaryValueGrammar
   mirror-E: none(waiver:binary-value-grammar)
   anchors: [mathlib/module/Mathlib.Data.Finset.Max, mathlib/module/Mathlib.Data.List.OfFn]
   utility: none
   digest: Run obstructions and the binary grammar of the Archer value-side cutoffs. -/

import D5.S3.Combinatorics.RotationAvoidance.ArcherBinaryRunCounts
import D5.S3.Combinatorics.RotationAvoidance.ArcherPositionCutoffs
import D5.S3.Combinatorics.RotationAvoidance.ArcherValueBinaryCutoffs

/-! The value-side cutoff predicates recognize a binary grammar at terminal zero
and detect long internal runs at terminal one. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArcherCircular1432

open ArcherBinaryRunCounts (alternatingPairs exceptionWord)

variable {m : ℕ}

private theorem not_last_of_step {b r : Fin (m + 1)} (h : b.val + 1 = r.val) :
    b ≠ Fin.last m := by
  intro he
  rw [he, Fin.val_last] at h
  have := r.isLt
  omega

private theorem rotate_eq_of_step {b r : Fin (m + 1)} (h : b.val + 1 = r.val) :
    finRotate (m + 1) b = r :=
  Fin.ext ((coe_finRotate_of_ne_last (not_last_of_step h)).trans h)

private theorem internal_of_adjacent {color : Fin (m + 1) → Bool} {b : Fin (m + 1)}
    {s : Bool} (hb : b ≠ Fin.last m) (hbit : color b ≠ s)
    (hnext : color (finRotate (m + 1) b) ≠ s)
    {p q : Fin (m + 1)} (hpb : p < b) (hbq : b < q)
    (hp : color p = s) (hq : color q = s) : HasLongInternalRun color := by
  classical
  let before := Finset.univ.filter (fun i : Fin (m + 1) => i < b ∧ color i = s)
  let after := Finset.univ.filter (fun i : Fin (m + 1) => b < i ∧ color i = s)
  have memBefore {i : Fin (m + 1)} : i ∈ before ↔ i < b ∧ color i = s := by simp [before]
  have memAfter {i : Fin (m + 1)} : i ∈ after ↔ b < i ∧ color i = s := by simp [after]
  have hbefore : before.Nonempty := ⟨p, memBefore.mpr ⟨hpb, hp⟩⟩
  have hafter : after.Nonempty := ⟨q, memAfter.mpr ⟨hbq, hq⟩⟩
  let a := before.max' hbefore
  let c := after.min' hafter
  have haMem : a ∈ before := Finset.max'_mem before hbefore
  have hcMem : c ∈ after := Finset.min'_mem after hafter
  obtain ⟨hab, ha⟩ := memBefore.mp haMem
  obtain ⟨hbc, hc⟩ := memAfter.mp hcMem
  have habVal := Fin.lt_def.mp hab
  have hbcVal := Fin.lt_def.mp hbc
  have hrc : b.val + 1 < c.val := by
    by_contra hn
    have he : finRotate (m + 1) b = c := Fin.ext ((coe_finRotate_of_ne_last hb).trans (by omega))
    exact hnext (by simpa only [he] using hc)
  refine ⟨a, c, by omega, ha.trans hc.symm, ?_⟩
  intro z haz hzc hz
  rw [ha] at hz
  rcases lt_trichotomy z b with hzb | rfl | hbz
  · have hza : z ≤ a := Finset.le_max' before z (memBefore.mpr ⟨hzb, hz⟩)
    exact haz.not_ge hza
  · exact hbit hz
  · have hcz : c ≤ z := Finset.min'_le after z (memAfter.mpr ⟨hbz, hz⟩)
    exact hzc.not_ge hcz

/-- With endpoints zero and one, the two value-side obstructions detect precisely the
long runs with flanks on both sides. -/
theorem length_four_value_long_iff {color : Fin (m + 1) → Bool}
    (hzero : color 0 = false) (hlast : color (Fin.last m) = true) :
    (ValueLongLow color ∨ ValueLongHigh color) ↔ HasLongInternalRun color := by
  constructor
  · rintro (⟨p, b, hpb, hp, hb, hbit, hnext⟩ |
      ⟨b, p, _, hbp, _, hp, _, hb, hbit, hnext⟩)
    · exact internal_of_adjacent hb (Bool.ne_true_of_eq_false hbit)
        (Bool.ne_true_of_eq_false hnext) hpb (b.le_last.lt_of_ne hb) hp hlast
    · have h0b : 0 < b := Fin.pos_iff_ne_zero.mpr (by
        intro he
        rw [he, hzero] at hbit
        exact Bool.false_ne_true hbit)
      exact internal_of_adjacent hb (Bool.ne_false_of_eq_true hbit)
        (Bool.ne_false_of_eq_true hnext) h0b hbp hzero hp
  · rintro ⟨a, c, hgap, hsame, hinterior⟩
    have hbound := c.isLt
    let b : Fin (m + 1) := ⟨a.val + 1, by omega⟩
    let r : Fin (m + 1) := ⟨a.val + 2, by omega⟩
    have hstep : b.val + 1 = r.val := rfl
    have hab : a < b := Fin.lt_def.mpr (by dsimp [b]; omega)
    have hbc : b < c := Fin.lt_def.mpr (by dsimp [b]; omega)
    have har : a < r := Fin.lt_def.mpr (by dsimp [r]; omega)
    have hrc : r < c := Fin.lt_def.mpr hgap
    have hbit := Bool.eq_not_of_ne (hinterior b hab hbc)
    have hnext : color (finRotate (m + 1) b) = !(color a) := by
      rw [rotate_eq_of_step hstep]
      exact Bool.eq_not_of_ne (hinterior r har hrc)
    cases ha : color a with
    | false =>
      have hc : color c = false := hsame.symm.trans ha
      have hclast : c < Fin.last m := c.le_last.lt_of_ne (fun he =>
        Bool.false_ne_true (hc.symm.trans (by simpa only [he] using hlast)))
      exact Or.inr ⟨b, c, Fin.last m, hbc, hclast, hc, hlast, not_last_of_step hstep,
        by simpa [ha] using hbit,
        by simpa [ha] using hnext⟩
    | true =>
      exact Or.inl ⟨a, b, hab, ha, not_last_of_step hstep,
        by simpa [ha] using hbit,
        by simpa [ha] using hnext⟩

private theorem parity_step (i : ℕ) :
    decide ((i + 1) % 2 = 0) = !(decide (i % 2 = 0)) := by
  by_cases hi : i % 2 = 0
  · simp [hi, show (i + 1) % 2 ≠ 0 by omega]
  · simp [hi, show (i + 1) % 2 = 0 by omega]

private def valueBit (first tail last i : ℕ) : Bool :=
  if i < first then false
  else if i < tail then decide ((i - first) % 2 = 0)
  else decide (i < last)

private theorem length_alternatingPairs (q : ℕ) : (alternatingPairs q).length = 2 * q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [alternatingPairs, List.length_cons, ih]
    omega

private theorem length_valuePrefix (a q d : ℕ) :
    (exceptionWord a q d).length = a + 1 + 2 * q + (d + 1) := by
  simp only [exceptionWord, List.length_append, List.length_replicate, length_alternatingPairs]
  omega

private theorem get_alternatingPairs (q i : ℕ) :
    (alternatingPairs q)[i]? = if i < 2 * q then some (decide (i % 2 = 0)) else none := by
  induction q generalizing i with
  | zero => simp [alternatingPairs]
  | succ q ih =>
    cases i with
    | zero =>
      rw [if_pos (show 0 < 2 * (q + 1) by omega)] <;> rfl
    | succ i =>
      cases i with
      | zero =>
        rw [if_pos (show 1 < 2 * (q + 1) by omega)] <;> rfl
      | succ i =>
        simp only [alternatingPairs, List.getElem?_cons_succ, ih]
        have hlt : i + 1 + 1 < 2 * (q + 1) ↔ i < 2 * q := by omega
        have hmod : (i + 1 + 1) % 2 = i % 2 := by omega
        by_cases h : i < 2 * q
        · rw [ite_eq_left h, ite_eq_left (hlt.mpr h)]
          exact congrArg (fun k : ℕ => some (decide (k = 0))) hmod.symm
        · have h' : ¬ i + 1 + 1 < 2 * (q + 1) := by
            intro hh
            exact h (hlt.mp hh)
          rw [ite_eq_right h, ite_eq_right h']

private theorem get_valueWord (a q d i : ℕ) :
    (exceptionWord a q d ++ [false])[i]? =
      if i < a + 1 + 2 * q + (d + 1) + 1 then
        some (valueBit (a + 1) (a + 1 + 2 * q) (a + 1 + 2 * q + (d + 1)) i)
      else none := by
  let last := a + 1 + 2 * q + (d + 1)
  have hlen : (exceptionWord a q d).length = last := length_valuePrefix a q d
  change (exceptionWord a q d ++ [false])[i]? = if i < last + 1 then
    some (valueBit (a + 1) (a + 1 + 2 * q) last i) else none
  by_cases hi : i < last
  · have hprefix : i < (exceptionWord a q d).length := by
      rw [hlen]
      exact hi
    rw [List.getElem?_append_left hprefix, if_pos (by omega : i < last + 1)]
    unfold exceptionWord valueBit
    rw [List.getElem?_append, List.length_replicate]
    by_cases hfirst : i < a + 1
    · simp only [if_pos hfirst, List.getElem?_replicate_of_lt hfirst]
    · rw [if_neg hfirst, if_neg hfirst, List.getElem?_append, length_alternatingPairs]
      by_cases htail : i < a + 1 + 2 * q
      · rw [if_pos htail, if_pos (by omega : i - (a + 1) < 2 * q),
          get_alternatingPairs, if_pos (by omega : i - (a + 1) < 2 * q)]
      · rw [if_neg htail, if_neg (by omega : ¬ i - (a + 1) < 2 * q)]
        have hd : i - (a + 1) - 2 * q < d + 1 := by dsimp [last] at hi; omega
        simp only [List.getElem?_replicate_of_lt hd, hi, decide_true]
  · have hprefix : (exceptionWord a q d).length ≤ i := by
      rw [hlen]
      exact Nat.le_of_not_gt hi
    rw [List.getElem?_append_right hprefix, hlen, List.getElem?_singleton]
    by_cases he : i = last
    · have hfirst : ¬ last < a + 1 := by dsimp [last]; omega
      have htail : ¬ last < a + 1 + 2 * q := by dsimp [last]; omega
      simp [he, valueBit, hfirst, htail]
    · have hsub : i - last ≠ 0 := by omega
      have hbound : ¬ i < last + 1 := by omega
      simp only [if_neg hsub, if_neg hbound]

private theorem valueWord_iff_eq_bits (color : Fin (m + 1) → Bool) (a q d : ℕ)
    (hlen : a + 1 + 2 * q + (d + 1) = m) :
    List.ofFn color = exceptionWord a q d ++ [false] ↔
      ∀ i : Fin (m + 1), color i = valueBit (a + 1) (a + 1 + 2 * q) m i.val := by
  constructor
  · intro h i
    have hi := congrArg (fun bits : List Bool => bits[i.val]?) h
    simpa only [List.getElem?_ofFn, get_valueWord, hlen, dif_pos i.isLt, if_pos i.isLt,
      Option.some.injEq] using hi
  · intro h
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_ofFn, get_valueWord, hlen]
    by_cases hi : i < m + 1
    · rw [dif_pos hi, if_pos hi, h ⟨i, hi⟩]
    · rw [dif_neg hi, if_neg hi]

private theorem valueBit_middle {first q last i : ℕ}
    (hfirst : first ≤ i) (htail : i ≤ first + 2 * q) (hlast : first + 2 * q < last) :
    valueBit first (first + 2 * q) last i = decide ((i - first) % 2 = 0) := by
  unfold valueBit
  rw [if_neg (by omega : ¬ i < first)]
  by_cases hi : i < first + 2 * q
  · rw [if_pos hi]
  · have hmod : (i - first) % 2 = 0 := by omega
    simp only [if_neg hi, show i < last by omega, hmod, decide_true]

private theorem endpoints_and_no_obstructions_of_valueWord (color : Fin (m + 1) → Bool)
    {a q d : ℕ} (hw : List.ofFn color = exceptionWord a q d ++ [false]) :
    color 0 = false ∧ Crosses color ∧ color (Fin.last m) = false ∧
      ¬ ValueLongLow color ∧ ¬ ValueLongHigh color := by
  have hlen := congrArg List.length hw
  simp only [List.length_ofFn, List.length_append, length_valuePrefix, List.length_singleton] at hlen
  have hsize : a + 1 + 2 * q + (d + 1) = m := by omega
  have hbits := (valueWord_iff_eq_bits color a q d hsize).mp hw
  have htail : a + 1 + 2 * q < m := by omega
  have hzero : color 0 = false := by simp [hbits, valueBit]
  have hlast : color (Fin.last m) = false := by
    rw [hbits, Fin.val_last]
    simp [valueBit, show ¬ m < a + 1 by omega, show ¬ m < a + 1 + 2 * q by omega]
  have before {i : Fin (m + 1)} (hi : i.val < a + 1) : color i = false := by
    rw [hbits]
    simp only [valueBit, if_pos hi]
  have after {i : Fin (m + 1)} (hi : a + 1 + 2 * q ≤ i.val) (him : i.val < m) :
      color i = true := by
    rw [hbits]
    simp only [valueBit, if_neg (show ¬ i.val < a + 1 by omega), if_neg (not_lt.mpr hi),
      him, decide_true]
  have different {b : Fin (m + 1)} (hb : b ≠ Fin.last m)
      (hfirst : a + 1 ≤ b.val) (hmid : b.val < a + 1 + 2 * q) :
      color (finRotate (m + 1) b) ≠ color b := by
    have hstep := coe_finRotate_of_ne_last hb
    have hnextFirst : a + 1 ≤ (finRotate (m + 1) b).val := by omega
    have hnextTail : (finRotate (m + 1) b).val ≤ a + 1 + 2 * q := by omega
    rw [hbits (finRotate (m + 1) b), hbits b, valueBit_middle hnextFirst hnextTail htail,
      valueBit_middle hfirst hmid.le htail, hstep]
    have he : b.val + 1 - (a + 1) = b.val - (a + 1) + 1 := by omega
    rw [he, parity_step]
    cases decide ((b.val - (a + 1)) % 2 = 0) <;> decide
  let t : Fin (m + 1) := ⟨a + 1 + 2 * q, by omega⟩
  have ht : color t = true := after (i := t) le_rfl htail
  refine ⟨hzero, ⟨t, Fin.last m, Fin.lt_def.mpr htail, ht, hlast⟩, hlast, ?_, ?_⟩
  · rintro ⟨p, b, hpb, hp, hb, hbit, hnext⟩
    have hpfirst : a + 1 ≤ p.val := by
      by_contra hn
      exact Bool.false_ne_true ((before (i := p) (by omega)).symm.trans hp)
    have hpbVal := Fin.lt_def.mp hpb
    have hbm : b.val < m := Fin.lt_def.mp (b.le_last.lt_of_ne hb)
    have hmid : b.val < a + 1 + 2 * q := by
      by_contra hn
      exact Bool.false_ne_true (hbit.symm.trans (after (i := b) (by omega) hbm))
    exact different hb (by omega) hmid (hnext.trans hbit.symm)
  · rintro ⟨b, p, q', hbp, hpq, hp, _, hb, hbit, hnext⟩
    have hfirst : a + 1 ≤ b.val := by
      by_contra hn
      exact Bool.false_ne_true ((before (i := b) (by omega)).symm.trans hbit)
    have hbpVal := Fin.lt_def.mp hbp
    have hpqVal := Fin.lt_def.mp hpq
    have hqbound := q'.isLt
    have hpm : p.val < m := by omega
    have hpmid : p.val < a + 1 + 2 * q := by
      by_contra hn
      exact Bool.false_ne_true (hp.symm.trans (after (i := p) (by omega) hpm))
    exact different hb hfirst (by omega) (hnext.trans hbit.symm)

private theorem valueWord_of_no_obstructions (color : Fin (m + 1) → Bool)
    (hzero : color 0 = false) (hcross : Crosses color) (hlast : color (Fin.last m) = false)
    (hlow : ¬ ValueLongLow color) (hhigh : ¬ ValueLongHigh color) :
    ArcherBinaryRunCounts.IsValueLengthThree (List.ofFn color) := by
  classical
  obtain ⟨x, y, hxy, hx, _⟩ := hcross
  have htrue : ∃ i, color i = true := ⟨x, hx⟩
  let a := Fin.find (fun i => color i = true) htrue
  have ha : color a = true := Fin.find_spec htrue
  have ha0 : a ≠ 0 := by
    intro he
    rw [he, hzero] at ha
    exact Bool.false_ne_true ha
  have hapos : 0 < a.val := Fin.lt_def.mp (Fin.pos_iff_ne_zero.mpr ha0)
  have ham : a.val < m := by
    have hax : a ≤ x := Fin.find_le_of_pos htrue hx
    have hxyVal := Fin.lt_def.mp hxy
    have hybound := y.isLt
    have haxVal := Fin.le_def.mp hax
    omega
  let zeros := Finset.univ.filter (fun i : Fin (m + 1) => i.val < m ∧ color i = false)
  have memZeros {i : Fin (m + 1)} : i ∈ zeros ↔ i.val < m ∧ color i = false := by simp [zeros]
  have hzeros : zeros.Nonempty := ⟨0, memZeros.mpr ⟨by simpa only [Fin.val_zero] using
    (show 0 < m by omega), hzero⟩⟩
  let c := zeros.max' hzeros
  have hc : c.val < m ∧ color c = false := memZeros.mp (Finset.max'_mem zeros hzeros)
  let t : ℕ := c.val + 1
  have htm : t < m := by
    by_contra hn
    have heVal : c.val + 1 = m := by
      have hcVal := hc.1
      dsimp [t] at hn
      omega
    have he : c.val + 1 = (Fin.last m).val := heVal
    have hle : a ≤ c := Fin.le_def.mpr (by omega)
    have hac : a < c := hle.lt_of_ne (fun h =>
      Bool.false_ne_true (hc.2.symm.trans (by simpa only [h] using ha)))
    exact hlow ⟨a, c, hac, ha, not_last_of_step he, hc.2,
      (congrArg color (rotate_eq_of_step he)).trans hlast⟩
  have before {i : Fin (m + 1)} (hi : i.val < a.val) : color i = false :=
    Bool.eq_false_of_ne_true (Fin.find_min htrue (Fin.lt_def.mpr hi))
  have after {i : Fin (m + 1)} (hi : t ≤ i.val) (him : i.val < m) : color i = true := by
    apply Bool.eq_true_of_ne_false
    intro h
    have hle := Fin.le_def.mp (Finset.le_max' zeros i (memZeros.mpr ⟨him, h⟩))
    dsimp [t] at hi
    omega
  let tail : Fin (m + 1) := ⟨t, by omega⟩
  have ht : color tail = true := after (i := tail) le_rfl htm
  have hat : a.val ≤ t := by
    by_contra hn
    have htailBefore : tail.val < a.val := by
      change t < a.val
      omega
    exact Bool.false_ne_true ((before (i := tail) htailBefore).symm.trans ht)
  -- Every edge from the first one to the final one run changes color.
  have different {b r : Fin (m + 1)} (hstep : b.val + 1 = r.val)
      (hab : a.val ≤ b.val) (hbt : b.val < t) : color r ≠ color b := by
    intro h
    have hrot := congrArg color (rotate_eq_of_step hstep)
    cases hb : color b with
    | false =>
      have hab' : a < b := (Fin.le_def.mpr hab).lt_of_ne (fun he =>
        Bool.false_ne_true (hb.symm.trans (by simpa only [he] using ha)))
      exact hlow ⟨a, b, hab', ha, not_last_of_step hstep, hb,
        hrot.trans (by simpa only [hb] using h)⟩
    | true =>
      have hbc : b < c := by
        have hle : b ≤ c := Fin.le_def.mpr (by dsimp [t] at hbt; omega)
        exact hle.lt_of_ne (fun he =>
          Bool.false_ne_true (hc.2.symm.trans (by simpa only [he] using hb)))
      have hct : c < tail := Fin.lt_def.mpr (by change c.val < c.val + 1; omega)
      exact hhigh ⟨b, c, tail, hbc, hct, hc.2, ht, not_last_of_step hstep, hb,
        hrot.trans (by simpa only [hb] using h)⟩
  have parity (j : ℕ) (hj : a.val + j ≤ t) :
      color ⟨a.val + j, by omega⟩ = decide (j % 2 = 0) := by
    induction j with
    | zero =>
      change color ⟨a.val, a.isLt⟩ = true
      exact ha
    | succ j ih =>
      have hj' : a.val + j ≤ t := by omega
      let b : Fin (m + 1) := ⟨a.val + j, by omega⟩
      let r : Fin (m + 1) := ⟨a.val + (j + 1), by omega⟩
      have hstep : b.val + 1 = r.val := rfl
      have hdiff := different hstep (by dsimp [b]; omega) (by dsimp [b]; omega)
      change color r = decide ((j + 1) % 2 = 0)
      have hb : color b = decide (j % 2 = 0) := ih hj'
      rw [Bool.eq_not_of_ne hdiff, hb, parity_step]
  have mid {i : Fin (m + 1)} (hai : a.val ≤ i.val) (hit : i.val ≤ t) :
      color i = decide ((i.val - a.val) % 2 = 0) := by
    have he : a.val + (i.val - a.val) = i.val := by omega
    have hi := parity (i.val - a.val) (by rw [he]; exact hit)
    have hbound : a.val + (i.val - a.val) < m + 1 := he.symm ▸ i.isLt
    have heq : (⟨a.val + (i.val - a.val), hbound⟩ : Fin (m + 1)) = i := Fin.ext he
    rwa [heq] at hi
  have heven : (t - a.val) % 2 = 0 := by
    have he := mid (i := tail) hat le_rfl
    change color tail = decide ((t - a.val) % 2 = 0) at he
    exact of_decide_eq_true (he.symm.trans ht)
  let q := (t - a.val) / 2
  have ha' : (a.val - 1) + 1 = a.val := by omega
  have ht' : (a.val - 1) + 1 + 2 * q = t := by dsimp [q]; omega
  have hsize : (a.val - 1) + 1 + 2 * q + ((m - t - 1) + 1) = m := by omega
  refine ⟨a.val - 1, q, m - t - 1, (valueWord_iff_eq_bits color _ _ _ hsize).mpr ?_⟩
  intro i
  rw [ht', ha']
  by_cases hi : i.val < a.val
  · simpa only [valueBit, if_pos hi] using before (i := i) hi
  · by_cases hit : i.val < t
    · simpa only [valueBit, if_neg hi, if_pos hit] using mid (i := i) (by omega) hit.le
    · by_cases him : i.val < m
      · simpa only [valueBit, if_neg hi, if_neg hit, him, decide_true] using
          after (i := i) (by omega) him
      · have hilast : i = Fin.last m := Fin.ext (by
          rw [Fin.val_last]
          have := i.isLt
          omega)
        have hibit := hlast
        rw [← hilast] at hibit
        simpa only [valueBit, if_neg hi, if_neg hit, him, decide_false] using hibit

/-- A crossing value word with initial and terminal zeros and no run obstructions is exactly
an initial zero run, alternating pairs, a final one run, and a single terminal zero. -/
theorem value_three_grammar_iff (color : Fin (m + 1) → Bool) :
    ArcherBinaryRunCounts.IsValueLengthThree (List.ofFn color) ↔
      color 0 = false ∧ Crosses color ∧ color (Fin.last m) = false ∧
        ¬ ValueLongLow color ∧ ¬ ValueLongHigh color := by
  constructor
  · rintro ⟨a, q, d, hw⟩
    exact endpoints_and_no_obstructions_of_valueWord color hw
  · rintro ⟨hzero, hcross, hlast, hlow, hhigh⟩
    exact valueWord_of_no_obstructions color hzero hcross hlast hlow hhigh

end ArcherCircular1432
