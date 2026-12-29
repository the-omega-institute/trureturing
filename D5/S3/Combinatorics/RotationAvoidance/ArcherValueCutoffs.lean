/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs
   mirror-E: none(waiver:value-interval-successor-conditions)
   anchors: [mathlib/module/Mathlib.Logic.Equiv.Fin.Rotate]
   utility: none
   digest: Decreasing successor patterns in a shuffle of two increasing value intervals. -/

import D5.S3.Combinatorics.RotationAvoidance.ArcherRootedCycleBridge
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases

/-! Successor patterns of length three and four in minimum-rooted shuffles of two
increasing value intervals. Ordinary edges are classified by their source and destination
intervals. The edge returning to the root is handled separately. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArcherCircular1432

section ValueIntervals

variable {m : ℕ} {w : Equiv.Perm (Fin (m + 1))} {cut : ℕ}

/-- The lower interval has side zero and the upper interval has side one. -/
def valueIntervalSide (w : Equiv.Perm (Fin (m + 1))) (cut : ℕ)
    (i : Fin (m + 1)) : ℕ :=
  if (w i).val < cut then 0 else 1

/-- An ordinary edge has the given source and destination sides and does not wrap to zero. -/
def OrdinaryValueIntervalEdge (w : Equiv.Perm (Fin (m + 1))) (cut : ℕ)
    (i : Fin (m + 1)) (source target : ℕ) : Prop :=
  i ≠ Fin.last m ∧ valueIntervalSide w cut i = source ∧
    valueIntervalSide w cut (finRotate (m + 1) i) = target

/-- An adjacent pair of low positions occurs after a high position.
The terminal low run is included when it follows a high position. -/
def HasNoninitialLongLowRun (w : Equiv.Perm (Fin (m + 1))) (cut : ℕ) : Prop :=
  ∃ p b : Fin (m + 1), p < b ∧ valueIntervalSide w cut p = 1 ∧
    OrdinaryValueIntervalEdge w cut b 0 0

/-- An adjacent pair of high positions is followed by a low position and then a high position.
The initial high run is included when another high run follows it. -/
def HasNonfinalLongHighRun (w : Equiv.Perm (Fin (m + 1))) (cut : ℕ) : Prop :=
  ∃ b p q : Fin (m + 1), b < p ∧ p < q ∧ valueIntervalSide w cut p = 0 ∧
    valueIntervalSide w cut q = 1 ∧ OrdinaryValueIntervalEdge w cut b 1 1

local notation "dst" => finRotate (m + 1)
local notation "side" => valueIntervalSide w cut
local notation "edge" => OrdinaryValueIntervalEdge w cut

private theorem side_le_one (i : Fin (m + 1)) : side i ≤ 1 := by
  by_cases hi : (w i).val < cut <;> simp [valueIntervalSide, hi]

private theorem side_zero_iff {i : Fin (m + 1)} : side i = 0 ↔ (w i).val < cut := by
  by_cases hi : (w i).val < cut <;> simp [valueIntervalSide, hi]

private theorem side_one_iff {i : Fin (m + 1)} : side i = 1 ↔ cut ≤ (w i).val := by
  by_cases hi : (w i).val < cut
  · simp [valueIntervalSide, hi, hi.not_ge]
  · simp [valueIntervalSide, hi, Nat.le_of_not_gt hi]

private theorem low_lt_high {a b : Fin (m + 1)} (ha : side a = 0) (hb : side b = 1) :
    w a < w b :=
  Fin.lt_def.mpr ((side_zero_iff.mp ha).trans_le (side_one_iff.mp hb))

private theorem root_low_of_low (hroot : w 0 = 0) {i : Fin (m + 1)} (hi : side i = 0) :
    side 0 = 0 := by
  apply side_zero_iff.mpr
  rw [hroot, Fin.val_zero]
  exact (Nat.zero_le (w i).val).trans_lt (side_zero_iff.mp hi)

private theorem ordinary_lt_dst {i : Fin (m + 1)} (hi : i ≠ Fin.last m) : i < dst i := by
  simp only [Fin.lt_def, coe_finRotate_of_ne_last hi]
  omega

private theorem ordinary_dst_lt_iff {a b : Fin (m + 1)}
    (ha : a ≠ Fin.last m) (hb : b ≠ Fin.last m) : dst a < dst b ↔ a < b := by
  simp only [Fin.lt_def, coe_finRotate_of_ne_last ha, coe_finRotate_of_ne_last hb]
  omega

private theorem ordinary_dst_lt_of_side_ne {a b : Fin (m + 1)} (ha : a ≠ Fin.last m)
    (hab : a < b) (hne : side (dst a) ≠ side b) : dst a < b := by
  have hle : dst a ≤ b := Fin.le_def.mpr (by
    rw [coe_finRotate_of_ne_last ha]
    exact Fin.lt_def.mp hab)
  exact hle.lt_of_ne (fun he => hne (congrArg side he))

variable
  (hlow : StrictMonoOn w {i | (w i).val < cut})
  (hhigh : StrictMonoOn w {i | cut ≤ (w i).val})

include hlow hhigh in
private theorem value_lt_iff_sides {a b : Fin (m + 1)} :
    w a < w b ↔ side a < side b ∨ (side a = side b ∧ a < b) := by
  by_cases ha : (w a).val < cut <;> by_cases hb : (w b).val < cut
  · simpa [valueIntervalSide, ha, hb] using hlow.lt_iff_lt (a := a) (b := b) ha hb
  · have hab : w a < w b := Fin.lt_def.mpr (ha.trans_le (Nat.le_of_not_gt hb))
    simp [valueIntervalSide, ha, hb, hab]
  · have hab : ¬ w a < w b :=
      (Fin.lt_def.mpr (hb.trans_le (Nat.le_of_not_gt ha))).not_gt
    simp [valueIntervalSide, ha, hb, hab]
  · simpa [valueIntervalSide, ha, hb] using
      hhigh.lt_iff_lt (a := a) (b := b) (Nat.le_of_not_gt ha) (Nat.le_of_not_gt hb)

include hlow hhigh in
private theorem same_side_value_lt_iff {a b : Fin (m + 1)} (h : side a = side b) :
    w a < w b ↔ a < b := by
  rw [value_lt_iff_sides hlow hhigh (a := a) (b := b), h]
  simp

include hlow hhigh in
private theorem ordinary_inversion_iff {a b : Fin (m + 1)}
    (ha : a ≠ Fin.last m) (hb : b ≠ Fin.last m) :
    (w a < w b ∧ w (dst b) < w (dst a)) ↔
      (side a < side b ∧ side (dst b) < side (dst a)) ∨
      (side a = side b ∧ a < b ∧ side (dst b) < side (dst a)) ∨
      (side a < side b ∧ side (dst b) = side (dst a) ∧ b < a) := by
  rw [value_lt_iff_sides hlow hhigh (a := a) (b := b),
    value_lt_iff_sides hlow hhigh (a := dst b) (b := dst a), ordinary_dst_lt_iff hb ha]
  constructor
  · rintro ⟨hs | ⟨hs, hab⟩, hd | ⟨hd, hba⟩⟩
    · exact Or.inl ⟨hs, hd⟩
    · exact Or.inr (Or.inr ⟨hs, hd, hba⟩)
    · exact Or.inr (Or.inl ⟨hs, hab, hd⟩)
    · exact (hab.not_gt hba).elim
  · rintro (⟨hs, hd⟩ | ⟨hs, hab, hd⟩ | ⟨hs, hd, hba⟩)
    · exact ⟨Or.inl hs, Or.inl hd⟩
    · exact ⟨Or.inr ⟨hs, hab⟩, Or.inl hd⟩
    · exact ⟨Or.inl hs, Or.inr ⟨hd, hba⟩⟩

include hlow hhigh in
private theorem ordinary_rank_lt {a b : Fin (m + 1)}
    (ha : a ≠ Fin.last m) (hb : b ≠ Fin.last m)
    (hs : w a < w b) (ht : w (dst b) < w (dst a)) :
    side a + 1 - side (dst a) < side b + 1 - side (dst b) := by
  have hda := side_le_one (w := w) (cut := cut) (dst a)
  have hdb := side_le_one (w := w) (cut := cut) (dst b)
  rcases (ordinary_inversion_iff hlow hhigh ha hb).mp ⟨hs, ht⟩ with
    ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

include hlow hhigh in
/-- In increasing source-value order, an ordinary decreasing triple has types
`LH, LL, HL` or `LH, HH, HL`. The position inequalities compare the sources or
destinations that lie on the same side of the cut. -/
theorem decreasing_ordinary_valueInterval_triple_iff {a b c : Fin (m + 1)}
    (ha : a ≠ Fin.last m) (hb : b ≠ Fin.last m) (hc : c ≠ Fin.last m) :
    (w a < w b ∧ w b < w c ∧ w (dst c) < w (dst b) ∧ w (dst b) < w (dst a)) ↔
      (edge a 0 1 ∧ edge b 0 0 ∧ edge c 1 0 ∧ a < b ∧ c < b) ∨
      (edge a 0 1 ∧ edge b 1 1 ∧ edge c 1 0 ∧ b < a ∧ b < c) := by
  constructor
  · rintro ⟨hab, hbc, hdc, hdb⟩
    have hrab := ordinary_rank_lt hlow hhigh ha hb hab hdb
    have hrbc := ordinary_rank_lt hlow hhigh hb hc hbc hdc
    have hsa := side_le_one (w := w) (cut := cut) a
    have hsb := side_le_one (w := w) (cut := cut) b
    have hsc := side_le_one (w := w) (cut := cut) c
    have hta := side_le_one (w := w) (cut := cut) (dst a)
    have htb := side_le_one (w := w) (cut := cut) (dst b)
    have htc := side_le_one (w := w) (cut := cut) (dst c)
    have htypes : side a = 0 ∧ side (dst a) = 1 ∧ side c = 1 ∧ side (dst c) = 0 ∧
        ((side b = 0 ∧ side (dst b) = 0) ∨ (side b = 1 ∧ side (dst b) = 1)) := by omega
    obtain ⟨has, hat, hcs, hct, ⟨hbs, hbt⟩ | ⟨hbs, hbt⟩⟩ := htypes
    · have habPos := (same_side_value_lt_iff hlow hhigh (has.trans hbs.symm)).mp hab
      have hcbDst := (same_side_value_lt_iff hlow hhigh (hct.trans hbt.symm)).mp hdc
      exact Or.inl ⟨⟨ha, has, hat⟩, ⟨hb, hbs, hbt⟩, ⟨hc, hcs, hct⟩, habPos,
        (ordinary_dst_lt_iff hc hb).mp hcbDst⟩
    · have hbaDst := (same_side_value_lt_iff hlow hhigh (hbt.trans hat.symm)).mp hdb
      have hbcPos := (same_side_value_lt_iff hlow hhigh (hbs.trans hcs.symm)).mp hbc
      exact Or.inr ⟨⟨ha, has, hat⟩, ⟨hb, hbs, hbt⟩, ⟨hc, hcs, hct⟩,
        (ordinary_dst_lt_iff hb ha).mp hbaDst, hbcPos⟩
  · rintro (⟨⟨_, has, hat⟩, ⟨_, hbs, hbt⟩, ⟨_, hcs, hct⟩, hab, hcb⟩ |
        ⟨⟨_, has, hat⟩, ⟨_, hbs, hbt⟩, ⟨_, hcs, hct⟩, hba, hbc⟩)
    · exact ⟨(same_side_value_lt_iff hlow hhigh (has.trans hbs.symm)).mpr hab,
        low_lt_high hbs hcs,
        (same_side_value_lt_iff hlow hhigh (hct.trans hbt.symm)).mpr
          ((ordinary_dst_lt_iff hc hb).mpr hcb),
        low_lt_high hbt hat⟩
    · exact ⟨low_lt_high has hbs,
        (same_side_value_lt_iff hlow hhigh (hbs.trans hcs.symm)).mpr hbc,
        low_lt_high hct hbt,
        (same_side_value_lt_iff hlow hhigh (hbt.trans hat.symm)).mpr
          ((ordinary_dst_lt_iff hb ha).mpr hba)⟩

private theorem exists_edge_between {i j : Fin (m + 1)} {s t : ℕ}
    (hij : i < j) (hi : side i = s) (hj : side j = t) (hst : s ≠ t) :
    ∃ a, i ≤ a ∧ a < j ∧ edge a s t := by
  classical
  let P (k : Fin (m + 1)) := i < k ∧ side k = t
  have hjP : P j := ⟨hij, hj⟩
  have hP : ∃ k, P k := ⟨j, hjP⟩
  let u := Fin.find P hP
  have hu : P u := Fin.find_spec hP
  have hiu : i < u := hu.1
  have hut : side u = t := hu.2
  have huj : u.val ≤ j.val := Fin.le_def.mp (Fin.find_le_of_pos hP hjP)
  have hiu' := Fin.lt_def.mp hiu
  let a : Fin (m + 1) := ⟨u.val - 1, (Nat.sub_le _ _).trans_lt u.isLt⟩
  have hau : a.val + 1 = u.val := by
    change u.val - 1 + 1 = u.val
    omega
  have ha : a ≠ Fin.last m := by
    intro h
    have hav : a.val = m := by rw [h, Fin.val_last]
    have hbound := u.isLt
    omega
  have hdst : dst a = u := Fin.ext ((coe_finRotate_of_ne_last ha).trans hau)
  have hia : i ≤ a := Fin.le_def.mpr (by omega)
  have has : side a = s := by
    by_cases he : i = a
    · simpa only [← he] using hi
    have hat : side a ≠ t := by
      intro ht
      have hau' : a < u := Fin.lt_def.mpr (by omega)
      exact Fin.find_min hP hau' (show P a from ⟨hia.lt_of_ne he, ht⟩)
    have ha' := side_le_one (w := w) (cut := cut) a
    have hi' := side_le_one (w := w) (cut := cut) i
    have hj' := side_le_one (w := w) (cut := cut) j
    omega
  exact ⟨a, hia, Fin.lt_def.mpr (by omega), ha, has, by simpa only [hdst] using hut⟩

include hlow hhigh in
/-- Any ordinary decreasing triple is witnessed by a long low run after the initial
low run or a long high run before the last high run, and either run yields a triple. -/
theorem exists_decreasing_ordinary_valueInterval_triple_iff (hroot : w 0 = 0) :
    (∃ a b c : Fin (m + 1), a ≠ Fin.last m ∧ b ≠ Fin.last m ∧ c ≠ Fin.last m ∧
      w a < w b ∧ w b < w c ∧ w (dst c) < w (dst b) ∧ w (dst b) < w (dst a)) ↔
      HasNoninitialLongLowRun w cut ∨ HasNonfinalLongHighRun w cut := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hs⟩
    rcases (decreasing_ordinary_valueInterval_triple_iff hlow hhigh ha hb hc).mp hs with
      ⟨_, hbb, hcc, _, hcb⟩ | ⟨haa, hbb, _, hba, _⟩
    · exact Or.inl ⟨c, b, hcb, hcc.2.1, hbb⟩
    · exact Or.inr ⟨b, a, dst a, hba, ordinary_lt_dst haa.1, haa.2.1, haa.2.2, hbb⟩
  · rintro (⟨p, b, hpb, hp, hbb⟩ | ⟨b, p, q, hbp, hpq, hp, hq, hbb⟩)
    · have hzero : side 0 = 0 := root_low_of_low hroot hbb.2.1
      have hp0 : 0 < p := Fin.pos_iff_ne_zero.mpr (by
        intro h
        rw [h, hzero] at hp
        exact Nat.zero_ne_one hp)
      obtain ⟨a, _, hap, haa⟩ := exists_edge_between hp0 hzero hp (by decide)
      obtain ⟨c, _, hcb, hcc⟩ := exists_edge_between hpb hp hbb.2.1 (by decide)
      exact ⟨a, b, c, haa.1, hbb.1, hcc.1,
        (decreasing_ordinary_valueInterval_triple_iff hlow hhigh haa.1 hbb.1 hcc.1).mpr
          (Or.inl ⟨haa, hbb, hcc, hap.trans hpb, hcb⟩)⟩
    · have hbd := ordinary_lt_dst hbb.1
      have hdp : dst b < p := ordinary_dst_lt_of_side_ne hbb.1 hbp (by
        rw [hbb.2.2, hp]
        decide)
      obtain ⟨c, hdc, _, hcc⟩ := exists_edge_between hdp hbb.2.2 hp (by decide)
      obtain ⟨a, hpa, _, haa⟩ := exists_edge_between hpq hp hq (by decide)
      exact ⟨a, b, c, haa.1, hbb.1, hcc.1,
        (decreasing_ordinary_valueInterval_triple_iff hlow hhigh haa.1 hbb.1 hcc.1).mpr
          (Or.inr ⟨haa, hbb, hcc, hbp.trans_le hpa, hbd.trans_le hdc⟩)⟩

include hlow hhigh in
private theorem ordinary_pair_run_or_high_to_low {a b : Fin (m + 1)}
    (ha : a ≠ Fin.last m) (hb : b ≠ Fin.last m)
    (hs : w a < w b) (ht : w (dst b) < w (dst a)) :
    HasNoninitialLongLowRun w cut ∨ (side b = 1 ∧ ∃ c, edge c 1 0) := by
  have hsA := side_le_one (w := w) (cut := cut) a
  have hsB := side_le_one (w := w) (cut := cut) b
  have htA := side_le_one (w := w) (cut := cut) (dst a)
  have htB := side_le_one (w := w) (cut := cut) (dst b)
  have hpair := (ordinary_inversion_iff hlow hhigh ha hb).mp ⟨hs, ht⟩
  by_cases hbs : side b = 0
  · rcases hpair with ⟨_, _⟩ | ⟨_, hab, htargets⟩ | ⟨_, _, _⟩
    · omega
    · have hat : side (dst a) = 1 := by omega
      have hbt : side (dst b) = 0 := by omega
      have hne : side (dst a) ≠ side b := by omega
      exact Or.inl ⟨dst a, b, ordinary_dst_lt_of_side_ne ha hab hne, hat, hb, hbs, hbt⟩
    · omega
  have hbs' : side b = 1 := by omega
  refine Or.inr ⟨hbs', ?_⟩
  by_cases hbt : side (dst b) = 0
  · exact ⟨b, hb, hbs', hbt⟩
  have hbt' : side (dst b) = 1 := by omega
  rcases hpair with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hba⟩
  · omega
  · omega
  · have has : side a = 0 := by omega
    have hne : side (dst b) ≠ side a := by omega
    obtain ⟨c, _, _, hc⟩ :=
      exists_edge_between (ordinary_dst_lt_of_side_ne hb hba hne) hbt' has (by decide)
    exact ⟨c, hc⟩

private theorem high_of_high_lt {a b : Fin (m + 1)} (ha : side a = 1) (hab : w a < w b) :
    side b = 1 :=
  side_one_iff.mpr ((side_one_iff.mp ha).trans (Fin.le_def.mp hab.le))

private theorem not_wrap_of_decreases (hroot : w 0 = 0) {a b : Fin (m + 1)}
    (h : w (dst b) < w (dst a)) : a ≠ Fin.last m := by
  intro ha
  rw [ha, finRotate_last, hroot] at h
  exact Fin.not_lt_zero _ h

private theorem wrap_lt_ordinary_destination (hroot : w 0 = 0) {a : Fin (m + 1)}
    (ha : a ≠ Fin.last m) : w (dst (Fin.last m)) < w (dst a) := by
  rw [finRotate_last, hroot, Fin.pos_iff_ne_zero]
  intro h
  have hzero := congrArg Fin.val (w.injective (h.trans hroot.symm))
  rw [coe_finRotate_of_ne_last ha, Fin.val_zero] at hzero
  omega

include hlow hhigh in
private theorem source_lt_high_wrap {a : Fin (m + 1)} (ha : a ≠ Fin.last m)
    (hwrap : side (Fin.last m) = 1) : w a < w (Fin.last m) := by
  apply (value_lt_iff_sides hlow hhigh).mpr
  have hle : side a ≤ side (Fin.last m) := by
    rw [hwrap]
    exact side_le_one (w := w) (cut := cut) a
  rcases lt_or_eq_of_le hle with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, (Fin.le_last a).lt_of_ne ha⟩

private theorem decreasing_three_witness {a b c : Fin (m + 1)}
    (hab : w a < w b) (hbc : w b < w c)
    (hcb : w (dst c) < w (dst b)) (hba : w (dst b) < w (dst a)) :
    ∃ i : Fin 3 → Fin (m + 1), StrictMono (fun j => w (i j)) ∧
      StrictAnti (fun j => w (dst (i j))) := by
  let i : Fin 3 → Fin (m + 1) := ![a, b, c]
  refine ⟨i, Fin.strictMono_iff_lt_succ.mpr ?_, Fin.strictAnti_iff_succ_lt.mpr ?_⟩
  · intro j
    fin_cases j
    · exact hab
    · exact hbc
  · intro j
    fin_cases j
    · exact hba
    · exact hcb

private theorem decreasing_four_witness {a b c d : Fin (m + 1)}
    (hab : w a < w b) (hbc : w b < w c) (hcd : w c < w d)
    (hdc : w (dst d) < w (dst c)) (hcb : w (dst c) < w (dst b))
    (hba : w (dst b) < w (dst a)) :
    ∃ i : Fin 4 → Fin (m + 1), StrictMono (fun j => w (i j)) ∧
      StrictAnti (fun j => w (dst (i j))) := by
  let i : Fin 4 → Fin (m + 1) := ![a, b, c, d]
  refine ⟨i, Fin.strictMono_iff_lt_succ.mpr ?_, Fin.strictAnti_iff_succ_lt.mpr ?_⟩
  · intro j
    fin_cases j
    · exact hab
    · exact hbc
    · exact hcd
  · intro j
    fin_cases j
    · exact hba
    · exact hcb
    · exact hdc

include hlow hhigh in
/-- A decreasing triple occurs exactly when there is an ordinary run witness, or a
high-to-low edge can be combined with a high wrap source. The cut may be either endpoint. -/
theorem avoidsDecreasing_three_valueInterval_iff (hroot : w 0 = 0) :
    AvoidsDecreasing (successorOfWord w) 3 ↔
      ¬ (HasNoninitialLongLowRun w cut ∨ HasNonfinalLongHighRun w cut ∨
        (side (Fin.last m) = 1 ∧ ∃ b, edge b 1 0)) := by
  rw [avoidsDecreasing_successorOfWord_iff]
  apply not_congr
  have hruns := exists_decreasing_ordinary_valueInterval_triple_iff hlow hhigh hroot
  constructor
  · rintro ⟨i, hs, ht⟩
    let a := i 0
    let b := i 1
    let c := i 2
    have h01 : (0 : Fin 3) < 1 := by decide
    have h12 : (1 : Fin 3) < 2 := by decide
    have hab : w a < w b := hs h01
    have hbc : w b < w c := hs h12
    have hba : w (dst b) < w (dst a) := ht h01
    have hcb : w (dst c) < w (dst b) := ht h12
    have ha := not_wrap_of_decreases hroot hba
    have hb := not_wrap_of_decreases hroot hcb
    by_cases hc : c = Fin.last m
    · rcases ordinary_pair_run_or_high_to_low hlow hhigh ha hb hab hba with hl | ⟨hsb, hex⟩
      · exact Or.inl hl
      · have hbwrap : w b < w (Fin.last m) := by simpa only [← hc] using hbc
        exact Or.inr (Or.inr ⟨high_of_high_lt hsb hbwrap, hex⟩)
    · rcases hruns.mp ⟨a, b, c, ha, hb, hc, hab, hbc, hcb, hba⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · intro h
    rcases or_assoc.symm.mp h with hr | ⟨hwrap, b, hbb⟩
    · obtain ⟨_, _, _, _, _, _, hab, hbc, hcb, hba⟩ := hruns.mpr hr
      exact decreasing_three_witness hab hbc hcb hba
    · have hzero := root_low_of_low hroot hbb.2.2
      have hb0 : 0 < b := Fin.pos_iff_ne_zero.mpr (by
        intro he
        have hone : side 0 = 1 := by simpa only [← he] using hbb.2.1
        exact Nat.zero_ne_one (hzero.symm.trans hone))
      obtain ⟨a, _, _, haa⟩ := exists_edge_between hb0 hzero hbb.2.1 (by decide)
      have hab : w a < w b := low_lt_high haa.2.1 hbb.2.1
      have hba : w (dst b) < w (dst a) := low_lt_high hbb.2.2 haa.2.2
      exact decreasing_three_witness hab (source_lt_high_wrap hlow hhigh hbb.1 hwrap)
        (wrap_lt_ordinary_destination hroot hbb.1) hba

include hlow hhigh in
/-- A decreasing quadruple must end at the wrap edge. It occurs exactly when the
wrap source is high and there is an ordinary decreasing triple. -/
theorem avoidsDecreasing_four_valueInterval_iff (hroot : w 0 = 0) :
    AvoidsDecreasing (successorOfWord w) 4 ↔
      ¬ (side (Fin.last m) = 1 ∧
        (HasNoninitialLongLowRun w cut ∨ HasNonfinalLongHighRun w cut)) := by
  rw [avoidsDecreasing_successorOfWord_iff]
  apply not_congr
  have hruns := exists_decreasing_ordinary_valueInterval_triple_iff hlow hhigh hroot
  constructor
  · rintro ⟨i, hs, ht⟩
    let a := i 0
    let b := i 1
    let c := i 2
    let d := i 3
    have h01 : (0 : Fin 4) < 1 := by decide
    have h12 : (1 : Fin 4) < 2 := by decide
    have h23 : (2 : Fin 4) < 3 := by decide
    have hab : w a < w b := hs h01
    have hbc : w b < w c := hs h12
    have hcd : w c < w d := hs h23
    have hba : w (dst b) < w (dst a) := ht h01
    have hcb : w (dst c) < w (dst b) := ht h12
    have hdc : w (dst d) < w (dst c) := ht h23
    have ha := not_wrap_of_decreases hroot hba
    have hb := not_wrap_of_decreases hroot hcb
    have hc := not_wrap_of_decreases hroot hdc
    have hd : d = Fin.last m := by
      by_contra hd
      have hrab := ordinary_rank_lt hlow hhigh ha hb hab hba
      have hrbc := ordinary_rank_lt hlow hhigh hb hc hbc hcb
      have hrcd := ordinary_rank_lt hlow hhigh hc hd hcd hdc
      have hsd := side_le_one (w := w) (cut := cut) d
      omega
    have htypes := (decreasing_ordinary_valueInterval_triple_iff hlow hhigh ha hb hc).mp
      ⟨hab, hbc, hcb, hba⟩
    have hsc : side c = 1 := by
      rcases htypes with ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ <;> exact h.2.1
    have hcwrap : w c < w (Fin.last m) := by simpa only [← hd] using hcd
    exact ⟨high_of_high_lt hsc hcwrap, hruns.mp ⟨a, b, c, ha, hb, hc, hab, hbc, hcb, hba⟩⟩
  · rintro ⟨hwrap, hr⟩
    obtain ⟨_, _, _, _, _, hc, hab, hbc, hcb, hba⟩ := hruns.mpr hr
    exact decreasing_four_witness hab hbc (source_lt_high_wrap hlow hhigh hc hwrap)
      (wrap_lt_ordinary_destination hroot hc) hcb hba

end ValueIntervals

end ArcherCircular1432
