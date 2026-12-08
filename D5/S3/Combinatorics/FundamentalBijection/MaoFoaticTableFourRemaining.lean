/- GID: D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFourRemaining
   mirror-E: none(waiver:pointwise-foatic-telescoping-identities)
   anchors: [mathlib/module/Mathlib.Data.Fin.Rev]
   utility: none
   digest: The remaining five numbered pointwise telescoping identities in Mao Table 4 and two caption potentials follow from the Foata word and its reflected graph edges. -/

import D5.S3.Combinatorics.FundamentalBijection.MaoFoaticRowFive
import D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour

/-!
Peter Mao, *Foatic Homomesy*, arXiv:2610.40882v1, §7, Table 4.
The paper's size is `n + 1`. Rotation acts on both coordinates by `Fin.rev`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining

open Equiv Equiv.Perm
open D5.S3.Combinatorics.FundamentalBijection
open D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
open _root_.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour
  (antidiagonal foatic rotation)

variable {n : ℕ}

def conjugatedInversion (p : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  foataInverse (foataForward p).symm

def conjugatedRotation (p : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  foataInverse (rotation (foataForward p))

def inversionDihedral (p : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  foatic Equiv.symm antidiagonal p

def rotationInversion (p : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  foatic rotation Equiv.symm p

def rotationRotation (p : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  foatic rotation rotation p

@[simp] private theorem rotation_apply (p : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    rotation p i = (p i.rev).rev := rfl

private theorem rotation_symm_apply (w : Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    (rotation w).symm x = (w.symm x.rev).rev := rfl

private theorem conjugatedInversion_fixes_first (p : Perm (Fin (n + 1))) :
    conjugatedInversion p 0 = 0 ↔ p 0 = 0 := by
  rw [← canonical_starts_first_iff_fixes_first (conjugatedInversion p),
    conjugatedInversion, foataForward_foataInverse, Equiv.symm_apply_eq,
    eq_comm (a := (0 : Fin (n + 1))), canonical_starts_first_iff_fixes_first]

private theorem conjugatedInversion_fixes_last (p : Perm (Fin (n + 1))) :
    conjugatedInversion p (Fin.last n) = Fin.last n ↔ p (Fin.last n) = Fin.last n := by
  rw [← canonical_ends_max_iff_fixes_max (conjugatedInversion p),
    conjugatedInversion, foataForward_foataInverse, Equiv.symm_apply_eq,
    eq_comm (a := Fin.last n), canonical_ends_max_iff_fixes_max]

private theorem rotation_fixes_rev (p : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    rotation p i = i ↔ p i.rev = i.rev := by
  rw [rotation_apply, Fin.rev_eq_iff]

/-- Table 4 row 6, with potential (A). -/
theorem table4_row6 (p : Perm (Fin (n + 1))) :
    fix p 0 - fix p (Fin.last n) = fix p 0 - fix (inversionDihedral p) 0 := by
  have h : inversionDihedral p 0 = 0 ↔ p (Fin.last n) = Fin.last n := by
    change rotation (conjugatedInversion p).symm 0 = 0 ↔ _
    rw [rotation_fixes_rev, Fin.rev_zero, Equiv.symm_apply_eq,
      eq_comm (a := Fin.last n), conjugatedInversion_fixes_last]
  simp only [fix, h]

/-- The caption's potential (-B) for row 6. -/
theorem table4_row6_caption (p : Perm (Fin (n + 1))) :
    fix p 0 - fix p (Fin.last n) =
      -fix p (Fin.last n) - (-fix (inversionDihedral p) (Fin.last n)) := by
  have h : inversionDihedral p (Fin.last n) = Fin.last n ↔ p 0 = 0 := by
    change rotation (conjugatedInversion p).symm (Fin.last n) = Fin.last n ↔ _
    rw [rotation_fixes_rev, Fin.rev_last, Equiv.symm_apply_eq,
      eq_comm (a := (0 : Fin (n + 1))), conjugatedInversion_fixes_first]
  simp only [fix, h]
  omega

/-- The caption's potential (-B) for row 5. -/
theorem table4_row5_caption (p : Perm (Fin (n + 1))) :
    fix p 0 - fix p (Fin.last n) =
      -fix p (Fin.last n) - (-fix (MaoFoaticRowFive.inversionRotation p) (Fin.last n)) := by
  have h : MaoFoaticRowFive.inversionRotation p = rotation (conjugatedInversion p) := rfl
  simp only [h, fix, rotation_fixes_rev, Fin.rev_last, conjugatedInversion_fixes_first]
  omega

private theorem getElem_block {α : Type*} (pre block post : List α) {i : ℕ}
    (hi : i < block.length) :
    ((pre ++ block) ++ post)[pre.length + i]'(by simp only [List.length_append]; omega) =
      block[i] := by
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  simp

/-- Mao Lemma 5.2 at the level of individual edges. The descending adjacent
pairs of the canonical word are precisely the strict descending graph edges. -/
private theorem descending_edge_iff_adjacent (p : Perm (Fin (n + 1))) {a b : Fin (n + 1)}
    (hab : b < a) :
    p a = b ↔ ((foataForward p).symm a).val + 1 = ((foataForward p).symm b).val := by
  obtain ⟨m, hm, ha⟩ := List.mem_flatMap.mp (mem_canonicalWord p a)
  obtain ⟨before, after, hsplit⟩ := List.append_of_mem hm
  let pre := before.flatMap (cycleWord p)
  let block := cycleWord p m
  let post := after.flatMap (cycleWord p)
  have hw : canonicalWord p = (pre ++ block) ++ post := by
    simp [canonicalWord, hsplit, pre, block, post, List.flatMap_append, List.append_assoc]
  have hlen : pre.length + block.length + post.length = n + 1 := by
    simpa only [hw, List.length_append, Fintype.card_fin] using length_canonicalWord p
  obtain ⟨k, hk, hak⟩ := List.getElem_of_mem (show a ∈ block from ha)
  let i : Fin (n + 1) := ⟨pre.length + k, by omega⟩
  have hletter (s : ℕ) (hs : s < block.length) :
      foataForward p ⟨pre.length + s, by omega⟩ = block[s] := by
    change (canonicalWord p)[pre.length + s]'(by rw [hw]; simp only [List.length_append]; omega) = _
    simp only [hw, getElem_block, hs]
  have hi : foataForward p i = a := (hletter k hk).trans hak
  have hiPos : (foataForward p).symm a = i := by rw [← hi, Equiv.symm_apply_apply]
  have hmax : a ≤ m := (mem_cycleMaxima.mp hm) a (mem_cycleWord.mp ha)
  by_cases hnext : k + 1 < block.length
  · let j : Fin (n + 1) := ⟨pre.length + (k + 1), by omega⟩
    have hstep : p a = block[k + 1] := by
      calc
        p a = block.formPerm a := (cycleWord_apply ha).symm
        _ = block[k + 1] := by
          rw [← hak]
          exact List.formPerm_apply_lt_getElem _ (cycleWord_nodup p m) _ hnext
    have hj : foataForward p j = p a := (hletter (k + 1) hnext).trans hstep.symm
    constructor
    · intro hp
      rw [hiPos, ← hp, ← hj, Equiv.symm_apply_apply]
      simp [i, j, Nat.add_assoc]
    · intro h
      rw [hiPos] at h
      have ej : (foataForward p).symm b = j :=
        Fin.ext (by simpa only [i, j, Nat.add_assoc] using h.symm)
      rw [← hj, ← ej, Equiv.apply_symm_apply]
  · obtain ⟨tail, ht⟩ := cycleWord_cons p m
    have hblock : block = m :: tail := ht
    have hlast : k = tail.length := by
      have hl : block.length = tail.length + 1 := by simp [hblock]
      omega
    have hclose : p a = m := by
      have he : block.formPerm block[k] = m := by
        simpa only [hblock, hlast] using List.formPerm_apply_getElem_length m tail
      rw [hak, cycleWord_apply ha] at he
      exact he
    constructor
    · intro h
      exact False.elim (hab.not_ge (h ▸ hclose ▸ hmax))
    · intro h
      rw [hiPos] at h
      let j := (foataForward p).symm b
      have hb : foataForward p j = b := (foataForward p).apply_symm_apply b
      have hjval : j.val = (pre ++ block).length := by
        have hj' : pre.length + k + 1 = j.val := h
        simp only [List.length_append]
        omega
      have hp : 0 < post.length := by
        have hj' := j.isLt
        simp only [List.length_append] at hjval
        omega
      cases after with
      | nil => simp [post] at hp
      | cons m' rest =>
        obtain ⟨tail', ht'⟩ := cycleWord_cons p m'
        have hm' : m < m' := by
          have hs := cycleMaxima_sorted p
          rw [hsplit, List.pairwise_append] at hs
          exact List.pairwise_cons.mp hs.2.1 |>.1 m' (by simp)
        have hletter' : foataForward p j = m' := by
          have hpost : post = m' :: (tail' ++ rest.flatMap (cycleWord p)) := by
            simp [post, ht']
          change (canonicalWord p)[j.val]'(by simpa [length_canonicalWord] using j.isLt) = m'
          simp only [hw, hjval, List.getElem_append_right
            (Nat.le_refl _), Nat.sub_self, hpost, List.getElem_cons_zero]
        exact False.elim (hab.not_ge (hb.symm ▸ hletter' ▸ hmax.trans hm'.le))

@[simp] private theorem conjugatedRotation_involutive (p : Perm (Fin (n + 1))) :
    conjugatedRotation (conjugatedRotation p) = p := by
  simp only [conjugatedRotation, foataForward_foataInverse]
  have h : rotation (rotation (foataForward p)) = foataForward p := by
    ext i
    simp
  rw [h, foataInverse_foataForward]

/-- Reverse-complement sends the descending edge `(a,b)` to `(J(b),J(a))`. -/
private theorem descending_edge_conjugatedRotation (p : Perm (Fin (n + 1))) {a b : Fin (n + 1)}
    (hab : b < a) : p a = b ↔ conjugatedRotation p b.rev = a.rev := by
  have forward (q : Perm (Fin (n + 1))) {x y : Fin (n + 1)} (hxy : y < x)
      (he : q x = y) : conjugatedRotation q y.rev = x.rev := by
    apply (descending_edge_iff_adjacent _ (Fin.rev_lt_rev.mpr hxy)).mpr
    rw [conjugatedRotation, foataForward_foataInverse]
    simp only [rotation_symm_apply, Fin.rev_rev, Fin.val_rev]
    have h := (descending_edge_iff_adjacent q hxy).mp he
    have hx := ((foataForward q).symm x).isLt
    have hy := ((foataForward q).symm y).isLt
    omega
  refine ⟨forward p hab, fun h => ?_⟩
  simpa using forward (conjugatedRotation p) (Fin.rev_lt_rev.mpr hab) h

/-- Integer count of positions satisfying a predicate, equivalently the sum of its indicators. -/
def pointCount (P : Fin (n + 1) → Prop) [DecidablePred P] : ℤ :=
  ((Finset.univ.filter P).card : ℤ)


private theorem pointCount_equiv (P Q : Fin (n + 1) → Prop)
    [DecidablePred P] [DecidablePred Q] (e : Perm (Fin (n + 1)))
    (he : ∀ i, P i ↔ Q (e i)) : pointCount P = pointCount Q := by
  unfold pointCount
  congr 1
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he i).mp (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact e.injective hij
  · intro j hj
    refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he _).mpr ?_⟩,
      e.apply_symm_apply j⟩
    simpa using (Finset.mem_filter.mp hj).2

/-- The paper's strict excedance count (E). -/
def excedances (p : Perm (Fin (n + 1))) : ℤ := pointCount fun i => i < p i

/-- The paper's weak excedance count (W). -/
def weakExcedances (p : Perm (Fin (n + 1))) : ℤ := pointCount fun i => i ≤ p i

/-- The strict deficiency count (H). -/
def deficiencies (p : Perm (Fin (n + 1))) : ℤ := pointCount fun i => p i < i

private theorem weakExcedances_add_deficiencies (p : Perm (Fin (n + 1))) :
    weakExcedances p + deficiencies p = ((n + 1 : ℕ) : ℤ) := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (fun i => i ≤ p i)
  simp only [not_le] at h
  simpa [weakExcedances, deficiencies, pointCount] using congrArg (fun k : ℕ => (k : ℤ)) h

theorem deficiencies_conjugatedRotation (p : Perm (Fin (n + 1))) :
    deficiencies (conjugatedRotation p) = deficiencies p := by
  symm
  refine pointCount_equiv _ _ (p.trans Fin.revPerm) fun i => ?_
  change p i < i ↔ conjugatedRotation p (p i).rev < (p i).rev
  constructor
  · intro hi
    rw [(descending_edge_conjugatedRotation p hi).mp rfl]
    exact Fin.rev_lt_rev.mpr hi
  · intro hi
    let q := conjugatedRotation p
    have he : p (q (p i).rev).rev = p i := by
      simpa [q] using (descending_edge_conjugatedRotation q hi).mp rfl
    have h := p.injective he
    have hlt : p i < (q (p i).rev).rev :=
      Fin.rev_lt_rev.mp (by simpa only [Fin.rev_rev] using hi)
    exact hlt.trans_le h.le

/-- The inverse-permutation correspondence in Mao Lemma 5.1. -/
private theorem excedances_inverse (p : Perm (Fin (n + 1))) :
    excedances p.symm = deficiencies p := by
  symm
  exact pointCount_equiv _ _ p fun i => by simp

/-- The reverse-complement correspondence in Mao Lemma 5.1. -/
private theorem excedances_rotation (p : Perm (Fin (n + 1))) :
    excedances (rotation p) = deficiencies p := by
  symm
  exact pointCount_equiv _ _ Fin.revPerm fun i => by
    change p i < i ↔ i.rev < (p i.rev.rev).rev
    simp

/-- Table 4 row 10, with potential (E) and constant (n+1). -/
theorem table4_row10 (p : Perm (Fin (n + 1))) :
    weakExcedances p + excedances p =
      excedances p - excedances (rotationInversion p) + ((n + 1 : ℕ) : ℤ) := by
  change _ = excedances p - excedances (conjugatedRotation p).symm + _
  rw [excedances_inverse, deficiencies_conjugatedRotation]
  have h := weakExcedances_add_deficiencies p
  omega

/-- Table 4 row 11, with potential (E) and constant (n+1). -/
theorem table4_row11 (p : Perm (Fin (n + 1))) :
    weakExcedances p + excedances p =
      excedances p - excedances (rotationRotation p) + ((n + 1 : ℕ) : ℤ) := by
  change _ = excedances p - excedances (rotation (conjugatedRotation p)) + _
  rw [excedances_rotation, deficiencies_conjugatedRotation]
  have h := weakExcedances_add_deficiencies p
  omega

/-- Position of a left-to-right maximum in one-line notation. -/
def IsLeftMaximum (p : Perm (Fin (n + 1))) (i : Fin (n + 1)) : Prop :=
  ∀ j, j < i → p j < p i

/-- Position of a right-to-left minimum in one-line notation. -/
def IsRightMinimum (p : Perm (Fin (n + 1))) (i : Fin (n + 1)) : Prop :=
  ∀ j, i < j → p i < p j

instance (p : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    Decidable (IsLeftMaximum p i) := by
  unfold IsLeftMaximum
  infer_instance

instance (p : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    Decidable (IsRightMinimum p i) := by
  unfold IsRightMinimum
  infer_instance

/-- The paper's left-to-right maximum count (L). -/
def leftMaxima (p : Perm (Fin (n + 1))) : ℤ := pointCount (IsLeftMaximum p)

/-- The paper's right-to-left minimum count (M). -/
def rightMinima (p : Perm (Fin (n + 1))) : ℤ := pointCount (IsRightMinimum p)

private theorem inverse_leftMaximum_iff (p : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    IsLeftMaximum p.symm (p i) ↔ IsRightMinimum p i := by
  unfold IsLeftMaximum IsRightMinimum
  simp only [Equiv.symm_apply_apply]
  constructor
  · intro h j hij
    rcases lt_trichotomy (p i) (p j) with hlt | he | hgt
    · exact hlt
    · exact False.elim ((ne_of_lt hij) (p.injective he))
    · have := h (p j) hgt
      rw [Equiv.symm_apply_apply] at this
      exact False.elim ((not_lt_of_gt hij) this)
  · intro h j hj
    rcases lt_trichotomy (p.symm j) i with hlt | he | hgt
    · exact hlt
    · have := congrArg p he
      rw [Equiv.apply_symm_apply] at this
      exact False.elim (hj.ne this)
    · have := h (p.symm j) hgt
      rw [Equiv.apply_symm_apply] at this
      exact False.elim ((not_lt_of_gt hj) this)

private theorem leftMaxima_inverse (p : Perm (Fin (n + 1))) :
    leftMaxima p.symm = rightMinima p := by
  symm
  exact pointCount_equiv _ _ p fun i => (inverse_leftMaximum_iff p i).symm

private theorem leftMaxima_rotation (p : Perm (Fin (n + 1))) :
    leftMaxima (rotation p) = rightMinima p := by
  symm
  refine pointCount_equiv _ _ Fin.revPerm fun i => ?_
  change IsRightMinimum p i ↔ IsLeftMaximum (rotation p) i.rev
  unfold IsRightMinimum IsLeftMaximum
  constructor
  · intro h j hj
    have hj' : i < j.rev := Fin.rev_lt_rev.mp (by simpa only [Fin.rev_rev] using hj)
    simpa using (Fin.rev_lt_rev.mpr (h j.rev hj'))
  · intro h j hj
    have hj' : j.rev < i.rev := Fin.rev_lt_rev.mpr hj
    simpa using h j.rev hj'

/-- A right-to-left minimum lies on or below the diagonal. -/
private theorem IsRightMinimum.le_position {p : Perm (Fin (n + 1))} {a : Fin (n + 1)}
    (h : IsRightMinimum p a) : p a ≤ a := by
  by_contra! hab
  let lo := (Finset.univ : Finset (Fin (n + 1))).filter (fun i => a < i)
  let hi := (Finset.univ : Finset (Fin (n + 1))).filter (fun i => p a < i)
  have hcard : lo.card ≤ hi.card := by
    apply Finset.card_le_card_of_injOn p
    · intro i hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i (Finset.mem_filter.mp hi').2⟩
    · exact p.injective.injOn
  have hsub : hi ⊂ lo := by
    refine lt_of_le_of_ne ?_ ?_
    · intro i hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.trans (Finset.mem_filter.mp hi').2⟩
    · intro he
      have hm : p a ∈ lo := by simp [lo, hab]
      rw [← he] at hm
      exact (Finset.mem_filter.mp hm).2.false
  exact (Finset.card_lt_card hsub).not_ge hcard

/-- A strict minimum remains a minimum at the reflected descending edge. -/
private theorem rightMinimum_conjugatedRotation_of_lt {p : Perm (Fin (n + 1))}
    {a : Fin (n + 1)} (h : IsRightMinimum p a) (ha : p a < a) :
    IsRightMinimum (conjugatedRotation p) (p a).rev := by
  let q := conjugatedRotation p
  have he : q (p a).rev = a.rev := (descending_edge_conjugatedRotation p ha).mp rfl
  intro c hc
  change q (p a).rev < q c
  rw [he]
  apply lt_of_le_of_ne
  · by_contra! hlt
    have hdesc : q c < c := hlt.trans ((Fin.rev_lt_rev.mpr ha).trans hc)
    have hback : p (q c).rev = c.rev := by
      simpa [q] using (descending_edge_conjugatedRotation q hdesc).mp rfl
    have hi : a < (q c).rev :=
      Fin.rev_lt_rev.mp (by simpa only [Fin.rev_rev] using hlt)
    have hj : c.rev < p a :=
      Fin.rev_lt_rev.mp (by simpa only [Fin.rev_rev] using hc)
    exact (h (q c).rev hi).not_gt (hback ▸ hj)
  · exact fun hEq => hc.ne (q.injective (he.trans hEq))

/-- The letters before `a` are smaller, and the letters after it are larger. -/
private def WordSeparates (w : Perm (Fin (n + 1))) (a : Fin (n + 1)) : Prop :=
  (∀ x, w.symm x < w.symm a → x < a) ∧
  (∀ x, w.symm a < w.symm x → a < x)

private theorem position_in_block (p : Perm (Fin (n + 1))) {pre block post : List (Fin (n + 1))}
    (hw : canonicalWord p = (pre ++ block) ++ post) {k : ℕ} (hk : k < block.length) :
    ((foataForward p).symm block[k]).val = pre.length + k := by
  have hlen : pre.length + block.length + post.length = n + 1 := by
    simpa only [hw, List.length_append, Fintype.card_fin] using length_canonicalWord p
  let i : Fin (n + 1) := ⟨pre.length + k, by omega⟩
  have hi : foataForward p i = block[k] := by
    change (canonicalWord p)[i.val]'(by simpa [length_canonicalWord] using i.isLt) = _
    simp only [i, hw, getElem_block, hk]
  rw [← hi, Equiv.symm_apply_apply]

private theorem positions_at_split (p : Perm (Fin (n + 1))) {a x : Fin (n + 1)}
    {pre post : List (Fin (n + 1))} (hw : canonicalWord p = pre ++ a :: post) :
    ((foataForward p).symm x < (foataForward p).symm a ↔ x ∈ pre) ∧
    ((foataForward p).symm a < (foataForward p).symm x ↔ x ∈ post) := by
  have ha : ((foataForward p).symm a).val = pre.length := by
    have hw' : canonicalWord p = (pre ++ [a]) ++ post := by simpa using hw
    simpa using position_in_block p hw' (k := 0) (by simp)
  have hpre (hx : x ∈ pre) : (foataForward p).symm x < (foataForward p).symm a := by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hw' : canonicalWord p = ([] ++ pre) ++ a :: post := by simpa using hw
    have hpos := position_in_block p hw' hk
    change ((foataForward p).symm pre[k]).val < ((foataForward p).symm a).val
    simpa [hpos, ha] using hk
  have hpost (hx : x ∈ post) : (foataForward p).symm a < (foataForward p).symm x := by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hw' : canonicalWord p = ((pre ++ [a]) ++ post) ++ [] := by simpa using hw
    have hpos := position_in_block p hw' hk
    change ((foataForward p).symm a).val < ((foataForward p).symm post[k]).val
    simp only [ha, hpos, List.length_append, List.length_singleton]
    omega
  have hx := mem_canonicalWord p x
  rw [hw, List.mem_append, List.mem_cons] at hx
  refine ⟨⟨fun hb => ?_, hpre⟩, ⟨fun hb => ?_, hpost⟩⟩
  · rcases hx with hp | rfl | hs
    · exact hp
    · exact False.elim (lt_irrefl _ hb)
    · exact False.elim ((hpost hs).not_gt hb)
  · rcases hx with hp | rfl | hs
    · exact False.elim ((hpre hp).not_gt hb)
    · exact False.elim (lt_irrefl _ hb)
    · exact hs

private theorem sameCycle_preserves_upper {p : Perm (Fin (n + 1))} {a x y : Fin (n + 1)}
    (h : ∀ j, a < j → a < p j) (hc : p.SameCycle x y) (hx : a < x) : a < y := by
  obtain ⟨k, rfl⟩ := hc.exists_nat_pow_eq
  clear hc
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact h _ ih

private theorem canonical_split_at_fixed (p : Perm (Fin (n + 1))) {a : Fin (n + 1)}
    (ha : p a = a) :
    ∃ before after, cycleMaxima p = before ++ a :: after ∧
      canonicalWord p = before.flatMap (cycleWord p) ++ a :: after.flatMap (cycleWord p) := by
  have hmax : IsCycleMax p a := fun _ h => (h.eq_of_left ha).symm.le
  obtain ⟨before, after, hsplit⟩ := List.append_of_mem (mem_cycleMaxima.mpr hmax)
  refine ⟨before, after, hsplit, ?_⟩
  simp [canonicalWord, hsplit, List.flatMap_append, show cycleWord p a = [a] by simp [cycleWord, ha]]

private theorem wordSeparates_of_diagonal_minimum (p : Perm (Fin (n + 1))) {a : Fin (n + 1)}
    (ha : p a = a) (h : IsRightMinimum p a) : WordSeparates (foataForward p) a := by
  obtain ⟨before, after, hsplit, hw⟩ := canonical_split_at_fixed p ha
  have hsorted := cycleMaxima_sorted p
  rw [hsplit, List.pairwise_append, List.pairwise_cons] at hsorted
  constructor
  · intro x hx
    obtain ⟨m, hm, hxm⟩ := List.mem_flatMap.mp ((positions_at_split (x := x) p hw).1.mp hx)
    have hma : m < a := hsorted.2.2 m hm a (by simp)
    have hm' : m ∈ cycleMaxima p := by simp [hsplit, hm]
    exact ((mem_cycleMaxima.mp hm') x (mem_cycleWord.mp hxm)).trans_lt hma
  · intro x hx
    obtain ⟨m, hm, hxm⟩ := List.mem_flatMap.mp ((positions_at_split (x := x) p hw).2.mp hx)
    have ham : a < m := hsorted.2.1.1 m hm
    exact sameCycle_preserves_upper (fun j hj => by simpa only [ha] using h j hj) (mem_cycleWord.mp hxm) ham

private theorem fixed_of_wordSeparates (p : Perm (Fin (n + 1))) {a : Fin (n + 1)}
    (h : WordSeparates (foataForward p) a) : p a = a := by
  obtain ⟨m, hm, ha⟩ := List.mem_flatMap.mp (mem_canonicalWord p a)
  obtain ⟨before, after, hsplit⟩ := List.append_of_mem hm
  obtain ⟨tail, ht⟩ := cycleWord_cons p m
  have hw : canonicalWord p =
      (before.flatMap (cycleWord p) ++ (m :: tail)) ++ after.flatMap (cycleWord p) := by
    simp [canonicalWord, hsplit, List.flatMap_append, ht, List.append_assoc]
  have hml : a ≤ m := (mem_cycleMaxima.mp hm) a (mem_cycleWord.mp ha)
  rw [ht] at ha
  obtain ⟨k, hk, hak⟩ := List.getElem_of_mem ha
  have hmpos : ((foataForward p).symm m).val = (before.flatMap (cycleWord p)).length := by
    have h0 := position_in_block p hw (k := 0) (by simp)
    change ((foataForward p).symm m).val = _ at h0
    simpa only [Nat.add_zero] using h0
  have hapos := position_in_block p hw hk
  rw [hak] at hapos
  have hma : m = a := by
    by_contra hne
    have hkpos : 0 < k := by
      cases k with
      | zero => exact False.elim (hne (by simpa using hak))
      | succ k => exact Nat.succ_pos _
    have hlt : (foataForward p).symm m < (foataForward p).symm a := by
      change ((foataForward p).symm m).val < ((foataForward p).symm a).val
      omega
    exact hml.not_gt (h.1 m hlt)
  subst m
  cases tail with
  | nil =>
    have he := cycleWord_apply (p := p) (x := a) (y := a) (by simp [ht])
    simpa [ht] using he.symm
  | cons x rest =>
    have hx : x ∈ cycleWord p a := by simp [ht]
    have hxa : x ≤ a := (mem_cycleMaxima.mp hm) x (mem_cycleWord.mp hx)
    have hxpos : ((foataForward p).symm x).val =
        (before.flatMap (cycleWord p)).length + 1 := by
      exact position_in_block p hw (k := 1) (by simp)
    have hlt : (foataForward p).symm a < (foataForward p).symm x := by
      change ((foataForward p).symm a).val < ((foataForward p).symm x).val
      omega
    exact False.elim (hxa.not_gt (h.2 x hlt))

private theorem diagonal_minimum_of_wordSeparates (p : Perm (Fin (n + 1))) {a : Fin (n + 1)}
    (h : WordSeparates (foataForward p) a) : p a = a ∧ IsRightMinimum p a := by
  have ha := fixed_of_wordSeparates p h
  refine ⟨ha, fun x hx => ?_⟩
  rw [ha]
  obtain ⟨before, after, _, hw⟩ := canonical_split_at_fixed p ha
  have hxpos : (foataForward p).symm a < (foataForward p).symm x := by
    rcases lt_trichotomy ((foataForward p).symm x) ((foataForward p).symm a) with hlt | he | hgt
    · exact False.elim (hx.not_gt (h.1 x hlt))
    · exact False.elim (hx.ne ((foataForward p).symm.injective he.symm))
    · exact hgt
  obtain ⟨m, hm, hxm⟩ := List.mem_flatMap.mp ((positions_at_split p hw).2.mp hxpos)
  have hpm : p x ∈ cycleWord p m := mem_cycleWord.mpr (mem_cycleWord.mp hxm).apply_right
  have hpost := List.mem_flatMap.mpr ⟨m, hm, hpm⟩
  exact h.2 (p x) ((positions_at_split p hw).2.mpr hpost)

/-- Diagonal right-to-left minima correspond to the split fixed points of the Foata word. -/
private theorem diagonal_minimum_iff_wordSeparates (p : Perm (Fin (n + 1))) (a : Fin (n + 1)) :
    (p a = a ∧ IsRightMinimum p a) ↔ WordSeparates (foataForward p) a :=
  ⟨fun h => wordSeparates_of_diagonal_minimum p h.1 h.2, diagonal_minimum_of_wordSeparates p⟩

private theorem wordSeparates_rotation (w : Perm (Fin (n + 1))) {a : Fin (n + 1)}
    (h : WordSeparates w a) : WordSeparates (rotation w) a.rev := by
  constructor
  · intro x hx
    rw [rotation_symm_apply, rotation_symm_apply, Fin.rev_rev, Fin.rev_lt_rev] at hx
    exact Fin.lt_rev_iff.mpr (h.2 x.rev hx)
  · intro x hx
    rw [rotation_symm_apply, rotation_symm_apply, Fin.rev_rev, Fin.rev_lt_rev] at hx
    exact Fin.rev_lt_iff.mpr (h.1 x.rev hx)

/-- A right-to-left minimum and its reflected graph point under Foata-conjugated rotation. -/
private theorem rightMinimum_reflected (p : Perm (Fin (n + 1))) {a : Fin (n + 1)}
    (h : IsRightMinimum p a) :
    conjugatedRotation p (p a).rev = a.rev ∧
      IsRightMinimum (conjugatedRotation p) (p a).rev := by
  rcases h.le_position.eq_or_lt with he | hlt
  · rw [he]
    apply (diagonal_minimum_iff_wordSeparates _ _).mpr
    rw [conjugatedRotation, foataForward_foataInverse]
    exact wordSeparates_rotation _ ((diagonal_minimum_iff_wordSeparates p a).mp ⟨he, h⟩)
  · exact ⟨(descending_edge_conjugatedRotation p hlt).mp rfl,
      rightMinimum_conjugatedRotation_of_lt h hlt⟩

/-- Mao Proposition 5.8 in terms of Foata-conjugated rotation. -/
theorem rightMinima_conjugatedRotation (p : Perm (Fin (n + 1))) :
    rightMinima (conjugatedRotation p) = rightMinima p := by
  symm
  refine pointCount_equiv _ _ (p.trans Fin.revPerm) fun a => ?_
  change IsRightMinimum p a ↔ IsRightMinimum (conjugatedRotation p) (p a).rev
  refine ⟨fun h => (rightMinimum_reflected p h).2, fun h => ?_⟩
  obtain ⟨he, hmin⟩ := rightMinimum_reflected (conjugatedRotation p) h
  rw [conjugatedRotation_involutive, Fin.rev_rev] at he
  rw [conjugatedRotation_involutive, p.injective he] at hmin
  exact hmin

/-- Table 4 row 12, with potential (L). -/
theorem table4_row12 (p : Perm (Fin (n + 1))) :
    leftMaxima p - rightMinima p = leftMaxima p - leftMaxima (rotationInversion p) := by
  change _ = leftMaxima p - leftMaxima (conjugatedRotation p).symm
  rw [leftMaxima_inverse, rightMinima_conjugatedRotation]

/-- Table 4 row 13, with potential (L). -/
theorem table4_row13 (p : Perm (Fin (n + 1))) :
    leftMaxima p - rightMinima p = leftMaxima p - leftMaxima (rotationRotation p) := by
  change _ = leftMaxima p - leftMaxima (rotation (conjugatedRotation p))
  rw [leftMaxima_rotation, rightMinima_conjugatedRotation]

end D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFourRemaining
