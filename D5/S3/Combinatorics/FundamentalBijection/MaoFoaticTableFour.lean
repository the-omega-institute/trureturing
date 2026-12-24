/- GID: D5/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FundamentalBijection/MaoFoaticTableFour
   mirror-E: none(waiver:pointwise-foatic-telescoping-identities)
   anchors: [mathlib/module/Mathlib.GroupTheory.Perm.Cycle.Concrete]
   utility: none
   digest: Five Foatic telescoping identities follow from endpoint and cycle statistics. -/

import D5.S3.Combinatorics.FundamentalBijection.MaoFoatic

/-! Peter Mao, *Foatic Homomesy*, arXiv:2610.40882v1, §7, Table 4, rows 3, 4, 7, 8 and 9.
Paper size is `n + 1`, and `Fin` indices and values are zero-based. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour

open Equiv Equiv.Perm MaoFoatic

variable {n : ℕ}

local notation "P" => Perm (Fin (n + 1))
local notation "top" => Fin.last n

/-- The paper's rotation by 180 degrees, reversing positions and complementing values. -/
def rotation (p : P) : P := complement (reversal p)

/-- The paper's reflection across the northeast–southwest diagonal. -/
def antidiagonal (p : P) : P := rotation p.symm

/-- The Foatic map for the paper's ordered pair of actions. -/
def foatic (X Y : P → P) (p : P) : P := Y (foataInverse (X (foataForward p)))

/-- The integer indicator of the maximum position having the minimum value. -/
def lastToFirst (p : P) : ℤ := if p top = 0 then 1 else 0

local instance (p : P) : DecidableRel (SameCycle.setoid p).r :=
  inferInstanceAs (DecidableRel p.SameCycle)

/-- The number of cycles, including singleton cycles, counted as classes of `SameCycle`. -/
def cycleCount (p : P) : ℕ := Fintype.card (Quotient (SameCycle.setoid p))

/-- The integer indicator of exactly one cycle. -/
def oneCycle (p : P) : ℤ := if cycleCount p = 1 then 1 else 0

private theorem rotation_first_eq_first (w : P) : rotation w 0 = 0 ↔ w top = top := by
  change (w (0 : Fin (n + 1)).rev).rev = 0 ↔ _
  rw [Fin.rev_zero, Fin.rev_eq_iff, Fin.rev_zero]

private theorem rotation_last_eq_last (w : P) : rotation w top = top ↔ w 0 = 0 := by
  change (w (top).rev).rev = top ↔ _
  rw [Fin.rev_last, Fin.rev_eq_iff, Fin.rev_last]

private theorem inverse_first (w : P) : foataInverse w 0 = 0 ↔ w 0 = 0 := by
  rw [← canonical_starts_first_iff_fixes_first, foataForward_foataInverse]

private theorem inverse_last (w : P) : foataInverse w top = top ↔ w top = top := by
  rw [← canonical_ends_max_iff_fixes_max, foataForward_foataInverse]

/-- A rotation of the Foata word interchanges the two fixed-endpoint conditions. -/
private theorem endpoints_foataRotation (p : P) :
    (foataInverse (rotation (foataForward p)) 0 = 0 ↔ p top = top) ∧
    (foataInverse (rotation (foataForward p)) top = top ↔ p 0 = 0) := by
  constructor
  · rw [inverse_first, rotation_first_eq_first, canonical_ends_max_iff_fixes_max]
  · rw [inverse_last, rotation_last_eq_last, canonical_starts_first_iff_fixes_first]

private theorem cycleMaxima_last (p : P) :
    ∃ pre, cycleMaxima p = pre ++ [top] := by
  have hmax : IsCycleMax p top := fun y _ => Fin.le_last y
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (mem_cycleMaxima.mpr hmax)
  have hs := cycleMaxima_sorted p
  rw [hsplit, List.pairwise_append, List.pairwise_cons] at hs
  have hnil : post = [] := List.eq_nil_iff_forall_not_mem.mpr fun y hy =>
    (not_lt_of_ge (Fin.le_last y)) (hs.2.1.1 y hy)
  exact ⟨pre, by simpa [hnil] using hsplit⟩

private theorem word_last_cycle (p : P) :
    ∃ pre, canonicalWord p = pre ++ cycleWord p top := by
  obtain ⟨pre, hpre⟩ := cycleMaxima_last p
  exact ⟨pre.flatMap (cycleWord p), by simp [canonicalWord, hpre]⟩

private theorem forward_at (p : P) (i : Fin (n + 1)) :
    foataForward p i = (canonicalWord p)[i.val]'(by
      simpa [length_canonicalWord] using i.isLt) := rfl

private theorem last_cycle_tail (p : P) (h : p top ≠ top) :
    ∃ tail, cycleWord p top = top :: p top :: tail := by
  obtain ⟨tail, he⟩ := cycleWord_cons p top
  have happly := cycleWord_apply (p := p) (x := top) (y := top) (by rw [he]; simp)
  rw [he] at happly
  cases tail with
  | nil => exact (h (by simpa using happly.symm)).elim
  | cons y ys =>
    have hnd := cycleWord_nodup p top
    rw [he] at hnd
    rw [List.formPerm_apply_head _ _ _ hnd] at happly
    exact ⟨ys, he.trans (congrArg (fun x => top :: x :: ys) happly)⟩

/-- Consecutive entries of a permutation word are indexed by successive natural positions. -/
private def adjacent (w : P) (a b : Fin (n + 1)) : Prop :=
    ∃ (i : ℕ) (hi : i + 1 < n + 1),
      w ⟨i, by omega⟩ = a ∧ w ⟨i + 1, hi⟩ = b

private theorem rotation_adjacent (w : P) (a b : Fin (n + 1)) :
    adjacent (rotation w) b.rev a.rev ↔ adjacent w a b := by
  have transport (v : P) (x y : Fin (n + 1)) :
      adjacent v x y → adjacent (rotation v) y.rev x.rev := by
    rintro ⟨i, hi, hx, hy⟩
    refine ⟨n - (i + 1), by omega, ?_, ?_⟩
    · change (v (⟨n - (i + 1), _⟩ : Fin (n + 1)).rev).rev = y.rev
      rw [show (⟨n - (i + 1), by omega⟩ : Fin (n + 1)).rev =
          ⟨i + 1, hi⟩ from Fin.ext (by simp only [Fin.val_rev]; omega), hy]
    · change (v (⟨n - (i + 1) + 1, _⟩ : Fin (n + 1)).rev).rev = x.rev
      rw [show (⟨n - (i + 1) + 1, by omega⟩ : Fin (n + 1)).rev =
          ⟨i, by omega⟩ from Fin.ext (by simp only [Fin.val_rev]; omega), hx]
  constructor
  · intro h
    have hr : rotation (rotation w) = w := by
      apply Equiv.ext
      intro i
      change ((w i.rev.rev).rev).rev = w i
      simp
    simpa only [hr, Fin.rev_rev] using transport (rotation w) b.rev a.rev h
  · exact transport w a b

/-- At size greater than one, the outgoing edge from the maximum to the minimum
    is visible as adjacent letters in the canonical word. -/
private theorem canonical_adjacent_iff (p : P) (hn : 0 < n) :
    adjacent (foataForward p) top 0 ↔ p top = 0 := by
  obtain ⟨pre, hpre⟩ := word_last_cycle p
  have hlen := length_canonicalWord p
  rw [Fintype.card_fin] at hlen
  have htop : top ≠ (0 : Fin (n + 1)) := by
    intro e
    have := congrArg Fin.val e
    exact (Nat.ne_of_gt hn) this
  by_cases h : p top = top
  · have hw : canonicalWord p = pre ++ [top] := by simpa [cycleWord, h] using hpre
    have hlength : pre.length + 1 = n + 1 := by simpa [hw] using hlen
    have hend : foataForward p ⟨pre.length, by omega⟩ = top := by
      simp [forward_at, hw, List.getElem_append_right]
    constructor
    · rintro ⟨i, hi, hmax, _⟩
      have he := congrArg Fin.val ((foataForward p).injective (hmax.trans hend.symm))
      change i = pre.length at he
      omega
    · intro he
      exact (htop (h.symm.trans he)).elim
  · obtain ⟨tail, htail⟩ := last_cycle_tail p h
    have hw : canonicalWord p = pre ++ top :: p top :: tail := hpre.trans (congrArg _ htail)
    have hlength : pre.length + (tail.length + 1 + 1) = n + 1 := by
      simpa [hw] using hlen
    have hmax : foataForward p ⟨pre.length, by omega⟩ = top := by
      simp [forward_at, hw, List.getElem_append_right]
    have hnext : foataForward p ⟨pre.length + 1, by omega⟩ = p top := by
      simp [forward_at, hw, List.getElem_append_right]
    constructor
    · rintro ⟨i, hi, he, hz⟩
      have hi' := congrArg Fin.val ((foataForward p).injective (he.trans hmax.symm))
      change i = pre.length at hi'
      subst i
      exact hnext.symm.trans hz
    · intro he
      exact ⟨pre.length, by omega, hmax, hnext.trans he⟩

private theorem lastToFirst_foataRotation (p : P) :
    lastToFirst (foataInverse (rotation (foataForward p))) = lastToFirst p := by
  by_cases hn : 0 < n
  · have h :
        foataInverse (rotation (foataForward p)) top = 0 ↔ p top = 0 := by
      rw [← canonical_adjacent_iff _ hn, foataForward_foataInverse,
        ← canonical_adjacent_iff p hn]
      simpa only [Fin.rev_zero, Fin.rev_last] using rotation_adjacent (foataForward p) top 0
    simp only [lastToFirst, h]
  · have hn' : n = 0 := by omega
    subst n
    simp only [lastToFirst, Subsingleton.elim (_ : Fin 1) (0 : Fin 1), ite_true]

private theorem cycleCount_eq_one_iff (p : P) :
    cycleCount p = 1 ↔ ∀ y, p.SameCycle top y := by
  rw [cycleCount, Fintype.card_eq_one_iff]
  let q : Fin (n + 1) → Quotient (SameCycle.setoid p) := Quotient.mk _
  constructor
  · rintro ⟨c, hc⟩ y
    exact Quotient.exact ((hc (q top)).trans (hc (q y)).symm)
  · intro h
    exact ⟨q top, fun c => Quotient.inductionOn c fun y => Quotient.sound ((h y).symm)⟩

private theorem rotation_cycleCount (p : P) : cycleCount (rotation p) = cycleCount p := by
  have hconj : rotation p = Fin.revPerm * p * (Fin.revPerm : P)⁻¹ := rfl
  unfold cycleCount
  apply Fintype.card_congr
  apply Quotient.congr (Fin.revPerm : P)
  intro x y
  change (rotation p).SameCycle x y ↔ p.SameCycle x.rev y.rev
  rw [hconj, sameCycle_conj]
  rfl

/-- The canonical word starts at the maximum exactly when there is only one cycle. -/
private theorem canonical_first_eq_max (p : P) :
    foataForward p 0 = top ↔ cycleCount p = 1 := by
  rw [cycleCount_eq_one_iff]
  obtain ⟨pre, hpre⟩ := cycleMaxima_last p
  obtain ⟨tail, htail⟩ := cycleWord_cons p top
  let prefixWord := pre.flatMap (cycleWord p)
  have hw : canonicalWord p = prefixWord ++ top :: tail := by
    simp [canonicalWord, hpre, htail, prefixWord]
  have hi : prefixWord.length < n + 1 := by
    have hlen := length_canonicalWord p
    rw [Fintype.card_fin, hw, List.length_append, List.length_cons] at hlen
    omega
  have hmax : foataForward p ⟨prefixWord.length, hi⟩ = top := by
    simp [forward_at, hw, List.getElem_append_right]
  constructor
  · intro h y
    have he := congrArg Fin.val ((foataForward p).injective (hmax.trans h.symm))
    change prefixWord.length = 0 at he
    have hempty : prefixWord = [] := List.length_eq_zero_iff.mp he
    have hy := mem_canonicalWord p y
    rw [hw, hempty, List.nil_append, ← htail] at hy
    exact mem_cycleWord.mp hy
  · intro h
    have hnil : pre = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
      have hmx := mem_cycleMaxima.mp (hpre ▸ List.mem_append_left [top] hx)
      have he := le_antisymm (Fin.le_last x) (hmx top (h x).symm)
      have hsorted := cycleMaxima_sorted p
      rw [hpre, List.pairwise_append] at hsorted
      exact (lt_irrefl x) (he ▸ hsorted.2.2 x hx top (by simp))
    simpa [prefixWord, hnil] using hmax

private theorem inversion_fixed (p : P) (x : Fin (n + 1)) :
    p.symm x = x ↔ p x = x := by rw [Equiv.symm_apply_eq, eq_comm]

/-- Table 4, row 3, with the published function `−B−K`. -/
theorem table4_row3 (p : P) :
    fix p 0 - fix p top =
      (-fix p top - lastToFirst p) -
        (-fix (foatic rotation complement p) top - lastToFirst (foatic rotation complement p)) := by
  let u := foataInverse (rotation (foataForward p))
  have hB : fix (complement u) top = lastToFirst u := by
    simp [fix, lastToFirst, complement, Fin.rev_eq_iff]
  have hK : lastToFirst (complement u) = fix p 0 := by
    simpa [lastToFirst, fix, complement, Fin.rev_eq_iff] using
      (show fix u top = fix p 0 by simp only [fix, u, (endpoints_foataRotation p).2])
  change _ = (-fix p top - lastToFirst p) - (-fix (complement u) top - lastToFirst (complement u))
  rw [hB, hK, show lastToFirst u = lastToFirst p from lastToFirst_foataRotation p]
  omega

/-- Table 4, row 4, with the published function `A+K`. -/
theorem table4_row4 (p : P) :
    fix p 0 - fix p top =
      (fix p 0 + lastToFirst p) -
        (fix (foatic rotation reversal p) 0 + lastToFirst (foatic rotation reversal p)) := by
  let u := foataInverse (rotation (foataForward p))
  have hA : fix (reversal u) 0 = lastToFirst u := by simp [fix, lastToFirst, reversal]
  have hK : lastToFirst (reversal u) = fix p top := by
    change (if u (top).rev = 0 then 1 else 0) = _
    rw [Fin.rev_last]
    simp only [u, (endpoints_foataRotation p).1, fix]
  change _ = (fix p 0 + lastToFirst p) - (fix (reversal u) 0 + lastToFirst (reversal u))
  rw [hA, hK, show lastToFirst u = lastToFirst p from lastToFirst_foataRotation p]
  omega

/-- Table 4, row 7, with the published function `A`. -/
theorem table4_row7 (p : P) :
    fix p 0 - fix p top = fix p 0 - fix (foatic antidiagonal Equiv.symm p) 0 := by
  have h : (foatic antidiagonal Equiv.symm p) 0 = 0 ↔ p top = top := by
    change (foataInverse (rotation (foataForward p).symm)).symm 0 = 0 ↔ _
    rw [inversion_fixed, inverse_first, rotation_first_eq_first, inversion_fixed,
      canonical_ends_max_iff_fixes_max]
  simp only [fix, h]

/-- Table 4's caption proposes `−B` as a second function for row 7. -/
theorem table4_row7_alternate (p : P) :
    fix p 0 - fix p top =
      -fix p top - (-fix (foatic antidiagonal Equiv.symm p) top) := by
  have h : (foatic antidiagonal Equiv.symm p) top = top ↔ p 0 = 0 := by
    change (foataInverse (rotation (foataForward p).symm)).symm top = top ↔ _
    rw [inversion_fixed, inverse_last, rotation_last_eq_last, inversion_fixed,
      canonical_starts_first_iff_fixes_first]
  simp only [fix, h]
  omega

/-- Table 4, row 8, with the published function `−B−E`. -/
theorem table4_row8 (p : P) :
    fix p 0 - fix p top =
      (-fix p top - oneCycle p) -
        (-fix (foatic complement rotation p) top - oneCycle (foatic complement rotation p)) := by
  let u := foataInverse (complement (foataForward p))
  have hB : fix (rotation u) top = oneCycle p := by
    have h : rotation u top = top ↔ cycleCount p = 1 := by
      rw [rotation_last_eq_last, inverse_first]
      change (foataForward p 0).rev = 0 ↔ _
      rw [Fin.rev_eq_iff, Fin.rev_zero, canonical_first_eq_max]
    simp only [fix, oneCycle, h]
  have hE : oneCycle (rotation u) = fix p 0 := by
    have h : cycleCount u = 1 ↔ p 0 = 0 := by
      rw [← canonical_first_eq_max, foataForward_foataInverse]
      change (foataForward p 0).rev = top ↔ _
      rw [Fin.rev_eq_iff, Fin.rev_last, canonical_starts_first_iff_fixes_first]
    simp only [oneCycle, rotation_cycleCount, h, fix]
  change _ = (-fix p top - oneCycle p) - (-fix (rotation u) top - oneCycle (rotation u))
  rw [hB, hE]
  omega

/-- Table 4, row 9, with the published function `A+E`. -/
theorem table4_row9 (p : P) :
    fix p 0 - fix p top =
      (fix p 0 + oneCycle p) -
        (fix (foatic reversal rotation p) 0 + oneCycle (foatic reversal rotation p)) := by
  let u := foataInverse (reversal (foataForward p))
  have hA : fix (rotation u) 0 = oneCycle p := by
    have h : rotation u 0 = 0 ↔ cycleCount p = 1 := by
      rw [rotation_first_eq_first, inverse_last]
      change foataForward p (top).rev = top ↔ _
      rw [Fin.rev_last, canonical_first_eq_max]
    simp only [fix, oneCycle, h]
  have hE : oneCycle (rotation u) = fix p top := by
    have h : cycleCount u = 1 ↔ p top = top := by
      rw [← canonical_first_eq_max, foataForward_foataInverse]
      change foataForward p (0 : Fin (n + 1)).rev = top ↔ _
      rw [Fin.rev_zero, canonical_ends_max_iff_fixes_max]
    simp only [oneCycle, rotation_cycleCount, h, fix]
  change _ = (fix p 0 + oneCycle p) - (fix (rotation u) 0 + oneCycle (rotation u))
  rw [hA, hE]
  omega

end D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour
