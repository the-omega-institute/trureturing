/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reusable unit-displacement specification for residual column permutations.
-/

import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Basic

namespace ColumnPermutation

abbrev Offset (n : ℕ) := {d : ZMod n // d ≠ 0 ∧ d ≠ 1}

/-- A column permutation carrying the exact unit-displacement obligation used by
residual factors. -/
structure Witness (n : ℕ) where
  perm : Offset n ≃ Offset n
  unit_displacement : ∀ d, IsUnit ((perm d).1 - d.1)

private def swap5 : Equiv.Perm (Offset 5) :=
  Equiv.swap ⟨2, by decide⟩ ⟨3, by decide⟩ |>.trans
    (Equiv.swap ⟨4, by decide⟩ ⟨3, by decide⟩)

/-- The preregistered modulus-five cycle on the residual offsets. -/
def witness5 : Witness 5 where
  perm := swap5
  unit_displacement := by
    intro d
    fin_cases d
    all_goals decide

private def swap7 : Equiv.Perm (Offset 7) :=
  (Equiv.swap ⟨4, by decide⟩ ⟨6, by decide⟩).trans
    ((Equiv.swap ⟨2, by decide⟩ ⟨3, by decide⟩).trans
      (Equiv.swap ⟨2, by decide⟩ ⟨5, by decide⟩))

/-- The preregistered modulus-seven exceptional permutation. -/
def witness7 : Witness 7 where
  perm := swap7
  unit_displacement := by
    intro d
    fin_cases d
    all_goals decide

/-- The step after multiplying the residual offsets by four. -/
def scaledStep (n x : ℕ) : ℕ :=
  if x = 1 then n - 1
  else if x = n - 1 then 1
  else if x = 2 then 3
  else if x = 3 then 2
  else if x = 5 then 6
  else if x = 6 then 7
  else if x = 7 then 5
  else if x % 2 = 0 then x + 1 else x - 1

/-- After scaling the residual offsets by four, the step stays in the allowed set
and has unit displacement for every odd modulus of size at least nine. -/
theorem scaledStep_spec {n x : ℕ} (hn : 9 ≤ n) (ho : Odd n)
    (hx : x < n) (h0 : x ≠ 0) (h4 : x ≠ 4) :
    scaledStep n x < n ∧ scaledStep n x ≠ 0 ∧ scaledStep n x ≠ 4 ∧
      IsUnit ((scaledStep n x : ZMod n) - (x : ZMod n)) := by
  have hp := Nat.odd_iff.mp ho
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try (unfold scaledStep; split_ifs <;> omega)
  have htwo : IsUnit (2 : ZMod n) := ZMod.isUnit_iff_coprime 2 n |>.mpr ho.coprime_two_left
  have hlast : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  unfold scaledStep
  split_ifs with h1 hlast' h2 h3 h5 h6 h7 hpar
  · subst x
    simpa [hlast, show (-1 : ZMod n) - 1 = -2 by ring] using htwo.neg
  · subst x
    rw [hlast]
    simpa [show (1 : ZMod n) - -1 = 2 by ring] using htwo
  · subst x
    simp [show (3 : ZMod n) - 2 = 1 by ring]
  · subst x
    simp [show (2 : ZMod n) - 3 = -1 by ring]
  · subst x
    simp [show (6 : ZMod n) - 5 = 1 by ring]
  · subst x
    simp [show (7 : ZMod n) - 6 = 1 by ring]
  · subst x
    simpa [show (5 : ZMod n) - 7 = -2 by ring] using htwo.neg
  · simp [Nat.cast_add]
  · rw [Nat.cast_sub (show 1 ≤ x by omega), Nat.cast_one,
      show (x : ZMod n) - 1 - x = -1 by ring]
    exact isUnit_neg_one

private abbrev ScaledOffset (n : ℕ) := {x : ℕ // x < n ∧ x ≠ 0 ∧ x ≠ 4}

private theorem scaledStep_tail {n x : ℕ} (hx : 8 ≤ x) (hlast : x ≠ n - 1) :
    scaledStep n x = if x % 2 = 0 then x + 1 else x - 1 := by
  simp [scaledStep, hlast, show x ≠ 1 by omega, show x ≠ 2 by omega,
    show x ≠ 3 by omega, show x ≠ 5 by omega, show x ≠ 6 by omega, show x ≠ 7 by omega]

private theorem scaledStep_pairs {n x : ℕ} (hn : 9 ≤ n) (ho : Odd n)
    (hx : x < n) (h0 : x ≠ 0) (h4 : x ≠ 4) (h5 : x ≠ 5) (h6 : x ≠ 6) (h7 : x ≠ 7) :
    (scaledStep n x ≠ 5 ∧ scaledStep n x ≠ 6 ∧ scaledStep n x ≠ 7) ∧
      scaledStep n (scaledStep n x) = x := by
  by_cases h1 : x = 1
  · subst x
    simp [scaledStep, show n - 1 ≠ 1 by omega, show n - 1 ≠ 5 by omega,
      show n - 1 ≠ 6 by omega, show n - 1 ≠ 7 by omega]
  by_cases hlast : x = n - 1
  · subst x
    simp [scaledStep, h1]
  by_cases h2 : x = 2
  · subst x
    simp [scaledStep, hlast, show 3 ≠ n - 1 by omega]
  by_cases h3 : x = 3
  · subst x
    simp [scaledStep, hlast, show 2 ≠ n - 1 by omega]
  have hp := Nat.odd_iff.mp ho
  rw [scaledStep_tail (by omega : 8 ≤ x) hlast]
  split_ifs with he
  · rw [scaledStep_tail (by omega : 8 ≤ x + 1) (by omega)]
    simp [show (x + 1) % 2 ≠ 0 by omega]
    omega
  · rw [scaledStep_tail (by omega : 8 ≤ x - 1) (by omega)]
    simp [show (x - 1) % 2 = 0 by omega]
    omega

private def scaledForward {n : ℕ} (hn : 9 ≤ n) (ho : Odd n) (x : ScaledOffset n) :
    ScaledOffset n :=
  let h := scaledStep_spec hn ho x.2.1 x.2.2.1 x.2.2.2
  ⟨scaledStep n x.1, h.1, h.2.1, h.2.2.1⟩

/-- The inverse reverses the three-cycle and follows the original step on every pair. -/
private def scaledBackward {n : ℕ} (hn : 9 ≤ n) (ho : Odd n) (x : ScaledOffset n) :
    ScaledOffset n :=
  if x.1 = 5 then ⟨7, by omega⟩
  else if x.1 = 6 then ⟨5, by omega⟩
  else if x.1 = 7 then ⟨6, by omega⟩
  else scaledForward hn ho x

private def scaledPerm {n : ℕ} (hn : 9 ≤ n) (ho : Odd n) : Equiv.Perm (ScaledOffset n) where
  toFun := scaledForward hn ho
  invFun := scaledBackward hn ho
  left_inv := by
    rintro ⟨x, hx, h0, h4⟩
    apply Subtype.ext
    change (scaledBackward hn ho (scaledForward hn ho ⟨x, hx, h0, h4⟩)).1 = x
    by_cases h5 : x = 5
    · subst x
      simp [scaledBackward, scaledForward, scaledStep, show 5 ≠ n - 1 by omega]
    by_cases h6 : x = 6
    · subst x
      simp [scaledBackward, scaledForward, scaledStep, show 6 ≠ n - 1 by omega]
    by_cases h7 : x = 7
    · subst x
      simp [scaledBackward, scaledForward, scaledStep, show 7 ≠ n - 1 by omega]
    obtain ⟨⟨hy5, hy6, hy7⟩, hpair⟩ := scaledStep_pairs hn ho hx h0 h4 h5 h6 h7
    simpa [scaledBackward, scaledForward, hy5, hy6, hy7] using hpair
  right_inv := by
    rintro ⟨x, hx, h0, h4⟩
    apply Subtype.ext
    change (scaledForward hn ho (scaledBackward hn ho ⟨x, hx, h0, h4⟩)).1 = x
    by_cases h5 : x = 5
    · subst x
      simp [scaledBackward, scaledForward, scaledStep, show 7 ≠ n - 1 by omega]
    by_cases h6 : x = 6
    · subst x
      simp [scaledBackward, scaledForward, scaledStep, show 5 ≠ n - 1 by omega]
    by_cases h7 : x = 7
    · subst x
      simp [scaledBackward, scaledForward, scaledStep, show 6 ≠ n - 1 by omega]
    have hpair := (scaledStep_pairs hn ho hx h0 h4 h5 h6 h7).2
    simpa [scaledBackward, scaledForward, h5, h6, h7] using hpair

private def scaleByFour {n : ℕ} (ho : Odd n) : Equiv.Perm (ZMod n) :=
  (ZMod.unitOfCoprime 4 (ho.coprime_two_left.pow_left 2)).mulLeft

private theorem scaleByFour_apply {n : ℕ} (ho : Odd n) (a : ZMod n) :
    scaleByFour ho a = 4 * a := rfl

private def scaleOffsets {n : ℕ} (hn : 9 ≤ n) (ho : Odd n) : Offset n ≃ ScaledOffset n := by
  letI : NeZero n := ⟨by omega⟩
  refine {
    toFun := fun d => ⟨(scaleByFour ho d.1).val, ZMod.val_lt _, ?_, ?_⟩
    invFun := fun x => ⟨(scaleByFour ho).symm (x.1 : ZMod n), ?_, ?_⟩
    left_inv := fun d => Subtype.ext (by simp)
    right_inv := fun x => Subtype.ext (by simp [ZMod.val_natCast_of_lt x.2.1]) }
  · intro h
    apply d.2.1 ((scaleByFour ho).injective ?_)
    simpa [ZMod.natCast_zmod_val, scaleByFour_apply] using
      congrArg (fun x : ℕ => (x : ZMod n)) h
  · intro h
    apply d.2.2 ((scaleByFour ho).injective ?_)
    simpa [ZMod.natCast_zmod_val, scaleByFour_apply] using
      congrArg (fun x : ℕ => (x : ZMod n)) h
  · intro h
    have hcast := congrArg (scaleByFour ho) h
    have hzero : (x.1 : ZMod n) = 0 := by simpa [scaleByFour_apply] using hcast
    exact x.2.2.1 (by simpa [ZMod.val_natCast_of_lt x.2.1] using congrArg ZMod.val hzero)
  · intro h
    have hcast := congrArg (scaleByFour ho) h
    have hfour : (x.1 : ZMod n) = 4 := by simpa [scaleByFour_apply] using hcast
    exact x.2.2.2 (by
      have hval := congrArg ZMod.val hfour
      change (x.1 : ZMod n).val = ((4 : ℕ) : ZMod n).val at hval
      rwa [ZMod.val_natCast_of_lt x.2.1, ZMod.val_natCast_of_lt (show 4 < n by omega)] at hval)

private theorem scaleOffsets_cast {n : ℕ} (hn : 9 ≤ n) (ho : Odd n) (d : Offset n) :
    ((scaleOffsets hn ho d).1 : ZMod n) = 4 * d.1 := by
  let : NeZero n := ⟨by omega⟩
  exact (ZMod.natCast_zmod_val _).trans (scaleByFour_apply ho d.1)

private def offsetPerm {n : ℕ} (hn : 9 ≤ n) (ho : Odd n) : Equiv.Perm (Offset n) :=
  let scale := scaleOffsets hn ho
  scale.trans ((scaledPerm hn ho).trans scale.symm)

private theorem offsetPerm_scaled {n : ℕ} (hn : 9 ≤ n) (ho : Odd n) (d : Offset n) :
    4 * (offsetPerm hn ho d).1 = (scaledStep n (scaleOffsets hn ho d).1 : ZMod n) := by
  rw [← scaleOffsets_cast hn ho (offsetPerm hn ho d)]
  change ((scaleOffsets hn ho ((scaleOffsets hn ho).symm
    (scaledPerm hn ho (scaleOffsets hn ho d)))).1 : ZMod n) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Residual column offsets have a unit-displacement permutation for every odd
modulus of size at least nine. -/
def witnessOdd {n : ℕ} (hn : 9 ≤ n) (ho : Odd n) : Witness n where
  perm := offsetPerm hn ho
  unit_displacement d := by
    let x := scaleOffsets hn ho d
    have hunit : IsUnit ((scaledStep n x.1 : ZMod n) - (x.1 : ZMod n)) :=
      (scaledStep_spec hn ho x.2.1 x.2.2.1 x.2.2.2).2.2.2
    apply isUnit_of_mul_isUnit_right (x := (4 : ZMod n))
    rw [mul_sub, offsetPerm_scaled hn ho d, ← scaleOffsets_cast hn ho d]
    exact hunit

/-- The distinguished input and output are the unique offsets scaled by four
to 2 and 3, respectively. -/
theorem witnessOdd_half {n : ℕ} (hn : 9 ≤ n) (ho : Odd n) (d : Offset n)
    (hd : 4 * d.1 = (2 : ZMod n)) :
    4 * ((witnessOdd hn ho).perm d).1 = (3 : ZMod n) := by
  have hcast : ((scaleOffsets hn ho d).1 : ZMod n) = 2 :=
    (scaleOffsets_cast hn ho d).trans hd
  have hval : (scaleOffsets hn ho d).1 = 2 := by
    have hval := congrArg ZMod.val hcast
    change ((scaleOffsets hn ho d).1 : ZMod n).val = ((2 : ℕ) : ZMod n).val at hval
    rwa [ZMod.val_natCast_of_lt (scaleOffsets hn ho d).2.1,
      ZMod.val_natCast_of_lt (show 2 < n by omega)] at hval
  change 4 * (offsetPerm hn ho d).1 = _
  rw [offsetPerm_scaled hn ho d, hval]
  simp [scaledStep, show 2 ≠ n - 1 by omega]

/-- At modulus five, the distinguished transition is from 3 to 2. -/
theorem witness5_half :
    (witness5.perm ⟨3, by decide⟩).1 = (2 : ZMod 5) := by decide

/-- At modulus seven, the distinguished transition is from 4 to 6. -/
theorem witness7_half :
    (witness7.perm ⟨4, by decide⟩).1 = (6 : ZMod 7) := by decide

end ColumnPermutation
