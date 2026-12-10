/- GID: D5/S3/Quantum/Analysis/NullConeGravity/AcousticLatticeDetuning
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/AcousticLatticeDetuning
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive acoustic detunings have a uniform integer-lattice bound and a sharp near-collinear family. -/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive acoustic detuning on the integer lattice

The frequency is the Euclidean length in units of the common acoustic speed.
The integer squared area controls the positive mismatch under a three-mode cutoff.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.AcousticLatticeDetuning

/-- Euclidean length of an integer triple. -/
@[expose] public noncomputable def modeLength (p : Fin 3 → ℤ) : ℝ :=
  Real.sqrt ((p 0 : ℝ) ^ 2 + (p 1 : ℝ) ^ 2 + (p 2 : ℝ) ^ 2)

/-- The mismatch for joining two waves with equal acoustic speed, divided by that speed. -/
@[expose] public noncomputable def detuning (p q : Fin 3 → ℤ) : ℝ :=
  modeLength p + modeLength q - modeLength (p + q)

/-- Integer near-neighbor modes used for the upper bound. -/
@[expose] public def neighbor (n : ℕ) : Fin 3 → ℤ := ![(n : ℤ), 1, 0]

private def dot (p q : Fin 3 → ℤ) : ℝ :=
  (p 0 : ℝ) * q 0 + (p 1 : ℝ) * q 1 + (p 2 : ℝ) * q 2

private def areaSquared (p q : Fin 3 → ℤ) : ℤ :=
  (p 0 * q 1 - p 1 * q 0) ^ 2 + (p 0 * q 2 - p 2 * q 0) ^ 2 +
    (p 1 * q 2 - p 2 * q 1) ^ 2

private theorem modeLength_nonneg (p : Fin 3 → ℤ) : 0 ≤ modeLength p :=
  Real.sqrt_nonneg _

private theorem modeLength_sq (p : Fin 3 → ℤ) :
    modeLength p ^ 2 = (p 0 : ℝ) ^ 2 + (p 1 : ℝ) ^ 2 + (p 2 : ℝ) ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem one_le_modeLength {p : Fin 3 → ℤ} (hp : p ≠ 0) : 1 ≤ modeLength p := by
  have hcoord : ∃ i : Fin 3, p i ≠ 0 := by
    by_contra! h
    exact hp (funext h)
  obtain ⟨i, hi⟩ := hcoord
  have hz : (1 : ℤ) ≤ |p i| := Int.one_le_abs hi
  have hr : (1 : ℝ) ≤ |(p i : ℝ)| := by exact_mod_cast hz
  have hs : (1 : ℝ) ≤ (p i : ℝ) ^ 2 := by
    simpa only [one_pow, sq_abs] using
      (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg (p i : ℝ))).2 hr
  apply (sq_le_sq₀ (by norm_num) (modeLength_nonneg p)).1
  rw [modeLength_sq]
  fin_cases i
  · change (1 : ℝ) ≤ (p 0 : ℝ) ^ 2 at hs
    nlinarith only [hs, sq_nonneg (p 1 : ℝ), sq_nonneg (p 2 : ℝ)]
  · change (1 : ℝ) ≤ (p 1 : ℝ) ^ 2 at hs
    nlinarith only [hs, sq_nonneg (p 0 : ℝ), sq_nonneg (p 2 : ℝ)]
  · change (1 : ℝ) ≤ (p 2 : ℝ) ^ 2 at hs
    nlinarith only [hs, sq_nonneg (p 0 : ℝ), sq_nonneg (p 1 : ℝ)]

private theorem area_nonneg (p q : Fin 3 → ℤ) : 0 ≤ areaSquared p q := by
  unfold areaSquared
  positivity

private theorem area_identity (p q : Fin 3 → ℤ) :
    modeLength p ^ 2 * modeLength q ^ 2 - dot p q ^ 2 = (areaSquared p q : ℝ) := by
  rw [modeLength_sq, modeLength_sq]
  unfold areaSquared dot
  push_cast
  ring

private theorem sum_length_sq (p q : Fin 3 → ℤ) :
    modeLength (p + q) ^ 2 = modeLength p ^ 2 + modeLength q ^ 2 + 2 * dot p q := by
  rw [modeLength_sq, modeLength_sq, modeLength_sq]
  unfold dot
  simp only [Pi.add_apply, Int.cast_add]
  ring

private theorem detuning_nonneg (p q : Fin 3 → ℤ) : 0 ≤ detuning p q := by
  have hs : dot p q ^ 2 ≤ (modeLength p * modeLength q) ^ 2 := by
    have harea : (0 : ℝ) ≤ (areaSquared p q : ℝ) := by exact_mod_cast area_nonneg p q
    rw [mul_pow]
    linarith only [area_identity p q, harea]
  have habs : |dot p q| ≤ modeLength p * modeLength q := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (modeLength_nonneg p) (modeLength_nonneg q))).1
    simpa only [sq_abs] using hs
  have hdot := le_trans (le_abs_self (dot p q)) habs
  have hk : modeLength (p + q) ≤ modeLength p + modeLength q := by
    apply (sq_le_sq₀ (modeLength_nonneg (p + q))
      (add_nonneg (modeLength_nonneg p) (modeLength_nonneg q))).1
    nlinarith only [sum_length_sq p q, hdot]
  exact sub_nonneg.mpr hk

private theorem detuning_identity (p q : Fin 3 → ℤ) :
    let a := modeLength p
    let b := modeLength q
    let k := modeLength (p + q)
    let gap := detuning p q
    4 * (areaSquared p q : ℝ) = gap * (gap + 2 * k) * (k ^ 2 - (a - b) ^ 2) := by
  dsimp only
  have hsum := sum_length_sq p q
  have hfirst : detuning p q * (detuning p q + 2 * modeLength (p + q)) =
      2 * (modeLength p * modeLength q - dot p q) := by
    unfold detuning
    nlinarith only [hsum]
  have hsecond : modeLength (p + q) ^ 2 - (modeLength p - modeLength q) ^ 2 =
      2 * (modeLength p * modeLength q + dot p q) := by
    nlinarith only [hsum]
  rw [hfirst, hsecond, ← area_identity]
  ring

private theorem lower_bound
    (p q : Fin 3 → ℤ) (radius : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hR : 1 ≤ radius) (hK : modeLength (p + q) ≤ radius) (hgap : 0 < detuning p q) :
    4 ≤ radius ^ 2 * detuning p q * (detuning p q + 2 * radius) := by
  let a := modeLength p
  let b := modeLength q
  let k := modeLength (p + q)
  let gap := detuning p q
  have hkn : 0 ≤ k := modeLength_nonneg (p + q)
  have hrn : 0 ≤ radius := by linarith
  have hk2 : k ^ 2 ≤ radius ^ 2 := (sq_le_sq₀ hkn hrn).2 hK
  have harea := area_nonneg p q
  have hprod := detuning_identity p q
  change 4 * (areaSquared p q : ℝ) = gap * (gap + 2 * k) * (k ^ 2 - (a - b) ^ 2) at hprod
  have hgapK : 0 < gap + 2 * k := by linarith
  change 4 ≤ radius ^ 2 * gap * (gap + 2 * radius)
  by_cases hzero : areaSquared p q = 0
  · have hzero' : (areaSquared p q : ℝ) = 0 := by exact_mod_cast hzero
    rw [hzero', mul_zero] at hprod
    rcases mul_eq_zero.mp hprod.symm with h | h
    · exact ((mul_pos hgap hgapK).ne' h).elim
    · have hsq : k ^ 2 = (a - b) ^ 2 := sub_eq_zero.mp h
      have hg2 : 2 ≤ gap := by
        have ha : 1 ≤ a := one_le_modeLength hp
        have hb : 1 ≤ b := one_le_modeLength hq
        by_cases hab : a ≤ b
        · have heq : k = b - a := by
            apply (sq_eq_sq₀ hkn (sub_nonneg.mpr hab)).1
            nlinarith only [hsq]
          change 2 ≤ a + b - k
          linarith
        · have heq : k = a - b :=
            (sq_eq_sq₀ hkn (sub_nonneg.mpr (le_of_not_ge hab))).1 hsq
          change 2 ≤ a + b - k
          linarith
      have hg_sq : 4 ≤ gap ^ 2 := by
        simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
          (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) hgap.le).2 hg2
      have hr_sq : 1 ≤ radius ^ 2 := by
        simpa only [one_pow] using (sq_le_sq₀ (by norm_num) hrn).2 hR
      have hstep : gap ^ 2 ≤ gap * (gap + 2 * radius) :=
        calc
          gap ^ 2 = gap * gap := by ring
          _ ≤ gap * (gap + 2 * radius) := mul_le_mul_of_nonneg_left (by linarith) hgap.le
      calc
        4 ≤ gap ^ 2 := hg_sq
        _ ≤ gap * (gap + 2 * radius) := hstep
        _ ≤ radius ^ 2 * (gap * (gap + 2 * radius)) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hr_sq
            (mul_nonneg hgap.le (by linarith))
        _ = radius ^ 2 * gap * (gap + 2 * radius) := by ring
  · have hmin : (1 : ℤ) ≤ areaSquared p q := by omega
    have hmin' : (1 : ℝ) ≤ (areaSquared p q : ℝ) := by exact_mod_cast hmin
    have hfactor : k ^ 2 - (a - b) ^ 2 ≤ radius ^ 2 := by
      linarith only [hk2, sq_nonneg (a - b)]
    calc
      4 ≤ 4 * (areaSquared p q : ℝ) := by linarith
      _ = gap * (gap + 2 * k) * (k ^ 2 - (a - b) ^ 2) := hprod
      _ ≤ gap * (gap + 2 * k) * radius ^ 2 :=
        mul_le_mul_of_nonneg_left hfactor (mul_pos hgap hgapK).le
      _ ≤ gap * (gap + 2 * radius) * radius ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hgap.le)
          (sq_nonneg radius)
      _ = radius ^ 2 * gap * (gap + 2 * radius) := by ring

private theorem neighbor_bound (n : ℕ) :
    let p := neighbor n
    let q := neighbor (n + 1)
    let k := modeLength (p + q)
    1 < k ∧ modeLength p ≤ k ∧ modeLength q ≤ k ∧
      0 < detuning p q ∧ detuning p q * k * (k ^ 2 - 1) ≤ 2 := by
  dsimp only
  let p := neighbor n
  let q := neighbor (n + 1)
  let a := modeLength p
  let b := modeLength q
  let k := modeLength (p + q)
  let gap := detuning p q
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ha : 0 ≤ a := modeLength_nonneg p
  have hb : 0 ≤ b := modeLength_nonneg q
  have hk : 0 ≤ k := modeLength_nonneg (p + q)
  have ha2 : a ^ 2 = (n : ℝ) ^ 2 + 1 := by
    dsimp [a, p]
    rw [modeLength_sq]
    norm_num [neighbor]
  have hb2 : b ^ 2 = ((n : ℝ) + 1) ^ 2 + 1 := by
    dsimp [b, q]
    rw [modeLength_sq]
    norm_num [neighbor]
  have hk2 : k ^ 2 = (2 * (n : ℝ) + 1) ^ 2 + 4 := by
    dsimp [k, p, q]
    rw [modeLength_sq]
    norm_num [Pi.add_apply, neighbor]
    ring
  have harea : areaSquared p q = 1 := by
    dsimp [p, q]
    norm_num [areaSquared, neighbor]
  have hgt : 1 < k := by
    apply (sq_lt_sq₀ (by norm_num) hk).1
    rw [hk2]
    nlinarith only [sq_nonneg (2 * (n : ℝ) + 1)]
  have hak : a ≤ k := (sq_le_sq₀ ha hk).1 (by nlinarith only [ha2, hk2, hn])
  have hbk : b ≤ k := (sq_le_sq₀ hb hk).1 (by nlinarith only [hb2, hk2, hn])
  have hab : a ≤ b := (sq_le_sq₀ ha hb).1 (by nlinarith only [ha2, hb2, hn])
  have hna : (n : ℝ) ≤ a := (sq_le_sq₀ hn ha).1 (by linarith only [ha2])
  have hba : b ≤ a + 1 := (sq_le_sq₀ hb (by linarith)).1
    (by nlinarith only [ha2, hb2, hna])
  have hdiff : (a - b) ^ 2 ≤ 1 := by
    have hbd : 0 ≤ b - a := by linarith
    have hbd_le : b - a ≤ 1 := by linarith
    have hbd_sq := (sq_le_sq₀ hbd (by norm_num : (0 : ℝ) ≤ 1)).2 hbd_le
    nlinarith only [hbd_sq]
  have hprod := detuning_identity p q
  change 4 * (areaSquared p q : ℝ) = gap * (gap + 2 * k) * (k ^ 2 - (a - b) ^ 2) at hprod
  rw [harea, Int.cast_one, mul_one] at hprod
  have hgn : 0 ≤ gap := detuning_nonneg p q
  have hgap : 0 < gap := by
    by_contra! hlo
    have hzero : gap = 0 := le_antisymm hlo hgn
    simp [hzero] at hprod
  have hkSq : 1 ≤ k ^ 2 := by
    simpa only [one_pow] using (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hk).2 hgt.le
  have hlower : (gap * (2 * k)) * (k ^ 2 - 1) ≤ 4 := by
    rw [hprod]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (by linarith only [hgn]) hgn
    · linarith only [hdiff]
    · linarith only [hkSq]
    · exact mul_nonneg hgn (by linarith)
  change 1 < k ∧ a ≤ k ∧ b ≤ k ∧ 0 < gap ∧ gap * k * (k ^ 2 - 1) ≤ 2
  refine ⟨hgt, hak, hbk, hgap, ?_⟩
  nlinarith only [hlower]

/-- The positive-gap lower inequality under a common cutoff and a family with
the matching leading inverse-cubic scale. -/
public theorem acoustic_lattice_detuning :
    let gap := detuning
    (∀ (p q : Fin 3 → ℤ) (radius : ℝ), p ≠ 0 → q ≠ 0 →
      1 ≤ radius → modeLength p ≤ radius → modeLength q ≤ radius →
      modeLength (p + q) ≤ radius → 0 < gap p q →
      4 ≤ radius ^ 2 * gap p q * (gap p q + 2 * radius)) ∧
    (∀ n : ℕ, let p := neighbor n
      let q := neighbor (n + 1)
      let k := modeLength (p + q)
      1 < k ∧ modeLength p ≤ k ∧ modeLength q ≤ k ∧
        0 < gap p q ∧ gap p q * k * (k ^ 2 - 1) ≤ 2) := by
  intro gap
  refine ⟨?_, neighbor_bound⟩
  intro p q radius hp hq hR _ _ hK hgap
  exact lower_bound p q radius hp hq hR hK hgap

#print axioms acoustic_lattice_detuning

end D5.S3.Quantum.Analysis.NullConeGravity.AcousticLatticeDetuning
