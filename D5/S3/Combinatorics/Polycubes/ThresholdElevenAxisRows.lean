/- GID: D5/S3/Combinatorics/Polycubes/ThresholdElevenAxisRows
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdElevenAxisRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Threshold exchanges rule out two gained axes at radius three. -/

import D5.S3.Combinatorics.Polycubes.ThresholdCoveringTwoGain

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdElevenAxisRows

open Finset
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers ThresholdComplementRows

theorem eleven_axis_two_gained_axes_excluded {n : ℕ} {w : Fin 11 → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin 11))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → 14 ≤ carrierCost 3 U V)
    {A B C D : Finset (Fin 11)} {z t x : Fin 11}
    (core : B ∩ D = {z}) (cover : B ∪ D = univ)
    (meet : A ∩ C = {z,t,x}) (zt : z ≠ t) (zx : z ≠ x) (tx : t ≠ x)
    (aSize : A.card = 4) (cSize : C.card = 4)
    (bOdd : B.card % 2 = 1) (_dOdd : D.card % 2 = 1)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D) : False := by
  have gained : A ∩ C = insert t (insert x ({z} : Finset (Fin 11))) := by
    rw [meet]
    ext i
    simp [or_comm, or_left_comm]
  exact ThresholdCoveringTwoGain.covering_two_gains_with_singleton_private_parts (r := 3)
    rows complete bound core cover (by simp) (by decide) (by decide) (by simpa using minimum)
    (by simpa using zt.symm) (by simpa using zx.symm) tx gained
    (by simpa using aSize) (by simpa using cSize) (by simp [bOdd]) mA mB mC mD

end D5.S3.Combinatorics.Polycubes.ThresholdElevenAxisRows
