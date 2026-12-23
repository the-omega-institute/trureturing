/- GID: D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The same normalized Euclidean area law holds in every signed Bell corner. -/

import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Distribution

/-! Transport of the concurrence-plane area measure to the four Bell corners. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.BellDiagonalCHSH

open Set MeasureTheory
open scoped ENNReal
open D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation (concurrence)

/-- Signed vertices in Bell order, acting by coordinatewise multiplication. -/
def sign (j : Fin 4) : ℝ × ℝ × ℝ :=
  ![(1,-1,1),(-1,1,1),(1,1,-1),(-1,-1,-1)] j

private def relabel (j : Fin 4) : Equiv.Perm (Fin 4) :=
  ![Equiv.refl _, Equiv.swap 0 1 * Equiv.swap 2 3,
     Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2] j

private theorem relabel_zero (j : Fin 4) : relabel j 0 = j := by
  fin_cases j <;> decide

private theorem weights_sign (j i : Fin 4) (x y z : ℝ) :
    weights ((sign j).1*x) ((sign j).2.1*y) ((sign j).2.2*z) (relabel j i) =
      weights x (-y) z i := by
  fin_cases j <;> fin_cases i <;> norm_num [sign, relabel, weights, Equiv.Perm.mul_apply,
    Equiv.swap_apply_def] <;> ring

private theorem scoreSq_sign (j : Fin 4) (x y z : ℝ) :
    scoreSq ((sign j).1*x) ((sign j).2.1*y) ((sign j).2.2*z) = scoreSq x (-y) z := by
  fin_cases j <;> norm_num [sign, scoreSq, even_two.neg_pow]

/-- The four affine weights give exactly the plane slice in each reflected corner. -/
theorem signed_slice_iff (j : Fin 4) {c x y z : ℝ} (hc : 0 < c) :
    let w := weights ((sign j).1*x) ((sign j).2.1*y) ((sign j).2.2*z)
    ((∀ i, 0 ≤ w i) ∧ concurrence w = c ∧
      w j = Finset.univ.sup' Finset.univ_nonempty w) ↔
    c ≤ x ∧ c ≤ y ∧ c ≤ z ∧ x+y+z = 1+2*c := by
  let w := weights ((sign j).1*x) ((sign j).2.1*y) ((sign j).2.2*z)
  let p := weights x (-y) z
  have hp : ∀ i, w (relabel j i) = p i := fun i => weights_sign j i x y z
  have ws : Finset.univ.sup' Finset.univ_nonempty w =
      Finset.univ.sup' Finset.univ_nonempty p := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      obtain ⟨k,rfl⟩ := (relabel j).surjective i
      rw [hp]
      exact Finset.le_sup' p (Finset.mem_univ k)
    · apply Finset.sup'_le
      intro i _
      rw [← hp i]
      exact Finset.le_sup' w (Finset.mem_univ (relabel j i))
  have hn : (∀ i, 0 ≤ w i) ↔ physical x (-y) z := by
    constructor
    · intro h i
      change 0 ≤ p i
      rw [← hp i]
      exact h _
    · intro h i
      obtain ⟨k,rfl⟩ := (relabel j).surjective i
      rw [hp]
      exact h k
  have hw : w j = p 0 := by simpa only [relabel_zero] using hp 0
  change ((∀ i, 0 ≤ w i) ∧ concurrence w = c ∧
      w j = Finset.univ.sup' Finset.univ_nonempty w) ↔ _
  unfold concurrence
  rw [hn, ws, hw]
  exact corner_slice_iff hc

/-- Coordinates in an orthonormal basis of the unsigned plane, centred at its centroid. -/
noncomputable def intrinsic (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1-p.2)/Real.sqrt 2, (3*(p.1+p.2)-2*(1+2*c))/Real.sqrt 6)

theorem intrinsic_distance_sq (c : ℝ) (p q : ℝ × ℝ) :
    ((intrinsic c p).1-(intrinsic c q).1)^2 + ((intrinsic c p).2-(intrinsic c q).2)^2 =
      (p.1-q.1)^2+(p.2-q.2)^2+(third c p-third c q)^2 := by
  have h6 : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by norm_num)
  simp only [intrinsic, ← sub_div, div_pow, sqrt_two_sq, h6, third]
  ring

/-- The projected measure changes by the constant Gram factor in orthonormal coordinates. -/
theorem volume_intrinsic (c : ℝ) (S : Set (ℝ × ℝ)) :
    volume (intrinsic c '' S) = ENNReal.ofReal (Real.sqrt 3) * volume S := by
  let r := Real.sqrt 2
  let s := Real.sqrt 6
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hdet : |(1/r)*(3/s)-(-1/r)*(3/s)| = Real.sqrt 3 := by
    have he : (1/r)*(3/s)-(-1/r)*(3/s) = 6/(r*s) := by ring
    rw [he, abs_of_pos (by positivity)]
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    have h6 : s^2 = 6 := Real.sq_sqrt (by norm_num)
    rw [div_pow, mul_pow, show r^2 = 2 from sqrt_two_sq, h6, Real.sq_sqrt (by norm_num)]
    norm_num
  have he : intrinsic c =
      (fun p => planeLinear (1/r) (-1/r) (3/s) (3/s) p + (0, -2*(1+2*c)/s)) := by
    funext p
    apply Prod.ext <;> simp [intrinsic, planeLinear, r, s] <;> ring
  rw [he, volume_planeAffine, hdet]

/-- Projection to the first two signed coordinates of a corner. -/
def signedChart (j : Fin 4) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((sign j).1*p.1,(sign j).2.1*p.2)

private theorem volume_signedChart (j : Fin 4) (S : Set (ℝ × ℝ)) :
    volume (signedChart j '' S) = volume S := by
  have he : signedChart j =
      (fun p => planeLinear (sign j).1 0 0 (sign j).2.1 p + (0 : ℝ × ℝ)) := by
    funext p
    simp [signedChart, planeLinear]
  rw [he, volume_planeAffine]
  fin_cases j <;> norm_num [sign]

/-- The sublevel measure in a signed chart, using the signed three-correlation score. -/
theorem signed_sublevel_area (j : Fin 4) (c r : ℝ) :
    volume (signedChart j '' {p ∈ slice c |
      Real.sqrt (scoreSq ((sign j).1*p.1) ((sign j).2.1*p.2) ((sign j).2.2*third c p)) ≤ r}) =
      volume (slice c ∩ {p | score c p ≤ r}) := by
  rw [volume_signedChart]
  simp only [scoreSq_sign, score, inter_ofPred_eq_sep]

/-- The coordinate and orthonormal area ratios agree. -/
theorem cdf_eq_intrinsic (c r : ℝ) :
    cdf c r = volume.real (intrinsic c '' (slice c ∩ {p | score c p ≤ r})) /
      volume.real (intrinsic c '' slice c) := by
  have h : 0 < Real.sqrt 3 := by positivity
  unfold cdf
  simp only [measureReal_def, volume_intrinsic, ENNReal.toReal_mul, ENNReal.toReal_ofReal h.le]
  field_simp

end D5.S3.Quantum.Entanglement.BellDiagonalCHSH
