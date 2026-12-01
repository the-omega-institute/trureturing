/- GID: D5/S3/Observer/Tomography/PaletteCovariance
   generality: G
   mirror-B: D5/B/S3/Observer/Tomography/PaletteCovariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A common finite palette annihilates the alternating paired-versus-independent matching statistic. -/

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

namespace D5.S3.Observer.Tomography.PaletteCovariance

open scoped BigOperators Matrix
open Finset Matrix

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Mean colour response of one slot, and shared and independent pair responses. -/
def mean (w f : I → R) : R := ∑ a, w a * f a

def shared (w f g : I → R) : R := ∑ a, w a * f a * g a

def independent (w f g : I → R) : R := mean w f * mean w g

/-- Centred left-right observation on every pair of slots. -/
def contrast (w : I → R) (L B : Matrix I I R) : Matrix I I R :=
  of fun i j => shared w (L i) (B j) - independent w (L i) (B j)

private def centered (w : I → R) : Matrix I I R :=
  of fun a b => (if a = b then w a else 0) - w a * w b

private theorem factor (w : I → R) (L B : Matrix I I R) :
    contrast w L B = L * centered w * B.transpose := by
  ext i j
  simp only [contrast, of_apply, mul_apply, transpose_apply, centered, shared, independent, mean]
  simp_rw [mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp [mul_ite]
    apply Finset.sum_congr rfl
    intro a _
    ring
  · rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring

private theorem centered_det [Nonempty I] (w : I → R) (hw : ∑ a, w a = 1) :
    (centered w).det = 0 := by
  let v : I → R := fun _ => 1
  have null : centered w *ᵥ v = 0 := by
    ext a
    simp [v, centered, Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
  have he := congrArg (fun y => (centered w).adjugate *ᵥ y) null
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at he
  simpa [v] using congrFun he (Classical.choice ‹Nonempty I›)

/-- Expanding each contrast chooses a tied pair or two independent draws. The full
permutation and subset sum vanishes for every normalized palette and all emission tables. -/
theorem matching_obstruction [Nonempty I] (w : I → R) (hw : ∑ a, w a = 1)
    (L B : Matrix I I R) :
    (contrast w L B).det = 0 ∧
    (∀ σ : Equiv.Perm I, (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ (∅ : Finset I).card ≠ 0) ∧
    (∑ σ : Equiv.Perm I, (Equiv.Perm.sign σ : R) *
      ∑ S ∈ (Finset.univ : Finset I).powerset, (-1 : R) ^ S.card *
        (∏ i ∈ Finset.univ \ S, shared w (L (σ i)) (B i)) *
        ∏ i ∈ S, independent w (L (σ i)) (B i)) = 0 := by
  have hz : (contrast w L B).det = 0 := by rw [factor, Matrix.det_mul, Matrix.det_mul, centered_det w hw]; ring
  refine ⟨hz, ?_, ?_⟩
  · intro σ
    simp
  · rw [Matrix.det_apply'] at hz
    simpa only [contrast, Matrix.of_apply, Finset.prod_sub] using hz

end D5.S3.Observer.Tomography.PaletteCovariance
