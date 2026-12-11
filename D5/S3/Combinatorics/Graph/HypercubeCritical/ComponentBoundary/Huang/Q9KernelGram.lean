/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9KernelGram
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9KernelGram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: The isotropic Huang kernel gives Gram and modular distance constraints. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang

/-! The standard coordinate pairing vanishes on an isotropic weighted Huang kernel.
Splitting coordinates gives a Gram identity for any rank or support cut. Over `ZMod 3`,
the norm of a difference counts Hamming disagreements modulo three.

Source: https://github.com/the-omega-institute/trureturing/issues/43272. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.Q9KernelGram

open scoped BigOperators
open BalancedCriticalSpectrum (Q flip)
open Q9IsotropicHuang (flipSign weightedAction weightedLinear weightedLinear_apply
  weightedAction_image_eq_kernel)
open private flipSign_cast from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang
open private huangMatrix_symmetric from
  D5.S3.Combinatorics.Graph.HypercubeSubQuorum

private theorem flipSign_flip {n : ℕ} (i : Fin n) (x : Q n) :
    flipSign i (flip x i) = flipSign i x := by
  apply Int.cast_injective (α := ℝ)
  rw [flipSign_cast, flipSign_cast, BalancedCriticalSpectrum.flip_flip, huangMatrix_symmetric]

/-- Weighted Huang action is self-adjoint for the coordinate pairing over any
commutative ring; no isotropy assumption is needed. -/
theorem weightedAction_self_adjoint {R : Type*} [CommRing R]
    (w : Fin 9 → R) (f g : Q 9 → R) :
    ∑ x, weightedAction w f x * g x = ∑ x, f x * weightedAction w g x := by
  classical
  calc
    _ = ∑ i, ∑ x, w i * (flipSign i x : R) * f (flip x i) * g x := by
      simp only [weightedAction, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ x, f x * (w i * (flipSign i x : R) * g (flip x i)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Fintype.sum_bijective (fun x : Q 9 => flip x i)
        (Function.Involutive.bijective (fun x => BalancedCriticalSpectrum.flip_flip x i))
      intro x
      rw [BalancedCriticalSpectrum.flip_flip, flipSign_flip]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [weightedAction, Finset.mul_sum]

/-- With isotropic weights and a nonzero coordinate, every two kernel words
are orthogonal, since each kernel word is an image of the self-adjoint action. -/
theorem kernel_pairing_eq_zero {F : Type*} [Field F]
    (w : Fin 9 → F) (hw : ∑ i, w i ^ 2 = 0) (i : Fin 9) (hi : w i ≠ 0)
    (f g : Q 9 → F) (hf : weightedAction w f = 0) (hg : weightedAction w g = 0) :
    ∑ x, f x * g x = 0 := by
  have hmem : f ∈ Set.range (weightedAction w) := by
    rw [weightedAction_image_eq_kernel w hw i hi]
    exact hf
  obtain ⟨u, rfl⟩ := hmem
  rw [weightedAction_self_adjoint, hg]
  simp

/-- The Gram contribution of any coordinate cut is the negative contribution
of its complement. A rank cut or a support cut is a choice of `p`. -/
theorem kernel_pairing_cut {F : Type*} [Field F]
    (w : Fin 9 → F) (hw : ∑ i, w i ^ 2 = 0) (i : Fin 9) (hi : w i ≠ 0)
    (f g : Q 9 → F) (hf : weightedAction w f = 0) (hg : weightedAction w g = 0)
    (p : Q 9 → Prop) [DecidablePred p] :
    ∑ x ∈ Finset.univ.filter p, f x * g x =
      -(∑ x ∈ Finset.univ.filter (fun x => ¬p x), f x * g x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [Finset.sum_filter_add_sum_filter_not]
  exact kernel_pairing_eq_zero w hw i hi f g hf hg

private theorem ternary_square (z : ZMod 3) : z * z = if z = 0 then 0 else 1 := by
  fin_cases z <;> decide

private theorem sum_sq_sub_eq_disagreements (s : Finset (Q 9)) (f g : Q 9 → ZMod 3) :
    ∑ x ∈ s, (f x - g x) * (f x - g x) =
      ((s.filter fun x => f x ≠ g x).card : ZMod 3) := by
  classical
  calc
    _ = ∑ x ∈ s, if f x ≠ g x then (1 : ZMod 3) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : f x = g x
      · simp [h]
      · have hn : f x - g x ≠ 0 := sub_ne_zero.mpr h
        simp [ternary_square, hn, h]
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- Any two ternary weighted kernel words have opposite Hamming disagreement
counts modulo three on a cut and its complement. -/
theorem kernel_hamming_cut (w : Fin 9 → ZMod 3) (hw : ∑ i, w i ^ 2 = 0)
    (i : Fin 9) (hi : w i ≠ 0) (f g : Q 9 → ZMod 3)
    (hf : weightedAction w f = 0) (hg : weightedAction w g = 0)
    (p : Q 9 → Prop) [DecidablePred p] :
    (((Finset.univ.filter p).filter fun x => f x ≠ g x).card : ZMod 3) =
      -(((Finset.univ.filter fun x => ¬p x).filter fun x => f x ≠ g x).card : ZMod 3) := by
  have hsub : weightedAction w (f - g) = 0 := by
    rw [← weightedLinear_apply, map_sub, weightedLinear_apply, weightedLinear_apply,
      hf, hg, sub_self]
  have h := kernel_pairing_cut w hw i hi (f - g) (f - g) hsub hsub p
  simpa only [Pi.sub_apply, sum_sq_sub_eq_disagreements] using h

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.Q9KernelGram
