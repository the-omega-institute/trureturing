/- GID: D5/S3/Quantum/FourierCircuit/KramersSharedVertexObstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersSharedVertexObstruction
   mirror-E: none(waiver:actual-quaternionic-packet-transport)
   anchors: []
   utility: none
   digest: Three permuted shared quaternionic Fourier vertices contradict simultaneous component autocorrelation. -/

import D5.S3.Quantum.Gauge.FiniteSpectralTripleSM
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open Matrix
open scoped Quaternion ComplexConjugate Matrix BigOperators
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.FourierCircuit.KramersSharedVertexObstruction

open D5.S3.Quantum.Gauge.FiniteSpectralTripleSM (quatMatrix)

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ

-- In order three, two permutations agree in slope or have opposite
-- slope. This finite exact structural dichotomy is consumed below.
private theorem permutation_slope :
    ∀ a b : Fin 3 → Fin 3, Function.Injective a → Function.Injective b →
      (∀ s, a s-b s=a 0-b 0) ∨ (∀ s, a s+b s=a 0+b 0) := by
  decide

-- A nonzero component whose consecutive phases have the same nonzero
-- ratio cannot satisfy literal three-point cyclic autocorrelation.
private theorem constant_ratio_impossible (f : Fin 3 → ℂ) (ζ : ℂ)
    (hn : ζ ≠ 0) (h0 : f 0 ≠ 0)
    (hstep : ∀ s, f (s+1)=ζ*f s)
    (hc : (∑ s : Fin 3, f s*conj (f (s+1)))=0) : False := by
  have he : (∑ s : Fin 3, f s*conj (f (s+1)))=
      conj ζ * (∑ s : Fin 3, f s*conj (f s)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [hstep s, map_mul]
    ring
  rw [hc] at he
  have hz : (∑ s : Fin 3, f s*conj (f s))=0 :=
    (mul_eq_zero.mp he.symm).resolve_left (by simpa using hn)
  have hr := congrArg Complex.re hz
  norm_num [Fin.sum_univ_three,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.add_re] at hr
  have hpos : 0 < Complex.normSq (f 0) := Complex.normSq_pos.mpr h0
  simp only [Complex.normSq_apply] at hpos
  nlinarith [sq_nonneg (f 1).re,sq_nonneg (f 1).im,
    sq_nonneg (f 2).re,sq_nonneg (f 2).im]

/-- Literal relative quaternionic packet transports cannot simultaneously
have three shared vertices whose two Fourier column lists are permutations,
two nonzero complex components, and both cyclic autocorrelations zero.

The diagonal matrices are the actual embedded order-three character phases.
An alignment proof in the common-antiunitary rank-two chart supplies the
two permutation hypotheses and nonzero components. This theorem proves the
composed transport obstruction, not the entire antiunitary orbit reduction. -/
theorem no_permuted_shared_vertices
    (χ : Fin 3 → ℂ) (a b : Fin 3 → Fin 3) (q : Fin 3 → ℍ[ℝ])
    (hmul : ∀ i j, χ (i+j)=χ i*χ j)
    (hnχ : ∀ i, χ i ≠ 0)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hnα : quatMatrix (q 0) 0 0 ≠ 0)
    (hnβ : quatMatrix (q 0) 0 1 ≠ 0)
    (hstep : ∀ s, quatMatrix (q (s+1)) =
      (!![χ (a s),0;0,χ (-(a s))] : M) * quatMatrix (q s) *
        (!![χ (-(b s)),0;0,χ (b s)] : M))
    (hcα : (∑ s : Fin 3, quatMatrix (q s) 0 0 *
      conj (quatMatrix (q (s+1)) 0 0))=0)
    (hcβ : (∑ s : Fin 3, quatMatrix (q s) 0 1 *
      conj (quatMatrix (q (s+1)) 0 1))=0) : False := by
  let α : Fin 3 → ℂ := fun s => quatMatrix (q s) 0 0
  let β : Fin 3 → ℂ := fun s => quatMatrix (q s) 0 1
  have hsα (s : Fin 3) : α (s+1)=χ (a s-b s)*α s := by
    have h := congrArg (fun A : M => A 0 0) (hstep s)
    simp only [Matrix.mul_apply,Fin.sum_univ_two] at h
    norm_num at h
    change quatMatrix (q (s+1)) 0 0=_
    dsimp [α]
    rw [sub_eq_add_neg,hmul]
    linear_combination h
  have hsβ (s : Fin 3) : β (s+1)=χ (a s+b s)*β s := by
    have h := congrArg (fun A : M => A 0 1) (hstep s)
    simp only [Matrix.mul_apply,Fin.sum_univ_two] at h
    norm_num at h
    change quatMatrix (q (s+1)) 0 1=_
    dsimp [β]
    rw [hmul]
    linear_combination h
  rcases permutation_slope a b ha hb with h|h
  · apply constant_ratio_impossible α (χ (a 0-b 0)) (hnχ _) hnα
    · intro s
      rw [hsα,h s]
    · exact hcα
  · apply constant_ratio_impossible β (χ (a 0+b 0)) (hnχ _) hnβ
    · intro s
      rw [hsβ,h s]
    · exact hcβ

#print axioms no_permuted_shared_vertices
end D5.S3.Quantum.FourierCircuit.KramersSharedVertexObstruction
