/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Farkas
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Farkas
   mirror-E: none(waiver:finite-mathematical-argument)
   anchors: []
   utility: none
   digest: Finite affine Farkas alternatives over ordered fields. -/

import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Basic
import D5.S3.Analytic.Convexity.FarkasAlternative


/-! Finite affine Farkas alternatives over ordered fields. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {P L R : ℕ} {V : Type} [Fintype V]

/-- Finite affine inequalities and strictly positive nonnegative row combinations. -/
public theorem farkas {X ι : Type} [Finite X] [Fintype ι]
    (r : ι → (X → K) → K)
    (aff : ∀ i f g t, r i (fun x => f x + t * g x) =
      r i f + t * (r i g - r i 0)) :
    (∃ f, ∀ i, r i f ≤ 0) ∨
    ∃ w : ι → K, (∀ i, 0 ≤ w i) ∧ ∀ f, 0 < ∑ i, w i * r i f := by
  let l (i : ι) : (X → K) →ₗ[K] K :=
    { toFun := fun f => r i f - r i 0
      map_add' := fun f g => by
        have h := aff i f g 1
        simp only [one_mul] at h
        change r i (fun x => f x + g x) - r i 0 = _
        rw [h]
        ring
      map_smul' := fun t g => by
        have h := aff i 0 g t
        simp only [Pi.zero_apply, zero_add] at h
        change r i (fun x => t * g x) - r i 0 = t * (r i g - r i 0)
        rw [h]
        ring }
  let A : ((X → K) × K) →ₗ[K] (ι → K) :=
    { toFun := fun y i => -(l i y.1 + y.2 * r i 0)
      map_add' := fun u v => by
        ext i
        simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, add_mul]
        ring
      map_smul' := fun t y => by
        ext i
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  let b : ((X → K) × K) →ₗ[K] K := -LinearMap.snd K (X → K) K
  have alternative :=
    D5.S3.Analytic.Convexity.FarkasAlternative.almost_farkas_bartl A b
  by_cases h : ∃ w : ι → K, 0 ≤ w ∧ ∀ y, ∑ i, A y i • w i = b y
  · obtain ⟨w, hw, he⟩ := h
    right
    refine ⟨w, hw, fun f => ?_⟩
    have e := he (f, 1)
    simp only [A, l, b, LinearMap.coe_mk, AddHom.coe_mk, one_mul,
      sub_add_cancel, LinearMap.neg_apply, LinearMap.snd_apply, smul_eq_mul] at e
    have e' : ∑ i, w i * r i f = 1 := by
      calc
        ∑ i, w i * r i f = -(∑ i, -r i f * w i) := by
          rw [← sum_neg_distrib]
          exact sum_congr rfl fun i _ => by ring
        _ = 1 := by rw [e]; ring
    rw [e']
    exact zero_lt_one
  · obtain ⟨⟨g, t⟩, hy, ht⟩ : ∃ y, 0 ≤ A y ∧ b y < 0 := by
      by_contra hn
      exact alternative (propext ⟨fun hw => (h hw).elim, fun hy => (hn hy).elim⟩)
    have tp : 0 < t := by
      change -t < 0 at ht
      linarith
    left
    refine ⟨fun x => t⁻¹ * g x, fun i => ?_⟩
    have hi := hy i
    change 0 ≤ -(r i g - r i 0 + t * r i 0) at hi
    have e := aff i 0 g t⁻¹
    simp only [Pi.zero_apply, zero_add] at e
    rw [e]
    have q := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr tp.le)
      (show r i g - r i 0 + t * r i 0 ≤ 0 by linarith)
    simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt tp), one_mul] at q
    linarith

end D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
