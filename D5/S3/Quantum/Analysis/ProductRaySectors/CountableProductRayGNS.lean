/- GID: D5/S3/Quantum/Analysis/ProductRaySectors/CountableProductRayGNS
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/ProductRaySectors/CountableProductRayGNS
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Squared Fubini–Study angles classify the canonical qubit product-ray GNS pair. -/

import D5.S3.QuantumBounds.CountableRayTailProducts
import D5.S3.Quantum.Analysis.NullConeGravity.PureGNSExtensionSectors
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# GNS sectors for countable qubit product rays

Each pair of product rays supplies the overlap sequence for the canonical pair of
product states on `pairAlgebra`. The Fubini–Study criterion concerns their GNS
representations on that algebra.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS

open Omega.QubitProduct

open D5.S3.QuantumBounds.CountableRayTailProducts
open Omega.Analysis.TailProducts
open D5.S3.QuantumBounds.FubiniStudyRecordTime
open D5.S3.Quantum.Analysis.NullConeGravity.PureGNSExtensionSectors
open scoped LinearAlgebra.Projectivization

/-- The exact qubit pair dichotomy expressed in terms of the projective angle. -/
theorem pure_product_gns_fsAngle_dichotomy (r : Overlaps) :
    (GNSEquivalent (firstProductState r).toPositiveLinearMap
        (secondProductState r).toPositiveLinearMap ↔
      Summable (fun k => Real.arccos (overlaps r k) ^ 2)) ∧
    (GNSDisjoint (firstProductState r).toPositiveLinearMap
        (secondProductState r).toPositiveLinearMap ↔
      ¬ Summable (fun k => Real.arccos (overlaps r k) ^ 2)) := by
  have hr : ∀ k, overlaps r k ∈ Set.Icc (0 : ℝ) 1 := fun k => (r k).2
  have hsum := summable_deficit_iff_summable_arccos_sq (overlaps r) hr
  exact ⟨(pure_product_gns_dichotomy r).1.trans hsum,
    (pure_product_gns_dichotomy r).2.trans
      ((all_tail_products_zero_iff (overlaps r) hr).trans (not_congr hsum))⟩

abbrev Qubit := EuclideanSpace ℂ (Fin 2)
abbrev QubitRay := ℙ ℂ Qubit
abbrev ProductRay := ℕ → QubitRay

/-- The projective ray of a unit qubit. -/
def rayOfUnit (a : Qubit) (ha : ‖a‖ = 1) : QubitRay :=
  Projectivization.mk ℂ a (norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero))

private def unitRep (a : QubitRay) : Qubit :=
  ((‖a.rep‖ : ℂ)⁻¹) • a.rep

private theorem norm_unitRep (a : QubitRay) : ‖unitRep a‖ = 1 := by
  rw [unitRep, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr a.rep_nonzero)

private theorem rayOfUnit_unitRep (a : QubitRay) : rayOfUnit (unitRep a) (norm_unitRep a) = a := by
  have hne : unitRep a ≠ 0 := norm_ne_zero_iff.mp ((norm_unitRep a).trans_ne one_ne_zero)
  have h := (Projectivization.mk_eq_mk_iff' ℂ (unitRep a) a.rep hne a.rep_nonzero).2
    ⟨(‖a.rep‖ : ℂ)⁻¹, rfl⟩
  exact h.trans a.mk_rep

private theorem unitRep_rayOfUnit_eq_phase (a : Qubit) (ha : ‖a‖ = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ unitRep (rayOfUnit a ha) = u • a := by
  let p := rayOfUnit a ha
  have hn := norm_unitRep p
  have hp : unitRep p ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have ha' : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff' ℂ (unitRep p) a hp ha').1
    (rayOfUnit_unitRep p)
  refine ⟨u, ?_, hu.symm⟩
  rwa [← hu, norm_smul, ha, mul_one] at hn

private theorem inner_norm_unitRep_rayOfUnit (a b : Qubit) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖inner ℂ (unitRep (rayOfUnit a ha)) (unitRep (rayOfUnit b hb))‖ =
      ‖inner ℂ a b‖ := by
  obtain ⟨u, hu, hrepA⟩ := unitRep_rayOfUnit_eq_phase a ha
  obtain ⟨v, hv, hrepB⟩ := unitRep_rayOfUnit_eq_phase b hb
  rw [hrepA, hrepB, inner_norm_smul_phases _ _ _ _ hu hv]

/-- The local overlap amplitudes of unit-vector representatives. -/
def unitVectorOverlaps (a b : ℕ → Qubit) (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1) :
    Overlaps := fun k =>
  ⟨‖inner ℂ (a k) (b k)‖, norm_nonneg _, by
    simpa only [ha k, hb k, mul_one] using norm_inner_le_norm (𝕜 := ℂ) (a k) (b k)⟩

/-- The local overlap amplitudes of a pair of product rays. -/
def productRayOverlaps (a b : ProductRay) : Overlaps :=
  unitVectorOverlaps (fun k => unitRep (a k)) (fun k => unitRep (b k))
    (fun k => norm_unitRep (a k)) (fun k => norm_unitRep (b k))

/-- The entire overlap sequence agrees with every choice of unit representatives. -/
private theorem productRayOverlaps_rayOfUnit (a b : ℕ → Qubit)
    (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1) :
    productRayOverlaps (fun k => rayOfUnit (a k) (ha k)) (fun k => rayOfUnit (b k) (hb k)) =
      unitVectorOverlaps a b ha hb := by
  funext k
  exact Subtype.ext (inner_norm_unitRep_rayOfUnit (a k) (b k) (ha k) (hb k))

/-- The overlap modulus at each site agrees with that of any unit representatives. -/
theorem productRayOverlaps_rayOfUnit_apply (a b : ℕ → Qubit)
    (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1) (k : ℕ) :
    overlaps (productRayOverlaps (fun n => rayOfUnit (a n) (ha n))
      (fun n => rayOfUnit (b n) (hb n))) k = ‖inner ℂ (a k) (b k)‖ :=
  congrArg (fun r => overlaps r k) (productRayOverlaps_rayOfUnit a b ha hb)

/-- Fubini–Study angle between two qubit rays. -/
def rayFsAngle (a b : QubitRay) : ℝ := fsAngle (unitRep a) (unitRep b)

theorem rayFsAngle_rayOfUnit (a b : Qubit) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    rayFsAngle (rayOfUnit a ha) (rayOfUnit b hb) = fsAngle a b :=
  congrArg Real.arccos (inner_norm_unitRep_rayOfUnit a b ha hb)

/-- The canonical pair of product states is GNS equivalent exactly when the squared
local Fubini–Study angles are summable, and disjoint exactly when they diverge. -/
theorem product_ray_gns_dichotomy (a b : ProductRay) :
    let r := productRayOverlaps a b
    (GNSEquivalent (firstProductState r).toPositiveLinearMap
        (secondProductState r).toPositiveLinearMap ↔
      Summable (fun k => rayFsAngle (a k) (b k) ^ 2)) ∧
    (GNSDisjoint (firstProductState r).toPositiveLinearMap
        (secondProductState r).toPositiveLinearMap ↔
      ¬ Summable (fun k => rayFsAngle (a k) (b k) ^ 2)) :=
  pure_product_gns_fsAngle_dichotomy (productRayOverlaps a b)

/-- The same equivalence criterion in terms of a positive amplitude tail. -/
theorem product_ray_gnsEquivalent_iff_exists_tailProduct_pos (a b : ProductRay) :
    let r := productRayOverlaps a b
    GNSEquivalent (firstProductState r).toPositiveLinearMap
        (secondProductState r).toPositiveLinearMap ↔
      ∃ s, 0 < tailProduct (overlaps r) s := by
  dsimp only
  let r := productRayOverlaps a b
  exact (product_ray_gns_dichotomy a b).1.trans
    (exists_tailProduct_pos_iff_summable_arccos_sq (overlaps r) (fun k => (r k).2)).symm

end D5.S3.Quantum.Analysis.ProductRaySectors.CountableProductRayGNS
