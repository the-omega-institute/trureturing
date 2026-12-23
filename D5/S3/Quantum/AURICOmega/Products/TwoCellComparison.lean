/- GID: D5/S3/Quantum/AURICOmega/Products/TwoCellComparison
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/TwoCellComparison
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two-cell joint reading is a ternary comparison reading iff 0 <= eps < 1. -/

import D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank
import D5.S3.Quantum.AURICOmega.TernaryComparisonProduct

/-! Ternary comparison structures on two unit-quaternion cells.

On pairs of unit quaternions take the componentwise transfer `(x, y, z) ↦ x y⁻¹ z` in each cell
and the joint reading `k₁ k₂ + ε (1 - k₁) (1 - k₂)` with parameter `ε`, where `kₐ` is the
single-cell reading in cell `a`. For `0 ≤ ε < 1` these data form a ternary comparison structure
`twoCellModel ε`. At `ε = 0` the reading is the product `k₁ k₂` of the single-cell readings.

The range of the parameter is exact: the joint reading with parameter `ε` is the reading of some
ternary comparison structure on pairs of unit quaternions if and only if `0 ≤ ε < 1`, whatever the
transfer. Neither bound can be dropped. For `ε < 0` the joint flip `(x₁, x₂) ↦ (-x₁, -x₂)` has the
negative reading `ε`. For `ε > 1` some finite Gram form of the reading is negative. For `ε = 1`
the joint flip has reading one although it differs from the configuration itself; the reading is
then constant on the orbits of the joint flip, and the quotient of the carrier by the joint flip
is not treated here.

Since the value of the reading on the joint flip is `ε`, different parameters give different
structures with the same transfer. -/

open scoped Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.TwoCellComparison

open D5.S3.Quantum.AURICOmega.TernaryComparisonGroup
open D5.S3.Quantum.AURICOmega.TernaryComparisonProduct
open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open D5.S3.Quantum.AURICOmega.Products.TwoCellReading
open D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank

/-- For `0 ≤ ε < 1`, the componentwise transfer on pairs of unit quaternions together with the
joint reading with parameter `ε` is a ternary comparison structure. -/
def twoCellModel (ε : ℝ) (h₀ : 0 ≤ ε) (h₁ : ε < 1) :
    TernaryComparison (unitary ℍ[ℝ] × unitary ℍ[ℝ]) where
  tri := (prod quaternionModel quaternionModel).tri
  kappa := reading ε
  tri_self_left := (prod quaternionModel quaternionModel).tri_self_left
  tri_self_right := (prod quaternionModel quaternionModel).tri_self_right
  tri_assoc := (prod quaternionModel quaternionModel).tri_assoc
  kappa_symm := reading_symm ε
  kappa_eq_one_iff x y := (reading_eq_one_iff_of_lt_one h₁ x y).trans eq_comm
  kappa_nonneg x y := by
    have h := (reading_isLeast ε).2 ⟨(x, y), rfl⟩
    rwa [min_eq_left h₀] at h
  kappa_tri_right x y u v := by
    simp only [reading, prod, quaternionModel.kappa_tri_right]
  kappa_tri_left u v x y := by
    simp only [reading, prod, quaternionModel.kappa_tri_left]
  kappa_gram_nonneg := (gram_nonneg_iff ε).mpr ⟨by linarith, h₁.le⟩

/-- The joint reading with parameter `ε` is the reading of some ternary comparison structure on
pairs of unit quaternions exactly when `0 ≤ ε < 1`; in that range `twoCellModel` realizes it with
the componentwise transfer. -/
theorem exists_ternaryComparison_reading_iff (ε : ℝ) :
    (∃ C : TernaryComparison (unitary ℍ[ℝ] × unitary ℍ[ℝ]), C.kappa = reading ε) ↔
      0 ≤ ε ∧ ε < 1 := by
  constructor
  · rintro ⟨C, hK⟩
    let x : unitary ℍ[ℝ] × unitary ℍ[ℝ] := (1, 1)
    have hflip : C.kappa x (-x.1, -x.2) = ε := by rw [hK, reading_neg_neg]
    have h₀ : 0 ≤ ε := hflip ▸ C.kappa_nonneg x (-x.1, -x.2)
    have hle : ε ≤ 1 := ((gram_nonneg_iff ε).mp fun n y c => hK ▸ C.kappa_gram_nonneg n y c).2
    refine ⟨h₀, lt_of_le_of_ne hle fun h => ?_⟩
    have hx := congrArg (fun p : unitary ℍ[ℝ] × unitary ℍ[ℝ] => (p.1 : ℍ[ℝ]).re)
      ((C.kappa_eq_one_iff x (-x.1, -x.2)).mp (hflip.trans h))
    simp only [x, Unitary.coe_neg, OneMemClass.coe_one, Quaternion.re_neg,
      Quaternion.re_one] at hx
    norm_num at hx
  · rintro ⟨h₀, h₁⟩
    exact ⟨twoCellModel ε h₀ h₁, rfl⟩

end D5.S3.Quantum.AURICOmega.Products.TwoCellComparison
