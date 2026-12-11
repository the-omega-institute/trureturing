/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveGuardedEquality
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFiveByFiveGuardedEquality
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Equality in the guarded fifth spectral prefix bound for raw real Grams. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFourthEigenvalueRigidity
import D5.S3.Quantum.Information.GramGeometry.RealFiveByFivePrefixBound

/-!
# Guarded fifth-prefix equality for a real five-by-five Gram

The prefix completion bounds and fourth-eigenvalue rigidity determine all
five leading eigenvalues at equality under the top-eigenvalue guard.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators Matrix
open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFivePrefixBound.Internal
  (raw_product_bounded_five_by_five_eigenvalue_bounds)
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFourthEigenvalueRigidity
  (raw_product_bounded_five_by_five_fifth_eigenvalue_le_two_of_fourth_ge_four)

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveGuardedEquality

/-- Under the unit product cap and a largest eigenvalue at least four, the leading
five eigenvalues sum to nineteen exactly when they are five, four, four, four, and two. -/
theorem raw_product_bounded_five_by_five_prefix_eq_nineteen_iff_of_top_ge_four
    (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (hbound : ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
    4 ≤ l 0 → ((∑ i, l i) = 19 ↔ l 0 = 5 ∧ l 1 = 4 ∧ l 2 = 4 ∧ l 3 = 4 ∧ l 4 = 2) := by
  let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
    (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
  change 4 ≤ l 0 → ((∑ i, l i) = 19 ↔ l 0 = 5 ∧ l 1 = 4 ∧ l 2 = 4 ∧ l 3 = 4 ∧ l 4 = 2)
  intro hguard
  rw [Fin.sum_univ_five]
  constructor
  · intro hsum
    obtain ⟨htop, hsecond, hlarge, _⟩ :=
      raw_product_bounded_five_by_five_eigenvalue_bounds B hB hbound
    have hl : Antitone l := fun _ _ h => hB.isHermitian.eigenvalues₀_antitone h
    have hthird : l 2 ≤ 4 := (hl (by decide : (1 : Fin 5) ≤ 2)).trans hsecond
    have hfourth : l 3 ≤ 4 := (hl (by decide : (1 : Fin 5) ≤ 3)).trans hsecond
    have hfifth : l 4 ≤ 7 - l 0 := hlarge hguard
    have hfourth_eq : l 3 = 4 := by linarith only [hsum, hsecond, hthird, hfourth, hfifth]
    have hfifth_le_two : l 4 ≤ 2 :=
      raw_product_bounded_five_by_five_fifth_eigenvalue_le_two_of_fourth_ge_four B hB hbound
        hfourth_eq.ge
    have hfifth_eq : l 4 = 7 - l 0 := by
      linarith only [hsum, hsecond, hthird, hfourth, hfifth]
    have htop_eq : l 0 = 5 := by linarith only [hfifth_eq, hfifth_le_two, htop]
    exact ⟨htop_eq,
      by linarith only [hsum, hsecond, hthird, hfourth, hfifth],
      by linarith only [hsum, hsecond, hthird, hfourth, hfifth],
      hfourth_eq, by linarith only [hfifth_eq, htop_eq]⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    norm_num [h₁, h₂, h₃, h₄, h₅]

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveGuardedEquality
