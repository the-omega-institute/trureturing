/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveExactPrefix
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFiveByFiveExactPrefix
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: The exact leading spectral sum of real five-by-five product-bounded Grams. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveGuardedEquality
import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveMiddleFifthBound

section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators Matrix
open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal (gramSlice)
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFivePrefixBound
  (raw_product_bounded_five_by_five_prefix_le_305_div_16)
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFivePrefixBound.Internal
  (exists_contracting_leadingFactor raw_product_bounded_five_by_five_eigenvalue_bounds
    raw_product_bounded_five_by_five_fifth_eigenvalue_le_of_top_middle)
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveGuardedEquality
  (raw_product_bounded_five_by_five_prefix_eq_nineteen_iff_of_top_ge_four)

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveExactPrefix

/-- The quantitative middle-pencil step from the four-mode deficit budget in #3322.
It takes the contracting leading factor in its original coordinates. -/
private def MiddlePencilBound : Prop :=
  ∀ (G : Matrix (Fin 5) (Fin 5 × Fin 5) ℝ) (l : Fin 5 → ℝ),
    Antitone l →
    G * Gᵀ = diagonal l →
    (∀ z : EuclideanSpace ℝ (Fin 5), ‖z‖ = 1 → ∀ x y : Fin 5 → ℝ,
      (x ⬝ᵥ (gramSlice G z *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y)) →
    l 0 < 4 →
    (4 - l 1) + (4 - l 2) + (4 - l 3) ≤ 3 / 16 →
    l 4 < 3

private theorem middle_deficit_budget {a b c d e : ℝ}
    (ha : a < 4) (hb : b ≤ a) (hc : c ≤ a) (hd : d ≤ a)
    (he : e ≤ 3 + Real.sqrt (4 - a)) (hsum : 19 ≤ a + b + c + d + e) :
    (4 - b) + (4 - c) + (4 - d) ≤ 3 / 16 := by
  let s := Real.sqrt (4 - a)
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.mpr ha)
  have hss : s ^ 2 = 4 - a := Real.sq_sqrt (by linarith only [ha])
  change e ≤ 3 + s at he
  have horder : 0 ≤ s - 4 * (4 - a) := by linarith
  have hsupper : s ≤ 1 / 4 := by
    by_contra! h
    have hneg := mul_neg_of_pos_of_neg hs (show 1 - 4 * s < 0 by linarith only [h])
    nlinarith only [hss, horder, hneg]
  have hgap := mul_nonneg (sub_nonneg.mpr hsupper)
    (show 0 ≤ 3 / 4 - s by linarith only [hsupper])
  nlinarith only [hss, hgap, he, hsum]

/-- The sharp bound and equality profile for actual raw PSD eigenvalues, conditional
on the quantitative middle-pencil estimate. -/
private theorem prefix_le_nineteen_of_middle
    (middle : MiddlePencilBound)
    (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (hbound : ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
    (∑ i, l i) ≤ 19 ∧ (l 0 < 4 → (∑ i, l i) < 19) ∧
      ((∑ i, l i) = 19 ↔ l 0 = 5 ∧ l 1 = 4 ∧ l 2 = 4 ∧ l 3 = 4 ∧ l 4 = 2) := by
  let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
    (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
  change (∑ i, l i) ≤ 19 ∧ (l 0 < 4 → (∑ i, l i) < 19) ∧
    ((∑ i, l i) = 19 ↔ l 0 = 5 ∧ l 1 = 4 ∧ l 2 = 4 ∧ l 3 = 4 ∧ l 4 = 2)
  by_cases hhigh : 4 ≤ l 0
  · exact ⟨(raw_product_bounded_five_by_five_prefix_le_305_div_16 B hB hbound).2 hhigh,
      fun hlt => (not_lt_of_ge hhigh hlt).elim,
      raw_product_bounded_five_by_five_prefix_eq_nineteen_iff_of_top_ge_four B hB hbound hhigh⟩
  have hlt := lt_of_not_ge hhigh
  have hl : Antitone l := fun _ _ h => hB.isHermitian.eigenvalues₀_antitone h
  have h1 : l 1 ≤ l 0 := hl (by decide)
  have h2 : l 2 ≤ l 0 := hl (by decide)
  have h3 : l 3 ≤ l 0 := hl (by decide)
  have h4 : l 4 ≤ l 0 := hl (by decide)
  have hstrict : (∑ i, l i) < 19 := by
    rw [Fin.sum_univ_five]
    by_cases hlow : l 0 ≤ 19 / 5
    · rcases hlow.lt_or_eq with hlow | hendpoint
      · linarith only [hlow, h1, h2, h3, h4]
      · have hfifth : l 4 ≤ 3 + Real.sqrt (4 - l 0) :=
          raw_product_bounded_five_by_five_fifth_eigenvalue_le_of_top_middle B hB hbound
            hendpoint.ge hlt
        have hs : Real.sqrt (4 - l 0) < 1 / 2 := by
          apply (Real.sqrt_lt' (by norm_num)).2
          rw [hendpoint]
          norm_num
        linarith only [hendpoint, h1, h2, h3, hfifth, hs]
    · by_contra! hsum
      have hfifth : l 4 ≤ 3 + Real.sqrt (4 - l 0) :=
        (raw_product_bounded_five_by_five_eigenvalue_bounds B hB hbound).2.2.2
          (lt_of_not_ge hlow) hlt
      have hbudget := middle_deficit_budget hlt h1 h2 h3 hfifth hsum
      obtain ⟨G, hG, hcontract⟩ := exists_contracting_leadingFactor B hB hbound
      have hsmall := middle G l hl hG hcontract hlt hbudget
      linarith only [hsum, hlt, h1, h2, h3, hsmall]
  refine ⟨hstrict.le, fun _ => hstrict, ?_⟩
  constructor
  · intro heq
    exact (hstrict.ne heq).elim
  · rintro ⟨htop, _, _, _, _⟩
    linarith only [hlt, htop]


end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveExactPrefix

end

section

open Matrix
open scoped BigOperators
open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveExactPrefix

private theorem middlePencilBound : MiddlePencilBound := by
  intro G l hl hG hcap htop hbudget
  exact (RealFiveByFiveMiddleFifthBound.fifth_lt_of_leading_factor
    G l hl hG hcap htop.le hbudget).trans (by norm_num)

/-- A real positive semidefinite Gram with product cap one has leading-five sum at most
nineteen, and equality has leading profile (5, 4, 4, 4, 2). -/
theorem raw_product_bounded_five_by_five_prefix_le_nineteen
    (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (hbound : ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) ≤
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let l (i : Fin 5) := hB.isHermitian.eigenvalues₀
      (Fin.castLE (by decide : 5 ≤ Fintype.card (Fin 5 × Fin 5)) i)
    (∑ i, l i) ≤ 19 ∧ (l 0 < 4 → (∑ i, l i) < 19) ∧
      ((∑ i, l i) = 19 ↔ l 0 = 5 ∧ l 1 = 4 ∧ l 2 = 4 ∧ l 3 = 4 ∧ l 4 = 2) :=
  prefix_le_nineteen_of_middle middlePencilBound B hB hbound

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveExactPrefix

end
