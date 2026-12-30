/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisPriceOrder
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The lexicographic pair choice gives a least price from radius seven. -/
import Mathlib.Tactic

/-! The lexicographic pair choice gives a least price from radius seven. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

namespace SevenPairSelection

def price (slope : ℕ) (zeroAxes residue : ℕ) (layerShift : ℤ) (r : ℕ) : ℤ :=
  (slope : ℤ) * r - zeroAxes - residue - layerShift

/-- One positive common axis in the steeper line leaves at most five common
zero axes. Both row-residue adjustments together cost at most two. -/
theorem price_mono_from_seven
    {s₀ s₁ z₀ z₁ d₀ d₁ r : ℕ} (shift : ℤ)
    (regularLimit : s₁ + z₁ ≤ 6) (residueLimit : d₁ ≤ 2)
    (radius : 7 ≤ r) (selects : s₀ < s₁ ∨ s₀ = s₁ ∧ z₁ + d₁ ≤ z₀ + d₀) :
    price s₀ z₀ d₀ shift r ≤ price s₁ z₁ d₁ shift r := by
  rcases selects with hs | ⟨hs, hz⟩
  · have hm : (s₀ + 1 : ℤ) * r ≤ (s₁ : ℤ) * r := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hs
      · positivity
    unfold price
    rw [add_mul, one_mul] at hm
    omega
  · subst s₁
    unfold price
    omega

structure PriceData where
  commonOnes : Nat
  commonZeros : Nat
  residue : Nat

def encodePrice (entry : PriceData) (shift : Nat) : Nat :=
  16 * entry.commonOnes + (10 - entry.commonZeros) - shift - entry.residue

theorem encode_le_of_preferred {a b : PriceData} {shift : Nat}
    (aSize : a.commonOnes + a.commonZeros ≤ 6) (bSize : b.commonOnes + b.commonZeros ≤ 6)
    (aResidue : a.residue ≤ 2) (bResidue : b.residue ≤ 2) (smallShift : shift ≤ 1) :
    encodePrice a shift ≤ encodePrice b shift ↔
      a.commonOnes < b.commonOnes ∨
        a.commonOnes = b.commonOnes ∧ b.commonZeros + b.residue ≤ a.commonZeros + a.residue := by
  unfold encodePrice
  omega

theorem decode_price (a : PriceData) (shift r : Nat)
    (size : a.commonOnes + a.commonZeros ≤ 6) (residue : a.residue ≤ 2)
    (smallShift : shift ≤ 1) :
    ((encodePrice a shift / 16 : Nat) : ℤ) * r + ((encodePrice a shift % 16 : Nat) : ℤ) - 10 =
      price a.commonOnes a.commonZeros a.residue shift r := by
  have hq : encodePrice a shift / 16 = a.commonOnes := by unfold encodePrice; omega
  have hm : ((encodePrice a shift % 16 : Nat) : ℤ) =
      10 - (a.commonZeros : ℤ) - shift - a.residue := by unfold encodePrice; omega
  rw [hq, hm]
  unfold price
  omega

end SevenPairSelection
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
