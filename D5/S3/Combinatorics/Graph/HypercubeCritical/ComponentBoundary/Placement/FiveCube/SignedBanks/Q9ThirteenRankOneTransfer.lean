import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeRowCovariance
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

/-! The signed transverse equations on the triangular prism in the
thirteen-pure branch have a one-dimensional solution space. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenRankOneTransfer

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q)
open Q9ModThreeRowCovariance (huangRow)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9IsotropicHuang (flipSign)
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

local notation "𝔽₃" => ZMod 3

def prism : Finset Mask := {0, 3, 5, 8, 11, 13}

def pattern (p : Mask) : 𝔽₃ :=
  if p ∈ ({0, 3, 13} : Finset Mask) then 1
  else if p ∈ ({5, 8, 11} : Finset Mask) then -1 else 0

private theorem sum_four (f : Fin 4 → 𝔽₃) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc] <;>
    congr 1 <;> rfl

private theorem rows {p : Mask} (x : Q 4 → 𝔽₃)
    (he : ∀ q, huangRow x q = x q) :
    (∑ i, (flipSign i (cubeMask p) : 𝔽₃) * x (cubeMask (maskFlip p i))) = x (cubeMask p) := by
  simpa only [huangRow, decode_flip] using he (cubeMask p)

/-- Values at three paired prism banks all follow from the coefficient at zero.
The exterior rows at masks two and four fix the two other coefficients of
the even transverse parity. The three even rows then determine the odd side. -/
theorem factors {x : Q 4 → 𝔽₃}
    (hz : ∀ p : Mask, p ∉ prism → x (cubeMask p) = 0)
    (he : ∀ q, huangRow x q = x q) (p : Mask) :
    x (cubeMask p) = pattern p * x (cubeMask 0) := by
  have h2 := rows (p := 2) x he
  have h4 := rows (p := 4) x he
  have h0 := rows (p := 0) x he
  have h3 := rows (p := 3) x he
  have h5 := rows (p := 5) x he
  rw [sum_four] at h2 h4 h0 h3 h5
  have h03 : x (cubeMask 3) = x (cubeMask 0) := by
    have H : x (cubeMask 3) - x (cubeMask 0) = 0 := by
      simpa only [show maskFlip 2 0 = 3 from rfl, show maskFlip 2 1 = 0 from rfl,
        show maskFlip 2 2 = 6 from rfl, show maskFlip 2 3 = 10 from rfl,
        show (flipSign 0 (cubeMask 2) : 𝔽₃) = 1 by decide,
        show (flipSign 1 (cubeMask 2) : 𝔽₃) = -1 by decide, hz 6 (by decide), hz 10 (by decide),
        hz 2 (by decide), mul_zero, one_mul, neg_one_mul, add_zero, sub_eq_add_neg] using h2
    exact sub_eq_zero.mp H
  have h05 : x (cubeMask 5) = -x (cubeMask 0) := by
    have H : x (cubeMask 5) + x (cubeMask 0) = 0 := by
      simpa only [show maskFlip 4 0 = 5 from rfl, show maskFlip 4 1 = 6 from rfl,
        show maskFlip 4 2 = 0 from rfl, show maskFlip 4 3 = 12 from rfl,
        show (flipSign 0 (cubeMask 4) : 𝔽₃) = 1 by decide,
        show (flipSign 2 (cubeMask 4) : 𝔽₃) = 1 by decide, hz 6 (by decide), hz 12 (by decide),
        hz 4 (by decide), mul_zero, one_mul, add_zero] using h4
    linear_combination H
  have h08 : x (cubeMask 8) = -x (cubeMask 0) := by
    have H : -x (cubeMask 8) = x (cubeMask 0) := by
      simpa only [show maskFlip 0 0 = 1 from rfl, show maskFlip 0 1 = 2 from rfl,
        show maskFlip 0 2 = 4 from rfl, show maskFlip 0 3 = 8 from rfl,
        show (flipSign 3 (cubeMask 0) : 𝔽₃) = -1 by decide, hz 1 (by decide),
        hz 2 (by decide), hz 4 (by decide), mul_zero, neg_one_mul, zero_add] using h0
    linear_combination -H
  have h11 : x (cubeMask 11) = -x (cubeMask 0) := by
    have H : -x (cubeMask 11) = x (cubeMask 3) := by
      simpa only [show maskFlip 3 0 = 2 from rfl, show maskFlip 3 1 = 1 from rfl,
        show maskFlip 3 2 = 7 from rfl, show maskFlip 3 3 = 11 from rfl,
        show (flipSign 3 (cubeMask 3) : 𝔽₃) = -1 by decide, hz 2 (by decide),
        hz 1 (by decide), hz 7 (by decide), mul_zero, neg_one_mul, zero_add] using h3
    rw [h03] at H
    linear_combination -H
  have h13 : x (cubeMask 13) = x (cubeMask 0) := by
    have H : -x (cubeMask 13) = x (cubeMask 5) := by
      simpa only [show maskFlip 5 0 = 4 from rfl, show maskFlip 5 1 = 7 from rfl,
        show maskFlip 5 2 = 1 from rfl, show maskFlip 5 3 = 13 from rfl,
        show (flipSign 3 (cubeMask 5) : 𝔽₃) = -1 by decide, hz 4 (by decide),
        hz 7 (by decide), hz 1 (by decide), mul_zero, neg_one_mul, zero_add] using h5
    rw [h05] at H
    linear_combination -H
  by_cases hp : p ∈ prism
  · simp only [prism, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show pattern 0 = 1 by decide, one_mul]
    · simpa only [show pattern 3 = 1 by decide, one_mul] using h03
    · simpa only [show pattern 5 = -1 by decide, neg_one_mul] using h05
    · simpa only [show pattern 8 = -1 by decide, neg_one_mul] using h08
    · simpa only [show pattern 11 = -1 by decide, neg_one_mul] using h11
    · simpa only [show pattern 13 = 1 by decide, one_mul] using h13
  · have ha : p ∉ ({0, 3, 13} : Finset Mask) := fun h =>
      hp ((by decide : ({0, 3, 13} : Finset Mask) ⊆ prism) h)
    have hb : p ∉ ({5, 8, 11} : Finset Mask) := fun h =>
      hp ((by decide : ({5, 8, 11} : Finset Mask) ⊆ prism) h)
    simp only [hz p hp, pattern, ha, hb, if_false, zero_mul]

#print axioms factors

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenRankOneTransfer
