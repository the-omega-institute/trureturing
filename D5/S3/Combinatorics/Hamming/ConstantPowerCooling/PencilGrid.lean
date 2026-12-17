/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilGrid
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilGrid
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: At most 56 full points in the two-pencil incidence count. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ResidualBlock

/-! Numerical consequences of the residual block incidence constraints. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

/-- Rows and columns number a and b. On the residual block, r and c count
single incidences, h counts grid positions and k counts shared-block points.
The corresponding full counts are x, y, t, z. The whole grid has g full points. -/
theorem pencil_grid_bound (a b r c h k x y t z g : ℕ)
    (sizes : a + b = 14) (lo : 6 ≤ a) (hi : a ≤ 8)
    (slots : r + c + h + k ≤ 11) (shared : k ≤ 1)
    (rows : r + h ≤ a) (cols : c + h ≤ b)
    (xr : x ≤ r) (yc : y ≤ c) (zk : z ≤ k) (th : t ≤ h)
    (capacity : g + h ≤ a * b + t)
    (rowMiss : r + h < a → x = 0) (colMiss : c + h < b → y = 0)
    (twoRows : r + h + 2 ≤ a → z = 0) (twoCols : c + h + 2 ≤ b → z = 0)
    (apart : k = 0 → t = 0) :
    g + x + y + z ≤ 56 ∧ (g + x + y + z = 56 → g = a * b) := by
  have small : a * b + x + y + z ≤ 56 ∨ (g + x + y + z < 56) := by
    have cases : (a = 6 ∧ b = 8) ∨ (a = 7 ∧ b = 7) ∨ (a = 8 ∧ b = 6) := by omega
    have limits : a * b ≤ 49 ∧ a * b + a ≤ 56 ∧ a * b + b ≤ 56 := by
      rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    by_cases dr : r + h < a
    · have := rowMiss dr
      have bound : y + z ≤ b := by
        by_contra! bad
        have zero := twoRows (by omega)
        omega
      left
      omega
    by_cases dc : c + h < b
    · have := colMiss dc
      have bound : x + z ≤ a := by
        by_contra! bad
        have zero := twoCols (by omega)
        omega
      left
      omega
    by_cases empty : k = 0
    · have := apart empty
      right
      omega
    left
    omega
  omega

end CPECCBridge
