/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCoreBound
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/SubcubicCoreBound
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: [mathlib/module/Mathlib.Data.Nat.Choose.Basic]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction.violating_component_order_le; premises=D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCoreBound.checkLowerCount
   digest: Numerical incidence and deletion bounds restrict the order of a violating core. -/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.Ring.Nat

/-! # Finite arithmetic for the connected-core order bounds -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCoreBound

private def coreLimit (n : ℕ) : ℕ := if n = 11 then 9 else 8
private def pairMinimum (t : ℕ) : ℕ := (3 * t + 1) / 2

private def lowerCount (n t : ℕ) : ℕ :=
  let s := pairMinimum t
  let q := max s (coreLimit n - 1 + t - t / 4)
  max (((n - 4) * s + 3 * t + 2) / 3)
    (max (if n = 11 then 10 * t else (n - 12) * s + 13 * t) ((n - 9) * q + 4 * t))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem checkLowerCount :
    ∀ (n t : Fin 35), 11 ≤ n.val → 1 ≤ t.val → t.val ≤ n.val →
      n.val.choose 2 * ((n.val - 4) * t.val) ≤ lowerCount n.val t.val ^ 2 := by
  decide +kernel

/-- The incidence and edge-deletion inequalities bound the order of a core with strict score. -/
theorem core_order_le {n m q s t x y : ℕ}
    (hn : 11 ≤ n) (hn' : n ≤ 34) (ht : 1 ≤ t) (ht' : t ≤ n)
    (hMultiplicity : 3 * t ≤ 2 * s) (hPair : s ≤ q)
    (hIncidence : (n - 4) * s + 3 * t ≤ 3 * x)
    (hProductive : (n - 12) * s + 13 * t ≤ x + (12 - n) * s)
    (hEligible : (n - 9) * q + 4 * t ≤ x)
    (hQuadruples : y ≤ (n - 4) * t)
    (hDeletion : m + t ≤ q + 2 + t / 4)
    (hFailure : x ^ 2 < n.choose 2 * y) :
    m ≤ 9 ∧ (12 ≤ n → m ≤ 8) := by
  suffices hm : m ≤ coreLimit n by
    constructor
    · exact hm.trans (by unfold coreLimit; split <;> decide)
    · intro h
      simpa [coreLimit, show n ≠ 11 by omega] using hm
  by_contra hm
  have hsm : pairMinimum t ≤ s := by unfold pairMinimum; omega
  have hqm : max (pairMinimum t) (coreLimit n - 1 + t - t / 4) ≤ q :=
    max_le (hsm.trans hPair) (by omega)
  have hL1 : ((n - 4) * pairMinimum t + 3 * t + 2) / 3 ≤ x := by
    have := Nat.mul_le_mul_left (n - 4) hsm
    omega
  have hL2 :
      (if n = 11 then 10 * t else (n - 12) * pairMinimum t + 13 * t) ≤ x := by
    split
    · next hn11 =>
        subst n
        simp at hProductive
        omega
    · next hn11 =>
        have hone : 12 - n = 0 := by omega
        have hsm' := Nat.mul_le_mul_left (n - 12) hsm
        rw [hone, Nat.zero_mul, Nat.add_zero] at hProductive
        omega
  have hL3 := (Nat.add_le_add_right (Nat.mul_le_mul_left (n - 9) hqm) (4 * t)).trans hEligible
  have hL : lowerCount n t ≤ x := max_le hL1 (max_le hL2 hL3)
  have hcheck := checkLowerCount ⟨n, by omega⟩ ⟨t, by omega⟩ hn ht ht'
  have hy := Nat.mul_le_mul_left (n.choose 2) hQuadruples
  have hx := Nat.pow_le_pow_left hL 2
  exact (not_lt_of_ge (hy.trans (hcheck.trans hx))) hFailure

#print axioms core_order_le

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCoreBound
