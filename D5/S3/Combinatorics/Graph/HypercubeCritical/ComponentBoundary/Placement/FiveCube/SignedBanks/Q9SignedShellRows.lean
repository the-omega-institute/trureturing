import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AffineFiveShell

/-! The signed integer row condition for a shell is a consequence of the
ambient Huang equation and cubic regularity. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SignedShellRows

open Finset
open BalancedCriticalSpectrum (Q flip IsSwitching switchingVector ambient_eigenvector)
open BalancedCubeComponentBoundary (directions regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9AffineFiveShell (centre validRow)
open Q9IsotropicHuang (flipSign)
set_option linter.style.longLine false
open private fromSignedReal unitOrZero_switch from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private matrix_row from
  D5.S3.Combinatorics.Graph.HypercubeCritical.HuangCubeCovariance
open private flipSign_cast from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang
set_option linter.style.longLine true

local notation "𝔽₃" => ZMod 3

private theorem lift_one : centre (1 : 𝔽₃) = 1 := by decide +kernel
private theorem lift_neg_one : centre (-1 : 𝔽₃) = -1 := by decide +kernel
private theorem lift_zero : centre (0 : 𝔽₃) = 0 := by decide +kernel

/-- Centering the ternary reduction of a switching vector recovers its
integer amplitude. This identity is used before taking signed row sums. -/
theorem centre_switching_cast {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hs : IsSwitching C σ) (x : Q 9) :
    (centre (fromSignedReal (switchingVector C σ x) : 𝔽₃) : ℝ) =
      switchingVector C σ x := by
  rcases unitOrZero_switch hs x with hz | hp | hn
  · rw [hz]
    norm_num [fromSignedReal, lift_zero]
  · rw [hp]
    norm_num [fromSignedReal, lift_one]
  · rw [hn]
    norm_num [fromSignedReal, lift_neg_one]

open Classical in
/-- On every ambient vertex, a centred Huang row either vanishes or has
magnitude three and exactly three nonzero neighbours. -/
theorem centred_row_valid {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (x : Q 9) :
    validRow
      (∑ i : Fin 9, flipSign i x *
        centre (fromSignedReal (switchingVector C σ (flip x i)) : 𝔽₃))
      (directions C x).card := by
  let R := ∑ i : Fin 9, flipSign i x *
    centre (fromSignedReal (switchingVector C σ (flip x i)) : 𝔽₃)
  have he := congrFun (ambient_eigenvector (d := 3) C σ hr hs) x
  rw [matrix_row] at he
  have hR : (R : ℝ) = 3 * switchingVector C σ x := by
    dsimp [R]
    push_cast
    simpa only [centre_switching_cast hs, flipSign_cast, Pi.smul_apply, smul_eq_mul,
      Nat.cast_ofNat] using he
  change validRow R _
  by_cases hx : x ∈ C
  · right
    refine ⟨?_, regular_directions C hr hx⟩
    have hswitch : switchingVector C σ x = σ x := ite_eq_left hx
    rw [hswitch] at hR
    rcases hs.1 x hx with hp | hn
    · have h : R = 3 := by exact_mod_cast (by simpa [hp] using hR : (R : ℝ) = 3)
      rw [h]
      decide
    · have h : R = -3 := by exact_mod_cast (by simpa [hn] using hR : (R : ℝ) = -3)
      rw [h]
      decide
  · left
    have hz : switchingVector C σ x = 0 := ite_eq_right hx
    exact_mod_cast (by simpa [hz] using hR : (R : ℝ) = 0)

#print axioms centred_row_valid

end Q9SignedShellRows
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
