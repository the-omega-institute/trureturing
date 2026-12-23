/- GID: D5/S3/Quantum/AURICOmega/NativeCyclicSpinObstruction
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeCyclicSpinObstruction
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: All eight right-axis lifts of one native six-cycle have a negative sixth iterate. -/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases

/-! The six-cycle of native signed-spinor lifts. -/

open scoped Quaternion

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction

local instance quaternionDecidableEq : DecidableEq ℍ[ℚ] := fun a b =>
  decidable_of_iff (a.re = b.re ∧ a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK)
    ⟨fun ⟨hr, hi, hj, hk⟩ => Quaternion.ext a b hr hi hj hk, by
      intro equal
      cases equal
      exact ⟨rfl, rfl, rfl, rfl⟩⟩

def axisI : ℍ[ℚ] := ⟨0, 1, 0, 0⟩
def axisJ : ℍ[ℚ] := ⟨0, 0, 1, 0⟩
def axisK : ℍ[ℚ] := ⟨0, 0, 0, 1⟩

/-- The positive octant rotor. -/
def octant : ℍ[ℚ] := ⟨1/2, 1/2, 1/2, 1/2⟩

/-- The rotor with the last octant sign reversed. -/
def lastFlipped : ℍ[ℚ] := ⟨1/2, 1/2, 1/2, -1/2⟩

/-- The right-axis subgroup in the chosen finite ordering. -/
def axisUnit : Fin 8 → ℍ[ℚ] :=
  ![1, -1, axisI, -axisI, axisJ, -axisJ, axisK, -axisK]

def twoSided (a b : ℍ[ℚ]) (q : ℍ[ℚ]) : ℍ[ℚ] := a * q * star b

theorem simultaneous_signs (a b q : ℍ[ℚ]) : twoSided (-a) (-b) q = twoSided a b q := by
  simp [twoSided]

def lift (index : Fin 8) : ℍ[ℚ] → ℍ[ℚ] :=
  twoSided axisI ((octant * octant) * axisUnit index)

private theorem bilateral_iterate (a b : ℍ[ℚ]) (n : ℕ) (q : ℍ[ℚ]) :
    (twoSided a b)^[n] q = a ^ n * q * (star b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ' a, pow_succ (star b)]
    simp only [twoSided, mul_assoc]

theorem native_word (q : ℍ[ℚ]) :
    twoSided lastFlipped octant (twoSided octant octant q) = lift 0 q := by
  have h : lastFlipped * octant = axisI := by decide +kernel
  change lastFlipped * (octant * q * star octant) * star octant =
    axisI * q * star ((octant * octant) * 1)
  rw [mul_one, star_mul, ← h]
  simp only [mul_assoc]

/-- Every one of the eight corrections in the right-axis subgroup retains the negative sixth
iterate on the whole rational spinor space. -/
theorem sixth_iterate (index : Fin 8) (q : ℍ[ℚ]) : (lift index)^[6] q = -q := by
  change (twoSided axisI ((octant * octant) * axisUnit index))^[6] q = -q
  rw [bilateral_iterate]
  have hi : axisI ^ (6 : ℕ) = -1 := by decide +kernel
  have hr : (star ((octant * octant) * axisUnit index)) ^ (6 : ℕ) = 1 := by
    fin_cases index <;> decide +kernel
  rw [hi, hr, mul_one, neg_one_mul]

theorem no_identity_sixth (index : Fin 8) : (lift index)^[6] ≠ id := by
  intro h
  have he := congrFun h (1 : ℍ[ℚ])
  rw [sixth_iterate] at he
  have hn : (-1 : ℍ[ℚ]) ≠ 1 := by decide
  exact hn he

theorem twelfth_iterate (index : Fin 8) (q : ℍ[ℚ]) : (lift index)^[12] q = q := by
  rw [show (12 : ℕ) = 6 + 6 by rfl, Function.iterate_add_apply,
    sixth_iterate, sixth_iterate, neg_neg]

/-- A multiplicative section of the six-cycle cannot choose any lift in this coset. -/
theorem no_cyclic_section (representative : Fin 6 → (ℍ[ℚ] → ℍ[ℚ]))
    (identity : representative 0 = id)
    (composition : ∀ j k, representative (j + k) = representative j ∘ representative k)
    (candidate : ∃ index, representative 1 = lift index) : False := by
  obtain ⟨index, equalLift⟩ := candidate
  have two : representative 2 = representative 1 ∘ representative 1 := composition 1 1
  have three : representative 3 = representative 1 ∘ representative 2 := composition 1 2
  have four : representative 4 = representative 1 ∘ representative 3 := composition 1 3
  have five : representative 5 = representative 1 ∘ representative 4 := composition 1 4
  have six : representative 0 = representative 1 ∘ representative 5 := composition 1 5
  have powers : representative 0 = (representative 1)^[6] := by
    rw [six, five, four, three, two]
    funext x
    rfl
  apply no_identity_sixth index
  rw [← equalLift, ← powers, identity]

end D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction
