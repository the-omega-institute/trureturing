/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerConjecture
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerConjecture
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: For all dyadic-minus-one path sizes at level at least four, the quadratic sign words have the conjectured count and cubic degree and its zero multiplicity are excluded. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerSquareCount
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicFoldExclusion

namespace D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture

open Polynomial BlattnerAffine BlattnerFoldCount BlattnerOrdered

/-- An ordered word of signs. The two Boolean values encode `-1` and `1`. -/
abbrev SignWord (K : ℕ) := Fin (2 ^ K - 2) → Bool

/-- The degree of the integer matching polynomial of the signed path. -/
noncomputable def degree (K : ℕ) (w : SignWord K) : ℕ :=
  (polynomial w).natDegree

/-- An edge entry in Blattner's skew-symmetric tridiagonal matrix. -/
def entry {K : ℕ} (w : SignWord K) (i : ℕ) : ℂ :=
  if hi : i < 2 ^ K - 2 then
    if w ⟨i, hi⟩ then 1 else Complex.I
  else 1

private theorem entry_sq {K : ℕ} (w : SignWord K) (i : ℕ) (hi : i < 2 ^ K - 2) :
    entry w i ^ 2 = (edgeSign w i : ℂ) := by
  cases h : w ⟨i, hi⟩ <;>
    simp [entry, edgeSign, sign, hi, h, Complex.I_sq]

/-- The algebraic multiplicity of zero in the matrix associated to the word. -/
noncomputable def zeroMultiplicity (K : ℕ) (w : SignWord K) : ℕ :=
  ((corlessMatrix (2 ^ K - 1) (entry w)).charpoly).rootMultiplicity 0

/-- Blattner's Conjecture 5.3. -/
theorem result (K : ℕ) (hK : 4 ≤ K) :
    let d := degree K
    Nat.card {w : SignWord K // d w = 2} = 3 * 2 ^ (K - 1) ∧
    (∀ w : SignWord K, d w ≠ 3) ∧
    (∀ w : SignWord K, zeroMultiplicity K w ≠ (2 ^ K - 1) - 6) := by
  refine ⟨card_degree_two_unconditional K hK, ?_, ?_⟩
  · intro w
    exact degree_three_exclusion (edgeSign w) K hK (fun i _ => edgeSign_sign w i)
  · intro w
    exact corless_cubic_multiplicity_exclusion (edgeSign w) (entry w) K hK
      (fun i _ => edgeSign_sign w i) (entry_sq w)

end D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture
