/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Cycles/DemandAssembly
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Demand Assembly for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.CycleIndex
import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.FixedDemand

set_option autoImplicit false

namespace ThawinrakCycles

open Equiv Equiv.Perm Finset Polynomial
open scoped BigOperators

/-- Source (44) as a polynomial, including at X = 1. -/
noncomputable def psi (b v : ℕ) : ℚ[X] :=
  C ((b.factorial : ℚ)⁻¹) * ∏ i ∈ range b, (C (v : ℚ) * X - C (i : ℚ) * (1 - X))

/-- Source (47). -/
noncomputable def sourceS (c v : ℕ) : ℚ[X] :=
  match c with
  | 0 => 1
  | r + 1 => ∑ b ∈ range (r + 1), C (r.choose b : ℚ) * psi (b + 1) v

section
variable {P A : Type*}

abbrev BlockLabel (P A : Type*) := Option (P ⊕ A)

def blockSize (r : P → ℕ) (k : A → ℕ) (ell : ℕ) : BlockLabel P A → ℕ
  | none => ell
  | some (.inl x) => r x + 2
  | some (.inr j) => k j

def BlockPerm (r : P → ℕ) (k : A → ℕ) (ell : ℕ) : BlockLabel P A → Type
  | none => Perm (Fin ell)
  | some (.inl x) => Anchored (r x)
  | some (.inr j) => Perm (Fin (k j))

noncomputable instance (r : P → ℕ) (k : A → ℕ) (ell : ℕ) (l : BlockLabel P A) :
    Fintype (BlockPerm r k ell l) := by
  rcases l with _ | (_ | _) <;> unfold BlockPerm <;> infer_instance

noncomputable def blockWeight (r : P → ℕ) (k v : A → ℕ) (ell : ℕ) :
    (l : BlockLabel P A) → BlockPerm r k ell l → ℚ[X]
  | none, _ => 1
  | some (.inl _), σ => X * cycleWeight geom (remainingLengths σ)
  | some (.inr j), σ => cycleWeight (auxiliaryWeight (v j)) (cycleLengths σ)

noncomputable def sourceFactor (r : P → ℕ) (k v : A → ℕ) : BlockLabel P A → ℚ[X]
  | none => 1
  | some (.inl x) => sourceT (r x)
  | some (.inr j) => sourceS (k j) (v j)

section
variable [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]

/-- Labeled partition and block permutations at these fixed demands. -/
noncomputable def assembledSum (r : P → ℕ) (k v : A → ℕ) (ell n : ℕ) : ℚ[X] :=
  ∑ _a : Assignments (blockSize r k ell) n,
    ∑ σ : ∀ l, BlockPerm r k ell l, ∏ l, blockWeight r k v ell l (σ l)

/-- The registered fixed-demand product, conditional on the source cycle expansions.
The d demand at a principal label is r+1. Inactive principal labels are absent from P. -/
theorem assembledSum_source (r : P → ℕ) (k v : A → ℕ) (ell n : ℕ)
    (hn : (∑ l, blockSize r k ell l) = n)
    (hR : ∀ x : P, (∑ ρ : Perm (Fin (r x)), cycleWeight geom (cycleLengths ρ)) =
      C ((r x).factorial : ℚ) * sourceR (r x))
    (hS : ∀ j : A, auxiliarySum (k j) (v j) = C ((k j).factorial : ℚ) * sourceS (k j) (v j)) :
    assembledSum r k v ell n =
      C (n.factorial : ℚ) * (∏ x, sourceT (r x)) * ∏ j, sourceS (k j) (v j) := by
  have hfac (m : ℕ) : ((m.factorial : ℚ[X])) = C (m.factorial : ℚ) := by simp
  have hfactor (l : BlockLabel P A) :
      (∑ σ : BlockPerm r k ell l, blockWeight r k v ell l σ) =
        ((blockSize r k ell l).factorial : ℚ[X]) * sourceFactor r k v l := by
    rcases l with _ | (x | j)
    · change (∑ _σ : Perm (Fin ell), (1 : ℚ[X])) = _
      simp [blockSize, sourceFactor, Fintype.card_perm]
    · change principalSum (r x) = _
      rw [principalSum_sourceT_of_cycleExpansion (r x) (hR x)]
      simp only [blockSize, sourceFactor, hfac]
    · change auxiliarySum (k j) (v j) = _
      simpa only [blockSize, sourceFactor, hfac] using hS j
  rw [assembledSum, fixed_demand_weighted_product _ _ hn _ _ _ hfactor, hfac,
    Fintype.prod_option, Fintype.prod_sum_type]
  simp [sourceFactor, mul_assoc]

end
end


end ThawinrakCycles
