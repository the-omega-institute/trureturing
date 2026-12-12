/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Cycles/DemandAssembly
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Demand Assembly for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.CycleIndex
import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.FixedDemand

import Mathlib.Combinatorics.Hall.Finite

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

end
end

end ThawinrakCycles

namespace ThawinrakCycles

open Equiv Finset
open scoped BigOperators

def DemandHall {L R : Type*} [DecidableEq R] (N : L → Finset R) (k : L → ℕ) : Prop :=
  ∀ J : Finset L, (∑ j ∈ J, k j) ≤ (J.biUnion N).card

end ThawinrakCycles
