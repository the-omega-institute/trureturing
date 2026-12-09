/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/NeighborhoodFamilies
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Neighborhood Families for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.DecorationFactors

set_option autoImplicit false

open Finset Polynomial ThawinrakCycles
open scoped BigOperators

namespace ThawinrakRegroup

section Instances

variable {R A : Type} [Fintype R] [DecidableEq R]

def preorderRows (p : R → R → Prop) [DecidableRel p] (aux : A → Finset R) :
    R ⊕ A → Finset R := Sum.elim (fun i => univ.filter (p i)) aux

omit [DecidableEq R] in
theorem preorderRows_diagonal (p : R → R → Prop) [DecidableRel p]
    (hrefl : ∀ i, p i i) (htrans : ∀ {i j k}, p i j → p j k → p i k) (aux : A → Finset R)
    (hupper : ∀ j i x, i ∈ aux j → p i x → x ∈ aux j) :
    Diagonal (preorderRows p aux) where
  self i := by simpa [preorderRows] using hrefl i
  closed l i hi x hx := by
    have hix : p i x := by simpa [preorderRows] using hx
    rcases l with k | j
    · have hki : p k i := by simpa [preorderRows] using hi
      simpa [preorderRows] using htrans hki hix
    · exact hupper j i _ hi hix

def antichainRows (aux : A → Finset R) : R ⊕ A → Finset R := Sum.elim singleton aux

omit [Fintype R] [DecidableEq R] in
theorem antichain_diagonal (aux : A → Finset R) : Diagonal (antichainRows aux) where
  self i := mem_singleton_self i
  closed _ i hi _ hx := by
    change _ ∈ ({i} : Finset R) at hx
    exact mem_singleton.mp hx ▸ hi

omit [Fintype R] in
theorem antichain_support_empty (aux : A → Finset R) (H : Finset R)
    (q : Inside H ⊕ A → ℕ) (hh : DemandHall (residual (antichainRows aux) H) q)
    (hp : Positive q) : H = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  let j : Inside H := ⟨i, hi⟩
  have he : residual (antichainRows aux) H (.inl j) = ∅ := by
    ext x
    change x ∈ ({i} : Finset R).subtype (· ∉ H) ↔ _
    have hn : x.val ≠ i := fun he => x.2 (he.symm ▸ hi)
    simp [hn]
  have hh' := hh {Sum.inl j}
  simp only [sum_singleton, singleton_biUnion, he, card_empty] at hh'
  exact (Nat.not_lt_of_ge hh') (hp j)

end Instances

end ThawinrakRegroup
