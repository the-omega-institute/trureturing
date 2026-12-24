/- GID: D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Specialization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One grid specialization preserves all root prefix-minor exponents. -/

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Combinatorics.Nullstellensatz
import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.RecursiveMinors
import Mathlib.Data.Fintype.Powerset

section

open scoped BigOperators

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Generic

/-- A Cartesian grid with more choices in each variable than there are nonzero
multiaffine polynomials has a point at which all of them are nonzero. -/
theorem exists_eval_ne_zero_of_multiaffine {σ ι F : Type*} [Finite σ] [Field F]
    (s : Finset ι) (p : ι → MvPolynomial σ F) (grid : σ → Finset F)
    (hp : ∀ j ∈ s, p j ≠ 0)
    (hdeg : ∀ j ∈ s, ∀ i, (p j).degreeOf i ≤ 1)
    (hgrid : ∀ i, s.card < (grid i).card) :
    ∃ x : σ → F, (∀ i, x i ∈ grid i) ∧ ∀ j ∈ s, MvPolynomial.eval x (p j) ≠ 0 := by
  classical
  let P : MvPolynomial σ F := ∏ j ∈ s, p j
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  have hPdeg (i : σ) : P.degreeOf i < (grid i).card := by
    calc
      P.degreeOf i ≤ ∑ j ∈ s, (p j).degreeOf i := MvPolynomial.degreeOf_prod_le i s p
      _ ≤ ∑ _j ∈ s, (1 : ℕ) := Finset.sum_le_sum fun j hj ↦ hdeg j hj i
      _ = s.card := by simp
      _ < (grid i).card := hgrid i
  have hex : ∃ x : σ → F, (∀ i, x i ∈ grid i) ∧ MvPolynomial.eval x P ≠ 0 := by
    by_contra! hvanishes
    exact hP (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P grid hPdeg hvanishes)
  obtain ⟨x, hx, hxP⟩ := hex
  refine ⟨x, hx, ?_⟩
  change MvPolynomial.eval x (∏ j ∈ s, p j) ≠ 0 at hxP
  rw [MvPolynomial.eval_prod] at hxP
  exact Finset.prod_ne_zero_iff.mp hxP

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Generic

end

section

set_option autoImplicit false

open Finset MvPolynomial

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

variable {F Γ : Type*} [Field F] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private theorem vars_finite {Δ : Type*} (t : Tree Δ) : Finite t.Vars := by
  induction t with
  | leaf selected => exact inferInstanceAs (Finite PEmpty)
  | node d children φ ih =>
    let (i : Fin d) : Finite (children i).Vars := ih i
    exact inferInstanceAs
      (Finite ((Fin (∑ i, (children i).size) × Fin (∑ i, (children i).size)) ⊕
        (Σ i, (children i).Vars)))

def prefixRows {n : ℕ} (s : Finset (Fin n)) : Fin s.card ↪o Fin n :=
  Fin.castLEOrderEmb (by simpa using s.card_le_univ)

noncomputable def columns {n : ℕ} (s : Finset (Fin n)) : Fin s.card ↪o Fin n :=
  s.orderEmbOfFin rfl

noncomputable def rootMinor {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (s : Finset (Fin n)) : R :=
  (M.submatrix (prefixRows s) (columns s)).det

theorem rootMinor_empty {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : rootMinor M ∅ = 1 := by
  let : IsEmpty (Fin (∅ : Finset (Fin n)).card) := by simp
  exact Matrix.det_isEmpty

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem exponent_empty (t : Tree Γ) : t.exponent ∅ = 0 := by
  induction t with
  | leaf selected => rfl
  | node d children φ ih =>
    have hz (i : Fin d) : Tree.childColumns children ∅ i = ∅ := by
      ext j
      simp [Tree.childColumns]
    rw [Tree.exponent]
    apply sum_eq_zero
    intro i _
    change (children i).exponent (Tree.childColumns children (∅ : Finset (Fin (∑ j, (children j).size))) i) +
      (φ i 0 - φ i (Tree.childColumns children (∅ : Finset (Fin (∑ j, (children j).size))) i).card) = 0
    rw [hz i, ih i]
    simp

noncomputable def specialize (t : Tree Γ) (x : t.Vars → F) :
    AddMonoidAlgebra (MvPolynomial t.Vars F) Γ →+* AddMonoidAlgebra F Γ :=
  AddMonoidAlgebra.mapRingHom Γ (MvPolynomial.eval x)

theorem exists_specialization (t : Tree Γ) (hc : t.Concave)
    (hF : Fin (2 ^ t.size) ↪ F) :
    ∃ x : t.Vars → F, ∀ s : Finset (Fin t.size),
      Below (rootMinor ((t.matrix F).map (specialize t x)) s) (t.exponent s) ∧
      (rootMinor ((t.matrix F).map (specialize t x)) s).coeff (t.exponent s) ≠ 0 := by
  classical
  let : Finite t.Vars := vars_finite t
  let families := (univ : Finset (Finset (Fin t.size))).erase ∅
  let grid := (univ : Finset (Fin (2 ^ t.size))).map hF
  let p (s : Finset (Fin t.size)) :=
    (rootMinor (t.matrix F) s).coeff (t.exponent s)
  have hlead (s : Finset (Fin t.size)) :
      Below (rootMinor (t.matrix F) s) (t.exponent s) ∧
      (∃ m, (p s).coeff m = 1) ∧ (∀ i, (p s).degreeOf i ≤ 1) := by
    have h := (recursiveMinorTheorem (R := F) (Γ := Γ) t hc) s.card (prefixRows s) (columns s)
    dsimp only at h
    simpa only [Below, rootMinor, p, columns, map_orderEmbOfFin_univ] using h
  have hcount : families.card < grid.card := by
    have hn : 0 < 2 ^ t.size := by positivity
    simp [families, grid, card_erase_of_mem, Fintype.card_finset]
  obtain ⟨x, _, hx⟩ := D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Generic.exists_eval_ne_zero_of_multiaffine families p
    (fun _ => grid) (fun s _ hz => by
      obtain ⟨m, hm⟩ := (hlead s).2.1
      simp [hz] at hm) (fun s _ => (hlead s).2.2) (fun _ => hcount)
  refine ⟨x, fun s => ?_⟩
  by_cases hs : s = ∅
  · subst s
    rw [rootMinor_empty, exponent_empty]
    exact ⟨fun a ha => by simp [AddMonoidAlgebra.one_def, ne_of_gt ha],
      by simp [AddMonoidAlgebra.one_def]⟩
  · have hdet : rootMinor ((t.matrix F).map (specialize t x)) s =
        specialize t x (rootMinor (t.matrix F) s) := by
      symm
      exact (specialize t x).map_det _
    rw [hdet]
    refine ⟨fun a ha => ?_, ?_⟩
    · rw [specialize, AddMonoidAlgebra.coeff_mapRingHom, (hlead s).1 a ha, map_zero]
    · simpa only [specialize, AddMonoidAlgebra.coeff_mapRingHom, p] using
        hx s (by simp [families, hs])

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

end
