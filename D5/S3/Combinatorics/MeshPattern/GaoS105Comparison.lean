/- GID: D5/S3/Combinatorics/MeshPattern/GaoS105Comparison
   generality: I
   mirror-B: D5/B/S3/Combinatorics/MeshPattern/GaoS105Comparison
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Relate S105 occurrences to non-record positions in a permutation. -/

/- Four-slot audit disposition: https://github.com/the-omega-institute/trureturing/issues/39907. -/

import D5.S3.Combinatorics.MeshPattern.GaoDistributions

namespace GaoConcreteMarkingStates

open D5.S1.Words.Patterns.Separable.CutFactorization (Avoider)
open D5.S3.Combinatorics.MeshPattern.SeparableHistogram (literalCoefficient)
open D5.S3.Combinatorics.MeshPattern.Class69InvolutionRefutation (box IsOccurrence occ)

set_option autoImplicit false

private def earlierSmaller {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => i < j ∧ π i < π j

private theorem mem_earlierSmaller {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    i ∈ earlierSmaller π j ↔ i < j ∧ π i < π j := by
  simp [earlierSmaller]

/-- Number of left-to-right minima, including the first entry at positive sizes. -/
def leftToRightMinima {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun j => ¬ (earlierSmaller π j).Nonempty).card

private theorem box_mem_s105 {n : ℕ} (π : Equiv.Perm (Fin n)) {i j r : Fin n}
    (hij : i < j) (hval : π i < π j) (hrj : r ≠ j) :
    box π i j r ∈ s105 ↔ i < r ∧ r < j ∧ π r < π j := by
  have valNe : π r ≠ π j := fun h => hrj (π.injective h)
  by_cases hir : i < r <;> by_cases hjr : j < r <;>
    by_cases hvr : π i < π r <;> by_cases hjv : π j < π r <;>
    simp [box, s105, hir, hjr, hvr, hjv] <;> omega

private theorem s105_iff_greatest {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    IsOccurrence s105 π i j ↔
      i ∈ earlierSmaller π j ∧ ∀ r ∈ earlierSmaller π j, r ≤ i := by
  rw [IsOccurrence, mem_earlierSmaller]
  constructor
  · rintro ⟨hij, hval, mesh⟩
    refine ⟨⟨hij, hval⟩, fun r hr => le_of_not_gt ?_⟩
    intro hir
    obtain ⟨hrj, hvr⟩ := (mem_earlierSmaller π r j).mp hr
    exact mesh r (ne_of_gt hir) (ne_of_lt hrj)
      ((box_mem_s105 π hij hval (ne_of_lt hrj)).mpr ⟨hir, hrj, hvr⟩)
  · rintro ⟨⟨hij, hval⟩, greatest⟩
    refine ⟨hij, hval, fun r _ hrj occupied => ?_⟩
    obtain ⟨hir, hrj', hvr⟩ := (box_mem_s105 π hij hval hrj).mp occupied
    exact (not_lt_of_ge (greatest r ((mem_earlierSmaller π r j).mpr ⟨hrj', hvr⟩))) hir

/-- Galehenbek et al., Theorem 3.1(iv). Each eligible right endpoint contributes
exactly one occurrence, with its last earlier smaller entry as the left endpoint. -/
theorem occ_s105 {n : ℕ} (π : Equiv.Perm (Fin n)) :
    occ s105 π = n - leftToRightMinima π := by
  calc
    occ s105 π = (Finset.univ.filter fun j => (earlierSmaller π j).Nonempty).card := by
      unfold occ
      apply Finset.card_bij (fun p _ => p.2)
      · intro p hp
        simp only [Finset.mem_filter] at hp
        have h := (s105_iff_greatest π p.1 p.2).mp hp.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.1, h.1⟩⟩
      · intro p hp q hq eq
        simp only [Finset.mem_filter] at hp hq
        have first := (s105_iff_greatest π p.1 p.2).mp hp.2
        have qOccurrence := hq.2
        rw [← eq] at qOccurrence
        have second := (s105_iff_greatest π q.1 p.2).mp qOccurrence
        exact Prod.ext (le_antisymm (second.2 _ first.1) (first.2 _ second.1)) eq
      · intro j hj
        have nonempty := (Finset.mem_filter.mp hj).2
        refine ⟨((earlierSmaller π j).max' nonempty, j), ?_, rfl⟩
        simp only [Finset.mem_filter]
        exact ⟨by simp, (s105_iff_greatest π _ j).mpr
          ⟨Finset.max'_mem _ _, fun r hr => Finset.le_max' _ r hr⟩⟩
    _ = n - leftToRightMinima π := by
      have total := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (fun j => (earlierSmaller π j).Nonempty)
      simp only [Finset.card_univ, Fintype.card_fin] at total
      unfold leftToRightMinima
      omega

/-- The recurrence recovers the S105 left-to-right-minimum distribution. -/
theorem gaoCoefficient_s105 (n k : ℕ) :
    gaoCoefficient s105 n k =
      if n = 0 then 0 else Nat.card {π : Avoider n // n - leftToRightMinima π.val = k} := by
  rw [gaoCoefficient_eq_literal, literalCoefficient]
  simp only [occ_s105]

end GaoConcreteMarkingStates
