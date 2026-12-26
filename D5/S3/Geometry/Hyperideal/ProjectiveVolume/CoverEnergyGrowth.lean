/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CoverEnergyGrowth
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CoverEnergyGrowth
   mirror-E: none(waiver:finite-incidence-growth)
   anchors: []
   utility: none
   digest: Balanced owner stars force geometric growth of nonzero cell discrepancy energy. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite incidence-ball cancellation and exponential discrepancy growth. -/

open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CoverEnergyGrowth

variable {O T K : Type*} [DecidableEq O] [DecidableEq T] [Fintype K]

/-- The full energy of a cell, retaining every ordered slot even when owners
coalesce. -/
def cellEnergy (e : T → K → ℝ) (t : T) : ℝ := ∑ k, e t k

/-- All cells incident to an owner set, retaining each cell only once while
each local slot remains multiplicity-sensitive. -/
def touched (star : O → Finset T) (B : Finset O) : Finset T := B.biUnion star

noncomputable def inner (star : O → Finset T) (owner : T → K → O)
    (B : Finset O) : Finset T := by
  classical
  exact (touched star B).filter (fun t => ∀ k, owner t k ∈ B)

noncomputable def totalEnergy (star : O → Finset T) (owner : T → K → O)
    (e : T → K → ℝ) (B : Finset O) : ℝ :=
  ∑ t ∈ inner star owner B, cellEnergy e t

private theorem owner_cancellation (star : O → Finset T) (owner : T → K → O)
    (e : T → K → ℝ) (B : Finset O)
    (hstar : ∀ v t, t ∈ star v ↔ ∃ k, owner t k = v)
    (hbal : ∀ v, (∑ t ∈ star v, ∑ k : K, if owner t k = v then e t k else 0)=0) :
    (∑ t ∈ touched star B, ∑ k : K, if owner t k ∈ B then e t k else 0)=0 := by
  classical
  have hlocal (v : O) (hv : v∈B) :
      (∑ t ∈ touched star B, ∑ k : K, if owner t k = v then e t k else 0)=0 := by
    have hs : star v ⊆ touched star B := by
      intro t ht
      exact Finset.mem_biUnion.mpr ⟨v,hv,ht⟩
    calc
      _ = ∑ t ∈ star v, ∑ k : K, if owner t k = v then e t k else 0 := by
        symm
        apply Finset.sum_subset hs
        intro t _ ht
        apply Finset.sum_eq_zero
        intro k _
        have hn : owner t k ≠ v := fun he => ht ((hstar v t).mpr ⟨k,he⟩)
        simp [hn]
      _ = 0 := hbal v
  calc
    _ = ∑ t ∈ touched star B, ∑ k : K, ∑ v ∈ B,
          if owner t k = v then e t k else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_ite_eq]
    _ = ∑ t ∈ touched star B, ∑ v ∈ B, ∑ k : K,
          if owner t k = v then e t k else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      exact Finset.sum_comm
    _ = ∑ v ∈ B, ∑ t ∈ touched star B, ∑ k : K,
          if owner t k = v then e t k else 0 := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      exact hlocal v hv

/-- An actual incidence-ball exhaustion with a balanced owner field and
bounded partial-cell energies satisfies a uniform exponential growth
lower bound. All balances are finite star sums; no sum over an infinite
cover and no graph growth hypothesis is required. -/
theorem balanced_incidence_energy_growth (star : O → Finset T)
    (owner : T → K → O) (e : T → K → ℝ) (B : ℕ → Finset O)
    (C : ℝ) (hC : 0<C)
    (hstar : ∀ v t, t∈star v ↔ ∃ k, owner t k=v)
    (hbal : ∀ v, (∑ t ∈ star v, ∑ k : K, if owner t k=v then e t k else 0)=0)
    (hpos : ∀ t, 0≤cellEnergy e t)
    (hbound : ∀ n t,
      |∑ k : K, if owner t k∈B n then e t k else 0|≤ C*cellEnergy e t)
    (hmono : ∀ n, B n⊆B (n+1))
    (hstarstep : ∀ n t, t∈touched star (B n) → ∀ k, owner t k∈B (n+1))
    (n r : ℕ) :
    (1+C⁻¹)^r * totalEnergy star owner e (B n) ≤
      totalEnergy star owner e (B (n+r)) := by
  classical
  have step (j : ℕ) : (1+C⁻¹)*totalEnergy star owner e (B j) ≤
      totalEnergy star owner e (B (j+1)) := by
    let A := touched star (B j)
    let I := inner star owner (B j)
    let J := A.filter (fun t => ¬∀ k, owner t k ∈ B j)
    let U := inner star owner (B (j+1))
    let f (t : T) : ℝ := ∑ k : K, if owner t k∈B j then e t k else 0
    have hzero : (∑ t ∈ A,f t)=0 :=
      owner_cancellation star owner e (B j) hstar hbal
    have hsplit : (∑ t ∈ I,f t)+(∑ t ∈ J,f t)=0 := by
      dsimp [I,J,inner]
      rw [Finset.sum_filter_add_sum_filter_not]
      exact hzero
    have hI : (∑ t ∈ I,f t)=∑ t ∈ I,cellEnergy e t := by
      apply Finset.sum_congr rfl
      intro t ht
      have hall : ∀ k, owner t k∈B j := (Finset.mem_filter.mp ht).2
      simp [f,cellEnergy,hall]
    have hboundary : -(∑ t ∈ J,f t)≤C*(∑ t ∈ J,cellEnergy e t) := by
      rw [←Finset.sum_neg_distrib,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t _
      exact (neg_le_abs (f t)).trans (hbound j t)
    have hA_U : A⊆U := by
      intro t ht
      apply Finset.mem_filter.mpr
      refine ⟨?_,hstarstep j t ht⟩
      obtain ⟨v,hv,hvt⟩ := Finset.mem_biUnion.mp ht
      exact Finset.mem_biUnion.mpr ⟨v,hmono j hv,hvt⟩
    have henergy : (∑ t ∈ I,cellEnergy e t)+(∑ t ∈ J,cellEnergy e t)≤
        ∑ t ∈ U,cellEnergy e t := by
      dsimp [I,J,inner]
      rw [Finset.sum_filter_add_sum_filter_not]
      exact Finset.sum_le_sum_of_subset_of_nonneg hA_U (by
        intro t _ _
        exact hpos t)
    rw [hI] at hsplit
    have hs : (∑ t ∈ I,cellEnergy e t) ≤ C*(∑ t ∈ J,cellEnergy e t) := by
      linarith
    have hdiv : C⁻¹*(∑ t ∈ I,cellEnergy e t)≤∑ t ∈ J,cellEnergy e t := by
      rw [←div_eq_inv_mul]
      exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hs)
    change (1+C⁻¹)*(∑ t ∈ I,cellEnergy e t)≤∑ t ∈ U,cellEnergy e t
    rw [add_mul,one_mul]
    linarith
  induction r with
  | zero => simp
  | succ r ih =>
      have hp : 0≤1+C⁻¹ := by positivity
      rw [pow_succ']
      calc
        _ = (1+C⁻¹)*((1+C⁻¹)^r*totalEnergy star owner e (B n)) := by ring
        _ ≤ (1+C⁻¹)*totalEnergy star owner e (B (n+r)) :=
          mul_le_mul_of_nonneg_left ih hp
        _ ≤ _ := by
          simpa only [Nat.add_assoc] using step (n+r)

#print axioms balanced_incidence_energy_growth
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CoverEnergyGrowth
