/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Cycles/HallDemand
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Hall Demand for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.DemandAssembly
import Mathlib.Combinatorics.Hall.Finite

set_option autoImplicit false

namespace ThawinrakCycles

open Equiv Finset
open scoped BigOperators

def DemandHall {L R : Type*} [DecidableEq R] (N : L → Finset R) (k : L → ℕ) : Prop :=
  ∀ J : Finset L, (∑ j ∈ J, k j) ≤ (J.biUnion N).card

theorem demandHall_iff_injection {L R : Type*} [Fintype L] [DecidableEq R]
    (N : L → Finset R) (k : L → ℕ) :
    DemandHall N k ↔ ∃ f : (Σ l, Fin (k l)) ↪ R, ∀ x, f x ∈ N x.1 := by
  classical
  constructor
  · intro h
    let T (x : Σ l, Fin (k l)) := N x.1
    have hs (s : Finset (Σ l, Fin (k l))) : s.card ≤ (s.biUnion T).card := by
      let J := s.image Sigma.fst
      have hsub : s ⊆ J.sigma (fun _ => univ) := fun ⟨l, i⟩ ha =>
        mem_sigma.mpr ⟨mem_image_of_mem _ ha, mem_univ i⟩
      have hUnion : s.biUnion T = J.biUnion N := by
        ext x
        simp only [T, J, mem_biUnion, mem_image]
        constructor
        · rintro ⟨a, ha, hx⟩
          exact ⟨a.1, ⟨a, ha, rfl⟩, hx⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
          exact ⟨a, ha, hx⟩
      rw [hUnion]
      apply (card_le_card hsub).trans
      simpa only [card_sigma, card_univ, Fintype.card_fin] using h J
    obtain ⟨f, hf, hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hs
    exact ⟨⟨f, hf⟩, hN⟩
  · rintro ⟨f, hf⟩ J
    let X := J.sigma (fun j => (univ : Finset (Fin (k j))))
    have hsub : X.map f ⊆ J.biUnion N := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
      exact mem_biUnion.mpr ⟨x.1, (mem_sigma.mp hx).1, hf x⟩
    simpa only [X, card_map, card_sigma, card_univ, Fintype.card_fin] using card_le_card hsub

/-- The registered Hall domain is exactly matching into the coordinates outside H. -/
theorem source_demand_iff_matching {P A : Type*} [Fintype P] [Fintype A]
    {n : ℕ} (H : Finset (Fin n)) (N : P ⊕ A → Finset (Fin n)) (r : P → ℕ) (k : A → ℕ) :
    DemandHall (fun l => N l \ H) (Sum.elim (fun x => r x + 1) k) ↔
      ∃ f : (Σ l, Fin (Sum.elim (fun x => r x + 1) k l)) ↪ Fin n,
        ∀ x, f x ∈ N x.1 ∧ f x ∉ H := by
  rw [demandHall_iff_injection]
  simp only [mem_sdiff]

/-- The unused block has a nonnegative size for every Hall-feasible demand. -/
theorem hall_exists_unique_unused {P A : Type*} [Fintype P] [Fintype A]
    {n : ℕ} (H : Finset (Fin n)) (hH : Fintype.card P = H.card)
    (N : P ⊕ A → Finset (Fin n)) (r : P → ℕ) (k : A → ℕ)
    (h : DemandHall (fun l => N l \ H) (Sum.elim (fun x => r x + 1) k)) :
    ∃! ell : ℕ, (∑ l, blockSize r k ell l) = n := by
  classical
  have hBound : ∑ x, (r x + 1) + ∑ j, k j ≤ n - H.card := by
    have hsub : (univ : Finset (P ⊕ A)).biUnion (fun l => N l \ H) ⊆ univ \ H := by
      intro z hz
      obtain ⟨l, _, hl⟩ := mem_biUnion.mp hz
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hl).2⟩
    have h0 := (h univ).trans (card_le_card hsub)
    rw [Fintype.sum_sum_type, card_sdiff_of_subset (subset_univ H), card_univ, Fintype.card_fin] at h0
    exact h0
  have hHn : H.card ≤ n := by simpa using card_le_card (subset_univ H)
  have hsum : (∑ x, (r x + 2)) = (∑ x, (r x + 1)) + H.card := by
    simp only [show ∀ i : ℕ, i + 2 = (i + 1) + 1 from fun _ => rfl, sum_add_distrib,
      sum_const, smul_eq_mul, mul_one, card_univ, hH]
  have hcount (ell : ℕ) : (∑ l, blockSize r k ell l) = ell + (∑ x, (r x + 2)) + ∑ j, k j := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    simp [blockSize, add_assoc]
  simp_rw [hcount]
  refine ⟨n - ((∑ x, (r x + 2)) + ∑ j, k j), by omega, ?_⟩
  intro ell hell
  omega


end ThawinrakCycles
