import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9DescendingEdgeParity

/-! Unsigned recovery extends the symmetries of one parity to the full
balanced cubic support. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ChosenParitySymmetry

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private indicator flip_parity balanced_neighbour_parity from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9DescendingEdgeParity

local notation "flip" => BalancedCriticalSpectrum.flip

open Classical in
/-- A parity-preserving cube automorphism that preserves the chosen side of
a balanced cubic support also preserves its other side. -/
theorem mem_iff_of_chosen_symmetry {C : Finset (Q 9)} (b : Bool)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (g : Q 9 → Q 9) (π : Equiv.Perm (Fin 9))
    (hflip : ∀ (x : Q 9) (i : Fin 9), g (flip x i) = flip (g x) (π i))
    (hchosen : ∀ x, cubeParity x = b → (g x ∈ C ↔ x ∈ C))
    (x : Q 9) : g x ∈ C ↔ x ∈ C := by
  by_cases hx : cubeParity x = b
  · exact hchosen x hx
  have hdirs : directions C (g x) = (directions C x).map π.toEmbedding := by
    ext j
    obtain ⟨i, rfl⟩ := π.surjective j
    have hpar : cubeParity (flip x i) = b := by
      rw [flip_parity]
      cases h : cubeParity x <;> cases b <;> simp_all
    rw [mem_directions, ← hflip]
    simpa only [mem_map, Equiv.toEmbedding_apply, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right, mem_directions] using hchosen (flip x i) hpar
  have h := (balanced_neighbour_parity hr hb (g x)).symm.trans <|
    (congrArg (fun n : ℕ => (n : ZMod 2)) (by rw [hdirs, card_map])).trans
      (balanced_neighbour_parity hr hb x)
  by_cases hg : g x ∈ C <;> by_cases hxC : x ∈ C <;> simp_all [indicator]

open Classical in
/-- A direction orbit with more than three elements cannot contribute a
neighbour at its fixed vertex. The orbit may be witnessed on the chosen
parity alone because the other parity is determined by it. -/
theorem missing_direction_of_large_orbit {C : Finset (Q 9)} (b : Bool)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) {x : Q 9} (hx : x ∈ C) (i : Fin 9)
    (orbit : Finset (Fin 9)) (hlarge : 3 < orbit.card)
    (hmove : ∀ j ∈ orbit, ∃ (g : Q 9 → Q 9) (π : Equiv.Perm (Fin 9)),
      g x = x ∧ π i = j ∧
      (∀ y k, g (flip y k) = flip (g y) (π k)) ∧
      (∀ y, cubeParity y = b → (g y ∈ C ↔ y ∈ C))) :
    flip x i ∉ C := by
  intro hi
  have hsub : orbit ⊆ directions C x := by
    intro j hj
    obtain ⟨g, π, hg, hπ, hf, hc⟩ := hmove j hj
    have hm := (mem_iff_of_chosen_symmetry b hr hb g π hf hc (flip x i)).mpr hi
    rw [hf, hg, hπ] at hm
    exact (mem_directions C x j).mpr hm
  have hcap := card_le_card hsub
  rw [regular_directions C hr hx] at hcap
  omega

#print axioms missing_direction_of_large_orbit

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ChosenParitySymmetry
