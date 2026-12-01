/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9TransverseEdgeProfile
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Directional edge counts balance the two parity banks of each transverse fibre. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity

/-! Parity-refined transverse edge counts for the occupied fibres of a nine-cube support. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TransverseEdgeProfile

open Finset
open scoped BigOperators Classical
open BalancedCriticalSpectrum (Q flip flip_flip directionEndpoints directionEdges)
open BalancedCubeComponentBoundary (directions)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (sameFibre freeEdges)
open Q9FibreTransverseDegree (parityBank transverseDegree transverseDegree_add_freeEdges)
open Q9WeightedCutEnergy (directedPairCount)
open private projected_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private directedPairCount_symm from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedCutEnergy
open private freeEdges_eq_sum_directionEdges from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity
open private endpoint_card_twice from
  D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCriticalSpectrum
open private mem_parityBank freeEdges_card_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree

/-- The occupied nine-cube vertices of parity `b` with transverse pattern `p`. -/
noncomputable def bank (S : Finset (Q 9)) (g : Fin 4 ↪ Fin 9) (b : Bool)
    (p : Q 4) : Finset (Q 9) :=
  (S.filter fun x => parity x = b).filter fun x => x ∘ g = p

theorem mem_bank {S : Finset (Q 9)} {g : Fin 4 ↪ Fin 9} {b : Bool} {p : Q 4}
    {x : Q 9} : x ∈ bank S g b p ↔ x ∈ S ∧ parity x = b ∧ x ∘ g = p := by
  simp only [bank, mem_filter, and_assoc]

/-- An occupied transverse flip lands in the bank with opposite parity and flipped pattern. -/
theorem flip_mem_bank {S : Finset (Q 9)} {g : Fin 4 ↪ Fin 9} {b : Bool} {p : Q 4}
    {x : Q 9} {i : Fin 4} (hx : x ∈ bank S g b p) (hy : flip x (g i) ∈ S) :
    flip x (g i) ∈ bank S g (!b) (flip p i) := by
  obtain ⟨_, hpar, hproj⟩ := mem_bank.mp hx
  refine mem_bank.mpr ⟨hy, (parity_flip x (g i)).trans (congrArg Bool.not hpar), ?_⟩
  exact (projected_flip g x i).trans (congrArg (fun q : Q 4 => flip q i) hproj)

/-- The selected edges in direction `g i` whose parity-`b` endpoint has pattern `p`. -/
noncomputable def transverseEdgeCount (S : Finset (Q 9)) (g : Fin 4 ↪ Fin 9) (b : Bool)
    (p : Q 4) (i : Fin 4) : ℕ :=
  directedPairCount (bank S g b p) (bank S g (!b) (flip p i)) (g i)

theorem transverseEdgeCount_eq_card_filter (S : Finset (Q 9)) (g : Fin 4 ↪ Fin 9)
    (b : Bool) (p : Q 4) (i : Fin 4) :
    transverseEdgeCount S g b p i = ((bank S g b p).filter fun x => flip x (g i) ∈ S).card := by
  unfold transverseEdgeCount directedPairCount
  apply congrArg Finset.card
  ext x
  constructor
  · intro hx
    obtain ⟨hx, hy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, (mem_bank.mp hy).1⟩
  · intro hx
    obtain ⟨hx, hy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, flip_mem_bank hx hy⟩

/-- Reversing every edge gives the same count from the receiving bank. -/
theorem transverseEdgeCount_reverse (S : Finset (Q 9)) (g : Fin 4 ↪ Fin 9)
    (b : Bool) (p : Q 4) (i : Fin 4) :
    transverseEdgeCount S g b p i = transverseEdgeCount S g (!b) (flip p i) i := by
  unfold transverseEdgeCount
  rw [Bool.not_not, BalancedCriticalSpectrum.flip_flip]
  exact directedPairCount_symm _ _ _

theorem transverseEdgeCount_le_source (S : Finset (Q 9)) (g : Fin 4 ↪ Fin 9)
    (b : Bool) (p : Q 4) (i : Fin 4) :
    transverseEdgeCount S g b p i ≤ (bank S g b p).card := by
  rw [transverseEdgeCount_eq_card_filter]
  exact card_le_card (filter_subset _ _)

theorem transverseEdgeCount_le_target (S : Finset (Q 9)) (g : Fin 4 ↪ Fin 9)
    (b : Bool) (p : Q 4) (i : Fin 4) :
    transverseEdgeCount S g b p i ≤ (bank S g (!b) (flip p i)).card :=
  (transverseEdgeCount_reverse S g b p i).trans_le
    (transverseEdgeCount_le_source S g (!b) (flip p i) i)

private theorem sum_transverseEdgeCount_eq_chosenEndpoints (S : Finset (Q 9))
    (g : Fin 4 ↪ Fin 9) (b : Bool) (i : Fin 4) :
    (∑ p : Q 4, transverseEdgeCount S g b p i) =
      ((directionEndpoints S (g i)).filter fun x => parity x = b).card := by
  let P := (directionEndpoints S (g i)).filter (fun x => parity x = b)
  change _ = P.card
  calc
    _ = ∑ p : Q 4, (P.filter fun x => x ∘ g = p).card := by
      apply sum_congr rfl
      intro p _
      rw [transverseEdgeCount_eq_card_filter]
      apply congrArg Finset.card
      ext x
      simp only [P, directionEndpoints, mem_filter, mem_bank]
      tauto
    _ = P.card :=
      (card_eq_sum_card_fiberwise (s := P) (t := (univ : Finset (Q 4)))
        (f := fun x => x ∘ g) (fun _ _ => mem_univ _)).symm

/-- Each occupied edge in direction `g i` contributes at exactly one transverse pattern for
the chosen parity. -/
theorem sum_transverseEdgeCount_eq_directionEdges (S : Finset (Q 9))
    (g : Fin 4 ↪ Fin 9) (b : Bool) (i : Fin 4) :
    (∑ p : Q 4, transverseEdgeCount S g b p i) = directionEdges S (g i) := by
  rw [sum_transverseEdgeCount_eq_chosenEndpoints]
  let A : Finset (Fin 9) := {g i}
  let P := (directionEndpoints S (g i)).filter (fun x => parity x = b)
  have hprod : freeEdges S (S.filter (fun x => parity x = b)) A = P ×ˢ A := by
    ext v
    rcases v with ⟨x, j⟩
    simp only [freeEdges, P, A, directionEndpoints, product_eq_sprod, mem_filter, mem_product,
      mem_singleton]
    constructor
    · rintro ⟨⟨⟨hx, hb⟩, rfl⟩, he⟩
      exact ⟨⟨⟨hx, he⟩, hb⟩, rfl⟩
    · rintro ⟨⟨⟨hx, he⟩, hb⟩, rfl⟩
      exact ⟨⟨⟨hx, hb⟩, rfl⟩, he⟩
  change P.card = _
  calc
    _ = (freeEdges S (S.filter (fun x => parity x = b)) A).card := by
      simpa only [card_product, A, card_singleton, Nat.mul_one] using
        (congrArg Finset.card hprod).symm
    _ = directionEdges S (g i) := by
      simpa only [A, sum_singleton] using freeEdges_eq_sum_directionEdges S A b

/-- Counting from both parities recovers all occupied endpoints in the direction. -/
theorem sum_transverseEdgeCount_add_opposite_eq_directionEndpoints (S : Finset (Q 9))
    (g : Fin 4 ↪ Fin 9) (b : Bool) (i : Fin 4) :
    (∑ p : Q 4, (transverseEdgeCount S g b p i + transverseEdgeCount S g (!b) p i)) =
      (directionEndpoints S (g i)).card := by
  rw [sum_add_distrib, sum_transverseEdgeCount_eq_directionEdges S g b i,
    sum_transverseEdgeCount_eq_directionEdges S g (!b) i, endpoint_card_twice, two_mul]

/-- The pattern bank agrees with the existing parity bank through any lift of the pattern. -/
theorem bank_eq_parityBank (S : Finset (Q 9)) (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j) (b : Bool) (p : Q 4)
    {z : Q 9} (hz : z ∘ g = p) :
    bank S g b p = parityBank S (univ.map e) z b := by
  ext x
  have hf : x ∘ g = p ↔ sameFibre (univ.map e) z x := by
    rw [← hz]
    constructor
    · intro h j hj
      obtain ⟨i, rfl⟩ := (hcover j).mp hj
      exact congrFun h i
    · intro h
      exact funext fun i => h (g i) ((hcover (g i)).mpr ⟨i, rfl⟩)
  rw [mem_bank, mem_parityBank, hf]
  tauto

/-- Transverse and free incidences account for every edge at each vertex of a cubic bank. -/
theorem sum_transverseEdgeCount_add_freeEdges (S : Finset (Q 9))
    (hreg : ∀ x ∈ S, (directions S x).card = 3)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j) (b : Bool) (p : Q 4) :
    (∑ i : Fin 4, transverseEdgeCount S g b p i) +
      (freeEdges S (bank S g b p) (univ.map e)).card = 3 * (bank S g b p).card := by
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
  simpa only [transverseDegree, transverseEdgeCount_eq_card_filter,
    bank_eq_parityBank S g e hcover b p hz] using
      transverseDegree_add_freeEdges S hreg e g hcover z b

/-- The two parity banks in a cubic fibre share the same free edges. The profile at the chosen
parity therefore balances the two bank sizes against incoming and outgoing transverse edges. -/
theorem cubic_bank_incidence_balance (S : Finset (Q 9))
    (hreg : ∀ x ∈ S, (directions S x).card = 3)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j) (b : Bool) (p : Q 4) :
    (∑ i : Fin 4, transverseEdgeCount S g b p i) + 3 * (bank S g (!b) p).card =
      (∑ i : Fin 4, transverseEdgeCount S g b (flip p i) i) + 3 * (bank S g b p).card := by
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
  have hfree : (freeEdges S (bank S g b p) (univ.map e)).card =
      (freeEdges S (bank S g (!b) p) (univ.map e)).card := by
    rw [bank_eq_parityBank S g e hcover b p hz, bank_eq_parityBank S g e hcover (!b) p hz]
    exact freeEdges_card_flip S S (univ.map e) z b
  have hchosen := sum_transverseEdgeCount_add_freeEdges S hreg g e hcover b p
  have hopposite := sum_transverseEdgeCount_add_freeEdges S hreg g e hcover (!b) p
  rw [← hfree] at hopposite
  have hincoming :
      (∑ i : Fin 4, transverseEdgeCount S g b (flip p i) i) =
        ∑ i : Fin 4, transverseEdgeCount S g (!b) p i := by
    apply sum_congr rfl
    intro i _
    simpa only [BalancedCriticalSpectrum.flip_flip] using transverseEdgeCount_reverse S g b (flip p i) i
  rw [hincoming]
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TransverseEdgeProfile
