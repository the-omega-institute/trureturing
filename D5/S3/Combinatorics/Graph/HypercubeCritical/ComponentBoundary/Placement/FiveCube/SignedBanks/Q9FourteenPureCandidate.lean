/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureCandidate
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The normalized cube pair satisfies the exact incidence premises and fibre capacity. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureExterior
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9EmptyChosenFibres
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AnyTransverseStar
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9SignedContactCells

/-! The normalized cubic pair supplies the signed incidence rows and unsigned vertex counts. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCandidate

open Finset
open scoped Classical
open BalancedCriticalSpectrum (Q IsBalanced)
open BalancedCubeComponentBoundary (regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9ChosenBankTransport (transverse chosenSupport)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9GeometricNumericalBridge (pureMasks)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9OneEmptyColourProfile (Admissible ofComponents)
open Q9FourteenPureIncidenceRows (Exterior support exterior_of_geometry)
open private freeAxis freeAxis_cover from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AnyTransverseStar
open private balanced_union from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram
open private union_cubic from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9SignedContactCells
open private fibre_capacity from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9EmptyChosenFibres
open private mem_pureMasks component from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9GeometricNumericalData
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter

structure Candidate (R B : Finset (Q 9)) : Prop where
  regularR : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3
  regularB : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3
  balancedR : IsBalanced R
  balancedB : IsBalanced B
  largeR : 66 ≤ R.card
  largeB : 66 ≤ B.card
  total : R.card + B.card = 258
  sep : ∀ x ∈ R, ∀ y ∈ B, 2 ≤ hammingDist x y
  inside : ∀ T ∈ minimumDisplacements R B false 2, ¬ T ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 9))
  missing : ∀ i : Fin 4,
    ({0, transverse i} : Finset (Fin 9)) ∉ minimumDisplacements R B false 2 ∧
    ({1, transverse i} : Finset (Fin 9)) ∉ minimumDisplacements R B false 2

variable {R B : Finset (Q 9)}

theorem Candidate.swap (h : Candidate R B) : Candidate B R := by
  have hm := minimumDisplacements_swap_two B R false
  exact ⟨h.regularB, h.regularR, h.balancedB, h.balancedR, h.largeB, h.largeR,
    (Nat.add_comm _ _).trans h.total, fun x hx y hy => (hammingDist_comm y x) ▸ h.sep y hy x hx,
    hm ▸ h.inside, hm ▸ h.missing⟩

theorem Candidate.disjoint (h : Candidate R B) : Disjoint R B :=
  disjoint_left.mpr fun x hx hy => by simpa using h.sep x hx x hy

private theorem Candidate.noAdj (h : Candidate R B) :
    ∀ x ∈ R, ∀ y ∈ B, ¬ (hypercube 9).Adj x y := by
  intro x hx y hy ha
  change hammingDist x y = 1 at ha
  have := h.sep x hx y hy
  omega

private theorem Candidate.unionBalanced (h : Candidate R B) : IsBalanced (R ∪ B) :=
  balanced_union h.disjoint h.noAdj h.balancedR h.balancedB

private theorem Candidate.unionCubic (h : Candidate R B) :
    ((hypercube 9).induce ((R ∪ B : Finset (Q 9)) : Set (Q 9))).IsRegularOfDegree 3 :=
  union_cubic h.noAdj h.regularR h.regularB

open Classical in
theorem Candidate.fibreCapacity (h : Candidate R B) (p : Mask) :
    (((R ∪ B).filter fun x => x ∘ transverse = cubeMask p).card ≤ 17) := by
  have hc := fibre_capacity (R ∪ B) false freeAxis transverse freeAxis_cover h.unionBalanced
    (fun x hx => (regular_directions _ h.unionCubic hx).le) (cubeMask p)
  have he : (R ∪ B).filter (fun x => x ∘ transverse = cubeMask p) =
      bank (R ∪ B) transverse false (cubeMask p) ∪ bank (R ∪ B) transverse true (cubeMask p) := by
    ext x
    simp only [mem_filter, mem_union, mem_bank]
    cases Q9IsotropicHuang.parity x <;> simp <;> tauto
  exact he ▸ (card_union_le _ _).trans hc

private theorem support_nonempty (S : Finset (Q 9)) (p : Mask) :
    cubeMask p ∈ chosenSupport S false ↔ (bank S transverse false (cubeMask p)).Nonempty := by
  classical
  simp [chosenSupport]

open Classical in
/-- Full chosen supports determine the pure and empty masks used in the incidence system. -/
theorem Candidate.profile (h : Candidate R B) {P : Bool → Finset Mask} {E : Finset Mask}
    (hPure : ∀ c p, p ∈ P c ↔
      p ∈ support P E c ∧ p ∉ support P E (!c))
    (hEmpty : ∀ p, p ∈ E ↔ p ∉ support P E false ∧ p ∉ support P E true)
    (hR : chosenSupport R false = (support P E false).map cubeMask.toEmbedding)
    (hB : chosenSupport B false = (support P E true).map cubeMask.toEmbedding) :
    Admissible (ofComponents R B false freeAxis transverse) P E ∧
      Exterior (ofComponents R B false freeAxis transverse) P E := by
  have hfree : (univ.map freeAxis : Finset (Fin 9)) = {0, 1, 2, 3, 4} := by decide
  have hinside : ∀ T ∈ minimumDisplacements R B false 2, ¬ T ⊆ univ.map freeAxis := by
    rw [hfree]
    exact h.inside
  have hmiss : ∀ i ∉ univ.map freeAxis,
      ({i, 0} : Finset (Fin 9)) ∉ minimumDisplacements R B false 2 ∧
      ({i, 1} : Finset (Fin 9)) ∉ minimumDisplacements R B false 2 := by
    intro i hi
    obtain ⟨k, rfl⟩ := (freeAxis_cover i).mp hi
    simpa only [pair_comm] using h.missing k
  have hr (p : Mask) : (bank R transverse false (cubeMask p)).Nonempty ↔ p ∈ support P E false := by
    rw [← support_nonempty, hR, mem_map_equiv, cubeMask.symm_apply_apply]
  have hb (p : Mask) : (bank B transverse false (cubeMask p)).Nonempty ↔ p ∈ support P E true := by
    rw [← support_nonempty, hB, mem_map_equiv, cubeMask.symm_apply_apply]
  have hP : pureMasks R B false transverse = P := by
    funext c
    ext p
    rw [mem_pureMasks, hPure]
    cases c <;> simp only [component, Bool.false_eq_true, ite_false, ite_true, Bool.not_false,
      Bool.not_true, ← not_nonempty_iff_eq_empty, hr, hb]
  have hE (p : Mask) (hp : p ∈ E) : bank (R ∪ B) transverse false (cubeMask p) = ∅ := by
    obtain ⟨h₀, h₁⟩ := (hEmpty p).mp hp
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨x, hx⟩
    obtain ⟨hmem, hparity, hproj⟩ := mem_bank.mp hx
    exact (mem_union.mp hmem).elim
      (fun hx => h₀ ((hr p).mp ⟨x, mem_bank.mpr ⟨hx, hparity, hproj⟩⟩))
      (fun hx => h₁ ((hb p).mp ⟨x, mem_bank.mpr ⟨hx, hparity, hproj⟩⟩))
  have hM : ∀ p ∈ Q9EmptyBankFlow.mixed
      (pureMasks R B false transverse false ∪ pureMasks R B false transverse true) E,
      (bank R transverse false (cubeMask p)).Nonempty ∧
        (bank B transverse false (cubeMask p)).Nonempty := by
    intro p hp
    simp only [hP, Q9EmptyBankFlow.mixed, mem_sdiff, mem_univ, true_and, mem_union,
      hPure, hEmpty, Bool.not_false, Bool.not_true] at hp
    rw [hr, hb]
    tauto
  have hsize : (R ∪ B).card = 258 := (card_union_of_disjoint h.disjoint).trans h.total
  have hprofile := Q9OneEmptyColourProfile.of_geometry false freeAxis transverse freeAxis_cover
    h.sep hinside h.balancedR h.balancedB h.regularR h.regularB
    (card_pos.mp (by have := h.largeR; omega)) (card_pos.mp (by have := h.largeB; omega))
    h.unionBalanced h.unionCubic hsize (j := 0) (k := 1)
    (by rw [hfree]; decide) (by rw [hfree]; decide) (by decide) hmiss E hE hM
  exact ⟨hP ▸ hprofile, exterior_of_geometry false freeAxis h.regularR h.regularB
    h.balancedR h.balancedB hR hB⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCandidate
