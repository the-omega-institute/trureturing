/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9AnyTransverseStar
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pointwise leaf synchronization and directional edge counts exclude a closed transverse star. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9GeometricNumericalData
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

/-! The full transverse star cannot be one parity's support in a large balanced cubic. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9AnyTransverseStar

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q IsBalanced IsSwitching switchingVector
  directionEdges direction_edge_count)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (directions mem_directions regular_directions flip_injective)
open Q9IsotropicHuang (parity)
open Q9ChosenBankTransport
open Q9TransverseEdgeProfile
open private lift_transverse lift_of_project flip_lift_free flip_lift_transverse
  transportSign_sq from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
open private sum_bank_eq_three_direction from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9GeometricNumericalData

private def leaf (center : Q 4) (i : Fin 4) : Q 4 := flip center i

/-- The center and its four transverse neighbours. -/
def fullStar (center : Q 4) : Finset (Q 4) := insert center (univ.image (leaf center))

private def starDirections (center p : Q 4) : Finset (Fin 4) :=
  univ.filter (fun i => flip p i ∈ fullStar center)

private theorem starDirections_eq (center p : Q 4) :
    incoming (fullStar center) p = starDirections center p := by
  ext i
  simp [starDirections]

private theorem star_eq_insert (center : Q 4) :
    fullStar center = insert center (univ.image (leaf center)) := rfl

private theorem starDirections_exterior :
    ∀ center p : Q 4, p ∉ fullStar center → (starDirections center p).card ≤ 2 := by decide

private theorem leaf_geometry :
    ∀ (center : Q 4) (i : Fin 4), leaf center i ≠ center ∧
      (∀ j : Fin 4, flip (leaf center i) j ∈ fullStar center ↔ j = i) := by decide

private theorem square_geometry :
    ∀ (center : Q 4) (i j : Fin 4), i ≠ j →
      let p := flip (leaf center i) j
      p ∉ fullStar center ∧ starDirections center p = {i, j} ∧
        flip p i = leaf center j ∧ flip p j = leaf center i := by decide

private def freeAxis : Fin 5 ↪ Fin 9 :=
  ⟨fun i => i.castAdd 4, fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) h)⟩

private theorem freeAxis_cover :
    ∀ j, j ∉ (univ.map freeAxis : Finset (Fin 9)) ↔ ∃ i, transverse i = j := by
  decide

private theorem freeAxis_ne_transverse (i : Fin 5) (j : Fin 4) :
    freeAxis i ≠ transverse j := by
  intro h
  have hval := congrArg Fin.val h
  change i.val = 5 + j.val at hval
  omega

open scoped Classical

private def wordBank (C : Finset (Q 9)) (b : Bool) (p : Q 4) : Finset (Q 5) :=
  univ.filter (fun u => lift u p ∈ C ∧ parity (lift u p) = b)

@[simp] private theorem mem_wordBank {C : Finset (Q 9)} {b : Bool} {p : Q 4} {u : Q 5} :
    u ∈ wordBank C b p ↔ lift u p ∈ C ∧ parity (lift u p) = b := by
  simp [wordBank]

private theorem lift_free_projection (u : Q 5) (p : Q 4) :
    lift u p ∘ freeAxis = u :=
  funext (Fin.append_left u p)

private theorem bank_eq_map (C : Finset (Q 9)) (b : Bool) (p : Q 4) :
    bank C transverse b p = (wordBank C b p).map
      ⟨fun u => lift u p, fun u v h =>
        (lift_free_projection u p).symm.trans
          ((congrArg (fun x : Q 9 => x ∘ freeAxis) h).trans (lift_free_projection v p))⟩ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxC, hxb, hxp⟩ := mem_bank.mp hx
    have he : lift (x ∘ freeAxis) p = x := by
      rw [← hxp]
      exact lift_of_project x
    refine mem_map.mpr ⟨x ∘ freeAxis, mem_wordBank.mpr ?_, he⟩
    rw [he]
    exact ⟨hxC, hxb⟩
  · intro hx
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    exact mem_bank.mpr ⟨(mem_wordBank.mp hu).1, (mem_wordBank.mp hu).2, lift_transverse u p⟩

private theorem bank_card (C : Finset (Q 9)) (b : Bool) (p : Q 4) :
    (bank C transverse b p).card = (wordBank C b p).card := by
  rw [bank_eq_map, card_map]

private theorem center_half_card (center : Q 4) (b : Bool) :
    (wordBank (univ : Finset (Q 9)) b center).card = 16 := by
  rw [← bank_card, bank_eq_parityBank _ transverse freeAxis freeAxis_cover b center
    (lift_transverse (fun _ => false) center)]
  simpa only [Q9FibreTransverseDegree.parityBank] using
    five_axis_parity_fibre_card freeAxis (lift (fun _ => false) center) b

private theorem wordBank_iff_vector {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hs : IsSwitching C σ) (b : Bool) (p : Q 4) (u : Q 5) :
    u ∈ wordBank C b p ↔ bankVector C σ b p u ≠ 0 := by
  rw [mem_wordBank]
  constructor
  · rintro ⟨hu, hb⟩
    rcases hs.1 _ hu with h | h <;> simp [bankVector, switchingVector, hu, hb, h]
  · intro h
    by_contra hn
    by_cases hb : parity (lift u p) = b
    · have hu : lift u p ∉ C := fun hu => hn ⟨hu, hb⟩
      exact h (by simp [bankVector, switchingVector, hu, hb])
    · exact h (by simp [bankVector, hb])

private theorem leaf_banks_equal {C : Finset (Q 9)} {b : Bool} {center : Q 4}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hS : chosenSupport C b = (fullStar center)) (i j : Fin 4) :
    wordBank C b (leaf center i) = wordBank C b (leaf center j) := by
  classical
  by_cases hij : i = j
  · subst j
    rfl
  obtain ⟨σ, hs⟩ := hb
  let p := flip (leaf center i) j
  obtain ⟨hp, hpair, hi, hj⟩ := square_geometry center i j hij
  have hpe : p ∉ chosenSupport C b := by rwa [hS]
  have hpdir : incoming (chosenSupport C b) p = {i, j} := by
    rw [hS, starDirections_eq]
    exact hpair
  ext u
  have ht := bankVector_transport hr hs hpe hij hpdir u
  change flip p i = leaf center j at hi
  change flip p j = leaf center i at hj
  rw [hi, hj] at ht
  have hsign : transportSign p i j ≠ 0 := by
    intro h
    have hsq := transportSign_sq p i j
    rw [h, zero_pow (by decide)] at hsq
    exact zero_ne_one hsq
  rw [wordBank_iff_vector hs, wordBank_iff_vector hs, ht]
  simp [hsign]

private abbrev freeNeighbours (C : Finset (Q 9)) (u : Q 5) (p : Q 4) :=
  directions (univ.filter (fun v => lift v p ∈ C)) u

private abbrev transverseNeighbours (C : Finset (Q 9)) (u : Q 5) (p : Q 4) :=
  directions (univ.filter (fun q => lift u q ∈ C)) p

@[simp] private theorem mem_freeNeighbours {C : Finset (Q 9)} {u : Q 5} {p : Q 4}
    {i : Fin 5} : i ∈ freeNeighbours C u p ↔ lift (flip u i) p ∈ C := by simp

@[simp] private theorem mem_transverseNeighbours {C : Finset (Q 9)} {u : Q 5} {p : Q 4}
    {i : Fin 4} : i ∈ transverseNeighbours C u p ↔ lift u (flip p i) ∈ C := by simp

private theorem degree_split (C : Finset (Q 9)) (u : Q 5) (p : Q 4) :
    (directions C (lift u p)).card =
      (freeNeighbours C u p).card + (transverseNeighbours C u p).card := by
  classical
  let F := freeNeighbours C u p
  let T := transverseNeighbours C u p
  have hd : Disjoint (F.map freeAxis) (T.map transverse) := by
    refine disjoint_left.mpr ?_
    intro k hk hl
    obtain ⟨i, _, rfl⟩ := mem_map.mp hk
    obtain ⟨j, _, hj⟩ := mem_map.mp hl
    exact freeAxis_ne_transverse i j hj.symm
  have he : directions C (lift u p) = F.map freeAxis ∪ T.map transverse := by
    ext k
    refine Fin.addCases (m := 5) (n := 4) (motive := fun k => _ ↔ _) ?_ ?_ k
    · intro i
      change freeAxis i ∈ _ ↔ freeAxis i ∈ _
      have hn : freeAxis i ∉ T.map transverse := by
        intro h
        obtain ⟨j, _, hj⟩ := mem_map.mp h
        exact freeAxis_ne_transverse i j hj.symm
      simp [F, hn, show flip (lift u p) (freeAxis i) = _ from flip_lift_free u p i]
    · intro i
      change transverse i ∈ _ ↔ transverse i ∈ _
      have hn : transverse i ∉ F.map freeAxis := by
        intro h
        obtain ⟨j, _, hj⟩ := mem_map.mp h
        exact freeAxis_ne_transverse j i hj
      simp [T, hn, flip_lift_transverse]
  rw [he, card_union_of_disjoint hd, card_map, card_map]

private theorem transverse_total_at_bank (C : Finset (Q 9)) (b : Bool) (p : Q 4) :
    (∑ i : Fin 4, transverseEdgeCount C transverse b p i) =
      ∑ u ∈ wordBank C b p, (transverseNeighbours C u p).card := by
  let indicator := fun (i : Fin 4) (u : Q 5) =>
    if lift u (flip p i) ∈ C then (1 : ℕ) else 0
  calc
    _ = ∑ i : Fin 4, ∑ u ∈ wordBank C b p, indicator i u := by
      apply sum_congr rfl
      intro i _
      rw [transverseEdgeCount_eq_card_filter, bank_eq_map, filter_map, card_map]
      simp only [indicator, Function.comp_apply, Function.Embedding.coeFn_mk, flip_lift_transverse,
        sum_filter, card_eq_sum_ones]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      simp only [indicator, directions, sum_filter, card_eq_sum_ones, mem_filter, mem_univ, true_and]

private theorem free_incidence_bound (A B : Finset (Q 5))
    (h : ∀ u ∈ A, 2 ≤ (directions B u).card) : 2 * A.card ≤ 5 * B.card := by
  calc
    _ = ∑ _u ∈ A, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ u ∈ A, (directions B u).card := sum_le_sum h
    _ = ∑ v ∈ B, (directions A v).card := by
      simp only [directions, card_eq_sum_ones, sum_filter]
      rw [sum_comm, sum_comm (s := B)]
      apply sum_congr rfl
      intro i _
      simp only [← sum_filter, ← card_eq_sum_ones]
      refine card_bij (fun u _ => flip u i) ?_ ?_ ?_
      · intro u hu
        obtain ⟨huA, huB⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨huB, by simpa only [BalancedCriticalSpectrum.flip_flip] using huA⟩
      · intro u _ v _ huv
        simpa only [BalancedCriticalSpectrum.flip_flip] using congrArg (fun w => flip w i) huv
      · intro v hv
        obtain ⟨hvB, hvA⟩ := mem_filter.mp hv
        exact ⟨flip v i, mem_filter.mpr ⟨hvA, by simpa only [BalancedCriticalSpectrum.flip_flip] using hvB⟩, BalancedCriticalSpectrum.flip_flip v i⟩
    _ ≤ ∑ _v ∈ B, (5 : ℕ) := by
      apply sum_le_sum
      intro v _
      simpa using card_le_card (subset_univ (directions A v))
    _ = _ := by simp [Nat.mul_comm]

/-- In the standard `Q 5 × Q 4` split, neither parity of a balanced induced cubic
with at least 66 vertices can have the full transverse star as its support. -/
theorem no_chosenSupport_fullStar {C : Finset (Q 9)} {b : Bool} (center : Q 4)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hlarge : 66 ≤ C.card) :
    chosenSupport C b ≠ (fullStar center) := by
  intro hS
  let A := wordBank C b center
  let B := wordBank C b (leaf center 0)
  let H := wordBank (univ : Finset (Q 9)) b center
  let d := directionEdges C 0
  have hdir (i : Fin 9) : directionEdges C i = d := by
    have hi := direction_edge_count (d := 3) C hr hb i
    have h0 := direction_edge_count (d := 3) C hr hb 0
    dsimp [d]
    omega
  have hd : 11 ≤ d := by
    have h0 := direction_edge_count (d := 3) C hr hb 0
    dsimp [d]
    omega
  have hleafB (i : Fin 4) : wordBank C b (leaf center i) = B :=
    leaf_banks_equal hr hb hS i 0
  have hAhalf : A ⊆ H := fun u hu =>
    mem_wordBank.mpr ⟨mem_univ _, (mem_wordBank.mp hu).2⟩
  have hH : H.card = 16 := center_half_card center b
  have hdegree (u : Q 5) (p : Q 4) (hu : lift u p ∈ C) :
      (freeNeighbours C u p).card + (transverseNeighbours C u p).card = 3 :=
    (degree_split C u p).symm.trans (regular_directions C hr hu)
  have hchosen (u : Q 5) (p : Q 4) (hu : lift u p ∈ C) (hpar : parity (lift u p) = b) :
      p ∈ (fullStar center) := by
    rw [← hS]
    exact mem_chosenSupport_iff.mpr ⟨u, hu, hpar⟩
  -- An opposite vertex outside the star has no free neighbours and at most two transverse ones.
  have hOutside (u : Q 5) (p : Q 4) (hp : p ∉ (fullStar center))
      (hpar : parity (lift u p) = !b) : lift u p ∉ C := by
    intro hu
    have hF : freeNeighbours C u p = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hp (hchosen _ _ (mem_freeNeighbours.mp hi) (by
        rw [← flip_lift_free, parity_flip, hpar, Bool.not_not]))
    have hT : transverseNeighbours C u p ⊆ starDirections center p := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, hchosen _ _ (mem_transverseNeighbours.mp hi) (by
        rw [← flip_lift_transverse, parity_flip, hpar, Bool.not_not])⟩
    have ht := (card_le_card hT).trans (starDirections_exterior center p hp)
    have hdeg := hdegree u p hu
    rw [hF, card_empty] at hdeg
    omega
  -- A word in the common leaf bank would give an opposite center all four transverse neighbours.
  have hCenterB (u : Q 5) (hu : u ∈ B) : lift u center ∉ C := by
    intro hc
    have hT : transverseNeighbours C u center = univ := by
      refine eq_univ_of_forall ?_
      intro i
      have hi : u ∈ wordBank C b (leaf center i) := by rwa [hleafB i]
      exact mem_transverseNeighbours.mpr (mem_wordBank.mp hi).1
    have hdeg := hdegree u center hc
    rw [hT, card_univ, Fintype.card_fin] at hdeg
    omega
  -- Every transverse edge is counted at the chosen center endpoint.
  have hEdge (i : Fin 4) : transverseEdgeCount C transverse b center i = d := by
    rw [← hdir (transverse i), ← sum_transverseEdgeCount_eq_directionEdges C transverse b i]
    symm
    apply sum_eq_single center
    · intro p _ hp
      rw [transverseEdgeCount_eq_card_filter, bank_eq_map, filter_map, card_map]
      apply card_filter_eq_zero_iff.mpr
      intro u hu hflip
      obtain ⟨huC, hub⟩ := mem_wordBank.mp hu
      have hpStar := hchosen u p huC hub
      rw [star_eq_insert, mem_insert] at hpStar
      rcases hpStar with heq | hpLeaf
      · exact hp heq
      obtain ⟨j, _, rfl⟩ := mem_image.mp hpLeaf
      have huB : u ∈ B := (hleafB j) ▸ hu
      change flip (lift u (leaf center j)) (transverse i) ∈ C at hflip
      rw [flip_lift_transverse] at hflip
      by_cases hij : i = j
      · subst j
        exact hCenterB u huB (by simpa only [leaf, BalancedCriticalSpectrum.flip_flip] using hflip)
      · have hout : flip (leaf center j) i ∉ (fullStar center) :=
          fun h => hij ((leaf_geometry center j).2 i |>.mp h)
        exact hOutside u _ hout (by rw [← flip_lift_transverse, parity_flip, hub]) hflip
    · simp
  have hTotal : 4 * d = ∑ u ∈ A, (transverseNeighbours C u center).card := by
    rw [← transverse_total_at_bank C b center]
    simp [hEdge]
  have hUpper : 4 * d ≤ 3 * A.card := by
    rw [hTotal, show 3 * A.card = ∑ _u ∈ A, (3 : ℕ) by simp [Nat.mul_comm]]
    apply sum_le_sum
    intro u hu
    have hdeg := hdegree u center (mem_wordBank.mp hu).1
    omega
  have hA15 : 15 ≤ A.card := by omega
  -- Even away from B, an opposite center sees at least four occupied free neighbours.
  have hCenter (u : Q 5) (hpar : parity (lift u center) = !b) :
      lift u center ∉ C := by
    intro hu
    let missing := (univ : Finset (Fin 5)).filter fun i => lift (flip u i) center ∉ C
    have hmiss : missing.card ≤ 1 := by
      have hsub : missing.image (flip u) ⊆ H \ A := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
        refine mem_sdiff.mpr ⟨mem_wordBank.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [← flip_lift_free, parity_flip, hpar, Bool.not_not]
        · exact fun hv => (mem_filter.mp hi).2 (mem_wordBank.mp hv).1
      have hc := card_le_card hsub
      rw [card_image_of_injective _ (flip_injective u), card_sdiff_of_subset hAhalf, hH] at hc
      omega
    have hcap : (freeNeighbours C u center).card + missing.card = 5 := by
      simpa only [freeNeighbours, directions, mem_filter, mem_univ, true_and, card_univ,
        Fintype.card_fin] using
          (card_filter_add_card_filter_not (s := (univ : Finset (Fin 5)))
            (fun i => lift (flip u i) center ∈ C))
    have hdeg := hdegree u center hu
    omega
  have hCenterDegree (u : Q 5) (hu : u ∈ A) : (transverseNeighbours C u center).card = 3 := by
    obtain ⟨huC, hub⟩ := mem_wordBank.mp hu
    have hF : freeNeighbours C u center = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hCenter _ (by rw [← flip_lift_free, parity_flip, hub]) (mem_freeNeighbours.mp hi)
    have hdeg := hdegree u center huC
    rwa [hF, card_empty, zero_add] at hdeg
  have hATotal : 4 * d = 3 * A.card := by
    calc
      4 * d = ∑ u ∈ A, (transverseNeighbours C u center).card := hTotal
      _ = ∑ _u ∈ A, (3 : ℕ) := sum_congr rfl hCenterDegree
      _ = 3 * A.card := by simp [Nat.mul_comm]
  have hBankSum : A.card + 4 * B.card = 3 * d := by
    have hsum := sum_bank_eq_three_direction C transverse b hb hr
    rw [Equiv.sum_comp Q9MonochromaticProfiles.cubeMask (fun p => (bank C transverse b p).card)]
      at hsum
    have hrestrict : (∑ p : Q 4, (bank C transverse b p).card) =
        ∑ p ∈ (fullStar center), (bank C transverse b p).card := by
      symm
      apply sum_subset (subset_univ _)
      intro p _ hp
      rw [bank_card]
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨huC, hub⟩ := mem_wordBank.mp hu
      exact hp (hchosen u p huC hub)
    rw [hrestrict, star_eq_insert, sum_insert] at hsum
    · rw [sum_image] at hsum
      · simpa [bank_card, hleafB, ← show A = wordBank C b center from rfl, d, Nat.mul_comm]
          using hsum
      · exact (flip_injective center).injOn
    · exact fun h => by
        obtain ⟨i, _, hi⟩ := mem_image.mp h
        exact (leaf_geometry center i).1 hi
  have hAtLeastTwo (u : Q 5) (hu : u ∈ A) : 2 ≤ (directions B u).card := by
    obtain ⟨huC, hub⟩ := mem_wordBank.mp hu
    have hN : (transverseNeighbours C u center).Nonempty :=
      card_pos.mp (by rw [hCenterDegree u hu]; decide)
    obtain ⟨i, hi⟩ := hN
    have huLeaf := mem_transverseNeighbours.mp hi
    have huOpp : parity (lift u (leaf center i)) = !b := by
      rw [leaf, ← flip_lift_transverse, parity_flip, hub]
    have hT : transverseNeighbours C u (leaf center i) = {i} := by
      ext j
      simp only [mem_transverseNeighbours, mem_singleton]
      constructor
      · intro h
        exact (leaf_geometry center i).2 j |>.mp
          (hchosen _ _ h (by rw [← flip_lift_transverse, parity_flip, huOpp, Bool.not_not]))
      · rintro rfl
        simpa only [leaf, BalancedCriticalSpectrum.flip_flip] using huC
    have hF : freeNeighbours C u (leaf center i) = directions B u := by
      ext j
      rw [mem_freeNeighbours, mem_directions, ← hleafB i, mem_wordBank]
      apply (and_iff_left_iff_imp.mpr ?_).symm
      intro _
      rw [← flip_lift_free, parity_flip, huOpp, Bool.not_not]
    have hdeg := hdegree u (leaf center i) huLeaf
    rw [hF, hT, card_singleton] at hdeg
    omega
  have hIncidence := free_incidence_bound A B hAtLeastTwo
  omega

#print axioms no_chosenSupport_fullStar

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9AnyTransverseStar
