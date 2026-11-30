import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9EightCircuitComplement
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FiveAxisSignedRows
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9RootStabilizer

/-! Anchor the complementary eight-cycle by a block-preserving cube isometry. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9CycleAnchorNormalization

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (chosenSupport transverse)
open Q9EightCircuitComplement (bankAction complementBanks)
open Q9FiveAxisSignedNormalization (exists_normalized_signing)
open Q9FiveAxisSignedRows (Signing)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9IsotropicHuang (flipSign parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9RootStabilizer (normalize_regular)
open Q9TightDistanceTwoNormalized (normalize_minimumDisplacements parity_normalize)
open Q9TransverseEdgeProfile (bank mem_bank)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
  (normalize origin)

set_option linter.style.longLine false
open private complementMasks map_bankAction from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9EightCircuitComplement
open private actionAt axesAt translateMask from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits
open private permute relabel from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private axisAction axisAction_free axisAction_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9PureStarExclusion
open private normalize_center from
  D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
open private parity_normalize_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoNormalized
open private normalize_hammingDist from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactNormalized
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
open private alternatingCharacter alternatingCharacter_sq cast_rupFlipSign from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FiveAxisSignedNormalization
open private flipSign_cast from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang
set_option linter.style.longLine true

/-- The canonical complementary cycle of bank masks `0, 1, 2, 5, 10, 13, 14, 15`. -/
def cycleBanks : Finset (Q 4) := (complementMasks 5).map cubeMask.toEmbedding

theorem complementBanks_five_map (a : Fin 384) :
    complementBanks 5 a = cycleBanks.map (bankAction a).toEmbedding :=
  (map_bankAction _ a).symm

private def stabilizerAt (p : Mask) : Fin 384 :=
  ![0, 33, 241, 0, 0, 261, 0, 0, 0, 0, 266, 0, 0, 254, 46, 15] p

private theorem stabilizerAt_spec :
    ∀ p ∈ complementMasks 5,
      actionAt (stabilizerAt p) p = 0 ∧
        (complementMasks 5).map (actionAt (stabilizerAt p)).toEmbedding = complementMasks 5 := by
  decide +kernel

/-- The stabilizer of the canonical cycle sends each of its banks to zero. -/
theorem cycle_stabilizer_to_zero {p : Q 4} (hp : p ∈ cycleBanks) :
    ∃ a : Fin 384, bankAction a p = cubeMask 0 ∧
      cycleBanks.map (bankAction a).toEmbedding = cycleBanks := by
  obtain ⟨r, rfl⟩ := cubeMask.surjective p
  have hr : r ∈ complementMasks 5 := by
    simpa only [cycleBanks, mem_map_equiv, Equiv.symm_apply_apply] using hp
  obtain ⟨hzero, hcycle⟩ := stabilizerAt_spec r hr
  refine ⟨stabilizerAt r, ?_, ?_⟩
  · simp only [bankAction, Equiv.trans_apply, Equiv.symm_apply_apply, hzero]
  · rw [cycleBanks, map_bankAction, hcycle]

private theorem cubeMask_translate (z p : Mask) (i : Fin 4) :
    cubeMask (translateMask z p) i = (cubeMask p i != cubeMask z i) := by
  change ((z.val ^^^ p.val) % (2 ^ 4)).testBit i.val =
    (p.val.testBit i.val != z.val.testBit i.val)
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor]
  simp [i.isLt, Bool.xor_comm]

private theorem bankAction_apply (a : Fin 384) (p : Q 4) (i : Fin 4) :
    bankAction a p i = (p ((axesAt a).symm i) != cubeMask (Fin.ofNat 16 a.val) i) := by
  simp only [bankAction, actionAt, Equiv.trans_apply, cubeMask_translate, relabel,
    Equiv.apply_symm_apply]
  rfl

private theorem bankAction_bne (a : Fin 384) (p q : Q 4) (i : Fin 4) :
    (bankAction a p i != bankAction a q i) = (p ((axesAt a).symm i) != q ((axesAt a).symm i)) := by
  simp only [bankAction_apply]
  cases p ((axesAt a).symm i) <;> cases q ((axesAt a).symm i) <;>
    cases cubeMask (Fin.ofNat 16 a.val) i <;> rfl

/-- Undo the given cube image, then use the cycle stabilizer to choose the origin.
The resulting translation is determined by the old anchor bank. -/
theorem exists_anchored_bank_action (a : Fin 384) {p : Q 4}
    (hp : p ∈ cycleBanks.map (bankAction a).toEmbedding) :
    ∃ (π : Equiv.Perm (Fin 4)) (e : Q 4 ≃ Q 4),
      (∀ q i, e q i = (q (π i) != p (π i))) ∧
      (cycleBanks.map (bankAction a).toEmbedding).map e.toEmbedding = cycleBanks := by
  let A := bankAction a
  obtain ⟨c, hc, hcycle⟩ := cycle_stabilizer_to_zero (mem_map_equiv.mp hp)
  refine ⟨(axesAt c).symm.trans (axesAt a), A.symm.trans (bankAction c), ?_, ?_⟩
  · intro q i
    change bankAction c (A.symm q) i =
      (q (axesAt a ((axesAt c).symm i)) != p (axesAt a ((axesAt c).symm i)))
    have hzero : bankAction c (A.symm p) i = false := by
      rw [hc]
      exact Nat.zero_testBit _
    rw [← Bool.bne_false (bankAction c (A.symm q) i), ← hzero, bankAction_bne]
    have h := bankAction_bne a (A.symm q) (A.symm p) (axesAt a ((axesAt c).symm i))
    rw [Equiv.symm_apply_apply] at h
    simpa only [show bankAction a = A from rfl, Equiv.apply_symm_apply] using h.symm
  · have hinv : (cycleBanks.map A.toEmbedding).map A.symm.toEmbedding = cycleBanks := by
      ext q
      simp only [mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
    rw [show (A.symm.trans (bankAction c)).toEmbedding =
      A.symm.toEmbedding.trans (bankAction c).toEmbedding from rfl, ← map_map, hinv, hcycle]

private theorem normalize_project (π : Equiv.Perm (Fin 4)) (o x : Q 9) (i : Fin 4) :
    normalize (axisAction π) o x (transverse i) =
      (x (transverse (π i)) != o (transverse (π i))) := by
  change (x (axisAction π (transverse i)) != o (axisAction π (transverse i))) = _
  rw [axisAction_transverse]

open Classical in
private theorem chosenSupport_normalize (π : Equiv.Perm (Fin 4)) (o : Q 9)
    (e : Q 4 ≃ Q 4) (he : ∀ q i, e q i = (q (π i) != o (transverse (π i))))
    (S : Finset (Q 9)) (b : Bool) :
    chosenSupport (S.map (normalize (axisAction π) o).toEmbedding) (b + parity o) =
      (chosenSupport S b).map e.toEmbedding := by
  let g := normalize (axisAction π) o
  have hproj (x : Q 9) : g x ∘ transverse = e (x ∘ transverse) := by
    funext i
    exact (normalize_project π o x i).trans (he (x ∘ transverse) i).symm
  have hmem (V : Finset (Q 9)) (t : Bool) (p : Q 4) :
      p ∈ chosenSupport V t ↔ ∃ x ∈ V, parity x = t ∧ x ∘ transverse = p := by
    simp only [chosenSupport, mem_filter, mem_univ, true_and, Finset.Nonempty,
      Q9TransverseEdgeProfile.mem_bank]
  ext p
  rw [mem_map_equiv, hmem, hmem]
  constructor
  · rintro ⟨y, hy, hpar, hbank⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    use x, hx
    exact ⟨(parity_normalize_eq (axisAction π) o x b).mp hpar,
      e.injective ((hproj x).symm.trans (hbank.trans (e.apply_symm_apply p).symm))⟩
  · rintro ⟨x, hx, hpar, hbank⟩
    refine ⟨g x, mem_map.mpr ⟨x, hx, rfl⟩, ?_, ?_⟩
    · rw [parity_normalize, hpar]
    · rw [hproj, hbank, Equiv.apply_symm_apply]

open Classical in
/-- The lifted action fixes the free axes, sends the chosen vertex to the
origin, and acts by the same bank permutation on every chosen support. -/
theorem exists_cycle_anchor_normalization (a : Fin 384) {o : Q 9}
    (ho : o ∘ transverse ∈ cycleBanks.map (bankAction a).toEmbedding) :
    ∃ (σ : Equiv.Perm (Fin 9)) (π : Equiv.Perm (Fin 4)) (e : Q 4 ≃ Q 4),
      (∀ i : Fin 5, σ (i.castAdd 4) = i.castAdd 4) ∧
      (∀ i : Fin 4, σ (transverse i) = transverse (π i)) ∧
      normalize σ o o = origin ∧
      (cycleBanks.map (bankAction a).toEmbedding).map e.toEmbedding = cycleBanks ∧
      ∀ (S : Finset (Q 9)) (b : Bool),
        chosenSupport (S.map (normalize σ o).toEmbedding) (b + parity o) =
          (chosenSupport S b).map e.toEmbedding := by
  obtain ⟨π, e, he, hcycle⟩ := exists_anchored_bank_action a ho
  exact ⟨axisAction π, π, e, axisAction_free π, axisAction_transverse π, normalize_center _ _,
    hcycle, chosenSupport_normalize π o e he⟩

#print axioms stabilizerAt_spec
#print axioms cycle_stabilizer_to_zero
#print axioms exists_anchored_bank_action
#print axioms exists_cycle_anchor_normalization

end Q9CycleAnchorNormalization
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
