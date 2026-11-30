import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SevenShellExclusion
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixShellReadout
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixPureComplement

/-! A marked endpoint of the six-bank orbit determines a single rank-one shell. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SixShellExclusion

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (shorten mem_shorten)
open Q9ChosenBankTransport (chosenSupport transverse)
open Q9EightCircuitComplement (bankAction orbitBanks)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9ModThreeRowCovariance (huangRow)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9SixShellCapacity (inSix)
open Q9SixShellReadout (normalized_six_capacity)
open Q9TransverseSelfDual (code mem_code)

set_option linter.style.longLine false
open private evenMask completeField completeField_of_fixed from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseEigenOrbits
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private mixed_origin_capacity from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SevenShellExclusion
open private orbit_base orbit_base_image from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SevenShellExclusion
open private axesAt actionAt from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits
open private bankAction_bne from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleAnchorNormalization
open private map_bankAction from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9EightCircuitComplement
open private cycle_word from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleExclusion
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
set_option linter.style.longLine true

local notation "𝔽₃" => ZMod 3

private def sixBanks : Finset Mask := {0, 1, 6, 7, 10, 11}

private def anchorAction (q : Mask) : Fin 384 :=
  ![0, 0, 2, 3, 34, 35, 0, 0, 50, 51, 0, 0, 0, 0, 0, 0] q

private theorem anchorAction_spec : ∀ q ∈ Q9TransverseEigenOrbits.representative 1,
    actionAt (anchorAction q) q = 0 ∧
      (Q9TransverseEigenOrbits.representative 1).map
          (actionAt (anchorAction q)).toEmbedding = sixBanks := by
  decide +kernel

private theorem anchored_six_action (a : Fin 384) {p : Q 4} (hp : p ∈ orbitBanks 1 a) :
    ∃ (π : Equiv.Perm (Fin 4)) (e : Q 4 ≃ Q 4),
      (∀ q i, e q i = (q (π i) != p (π i))) ∧
      (orbitBanks 1 a).map e.toEmbedding = sixBanks.map cubeMask.toEmbedding := by
  let A := bankAction a
  let r := cubeMask.symm (A.symm p)
  have hr : r ∈ Q9TransverseEigenOrbits.representative 1 := by
    rw [← orbit_base_image 1 a, mem_map_equiv] at hp
    have hbase : orbitBanks 1 0 =
        (Q9TransverseEigenOrbits.representative 1).map cubeMask.toEmbedding := by
      decide +kernel
    rw [hbase, mem_map_equiv] at hp
    exact hp
  let c := anchorAction r
  have hzero : bankAction c (A.symm p) = cubeMask 0 := by
    change cubeMask (actionAt (anchorAction r) r) = cubeMask 0
    rw [(anchorAction_spec r hr).1]
  refine ⟨(axesAt c).symm.trans (axesAt a), A.symm.trans (bankAction c), ?_, ?_⟩
  · intro q i
    change bankAction c (A.symm q) i =
      (q (axesAt a ((axesAt c).symm i)) != p (axesAt a ((axesAt c).symm i)))
    have hz : bankAction c (A.symm p) i = false := by
      rw [hzero]
      exact Nat.zero_testBit _
    rw [← Bool.bne_false (bankAction c (A.symm q) i), ← hz, bankAction_bne]
    have h := bankAction_bne a (A.symm q) (A.symm p) (axesAt a ((axesAt c).symm i))
    rw [Equiv.symm_apply_apply] at h
    simpa only [show bankAction a = A from rfl, Equiv.apply_symm_apply] using h.symm
  · rw [show (A.symm.trans (bankAction c)).toEmbedding =
        A.symm.toEmbedding.trans (bankAction c).toEmbedding from rfl,
      ← map_map, orbit_base 1 a]
    have hbase : orbitBanks 1 0 =
        (Q9TransverseEigenOrbits.representative 1).map cubeMask.toEmbedding := by
      decide +kernel
    rw [hbase, map_bankAction, (anchorAction_spec r hr).2]

private theorem even_coverage : ∀ i : Fin 8, inSix (evenMask i).val = true →
    evenMask i = 0 ∨ evenMask i = 6 ∨ evenMask i = 10 := by
  decide +kernel

open Classical in
private theorem six_rank_one {C : Finset (Q 9)}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hs : ∀ p : Mask, cubeMask p ∈ chosenSupport C false ↔ inSix p.val = true) :
    finrank 𝔽₃ (shorten code (chosenSupport C false)) = 1 := by
  let W := shorten code (chosenSupport C false)
  let ev : W →ₗ[𝔽₃] 𝔽₃ := (LinearMap.proj (cubeMask 0)).comp W.subtype
  have hinj : Function.Injective ev := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro f hf
    have h0 : (f : Q 4 → 𝔽₃) (cubeMask 0) = 0 := LinearMap.mem_ker.mp hf
    obtain ⟨hc, hz⟩ := mem_shorten.mp f.property
    have hzero (p : Mask) (hp : inSix p.val = false) : (f : Q 4 → 𝔽₃) (cubeMask p) = 0 :=
      hz _ (fun h => by simpa [hp] using (hs p).mp h)
    have h4 := (mem_code _).mp hc (cubeMask 4)
    have h2 := (mem_code _).mp hc (cubeMask 2)
    simp only [huangRow, ← decode_flip, Fin.sum_univ_four] at h4 h2
    change (1 : 𝔽₃) * f.val (cubeMask 5) + (-1) * f.val (cubeMask 6) +
      1 * f.val (cubeMask 0) + 1 * f.val (cubeMask 12) = f.val (cubeMask 4) at h4
    change (1 : 𝔽₃) * f.val (cubeMask 3) + (-1) * f.val (cubeMask 0) +
      (-1) * f.val (cubeMask 6) + 1 * f.val (cubeMask 10) = f.val (cubeMask 2) at h2
    rw [hzero 5 (by decide), hzero 12 (by decide), hzero 4 (by decide), h0] at h4
    have h6 : f.val (cubeMask 6) = 0 := by linear_combination -h4
    rw [hzero 3 (by decide), hzero 2 (by decide), h0, h6] at h2
    have h10 : f.val (cubeMask 10) = 0 := by linear_combination h2
    have hEven : (fun i => f.val (cubeMask (evenMask i))) = fun _ => 0 := by
      funext i
      cases h : inSix (evenMask i).val
      · exact hzero _ h
      · rcases even_coverage i h with hp | hp | hp
        · rw [hp]; exact h0
        · rw [hp]; exact h6
        · rw [hp]; exact h10
    apply Subtype.ext
    funext p
    obtain ⟨p, rfl⟩ := cubeMask.surjective p
    rw [← completeField_of_fixed f ((mem_code _).mp hc), hEven]
    change completeField (fun _ => 0) p = (0 : 𝔽₃)
    revert p
    decide +kernel
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_self] at hle
  obtain ⟨f, hf, hz, he⟩ := Q9ModThreeTransverseCompression.exists_mod_three_transverse_eigenvector
    hr hb _ ((hs 0).mpr (by decide))
  have hW : W ≠ ⊥ := by
    intro h
    have hm : f ∈ W := mem_shorten.mpr ⟨(mem_code f).mpr he, hz⟩
    rw [h, Submodule.mem_bot] at hm
    exact hf (congrFun hm _)
  exact le_antisymm hle (Submodule.one_le_finrank_iff.mpr hW)

open Classical in
private theorem six_capacity_of_anchored_action {C D : Finset (Q 9)} {b : Bool}
    (p : Q 4) (π : Equiv.Perm (Fin 4)) (e : Q 4 ≃ Q 4)
    (he : ∀ q i, e q i = (q (π i) != p (π i)))
    (hp : p ∈ chosenSupport D b)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements C D b 2)
    (hs : (chosenSupport C b).map e.toEmbedding =
      sixBanks.map cubeMask.toEmbedding)
    (hmixed : (chosenSupport C b ∩ chosenSupport D b).card ≤ 2)
    (hmissing : ∃ q : Q 4, q ∉ chosenSupport C b ∪ chosenSupport D b) :
    (C.filter fun x => parity x = b).card + (D.filter fun x => parity x = b).card ≤ 127 := by
  apply mixed_origin_capacity p π e he hp hr hb hsep hfree haxis
  intro C' D' hr' hb' hC' hD' hanchor hsep' hfree' haxis'
  have hnorm (q : Mask) : cubeMask q ∈ chosenSupport C' false ↔ inSix q.val = true := by
    rw [hC', hs, mem_map_equiv, cubeMask.symm_apply_apply]
    revert q
    decide +kernel
  have hmixed' : (chosenSupport C' false ∩ chosenSupport D' false).card ≤ 2 := by
    rwa [hC', hD', ← map_inter, card_map]
  have hmissing' : ∃ q : Q 4, q ∉ chosenSupport C' false ∪ chosenSupport D' false := by
    obtain ⟨q, hq⟩ := hmissing
    refine ⟨e q, ?_⟩
    rwa [hC', hD', ← map_union, mem_map_equiv, e.symm_apply_apply]
  exact normalized_six_capacity hr' hb' (six_rank_one hr' hb' hnorm)
    (fun q => by rw [cycle_word]; exact hnorm q)
    hanchor hsep' hfree' haxis' hmixed' hmissing'

open Classical in
/-- The stabilizer of the three parallel edges makes the 127 bound independent
of the choice of mixed bank and of the initial transverse coordinates. -/
theorem six_orbit_capacity {C D : Finset (Q 9)} {b : Bool} (a : Fin 384)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements C D b 2)
    (hC : chosenSupport C b = orbitBanks 1 a)
    (hmixed : (chosenSupport C b ∩ chosenSupport D b).Nonempty)
    (hcount : (chosenSupport C b ∩ chosenSupport D b).card ≤ 2)
    (hmissing : ∃ q : Q 4, q ∉ chosenSupport C b ∪ chosenSupport D b) :
    (C.filter fun x => parity x = b).card + (D.filter fun x => parity x = b).card ≤ 127 := by
  obtain ⟨p, hp⟩ := hmixed
  obtain ⟨π, e, he, hs⟩ := anchored_six_action a (hC ▸ (mem_inter.mp hp).1)
  exact six_capacity_of_anchored_action p π e he (mem_inter.mp hp).2 hr hb hsep hfree haxis
    (hC.symm ▸ hs) hcount hmissing

#print axioms six_orbit_capacity

end Q9SixShellExclusion
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
