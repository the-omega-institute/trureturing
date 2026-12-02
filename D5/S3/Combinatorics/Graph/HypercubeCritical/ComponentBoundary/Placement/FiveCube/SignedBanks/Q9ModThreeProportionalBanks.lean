/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ModThreeProportionalBanks
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Proportional coordinates of the transverse eigenspace synchronize chosen free words. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence

/-! A nonzero proportionality on the supported transverse eigenspace is an
equality of chosen free-word sets in banks of the same transverse parity. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ModThreeTransverseCompression

open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (flipSign)
open Q9ChosenBankTransport (transverse chosenSupport lift bankVector mem_chosenSupport_iff_bankVector)
open Q9TransverseEdgeProfile (bank)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private bankMod bankMod_ne_zero bankMod_annihilation twistBanks_ne_zero transverseAction_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private bankVector_ne_zero_iff_mem_bank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence

open Classical in
/-- A scalar eigenvector relation for two banks of equal transverse parity
transfers to pointwise membership in the original chosen banks. -/
theorem chosen_bank_mem_iff_of_proportional {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced C)
    {p q : Q 4} (hpq : cubeParity p = cubeParity q)
    {a : ZMod 3} (ha : a ≠ 0)
    (h : ∀ x : Q 4 → ZMod 3, (∀ r ∉ chosenSupport C b, x r = 0) →
      (∀ r, (∑ i : Fin 4, (flipSign i r : ZMod 3) *
        x (BalancedCriticalSpectrum.flip r i)) = x r) →
      x p = a * x q) (u : Q 5) :
    lift u p ∈ bank C transverse b p ↔ lift u q ∈ bank C transverse b q := by
  obtain ⟨σ, hs⟩ := hb
  let f := bankMod C σ b
  let g := twistBanks f
  have he : ∀ r, transverseAction g r = g r :=
    (bank_annihilation_iff f).mp (bankMod_annihilation hr hs)
  have hzero (r : Q 4) (hp : r ∉ chosenSupport C b) : g r = 0 := by
    by_contra hn
    have hf := (twistBanks_ne_zero f r).mp hn
    apply hf
    funext v
    by_contra hv
    exact hp ((mem_chosenSupport_iff_bankVector hs).mpr ⟨v, (bankMod_ne_zero hs b r v).mp hv⟩)
  have hg : g p = a • g q := by
    funext v
    exact h (fun r => g r v) (fun r hr => congrFun (hzero r hr) v)
      (fun r => by simpa only [transverseAction_apply] using congrFun (he r) v)
  have hf : f p = a • f q := by
    cases hp : cubeParity p
    · have hq := hpq.symm.trans hp
      simpa only [g, twistBanks, hp, hq, Bool.false_eq_true, ite_false] using hg
    · have hq := hpq.symm.trans hp
      have hJ : freeTwist (f p) = a • freeTwist (f q) := by
        simpa only [g, twistBanks, hp, hq, ite_true] using hg
      have hj := congrArg freeTwist hJ
      rwa [map_smul, freeTwist_involutive, freeTwist_involutive] at hj
  have hu : f p u = a * f q u := congrFun hf u
  have hmem (r : Q 4) : f r u ≠ 0 ↔ lift u r ∈ bank C transverse b r :=
    (bankMod_ne_zero hs b r u).trans (bankVector_ne_zero_iff_mem_bank hs b r u)
  rw [← hmem p, ← hmem q, hu, mul_ne_zero_iff, and_iff_right ha]

#print axioms chosen_bank_mem_iff_of_proportional

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ModThreeTransverseCompression
