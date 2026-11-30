/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9OppositeMixedTwist
   generality: G
   mirror-B: none(waiver:covered-by-q9-opposite-mixed-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The signed free involution transfers opposite mixed banks. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseOverlap

/-! Two opposite-parity mixed banks of one colour are related by the free twist. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9OppositeMixedTwist

open Finset
open BalancedCriticalSpectrum (Q IsBalanced IsSwitching)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (chosenSupport mem_chosenSupport_iff_bankVector)
open Q9ModThreeRowCovariance (huangRow rowSupported_chosenSupport)
open Q9TransverseOverlap (proportional_of_inter_pair)
open Q9ModThreeTransverseCompression
  (freeTwist freeTwist_involutive twistBanks transverseAction bank_annihilation_iff)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private bankMod bankMod_ne_zero bankMod_annihilation twistBanks_ne_zero transverseAction_apply
  from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression

local notation "𝔽₃" => ZMod 3

open Classical in
/-- In the two-mixed-bank case of opposite transverse parity, the raw
chosen-bank field of one colour at either bank determines the other by a
nonzero scalar and the signed free involution. -/
theorem opposite_bank_twist {C D : Finset (Q 9)} {b : Bool} {p q : Q 4}
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    {σ : Q 9 → ℝ} (hs : IsSwitching C σ) (hbD : IsBalanced D)
    (hpar : cubeParity p ≠ cubeParity q)
    (hST : chosenSupport C b ∩ chosenSupport D b = {p, q}) :
    ∃ a : 𝔽₃, a ≠ 0 ∧ bankMod C σ b p = a • freeTwist (bankMod C σ b q) := by
  have hpq : p ≠ q := fun h => hpar (congrArg cubeParity h)
  have hC := rowSupported_chosenSupport (b := b) hrC ⟨σ, hs⟩
  have hD := rowSupported_chosenSupport (b := b) hrD hbD
  obtain ⟨a, ha, he⟩ := proportional_of_inter_pair hpq hST hC hD
  let f := bankMod C σ b
  let g := twistBanks f
  have hg : ∀ r, transverseAction g r = g r :=
    (bank_annihilation_iff f).mp (bankMod_annihilation hrC hs)
  have hzero (r : Q 4) (hr : r ∉ chosenSupport C b) : g r = 0 := by
    by_contra hn
    have hf := (twistBanks_ne_zero f r).mp hn
    apply hf
    funext v
    by_contra hv
    exact hr ((mem_chosenSupport_iff_bankVector hs).mpr ⟨v, (bankMod_ne_zero hs b r v).mp hv⟩)
  have htwist : g p = a • g q := by
    funext v
    exact he (fun r => g r v) (fun r hr => congrFun (hzero r hr) v)
      (fun r => by simpa only [huangRow, transverseAction_apply] using congrFun (hg r) v)
  refine ⟨a, ha, ?_⟩
  have hcases : cubeParity p = false ∧ cubeParity q = true ∨
      cubeParity p = true ∧ cubeParity q = false := by
    cases hp : cubeParity p <;> cases hq : cubeParity q <;> simp_all
  rcases hcases with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · simpa only [g, twistBanks, hp, hq, Bool.false_eq_true, ite_false, ite_true] using htwist
  · have hJ : freeTwist (f p) = a • f q := by
      simpa only [g, twistBanks, hp, hq, Bool.false_eq_true, ite_false, ite_true] using htwist
    have h := congrArg freeTwist hJ
    rwa [map_smul, freeTwist_involutive] at h

end Q9OppositeMixedTwist
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
