/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9CoherentFreeShell
   generality: G
   mirror-B: none(waiver:covered-by-q9-opposite-mixed-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A coherent five-leaf shell exceeds the signed cancellation budget. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression

/-! A coherent five-leaf free shell exceeds the transverse cancellation budget. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9CoherentFreeShell

open Finset
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip_adj IsSwitching switchingVector ambient_eigenvector)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions)
open Q9IsotropicHuang (flipSign parity)
open Q9ChosenBankTransport (lift transverse bankVector)
open Q9TransverseEdgeProfile (mem_bank)
open private flipSign_cast from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang
open private matrix_row from D5.S3.Combinatorics.Graph.HypercubeCritical.HuangCubeCovariance
open private flip_lift_free unitOrZero_switch from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private flipSign_lift_free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private bankVector_ne_zero_iff_mem_bank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence

local notation "flip" => BalancedCriticalSpectrum.flip

open Classical in
/-- Five identical nonzero signed free contributions cannot occur at one
centre. The centre has too many neighbours to belong to the cubic component,
and a transverse row can cancel at most four units. -/
theorem no_coherent_shell {C : Finset (Q 9)} {σ : Q 9 → ℝ} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) (u : Q 5) (p : Q 4) {a : ℝ} (ha : |a| = 1)
    (h : ∀ i : Fin 5, (flipSign i u : ℝ) * bankVector C σ b p (flip u i) = a) : False := by
  have ha0 : a ≠ 0 := by intro hz; simp [hz] at ha
  have hbank (i : Fin 5) := (bankVector_ne_zero_iff_mem_bank hs b p (flip u i)).mp
    (fun hz => ha0 (by simpa only [hz, mul_zero] using (h i).symm))
  let e : Fin 5 ↪ Fin 9 :=
    ⟨Fin.castAdd 4, fun _ _ he => Fin.ext (congrArg (fun j : Fin 9 => j.val) he)⟩
  have hcentre : lift u p ∉ C := by
    intro hc
    have hsub : (univ : Finset (Fin 5)).map e ⊆ directions C (lift u p) := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := mem_map.mp hj
      apply (mem_directions C (lift u p) (e i)).mpr
      change flip (lift u p) (i.castAdd 4) ∈ C
      rw [flip_lift_free]
      exact (mem_bank.mp (hbank i)).1
    have hle := card_le_card hsub
    rw [card_map, card_univ, Fintype.card_fin, regular_directions C hr hc] at hle
    omega
  have hraw (i : Fin 5) : bankVector C σ b p (flip u i) =
      switchingVector C σ (lift (flip u i) p) := by
    rw [bankVector, ite_eq_left (mem_bank.mp (hbank i)).2.1]
  let term (i : Fin 4) : ℝ :=
    (flipSign (transverse i) (lift u p) : ℝ) *
      switchingVector C σ (flip (lift u p) (transverse i))
  have hrow := congrFun (ambient_eigenvector (d := 3) C σ hr hs) (lift u p)
  rw [matrix_row, Fin.sum_univ_add (a := 5) (b := 4)] at hrow
  simp only [← flipSign_cast, flipSign_lift_free, flip_lift_free, Pi.smul_apply,
    smul_eq_mul] at hrow
  change (∑ i : Fin 5, (flipSign i u : ℝ) * switchingVector C σ (lift (flip u i) p)) +
      (∑ i, term i) = (3 : ℝ) * switchingVector C σ (lift u p) at hrow
  have hz : switchingVector C σ (lift u p) = 0 := by
    unfold switchingVector
    exact ite_eq_right hcentre
  simp only [← hraw, h, sum_const, card_univ, Fintype.card_fin, hz, mul_zero] at hrow
  have hbnd (i : Fin 4) : |term i| ≤ 1 := by
    have hsign : |(flipSign (transverse i) (lift u p) : ℝ)| = 1 := by
      rw [flipSign_cast]
      rcases sq_eq_one_iff.mp (SupportedEigenSaturation.matrix_sq_of_adj
        (flip_adj (lift u p) (transverse i))) with hunit | hunit <;> rw [hunit] <;> norm_num
    dsimp only [term]
    rw [abs_mul, hsign, one_mul]
    rcases unitOrZero_switch hs (flip (lift u p) (transverse i)) with hunit | hunit | hunit <;>
      rw [hunit] <;> norm_num
  have ht : |∑ i, term i| ≤ 4 := calc
    _ ≤ ∑ i, |term i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 4, (1 : ℝ) := sum_le_sum (fun i _ => hbnd i)
    _ = 4 := by norm_num
  rw [show (∑ i, term i) = -((5 : ℕ) • a) by linarith [hrow],
    abs_neg, nsmul_eq_mul, abs_mul, show |((5 : ℕ) : ℝ)| = 5 by norm_num, ha] at ht
  norm_num at ht

end Q9CoherentFreeShell
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
