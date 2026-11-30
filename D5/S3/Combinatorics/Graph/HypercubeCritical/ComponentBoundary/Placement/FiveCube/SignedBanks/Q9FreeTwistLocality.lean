import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedPureCircuit

/-! A perturbation in compressed free columns affects only one or two
free-coordinate steps of the signed nine-cube adjacency. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FreeTwistLocality

open Finset
open BalancedCriticalSpectrum (Q flip_adj)
open Q9ChosenBankTransport (lift transverse)
open Q9IsotropicHuang (weightedAction)
open Q9ModThreeTransverseCompression (freeTwist)
open private cubeParity cubeParity_ne_of_adj from
  D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private lift_transverse flip_lift_free flip_lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private exists_flip_of_nonzero from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FreeTwistShellBound
open private near from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedPureCircuit

local notation "flip" => BalancedCriticalSpectrum.flip
local notation "V" => (Q 5 → ZMod 3)

private theorem eq_twist_off_near {f g : V} {U : Finset (Q 5)} {u : Q 5}
    (h : ∀ x ∉ U, f x = g x) (hu : u ∉ near U) : freeTwist f u = freeTwist g u := by
  have hz : freeTwist (f - g) u = 0 := by
    by_contra hne
    obtain ⟨i, hi⟩ := exists_flip_of_nonzero hne
    have hm : flip u i ∉ U :=
      fun hm => hu (mem_filter.mpr ⟨mem_univ _, i, hm⟩)
    exact hi (by simpa only [Pi.sub_apply, sub_eq_zero] using h _ hm)
  simpa only [map_sub, Pi.sub_apply, sub_eq_zero] using hz

/-- Lift a compressed field, applying the free twist on the transverse parity
opposite to the chosen reference parity. -/
def liftField {R : Type*} (readout : ZMod 3 → R) (reference : Bool)
    (f : Q 4 → V) (x : Q 9) : R :=
  let p := x ∘ transverse
  let u := x ∘ fun i : Fin 5 => i.castAdd 4
  readout ((if cubeParity p = reference then f p else freeTwist (f p)) u)

private theorem liftField_apply {R : Type*} (readout : ZMod 3 → R) (reference : Bool)
    (f : Q 4 → V) (u : Q 5) (p : Q 4) :
    liftField readout reference f (lift u p) =
      readout ((if cubeParity p = reference then f p else freeTwist (f p)) u) := by
  have hfree : lift u p ∘ (fun i : Fin 5 => i.castAdd 4) = u :=
    funext (Fin.append_left u p)
  rw [liftField, lift_transverse, hfree]

/-- A change supported on free columns `U` preserves every weighted signed row
outside one free-neighbourhood at the reference transverse parity, or outside
two free-neighbourhood steps at the opposite parity. The readout may be the
centred integer lift, so it need not be additive. -/
theorem weighted_row_eq_outside {R : Type*} [Ring R] (readout : ZMod 3 → R)
    (w : Fin 9 → R) (reference : Bool) {f g : Q 4 → V} {U : Finset (Q 5)}
    (h : ∀ p u, u ∉ U → f p u = g p u) (p : Q 4) (u : Q 5)
    (hfar : if cubeParity p = reference then ∀ i : Fin 5, flip u i ∉ U
      else ∀ i j : Fin 5, flip (flip u i) j ∉ U) :
    weightedAction w (liftField readout reference f) (lift u p) =
      weightedAction w (liftField readout reference g) (lift u p) := by
  unfold weightedAction
  apply sum_congr rfl
  intro i _
  congr 1
  refine Fin.addCases (m := 5) (n := 4) (motive := fun i =>
    liftField readout reference f (flip (lift u p) i) =
      liftField readout reference g (flip (lift u p) i)) ?_ ?_ i
  · intro j
    rw [flip_lift_free, liftField_apply, liftField_apply]
    by_cases hp : cubeParity p = reference
    · simp only [ite_eq_left hp]
      apply congrArg readout
      have hn : ∀ i : Fin 5, flip u i ∉ U := by simpa [hp] using hfar
      exact h p _ (hn j)
    · simp only [ite_eq_right hp]
      apply congrArg readout
      have hn : ∀ i j : Fin 5, flip (flip u i) j ∉ U := by simpa [hp] using hfar
      refine eq_twist_off_near (h p) (fun hm => ?_)
      obtain ⟨k, hk⟩ := (mem_filter.mp hm).2
      exact hn j k hk
  · intro j
    change liftField readout reference f (flip (lift u p) (transverse j)) =
      liftField readout reference g (flip (lift u p) (transverse j))
    rw [flip_lift_transverse, liftField_apply, liftField_apply]
    have hpar := cubeParity_ne_of_adj (flip_adj p j)
    by_cases hp : cubeParity p = reference
    · have hq : cubeParity (flip p j) ≠ reference := by
        intro hq
        exact hpar (hp.trans hq.symm)
      simp only [ite_eq_right hq]
      have hn : ∀ i : Fin 5, flip u i ∉ U := by simpa [hp] using hfar
      refine congrArg readout (eq_twist_off_near (h (flip p j)) (fun hm => ?_))
      obtain ⟨i, hi⟩ := (mem_filter.mp hm).2
      exact hn i hi
    · have hq : cubeParity (flip p j) = reference := by
        cases h₁ : cubeParity p <;> cases h₂ : cubeParity (flip p j) <;>
          cases reference <;> simp_all
      simp only [ite_eq_left hq]
      have hn : ∀ i j : Fin 5, flip (flip u i) j ∉ U := by simpa [hp] using hfar
      exact congrArg readout (h (flip p j) u (by
        simpa only [BalancedCriticalSpectrum.flip_flip] using hn 0 0))

#print axioms weighted_row_eq_outside

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FreeTwistLocality
