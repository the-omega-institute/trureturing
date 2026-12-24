import D5.S3.Combinatorics.Polycubes.BalancedFillProbe
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Readout of the radius at which the full parity grid is optimized. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.BalancedFillProbe

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.BalancedFillProbe
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ r => r) (fun e => nomatch e)

private def zeroRadius : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev probeArena : Arena where
  signature := signature
  Law T := ∀ {d k : ℕ} {left right : Fin d → ℕ} (e : Fin k ≃ Axis left right)
    (_ : Monotone (marginGap left right ∘ e)) (D r : ℕ)
    (hA : (signFamily left right D).Nonempty) (_ : (bilateralAxes left right).card ≤ D),
    ∃ t : Axis left right → Fin (r+1),
      (∀ i, 0 ≤ alignedCoordinate t i) ∧ Monotone (alignedCoordinate t ∘ e) ∧
      (∀ i j, marginGap left right i = marginGap left right j →
        alignedCoordinate t j ≤ alignedCoordinate t i + 2) ∧
      probeMin (signFamily left right D) hA t =
        gridLevel (signFamily left right D) hA (T.readout () () r) ∧
      ∀ n, AttainableBy left right (r+1) D n ↔
        (2 : ℤ)*(r+1)*D + probeMin (signFamily left right D) hA t ≤
          2*n+(bilateralAxes left right).card*(r : ℤ)

private theorem grid_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι → ℤ)) (hA : A.Nonempty) : gridLevel A hA 0 = 0 := by
  classical
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp
    (Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := 0))))
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hA.image (probeDot t)))
  change probeMin A hA t = gridLevel A hA 0 at ht
  change probeDot t s = probeMin A hA t at hs
  rw [← ht, ← hs]
  simp [probeDot]

private theorem zero_rejected : ¬ probeArena.Law zeroRadius := by
  classical
  intro law
  let L : Fin 1 → ℕ := fun _ => 1
  have haxis : bilateralAxes L L = Finset.univ := by ext i; simp [bilateralAxes, L]
  let axis : Axis L L := ⟨0, by rw [haxis]; exact Finset.mem_univ _⟩
  let e : Fin 1 ≃ Axis L L :=
    { toFun := fun _ => axis
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subtype.ext (Subsingleton.elim _ _) }
  have hmono : Monotone (marginGap L L ∘ e) := fun _ _ _ => by simp [marginGap]
  let σ : Fin 1 → Bool := fun _ => false
  have hf : feasible L L 1 σ := by simp [feasible, orientedCapacity, haxis, L]
  have hA : (signFamily L L 1).Nonempty :=
    ⟨reversedSign L L σ, mem_signFamily.mpr ⟨σ, hf, rfl⟩⟩
  obtain ⟨t, _, _, _, hvalue, _⟩ := law e hmono 1 1 hA (by simp [haxis])
  change probeMin (signFamily L L 1) hA t = gridLevel (signFamily L L 1) hA 0 at hvalue
  rw [grid_zero] at hvalue
  obtain ⟨s, hs, hv⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hA.image (probeDot t)))
  change probeDot t s = probeMin (signFamily L L 1) hA t at hv
  rw [hvalue] at hv
  have hdot : probeDot t s = s axis * (2 * ((t axis).val : ℤ) - 1) := by
    unfold probeDot
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm.trans (Fin.sum_univ_one _)
  obtain ⟨direction, _, rfl⟩ := mem_signFamily.mp hs
  rw [hdot] at hv
  cases hd : direction axis.val <;> simp [reversedSign, hd] at hv <;> omega

def probeFamily : Registration probeArena (type_of% @balanced_fill_probe) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@balanced_fill_probe, zeroRadius, zero_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ zero_rejected
  dependence := depends

def probeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@balanced_fill_probe) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.BalancedFillProbe.balanced_fill_probe "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.BalancedFillProbe.probeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨probeArena⟩
  objectArena := .source ⟨probeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source probeArena ⟨probeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.BalancedFillProbe
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev sharpnessArena : Arena where
  signature := signature
  Law T :=
    let L : Fin 4 → ℕ := ![1, 1, 1, 1]
    let R : Fin 4 → ℕ := ![2, 2, 3, 3]
    ∃ i j : Axis L R, i ≠ j ∧ marginGap L R i = marginGap L R j ∧
      ∃ hA : (signFamily L R 8).Nonempty,
        gridLevel (signFamily L R 8) hA 2 = 2 ∧
        (∀ t : Axis L R → Fin 3,
          alignedCoordinate (r := 2) t i = alignedCoordinate (r := 2) t j →
          probeMin (signFamily L R 8) hA (r := 2) t ≤ 0) ∧
        ∀ n : ℕ, AttainableBy L R 3 8 (T.readout () () n) ↔ 21 ≤ n

private theorem sharpness_rejected : ¬ sharpnessArena.Law zeroRadius := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, hbad⟩ := h
  obtain ⟨_, _, _, _, _, _, _, htick⟩ := equality_on_tied_axes_loses_score
  have impossible := (htick 0).mp ((hbad 21).mpr (by decide))
  omega

def sharpnessFamily : Registration sharpnessArena (type_of% @equality_on_tied_axes_loses_score) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@equality_on_tied_axes_loses_score, zeroRadius, sharpness_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ sharpness_rejected
  dependence := depends

def sharpnessRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@equality_on_tied_axes_loses_score) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.BalancedFillProbe.equality_on_tied_axes_loses_score
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.BalancedFillProbe.sharpnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sharpnessArena⟩
  objectArena := .source ⟨sharpnessArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sharpnessArena ⟨sharpnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.BalancedFillProbe
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "body",
        "arg", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Polycubes.BalancedFillProbe
