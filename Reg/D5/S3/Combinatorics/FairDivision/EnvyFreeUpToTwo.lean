import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo

namespace Reg.D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo
open _root_.D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo.Construction
open Finset

noncomputable section

private abbrev Parameters := Σ n m : ℕ, Fin n → Fin m → ℝ

private abbrev AllocationAt (p : Parameters) := Fin p.2.1 → Fin p.1

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Parameters AllocationAt (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ p allocation => IsEFkX 2 p.2.2 allocation) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ n m : ℕ, 0 < n → n ≤ 4 → ∀ v : Fin n → Fin m → ℝ,
    (∀ i g, 0 ≤ v i g) → ∃ allocation : Fin m → Fin n, R.readout () ⟨n,m,v⟩ allocation

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_,hf⟩ := h 1 0 (by decide) (by decide) (fun _ _ => 0) (by simp)
  exact hf

private def unitValues : Fin 2 → Fin 3 → ℝ := fun _ _ => 1
private def balanced : Fin 3 → Fin 2 := fun g => if g = 0 then 0 else 1
private def concentrated : Fin 3 → Fin 2 := fun _ => 0

private theorem balanced_ef2x : IsEFkX 2 unitValues balanced := by
  apply (frozen_iff (v := unitValues) (k := 2) (A := balanced) (by intro i g; norm_num [unitValues])).mpr
  intro i j
  have hCard : (allocBundle balanced j).card ≤ 2 := by
    fin_cases j <;> decide +kernel
  rw [trim_small hCard]
  exact value_nonneg (fun g => by norm_num [unitValues]) _

private theorem concentrated_not_ef2x : ¬ IsEFkX 2 unitValues concentrated := by
  intro good
  let removed : Finset (Fin 3) := {0,1}
  have hSub : removed ⊆ allocBundle concentrated 0 := by
    simp [allocBundle,concentrated]
  have hCard : removed.card = min 2 (allocBundle concentrated 0).card := by
    decide +kernel
  have H := good (1 : Fin 2) (0 : Fin 2) removed hSub hCard
  have he : allocBundle concentrated 0 \ removed = ({2} : Finset (Fin 3)) := by
    decide +kernel
  rw [he] at H
  norm_num [goodsValue,allocBundle,concentrated,unitValues] at H

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨2,3,unitValues⟩,balanced,concentrated,?_⟩
  change IsEFkX 2 unitValues balanced ≠ IsEFkX 2 unitValues concentrated
  intro he
  exact concentrated_not_ef2x (he ▸ balanced_ef2x)

def source_registration : Registration arena (type_of% @exists_ef2x) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_ef2x,rejected,rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_ef2x) (Realization signature) Unit Unit where
  unitName := .str ``exists_ef2x "__information_unit"
  realizationName := ``source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p allocation => IsEFkX 2 p.2.2 allocation) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo
