import D5.S3.ConceptDynamics.Sufficiency.ExtensiveOctantLocality
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound radius and extensive canonical rule sensing observations. -/

namespace Reg.D5.S3.ConceptDynamics.Sufficiency.ExtensiveOctantLocality

open _root_.D5.S3.ConceptDynamics.Sufficiency.ExtensiveOctantLocality
open _root_.D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality
open _root_.D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality (Local)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

namespace Radius

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun _ => ℕ) (fun w => Voxel w → Set (Voxel w))

def actual : Realization signature :=
  realize signature (fun _ w r => sensing (w := w) r) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ w _ => sensing (w := w) (extensiveRadius w)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {w : ℕ}, 0 < w → ∀ r : ℕ,
    (∃ T : State w → State w, Local (R.readout () w r) T ∧ Commutes T ∧ Extensive T) ↔ extensiveRadius w ≤ r

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := (extensive_radius_iff (w := 1) (by decide) (extensiveRadius 1)).mpr le_rfl
  have he' := (h (w := 1) (by decide) 0).mp he
  exact (by decide : ¬ extensiveRadius 1 ≤ 0) he'

def family : Registration arena (type_of% @extensive_radius_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@extensive_radius_iff, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro i
    refine ⟨1, 0, 1, ?_⟩
    intro h
    let p : Voxel 1 := fun _ => 0
    let q : Voxel 1 := fun k => if k = 0 then 1 else 0
    have he : sensing 0 p = sensing 1 p := congrFun h p
    have h1 : q ∈ sensing 1 p := by
      change _root_.D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality.dist p q ≤ 1
      decide
    have h0 : q ∉ sensing 0 p := by
      change ¬ _root_.D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality.dist p q ≤ 0
      decide
    exact h0 (he ▸ h1)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@extensive_radius_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.ExtensiveOctantLocality.extensive_radius_iff.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.ExtensiveOctantLocality.Radius.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ w r => sensing (w := w) r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.ExtensiveOctantLocality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Radius

namespace Canonical

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun _ => ℕ) (fun w => Voxel w → Set (Voxel w))

def actual : Realization signature :=
  realize signature (fun _ w r => sensing (w := w) r) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {w : ℕ}, 0 < w → ∀ {r : ℕ}, extensiveRadius w ≤ r →
    Local (R.readout () w r) (extensiveRule (w := w) r) ∧
    Commutes (extensiveRule (w := w) r) ∧ Extensive (extensiveRule (w := w) r) ∧
      (∀ x y : State w, (∀ q, x q = true → y q = true) →
        ∀ p, extensiveRule r x p = true → extensiveRule r y p = true) ∧
      (∀ p : Voxel w, extensiveRule r (fun _ => false) p = false ∧
        extensiveRule r (fun _ => true) p = true) ∧
      (∀ axes s x p, extensiveRule r (x ∘ signedVoxel (w := w) axes s) p =
        extensiveRule r x (signedVoxel axes s p)) ∧
      (∀ T : State w → State w, Commutes T → Extensive T →
        ∀ x p, extensiveRule r x p = true → T x p = true)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  let p : Voxel 1 := fun _ => 0
  have hh := h (w := 1) (by decide) (r := 1) (by decide)
  have heq := hh.1 p (fun _ => false) (fun _ => true) (by
    intro q hq
    change q ∈ (∅ : Set (Voxel 1)) at hq
    exact False.elim hq)
  have hu := hh.2.2.2.2.1 p
  exact Bool.false_ne_true (hu.1.symm.trans (heq.trans hu.2))

def family : Registration arena (type_of% @canonical_extensive) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@canonical_extensive, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro i
    refine ⟨1, 0, 1, ?_⟩
    intro h
    let p : Voxel 1 := fun _ => 0
    let q : Voxel 1 := fun k => if k = 0 then 1 else 0
    have he : sensing 0 p = sensing 1 p := congrFun h p
    have h1 : q ∈ sensing 1 p := by
      change _root_.D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality.dist p q ≤ 1
      decide
    have h0 : q ∉ sensing 0 p := by
      change ¬ _root_.D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality.dist p q ≤ 0
      decide
    exact h0 (he ▸ h1)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@canonical_extensive) (Realization signature) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.ExtensiveOctantLocality.canonical_extensive.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.ExtensiveOctantLocality.Canonical.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ w r => sensing (w := w) r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.ExtensiveOctantLocality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Canonical

end
end Reg.D5.S3.ConceptDynamics.Sufficiency.ExtensiveOctantLocality
