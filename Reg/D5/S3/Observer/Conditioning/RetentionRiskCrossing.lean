import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.RetentionRiskCrossing
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.RetentionRiskCrossing
open _root_.D5.S3.Observer.Conditioning.RetentionRiskCrossing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

open Set

abbrev momentSig := SingleDependentReadout.signature Unit (fun _ => ℕ → ℝ) (fun _ => ℕ → ℝ)

def measured : Realization momentSig := realize momentSig (fun _ _ m => m) (fun e => nomatch e)

def erased : Realization momentSig :=
  realize momentSig (fun _ _ _ => fun _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence momentSig measured := by
  intro _
  refine ⟨(), fun _ => 0, fun _ => 1, ?_⟩
  intro h
  have e := congrFun h 1
  norm_num [measured,realize] at e

abbrev momentArena : Arena where
  signature := momentSig
  Law observer := ∀ (n : ℕ) (m v : ℕ → ℝ) (r : ℝ),
    (r ≠ 1 → gap n (observer.readout () () m) v r = (1-r)^n * (oddsPoly n m v).eval (r/(1-r))) ∧
    ∀ l h : ℝ, 0 ≤ l → l < h → h ≤ 1 → (oddsPoly n m v).signVariations ≤ 1 →
      0 < gap n m v l → gap n m v h < 0 →
      ∃ t ∈ Ioo l h, gap n m v t = 0 ∧
        ∀ u ∈ Ioo (0:ℝ) 1, (gap n m v u = 0 ↔ u = t) ∧
          (u < t → 0 < gap n m v u) ∧ (t < u → gap n m v u < 0)

private theorem firstGap (m v : ℕ → ℝ) : gap 0 m v 0 = m 1 - v 1 := by
  classical
  have all (c : Composition 1) : c = Composition.ones 1 := by
    apply Composition.eq_ones_iff_le_length.mpr
    exact c.length_pos_iff.mpr (by decide)
  have h : (Finset.univ : Finset (Composition 1)) = {Composition.ones 1} := by
    ext c
    simp [all c]
  simp [gap,h,weight]

private theorem erased_fails : ¬ momentArena.Law erased := by
  intro h
  let one : ℕ → ℝ := fun _ => 1
  let zero : ℕ → ℝ := fun _ => 0
  have no := (h 0 one zero 0).1 (by norm_num)
  have yes := (retention_crossing 0 one zero 0).1 (by norm_num)
  change gap 0 zero zero 0 = _ at no
  rw [← yes,firstGap,firstGap] at no
  norm_num [one,zero] at no

def evidence : Registration momentArena (type_of% (@retention_crossing)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@retention_crossing,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity momentArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@retention_crossing) (Realization momentSig) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.RetentionRiskCrossing.retention_crossing.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.RetentionRiskCrossing.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨momentArena⟩
  objectArena := .source ⟨momentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source momentArena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize momentSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the first moment profile.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.RetentionRiskCrossing
    definition := none
    coordinates := #[]
    readouts := #[{
      path :=  #["body","body","body","body","fn","arg","body","fn","arg","fn","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.RetentionRiskCrossing
