import D5.S3.Combinatorics.Polycubes.FamilyFillParity
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Combinatorics.Polycubes.FamilyFillParity
open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.FamilyFillParity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section
private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev tickArena : Arena where
  signature := signature
  Law R := ∀ {m w : ℕ}, 3 ≤ m → 0 < w →
    (∃ S : Set (Offset (m+1)),
      (∀ s ∈ S, coarseBox (fun _ => 1) (Fin.cons m (fun _ : Fin m => 2)) s) ∧
      Closest S (2*m+1) ∧
      FullAfter (fun _ => 1) (Fin.cons m (fun _ : Fin m => 2)) w S (tickFormula m w)) ∧
    ∀ n, (∃ S : Set (Offset (m+1)),
      (∀ s ∈ S, coarseBox (fun _ => 1) (Fin.cons m (fun _ : Fin m => 2)) s) ∧
      Closest S (2*m+1) ∧ FullAfter (fun _ => 1) (Fin.cons m (fun _ : Fin m => 2)) w S n) →
      tickFormula m w ≤ R.readout () () n

private theorem tick_rejected : ¬ tickArena.Law zero := by
  intro h
  have hlaw := h (m := 3) (w := 1) (by decide) (by decide)
  have hbad := hlaw.2 _ hlaw.1
  change tickFormula 3 1 ≤ 0 at hbad
  exact (by decide : ¬ tickFormula 3 1 ≤ 0) hbad

def tickFamily : Registration tickArena (type_of% @family_exact_tick) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@family_exact_tick,zero,tick_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ tick_rejected
  dependence := depends

def tickRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@family_exact_tick) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FamilyFillParity.family_exact_tick.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FamilyFillParity.tickFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tickArena⟩
  objectArena := .source ⟨tickArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tickArena ⟨tickFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FamilyFillParity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.FamilyFillParity
