import D5.S3.Combinatorics.PerfectMatchings.JohnsonMatchingBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.PerfectMatchings.JohnsonMatchingBound

open _root_.D5.S3.Combinatorics.PerfectMatchings.JohnsonMatchingBound
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S0.Certificates.Combinatorics.DeformedJucysMurphyNoncommutation (P e)
open _root_.D5.S0.Certificates.Combinatorics.NormalizedPfaffianCount (Pos lowerEndpoints)
open _root_.D5.S0.Certificates.IshikawaKoutschanMotzkinPfaffianRefutation
  (pfaffian normalizedListings)

noncomputable section

abbrev signature := Reg.Support.SingleDependentReadout.signature
  (Σ _ : ℕ, ℝ → ℝ) (fun z => Pos z.1 → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ z x => pfaffian (kernelSkew z.2 x)) (fun a => nomatch a)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ) (f : ℝ → ℝ)
    (_hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (_hanti : AntitoneOn f (Set.Ioi 0))
    (_hlog : ConvexOn ℝ (Set.Ioi 0) (fun t => Real.log (f t)))
    (x : Pos k → ℝ) (_hx : StrictMono x) (p : P k),
    (∏ a : lowerEndpoints p, f (x (p.val a.val) - x a.val)) ≤ R.readout () ⟨k, f⟩ x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let x : Pos 0 → ℝ := Fin.elim0
  have hx : StrictMono x := fun i => Fin.elim0 i
  have hlog : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun _ : ℝ => Real.log (1 : ℝ)) :=
    convexOn_const _ (convex_Ioi _)
  have hbad := h 0 (fun _ => 1) (by simp) (fun _ _ _ _ _ => le_rfl) hlog x hx (e 0)
  change (∏ _ : lowerEndpoints (e 0), (1 : ℝ)) ≤ 0 at hbad
  norm_num at hbad

private theorem pfaffian_two (A : Matrix (Pos 1) (Pos 1) ℝ) : pfaffian A = A 0 1 := by
  unfold pfaffian
  have h : normalizedListings 1 = {1} := by decide
  rw [h, Finset.sum_singleton]
  simp

private theorem dependence : ObservationalDependence signature actual := by
  intro a
  let x : Pos 1 → ℝ := fun i => i.val
  let y : Pos 1 → ℝ := fun _ => 0
  refine ⟨⟨1, id⟩, x, y, ?_⟩
  change pfaffian (kernelSkew id x) ≠ pfaffian (kernelSkew id y)
  rw [pfaffian_two, pfaffian_two]
  have h : (0 : Pos 1) < 1 := by decide
  norm_num [kernelSkew, x, y, h, Fin.val_one]

def family : Registration arena (type_of% (@johnson_conjecture_7_1)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨johnson_conjecture_7_1, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@johnson_conjecture_7_1) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.PerfectMatchings.JohnsonMatchingBound.johnson_conjecture_7_1.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.PerfectMatchings.JohnsonMatchingBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ z x => pfaffian (kernelSkew z.2 x)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PerfectMatchings.JohnsonMatchingBound
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Combinatorics.PerfectMatchings.JohnsonMatchingBound
