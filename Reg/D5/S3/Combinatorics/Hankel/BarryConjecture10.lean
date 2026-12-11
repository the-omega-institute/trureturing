import D5.S3.Combinatorics.Hankel.BarryConjecture10
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The determinant observation in Barry's all-index integer Hankel theorem. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Hankel.BarryConjecture10

open _root_.D5.S3.Combinatorics.Hankel.BarryConjecture10
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun n => Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ _ A => A.det) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : ℕ,
    r.readout () n (Matrix.of (fun i j : Fin (n + 1) => PowerSeries.coeff (i.val + j.val)
      (1 - PowerSeries.X * PowerSeries.subst (PowerSeries.X ^ 2)
        (PowerSeries.invOfUnit rueppel 1)))) =
      if n % 4 = 0 then 1 else if n % 4 = 3 then 0 else -1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h 0
  change (0 : ℤ) = 1 at h0
  exact zero_ne_one h0

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, 0, 1, ?_⟩
  change (0 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℤ).det ≠
    (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℤ).det
  norm_num

def family : Registration arena (type_of% (@barry_conjecture_10)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@barry_conjecture_10, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@barry_conjecture_10) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Hankel.BarryConjecture10.barry_conjecture_10.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Hankel.BarryConjecture10.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.det) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.BarryConjecture10
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Combinatorics.Hankel.BarryConjecture10
