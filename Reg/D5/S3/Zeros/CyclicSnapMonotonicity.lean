import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.CyclicSnapMonotonicity
import Reg.Support.DependentFamily

/-! Dependent-family registration of the two rate evaluations in cyclic-snap monotonicity. -/

open _root_.CyclicSnapMonotonicity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Zeros.CyclicSnapMonotonicity

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law R := ∀ N : ℕ, 3 ≤ N → R.readout true () N < R.readout false () (N + 1)

private def actual : Realization signature :=
  realize signature (fun _ _ N => C_N N) (fun e => nomatch e)

private def rejected (i : Bool) : Realization signature :=
  realize signature (fun j _ N => if j = i then C_N (if i then 4 else 3) else C_N N)
    (fun e => nomatch e)

private theorem rejected_law (i : Bool) : ¬ arena.Law (rejected i) := by
  intro law
  have test := law 3 (Nat.le_refl 3)
  cases i <;> simp [rejected, realize] at test

def sourceRegistration : Registration arena (type_of% (@C_N_lt_succ)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨C_N_lt_succ, rejected true, rejected_law true⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected i, ?_, rfl, rejected_law i⟩
      intro j hj
      funext p N
      change C_N N = if j = i then C_N (if i then 4 else 3) else C_N N
      rw [if_neg hj]
    · intro e
      exact nomatch e
  dependence := by
    intro i
    exact ⟨(), (3 : ℕ), (4 : ℕ), (C_N_lt_succ 3 (Nat.le_refl 3)).ne⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@C_N_lt_succ)
    (type_of% (realize signature (fun _ _ N => C_N N) (fun e => nomatch e)))
    Unit Unit := {
  unitName := `CyclicSnapMonotonicity.C_N_lt_succ.information_unit,
  realizationName := `Reg.D5.S3.Zeros.CyclicSnapMonotonicity.sourceRegistration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨arena⟩,
  objectArena := .source ⟨arena⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source arena ⟨sourceRegistration⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize signature (fun _ _ N => C_N N) (fun e => nomatch e)),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S3.Zeros.CyclicSnapMonotonicity,
    definition := none,
    coordinates := #[],
    readouts := #[
      { path := #["body", "body", "fn", "arg"], stateBinder := 0,
        functionOperand := false, stateOperand := none, booleanPredicate := false },
      { path := #["body", "body", "arg"], stateBinder := 0,
        functionOperand := false, stateOperand := some #["arg"], booleanPredicate := false }
    ] },
  continuation := .unknown,
  familyRecord := none,
  options := #[] }

end

end Reg.D5.S3.Zeros.CyclicSnapMonotonicity
