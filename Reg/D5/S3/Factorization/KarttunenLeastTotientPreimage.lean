import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Factorization.KarttunenLeastTotientPreimage

set_option autoImplicit false

namespace Reg.D5.S3.Factorization.KarttunenLeastTotientPreimage

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ k => k.gcd k.totient) (fun e => nomatch e)

/-- The identity has a least positive preimage at every positive index. -/
def rejected : Realization signature :=
  realize signature (fun _ _ k => k) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (_hn : 1 < n),
    ∃ m : ℕ, IsLeast {k : ℕ | 0 < k ∧ R.readout () () k = n} m ∧
      n * n.maxPrimeFac ∣ m

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨m, hleast, hdvd⟩ := law 2 (by decide)
  have hm : m = 2 := hleast.1.2
  rw [hm, Nat.prime_two.maxPrimeFac_eq_self] at hdvd
  exact (by decide : ¬ (2 : ℕ) * 2 ∣ 2) hdvd

def source_registration : Registration arena
    (type_of% (@_root_.D5.S3.Factorization.KarttunenLeastTotientPreimage.result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Factorization.KarttunenLeastTotientPreimage.result,
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    refine ⟨(), 2, 4, ?_⟩
    change Nat.gcd 2 (Nat.totient 2) ≠ Nat.gcd 4 (Nat.totient 4)
    decide

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.Factorization.KarttunenLeastTotientPreimage.result)
      (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Factorization.KarttunenLeastTotientPreimage.least_preimage
  realizationName := `Reg.D5.S3.Factorization.KarttunenLeastTotientPreimage.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => k.gcd k.totient) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.KarttunenLeastTotientPreimage
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Enter the existential body, then IsLeast's Set.ofPred lambda and the equality's left side.
      path := #["body", "body", "arg", "body", "fn", "arg", "fn", "arg", "arg",
        "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Factorization.KarttunenLeastTotientPreimage
