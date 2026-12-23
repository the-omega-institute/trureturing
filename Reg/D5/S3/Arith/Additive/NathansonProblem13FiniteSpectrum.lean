import D5.S3.Arith.Additive.NathansonProblem13FiniteSpectrum
import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Information escape registration for Nathanson's finite spectrum theorem. -/

namespace Reg.D5.S3.Arith.Additive.NathansonProblem13FiniteSpectrum

open _root_.D5.S3.Arith.Additive.NathansonProblem13FiniteSpectrum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open private fold from D5.S3.Arith.Additive.NathansonProblem13FiniteSpectrum

set_option autoImplicit false
universe u

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => Set ℕ) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ h B => fold h B) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => Set.univ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (X : Set ℕ), X.Finite → 0 ∉ X → 1 ∈ X → ∀ (Q : Type u) [Infinite Q],
    ∃ A : Q → Set ℕ, (Set.range A).Infinite ∧
      X = {h | 0 < h ∧ R.readout () h (⋂ q, A q) = ⋂ q, fold h (A q)}

private theorem fold_one (B : Set ℕ) : fold 1 B = B := by
  ext x
  constructor
  · rintro ⟨f, hf, hsum⟩
    have eq : f 0 = x := by simpa [Fin.sum_univ_one] using hsum
    exact eq ▸ hf 0
  · intro hx
    exact ⟨fun _ => x, fun _ => hx, by simp⟩

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  have hone : (1 : ℕ) ∈ ({1} : Set ℕ) := rfl
  obtain ⟨A, hA, hspectrum⟩ := law {1} (Set.finite_singleton 1) (by simp) hone (ULift.{u} ℕ)
  rw [hspectrum] at hone
  have hfull : Set.univ = ⋂ q, A q := by
    have honeEq := hone.2
    change (Set.univ : Set ℕ) = ⋂ q, fold 1 (A q) at honeEq
    simpa only [fold_one] using honeEq
  have hall (q : ULift.{u} ℕ) : A q = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iInter.mp (hfull ▸ Set.mem_univ x) q
  have hfinite : (Set.range A).Finite := (Set.finite_singleton Set.univ).subset (by
    rintro _ ⟨q, rfl⟩
    exact Set.mem_singleton_iff.mpr (hall q))
  exact hA hfinite

def family : Registration arena.{u} (type_of% (@result.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result.{u}, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change fold 1 ∅ ≠ fold 1 {0}
    simp [fold_one]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@result.{u}) (Realization signature) Type Unit where
  unitName := `D5.S3.Arith.Additive.NathansonProblem13FiniteSpectrum.result.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.NathansonProblem13FiniteSpectrum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ h B => fold h B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some (Set ℕ)
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.NathansonProblem13FiniteSpectrum
    definition := none
    coordinates := #[7]
    readouts := #[{
      -- Enter the quantifiers and select the left sumset in the spectrum equality.
      path := #["body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Additive.NathansonProblem13FiniteSpectrum
