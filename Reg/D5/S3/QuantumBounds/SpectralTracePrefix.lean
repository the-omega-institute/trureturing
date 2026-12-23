import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.QuantumBounds.SpectralTracePrefix

/-! Source observations for the Hermitian trace deficit and prefix identity. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuantumBounds.SpectralTracePrefix

open _root_.D5.S3.QuantumBounds.SpectralTracePrefix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

universe u
noncomputable section

private abbrev Singleton := ULift.{u} (Fin 1)
private abbrev entry : Singleton.{u} := ⟨0⟩

private theorem identity_trace : (1 : Matrix Singleton.{u} Singleton.{u} ℝ).trace = 1 := by
  simp [Singleton, Matrix.trace_one]

private theorem identity_eigenvalue (i : Singleton.{u}) :
    (Matrix.isHermitian_one (n := Singleton.{u}) (α := ℝ)).eigenvalues i = 1 := by
  have h := (Matrix.isHermitian_one (n := Singleton.{u}) (α := ℝ)).trace_eq_sum_eigenvalues
  rw [identity_trace, Finset.sum_eq_single i (fun j _ hj => (hj (Subsingleton.elim j i)).elim)
    (fun hi => (hi (Finset.mem_univ i)).elim)] at h
  exact h.symm

namespace Deficit

private abbrev signature : Signature where
  Params := Σ ι : Type u, Σ _ : Fintype ι, DecidableEq ι
  State p := Matrix p.1 p.1 ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe : ∀ role p, signature.{u}.State p → signature.{u}.Output role p :=
  fun _ p A =>
    letI := p.2.1
    letI := p.2.2
    (A ^ (2 : ℕ)).trace

private def actual : Realization signature.{u} :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Observe the square trace in the exact deficit equation. -/
private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} [f : Fintype ι] [d : DecidableEq ι]
      {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (r : ι) (_hr : hA.eigenvalues r = 1),
    let M := (1 + Real.sqrt (Fintype.card ι : ℝ)) / 2
    M * R.readout () ⟨ι, f, d⟩ A - A.trace =
      M * (∑ j ∈ Finset.univ.erase r, (hA.eigenvalues j - 1 / (2 * M)) ^ 2) ∧
    A.trace ≤ M * (A ^ 2).trace ∧
    (A.trace = M * (A ^ 2).trace ↔ ∀ j ≠ r, hA.eigenvalues j = 1 / (2 * M))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law (ι := Singleton.{u}) Matrix.isHermitian_one entry (identity_eigenvalue entry)).1
  have herase : (Finset.univ.erase (entry : Singleton.{u})) = ∅ := by
    ext i
    simp [Subsingleton.elim i (entry : Singleton.{u})]
  rw [herase, Finset.sum_empty] at h
  simp [rejected, realize] at h

def source : Registration arena.{u} (type_of% (@matrix_deficit.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@matrix_deficit.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j role)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro role
    refine ⟨⟨Singleton.{u}, inferInstance, inferInstance⟩, 0, 1, ?_⟩
    change ((0 : Matrix Singleton.{u} Singleton.{u} ℝ) ^ (2 : ℕ)).trace ≠
      ((1 : Matrix Singleton.{u} Singleton.{u} ℝ) ^ (2 : ℕ)).trace
    simp


def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@matrix_deficit.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.QuantumBounds.SpectralTracePrefix.matrix_deficit.__information_unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.SpectralTracePrefix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Deficit

namespace Prefix

private abbrev signature : Signature where
  Params := Σ ι : Type u, Fintype ι
  State p := Matrix p.1 p.1 ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe : ∀ role p, signature.{u}.State p → signature.{u}.Output role p :=
  fun _ p A => @Matrix.trace p.1 ℝ p.2 _ A

private def actual : Realization signature.{u} :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Observe the terminal normalized trace in the prefix identity. -/
private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} [f : Fintype ι] [DecidableEq ι] {k : ℕ}
      (A : Fin (k + 1) → Matrix ι ι ℝ) (hA : ∀ i, (A i).IsHermitian)
      (r : Fin (k + 1) → ι) (_hr : ∀ i, (hA i).eigenvalues (r i) = 1)
      (_hspec : ∀ i j, (hA i).eigenvalues j ∈ Set.Icc (0 : ℝ) 1)
      (s₀ : ℝ) (_hs₀ : 0 < s₀) (loss : Fin (k + 1) → ℝ)
      (_hfirst : loss 0 * (A 0).trace = s₀)
      (_hstep : ∀ i : Fin k, loss i.succ * (A i.succ).trace = (A i.castSucc ^ 2).trace),
    let M := (1 + Real.sqrt (Fintype.card ι : ℝ)) / 2
    s₀ * (∏ i, (loss i)⁻¹) =
      R.readout () ⟨ι, f⟩ (A (Fin.last k)) *
        (∏ i : Fin k, (A i.castSucc).trace / (A i.castSucc ^ 2).trace) ∧
    s₀ * (∏ i, (loss i)⁻¹) ≤ (Fintype.card ι : ℝ) * M ^ k

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  have h := law (ι := Singleton.{u}) (k := 0) (fun _ => 1)
    (fun _ => Matrix.isHermitian_one) (fun _ => entry)
    (fun _ => identity_eigenvalue entry)
    (fun _ j => by simp [identity_eigenvalue]) 1 zero_lt_one (fun _ => 1)
    (by simp) Fin.elim0
  simpa [rejected, realize] using h.1

def source : Registration arena.{u} (type_of% (@matrix_prefix.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@matrix_prefix.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨rejected, fun j h => (h (Subsingleton.elim j role)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro role
    refine ⟨⟨Singleton.{u}, inferInstance⟩, 0, 1, ?_⟩
    change (0 : Matrix Singleton.{u} Singleton.{u} ℝ).trace ≠
      (1 : Matrix Singleton.{u} Singleton.{u} ℝ).trace
    simp


def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@matrix_prefix.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.QuantumBounds.SpectralTracePrefix.matrix_prefix.__information_unit
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.SpectralTracePrefix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Prefix

end
end Reg.D5.S3.QuantumBounds.SpectralTracePrefix
