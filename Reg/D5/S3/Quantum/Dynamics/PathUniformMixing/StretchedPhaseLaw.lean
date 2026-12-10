import D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

/-! Observe how the residue partition controls support for the phase law. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators ComplexConjugate

noncomputable section

private abbrev partitionSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℕ)

private def foldedPartition : Realization partitionSignature :=
  realize partitionSignature (fun _ pe i => foldedResidue (pe.1 ^ pe.2) i) (fun a => nomatch a)

private def singletonPartition : Realization partitionSignature :=
  realize partitionSignature (fun _ _ i => if i ≤ 2 then i else 0) (fun a => nomatch a)

private abbrev phaseArena : Arena where
  signature := partitionSignature
  Law R := ∀ {p e : ℕ} (_ : 1 < p) (_ : Odd p) (_ : 2 ≤ e),
    let h := p ^ e
    let q := p ^ (e + 1)
    let b := h / 2
    let s := p / 2
    let n : ℝ := (b : ℝ) + s
    let m : ℝ := (q / 2 : ℕ)
    let L := 2 * m / (p * n + 2 * s)
    let stretch := (1 + L) / 2
    let x := (1 - stretch * s / m) / p
    let alpha := stretch * n / (2 * m * x)
    1 < L ∧ 1 < stretch ∧ 0 < x ∧ x < 1 ∧ 0 < alpha ∧ alpha < 1 ∧
      ∃ (k : ℕ) (w : Fin k → ℝ) (z : Fin k → PathIndex q → ℂ),
        (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ (∀ a i, ‖z a i‖ = 1) ∧
        (∀ a r, 1 ≤ r → r ≤ b →
          (∏ i ∈ Finset.univ.filter (fun i : PathIndex q => R.readout () ⟨p, e⟩ i.val = r),
            z a i) = 1) ∧
        (∀ i j, i ≠ j → (∑ a, (w a : ℂ) * (z a i * conj (z a j))) = (-stretch / (2 * m) : ℝ)) ∧
        (∀ i j, (∑ a, (w a : ℂ) * (z a i * z a j)) = 0)

private theorem singletonPartition_fails : ¬ phaseArena.Law singletonPartition := by
  intro bad
  obtain ⟨_, hstretch, _, _, _, _, k, w, z, _, hmass, _, hprod, hconj, _⟩ :=
    bad (p := 3) (e := 2) (by decide) ⟨1, rfl⟩ (by decide)
  let i : PathIndex 27 := ⟨1, by decide⟩
  let j : PathIndex 27 := ⟨2, by decide⟩
  have hi : Finset.univ.filter (fun a : PathIndex 27 =>
      (if a.val ≤ 2 then a.val else 0) = 1) = {i} := by decide
  have hj : Finset.univ.filter (fun a : PathIndex 27 =>
      (if a.val ≤ 2 then a.val else 0) = 2) = {j} := by decide
  have hzi (a : Fin k) : z a i = 1 := by
    have h := hprod a 1 (by decide) (by decide)
    change (∏ i ∈ Finset.univ.filter (fun a : PathIndex 27 =>
      (if a.val ≤ 2 then a.val else 0) = 1), z a i) = 1 at h
    simpa only [hi, Finset.prod_singleton] using h
  have hzj (a : Fin k) : z a j = 1 := by
    have h := hprod a 2 (by decide) (by decide)
    change (∏ i ∈ Finset.univ.filter (fun a : PathIndex 27 =>
      (if a.val ≤ 2 then a.val else 0) = 2), z a i) = 1 at h
    simpa only [hj, Finset.prod_singleton] using h
  have h := hconj i j (by decide)
  simp only [hzi, hzj, map_one, mul_one, ← Complex.ofReal_sum, hmass,
    Complex.ofReal_inj] at h
  change (1 : ℝ) = _ / (2 * ((27 / 2 : ℕ) : ℝ)) at h
  norm_num at hstretch h

def partitionFamily :
    Registration phaseArena (type_of% @finite_stretched_phase_law) where
  actual := foldedPartition
  bridge := Iff.rfl
  variation := ⟨@finite_stretched_phase_law, singletonPartition, singletonPartition_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity _ foldedPartition singletonPartition
      singletonPartition_fails
  dependence := by
    intro i
    refine ⟨⟨3, 2⟩, 1, 2, ?_⟩
    change (1 : ℕ) ≠ 2
    decide

def partitionAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@finite_stretched_phase_law) (Realization partitionSignature) Unit Unit where
  unitName := Lean.Name.str ``finite_stretched_phase_law "__information_unit"
  realizationName := ``partitionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨phaseArena⟩
  objectArena := .source ⟨phaseArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source phaseArena ⟨partitionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize partitionSignature (fun _ pe i => foldedResidue (pe.1 ^ pe.2) i) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "arg", "body", "arg", "body", "arg",
        "body", "arg", "arg", "arg", "fn", "arg", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev squarePartitionSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

private def squareFoldedPartition : Realization squarePartitionSignature :=
  realize squarePartitionSignature (fun _ p i => foldedResidue p i) (fun a => nomatch a)

private def squareSingletonPartition : Realization squarePartitionSignature :=
  realize squarePartitionSignature (fun _ _ i => if i ≤ 2 then i else 0) (fun a => nomatch a)

private abbrev squarePhaseArena : Arena where
  signature := squarePartitionSignature
  Law R := ∀ {p : ℕ} (_ : 1 < p) (_ : Odd p),
    let q := p * p
    let b := p / 2
    let stretch : ℝ := 1 + 1 / (2 * p)
    1 < stretch ∧
      ∃ (k : ℕ) (w : Fin k → ℝ) (z : Fin k → PathIndex q → ℂ),
        (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ (∀ a i, ‖z a i‖ = 1) ∧
        (∀ a r, 1 ≤ r → r ≤ b →
          (∏ i ∈ Finset.univ.filter (fun i : PathIndex q => R.readout () p i.val = r),
            z a i) = 1) ∧
        (∀ i j, i ≠ j →
          (∑ a, (w a : ℂ) * (z a i * conj (z a j))) = (-stretch / ((p : ℝ) ^ 2 - 1) : ℝ)) ∧
        (∀ i j, (∑ a, (w a : ℂ) * (z a i * z a j)) = 0)

private theorem squareSingletonPartition_fails : ¬ squarePhaseArena.Law squareSingletonPartition := by
  intro bad
  obtain ⟨_, k, w, z, _, hmass, _, hprod, hconj, _⟩ :=
    bad (p := 5) (by decide) ⟨2, rfl⟩
  let i : PathIndex 25 := ⟨1, by decide⟩
  let j : PathIndex 25 := ⟨2, by decide⟩
  have hi : Finset.univ.filter (fun a : PathIndex 25 =>
      (if a.val ≤ 2 then a.val else 0) = 1) = {i} := by decide
  have hj : Finset.univ.filter (fun a : PathIndex 25 =>
      (if a.val ≤ 2 then a.val else 0) = 2) = {j} := by decide
  have hzi (a : Fin k) : z a i = 1 := by
    have h := hprod a 1 (by decide) (by decide)
    change (∏ i ∈ Finset.univ.filter (fun a : PathIndex 25 =>
      (if a.val ≤ 2 then a.val else 0) = 1), z a i) = 1 at h
    simpa only [hi, Finset.prod_singleton] using h
  have hzj (a : Fin k) : z a j = 1 := by
    have h := hprod a 2 (by decide) (by decide)
    change (∏ i ∈ Finset.univ.filter (fun a : PathIndex 25 =>
      (if a.val ≤ 2 then a.val else 0) = 2), z a i) = 1 at h
    simpa only [hj, Finset.prod_singleton] using h
  have h := hconj i j (by decide)
  simp only [hzi, hzj, map_one, mul_one, ← Complex.ofReal_sum, hmass, Complex.ofReal_inj] at h
  change (1 : ℝ) = -(1 + 1 / (2 * 5)) / (5 ^ 2 - 1) at h
  norm_num at h

def squarePartitionFamily :
    Registration squarePhaseArena (type_of% @finite_square_stretched_phase_law) where
  actual := squareFoldedPartition
  bridge := Iff.rfl
  variation := ⟨@finite_square_stretched_phase_law, squareSingletonPartition,
    squareSingletonPartition_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity _ squareFoldedPartition squareSingletonPartition
      squareSingletonPartition_fails
  dependence := by
    intro _
    refine ⟨5, 1, 2, ?_⟩
    change (1 : ℕ) ≠ 2
    decide

def squarePartitionAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@finite_square_stretched_phase_law) (Realization squarePartitionSignature) Unit Unit where
  unitName := Lean.Name.str ``finite_square_stretched_phase_law "__information_unit"
  realizationName := ``squarePartitionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨squarePhaseArena⟩
  objectArena := .source ⟨squarePhaseArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source squarePhaseArena ⟨squarePartitionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize squarePartitionSignature (fun _ p i => foldedResidue p i) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "body", "arg",
        "body", "arg", "body", "arg", "arg", "arg", "fn", "arg", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw
