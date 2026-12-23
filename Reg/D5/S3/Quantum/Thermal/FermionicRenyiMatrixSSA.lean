import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Thermal.FermionicRenyiMatrixSSA
import Reg.Support.DependentFamily

/-! Source-bound whole-family audits of the spectral matrix entropy. -/

namespace Reg.D5.S3.Quantum.Thermal.FermionicRenyiMatrixSSA

open _root_.D5.S3.Quantum.Thermal.FermionicRenyiMatrixSSA
open _root_.D5.S3.Quantum.Analysis.FermionicRenyiStieltjes.PositiveKernel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory
open scoped ComplexOrder

noncomputable section
universe u

structure Input where
  Index : Type u
  finite : Fintype Index
  decidable : DecidableEq Index
  matrix : Matrix Index Index ℂ

attribute [instance] Input.finite Input.decidable

abbrev signature : Signature where
  Params := Input.{u}
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p α => spectralEntropy α p.matrix) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p α => spectralEntropy α p.matrix + 1) (fun e => nomatch e)

private lemma empty_entropy {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (α : ℝ) (H : Matrix ι ι ℂ) : spectralEntropy α H = 0 := by
  unfold spectralEntropy
  split_ifs <;> simp

private lemma zero_entropy {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ℝ) :
    spectralEntropy α (0 : Matrix ι ι ℂ) =
      (1 / 2 : ℝ) * ((Fintype.card ι : ℝ) * renyiFunction α 0) := by
  have hH : (0 : Matrix ι ι ℂ).IsHermitian := Matrix.isHermitian_zero
  have he : hH.eigenvalues = 0 := hH.eigenvalues_eq_zero_iff.mpr rfl
  rw [spectralEntropy, dite_eq_left hH]
  simp [he]

theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨⟨ULift.{u} Unit, inferInstance, inferInstance, 0⟩, 0, 1, ?_⟩
  change spectralEntropy 0 (0 : Matrix (ULift.{u} Unit) _ ℂ) ≠ spectralEntropy 1 0
  rw [zero_entropy, zero_entropy]
  have hz0 : renyiFunction 0 0 = Real.log 2 := by norm_num [renyiFunction]
  have hz1 : renyiFunction 1 0 = 0 := by simp [renyiFunction]
  rw [hz0, hz1]
  simp only [Fintype.card_unique, Nat.cast_one, one_mul,
    mul_zero]
  exact mul_ne_zero (by norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

private lemma sensitivity (law : Realization signature.{u} → Prop) (hbad : ¬ law rejected) :
    Sensitivity ⟨signature, law⟩ actual := by
  constructor
  · intro i
    refine ⟨rejected, ?_, rfl, hbad⟩
    intro j hj
    exact (hj (Subsingleton.elim j i)).elim
  · intro e
    exact nomatch e

abbrev mixture_arena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ},
    IsContraction H → ∀ {α : ℝ}, 0 < α → α < 1 →
      IntegrableOn (fun x => renyiWeight α x * logPencil H x) (Set.Ioo 0 1) ∧
        R.readout () ⟨ι, inferInstance, inferInstance, H⟩ α =
          (Fintype.card ι : ℝ) / 2 * Real.log 2 +
            (1 / 2 : ℝ) * ∫ x in Set.Ioo (0 : ℝ) 1, renyiWeight α x * logPencil H x

theorem mixture_rejected : ¬ mixture_arena.{u}.Law rejected := by
  intro h
  have hc : IsContraction (0 : Matrix (ULift.{u} (Fin 0)) _ ℂ) := by
    simp [IsContraction, Matrix.PosSemidef.one]
  have hh := (h hc (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).2
  change spectralEntropy _ (0 : Matrix (ULift.{u} (Fin 0)) _ ℂ) + 1 = _ at hh
  simp [empty_entropy, logPencil, Matrix.det_isEmpty] at hh

def mixture_source : Registration mixture_arena.{u} (mixture_arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨by
    intro ι _ _ H hH α hα0 hα1
    exact entropy_mixture hH hα0 hα1, rejected, mixture_rejected⟩
  sensitivity := sensitivity _ mixture_rejected
  dependence := dependence

abbrev ssa_arena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} [DecidableEq ι] {H : Matrix ι ι ℂ},
    IsContraction H → ∀ (A B C : Finset ι),
      Disjoint A B → Disjoint A C → Disjoint B C → ∀ {α : ℝ}, 0 < α → α < 1 →
        spectralEntropy α (H.submatrix (Subtype.val : ↥(A ∪ B ∪ C) → ι) Subtype.val) +
            R.readout () ⟨↥B, inferInstance, inferInstance,
              H.submatrix Subtype.val Subtype.val⟩ α ≤
          spectralEntropy α (H.submatrix (Subtype.val : ↥(A ∪ B) → ι) Subtype.val) +
            spectralEntropy α (H.submatrix (Subtype.val : ↥(B ∪ C) → ι) Subtype.val)

theorem ssa_rejected : ¬ ssa_arena.{u}.Law rejected := by
  intro h
  have hc : IsContraction (0 : Matrix (ULift.{u} (Fin 0)) _ ℂ) := by
    simp [IsContraction, Matrix.PosSemidef.one]
  have hh := h hc ∅ ∅ ∅ (by simp) (by simp) (by simp)
    (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  change spectralEntropy _ _ + (spectralEntropy _ _ + 1) ≤ _ at hh
  simp [empty_entropy] at hh
  norm_num at hh

def ssa_source : Registration ssa_arena.{u} (ssa_arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨by
    intro ι _ H hH A B C hAB hAC hBC α hα0 hα1
    exact strong_subadditivity hH A B C hAB hAC hBC hα0 hα1, rejected, ssa_rejected⟩
  sensitivity := sensitivity _ ssa_rejected
  dependence := dependence

def mixture_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@entropy_mixture.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Thermal.FermionicRenyiMatrixSSA.mixture
  realizationName := `Reg.D5.S3.Quantum.Thermal.FermionicRenyiMatrixSSA.mixture_source
  realizationSource := none
  generated := false
  arena := .source ⟨mixture_arena⟩
  objectArena := .source ⟨mixture_arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source mixture_arena ⟨mixture_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p α => spectralEntropy α p.matrix) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Thermal.FermionicRenyiMatrixSSA
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def ssa_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@strong_subadditivity.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Thermal.FermionicRenyiMatrixSSA.ssa
  realizationName := `Reg.D5.S3.Quantum.Thermal.FermionicRenyiMatrixSSA.ssa_source
  realizationSource := none
  generated := false
  arena := .source ⟨ssa_arena⟩
  objectArena := .source ⟨ssa_arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ssa_arena ⟨ssa_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p α => spectralEntropy α p.matrix) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Thermal.FermionicRenyiMatrixSSA
    definition := none
    coordinates := #[0, 1, 2, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.Thermal.FermionicRenyiMatrixSSA
