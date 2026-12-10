import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression

open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Factor) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ G => (compression G * compression G).trace) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model :=
    IsGreatest {q : ℝ | ∃ G : Factor, NormComposing G ∧ model.readout () () G = q} (89 / 625)

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro h
  obtain ⟨G, _, hq⟩ := h.1
  change (0 : ℝ) = 89 / 625 at hq
  norm_num at hq

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨G, _, hq⟩ := sharp_compression_purity.1
  refine ⟨(), 0, G, ?_⟩
  change (compression 0 * compression 0).trace ≠ (compression G * compression G).trace
  change (compression G * compression G).trace = 89 / 625 at hq
  have hzero : compression 0 = 0 := by
    unfold compression
    have hsub : (0 : Factor).submatrix id (Prod.map Sum.inl Sum.inl) =
        (0 : Matrix (Fin 8) (Fin 5 × Fin 5) ℝ) := rfl
    change (25 : ℝ)⁻¹ •
      (((0 : Factor).submatrix id (Prod.map Sum.inl Sum.inl))ᵀ *
        (0 : Factor).submatrix id (Prod.map Sum.inl Sum.inl)) = 0
    rw [hsub]
    simp
  rw [hzero, hq]
  norm_num

def source : Registration arena (type_of% @sharp_compression_purity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_compression_purity, rejected, rejects_zero⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sharp_compression_purity) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression.sharp_compression_purity.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => (compression G * compression G).trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression.SingletHerald

open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Matrix Complex
open scoped ComplexOrder Kronecker

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev Filters := Matrix (Fin 5) (Fin 2) ℂ
private abbrev Output := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Filters (fun _ => Filters) (fun _ => Output)

/- Read the exact closed input operand from the compiled owner statement. -/
open Lean Elab Term in
elab "heraldInput%" : term => do
  let info ← getConstInfo `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression.optimal_singlet_herald
  let .letE `input _ value _ _ := info.type | throwError "Expected the canonical input let"
  return value

private def actual : Realization signature :=
  realize signature (fun _ A B => (A ⊗ₖ B)ᴴ * heraldInput% * (A ⊗ₖ B)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ A B => (1 / 25 : ℂ) • ((Aᴴ * A) ⊗ₖ (Bᴴ * B))) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let _input := heraldInput%
    let w := fun q : Fin 2 × Fin 2 => (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) q.1 q.2
    IsGreatest {p : ℝ | ∃ (A B : Filters) (t : ℂ),
      let S := R.readout () A B
      (1 - Aᴴ * A).PosSemidef ∧ (1 - Bᴴ * B).PosSemidef ∧
        S = t • (fun a b => w a * w b : Output) ∧ p = S.trace.re} (4 / 25 : ℝ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨A, B, t, _, _, hs, hp⟩ := h.1
  let a₀ := (Aᴴ * A) 0 0
  let a₁ := (Aᴴ * A) 1 1
  let b₀ := (Bᴴ * B) 0 0
  let b₁ := (Bᴴ * B) 1 1
  let w := fun q : Fin 2 × Fin 2 => (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) q.1 q.2
  change (1 / 25 : ℂ) • ((Aᴴ * A) ⊗ₖ (Bᴴ * B)) = t • (fun a b => w a * w b : Output) at hs
  have h₀₀ := congr_fun (congr_fun hs (0, 0)) (0, 0)
  have h₀₁ := congr_fun (congr_fun hs (0, 1)) (0, 1)
  have h₁₀ := congr_fun (congr_fun hs (1, 0)) (1, 0)
  simp [w] at h₀₀ h₀₁ h₁₀
  change (25 : ℂ)⁻¹ * (a₀ * b₁) = t at h₀₁
  change (25 : ℂ)⁻¹ * (a₁ * b₀) = t at h₁₀
  have ht : t = 0 := by
    rcases h₀₀ with ha | hb
    · change a₀ = 0 at ha
      rw [ha, zero_mul, mul_zero] at h₀₁
      exact h₀₁.symm
    · change b₀ = 0 at hb
      rw [hb, mul_zero, mul_zero] at h₁₀
      exact h₁₀.symm
  rw [ht, zero_smul] at hs
  change (4 / 25 : ℝ) = ((1 / 25 : ℂ) • ((Aᴴ * A) ⊗ₖ (Bᴴ * B))).trace.re at hp
  rw [hs] at hp
  change (4 / 25 : ℝ) = (0 : Output).trace.re at hp
  norm_num at hp

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  obtain ⟨A, B, t, _, _, _, hp⟩ := optimal_singlet_herald.1
  refine ⟨A, 0, B, ?_⟩
  intro he
  change ((A ⊗ₖ (0 : Filters))ᴴ * heraldInput% * (A ⊗ₖ (0 : Filters))) =
    (A ⊗ₖ B)ᴴ * heraldInput% * (A ⊗ₖ B) at he
  have hzero : ((A ⊗ₖ (0 : Filters))ᴴ * heraldInput% * (A ⊗ₖ (0 : Filters))) = 0 := by simp
  change (4 / 25 : ℝ) = ((A ⊗ₖ B)ᴴ * heraldInput% * (A ⊗ₖ B)).trace.re at hp
  rw [← he, hzero] at hp
  change (4 / 25 : ℝ) = (0 : Output).trace.re at hp
  norm_num at hp

def source : Registration arena (type_of% @optimal_singlet_herald) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨optimal_singlet_herald, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@optimal_singlet_herald) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression.optimal_singlet_herald.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression.SingletHerald.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ A B => (A ⊗ₖ B)ᴴ * heraldInput% * (A ⊗ₖ B)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "value"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end
end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression.SingletHerald
