import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of bath radius and negativity. -/

namespace Reg.D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceRight)
open _root_.ExactQubitBathErasure (TwoQubits biasedQubit supportedInput bathHeat
  IsRankTwoProjection thermalSpectrumState supported_unitary_orbit_iff)
open _root_.QubitBathPartialTransposeSpectrum (bathBlochRadius bathBlochRadius_heat_iff
  negativity_heat_range negativity_eq partialTranspose_spectrum)
open _root_.D5.S3.QuantumBounds.NegativityReductionInclusionRefutation (negativity)
open _root_.QubitBathHeatOptimality (signed_bias_witness)
open _root_.D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open _root_.D5.S3.Quantum.Entanglement.StructuredNegativityCoincidenceRefutation (eigenvalues)
open LeanInformationAudit Matrix Unitary

set_option autoImplicit false
noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => TwoQubits) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ ρ => bathBlochRadius ρ) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r s Δ Q b : ℝ}, 0 ≤ s → s ≤ r → 0 < Δ →
    ((∃ ρ : TwoQubits, (∃ U : unitary TwoQubits, conjStarAlgAut ℂ _ U (supportedInput r) = ρ) ∧
      partialTraceRight ρ = biasedQubit s ∧ bathHeat Δ r ρ = Q ∧ R.readout () () ρ = b) ↔
      b ∈ Set.Icc |r - 2 * Q / Δ| (r - s))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hends : (1 / 2 : ℝ) ∈ Set.Icc |1 - 2 * (1 / 2) / 1| (1 - 1 / 2) := by norm_num
  obtain ⟨ρ, _, _, _, heq⟩ :=
    (h (r := 1) (s := 1 / 2) (Δ := 1) (Q := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)).2 hends
  change (0 : ℝ) = 1 / 2 at heq
  norm_num at heq

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  have attain {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1 / 2) :
      ∃ ρ, bathBlochRadius ρ = b := by
    have hb : b ∈ Set.Icc |1 - 2 * (1 / 2) / 1| (1 - 1 / 2) := by
      refine ⟨?_, ?_⟩ <;> norm_num <;> assumption
    obtain ⟨ρ, _, _, _, heq⟩ :=
      (bathBlochRadius_heat_iff (r := 1) (s := 1 / 2) (Δ := 1) (Q := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)).2 hb
    exact ⟨ρ, heq⟩
  obtain ⟨ρ₀, h₀⟩ := attain (b := 0) (by norm_num) (by norm_num)
  obtain ⟨ρ₁, h₁⟩ := attain (b := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨(), ρ₀, ρ₁, ?_⟩
  change bathBlochRadius ρ₀ ≠ bathBlochRadius ρ₁
  rw [h₀, h₁]
  norm_num

def source_registration : Registration arena (type_of% @bathBlochRadius_heat_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bathBlochRadius_heat_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bathBlochRadius_heat_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ρ => bathBlochRadius ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev negativitySignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => TwoQubits) (fun _ => ℝ)

private def actualNegativity : Realization negativitySignature :=
  realize negativitySignature (fun _ _ ρ => negativity ρ) (fun e => nomatch e)

private def zeroNegativity : Realization negativitySignature :=
  realize negativitySignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem central_negativity_range :
    {n : ℝ | ∃ ρ : TwoQubits, (∃ U : unitary TwoQubits,
      conjStarAlgAut ℂ _ U (supportedInput 1) = ρ) ∧
      partialTraceRight ρ = biasedQubit (1 / 2) ∧ bathHeat 1 1 ρ = 1 / 2 ∧
      negativity ρ = n} = Set.Icc 0 ((Real.sqrt 2 - 1) / 4) := by
  have hsqrt : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h := negativity_heat_range (r := 1) (s := 1 / 2) (Δ := 1) (Q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  rw [show (1 : ℝ) ^ 2 + 4 * (1 / 2) * (1 - 1 / 2) = 2 by norm_num] at h
  simpa [max_eq_right (sub_nonneg.mpr hsqrt.le)] using h

private theorem central_negativity_upper_pos : 0 < (Real.sqrt 2 - 1) / 4 := by
  have hsqrt : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

private theorem central_negativity_upper_attained :
    ∃ ρ : TwoQubits, (∃ U : unitary TwoQubits, conjStarAlgAut ℂ _ U (supportedInput 1) = ρ) ∧
      partialTraceRight ρ = biasedQubit (1 / 2) ∧ bathHeat 1 1 ρ = 1 / 2 ∧
      negativity ρ = (Real.sqrt 2 - 1) / 4 := by
  exact (Set.ext_iff.mp central_negativity_range _).mpr ⟨central_negativity_upper_pos.le, le_rfl⟩

private theorem negativity_dependence :
    ObservationalDependence negativitySignature actualNegativity := by
  intro _
  obtain ⟨ρ₀, _, _, _, h₀⟩ := (Set.ext_iff.mp central_negativity_range 0).mpr
    ⟨le_rfl, central_negativity_upper_pos.le⟩
  obtain ⟨ρ₁, _, _, _, h₁⟩ := central_negativity_upper_attained
  refine ⟨(), ρ₀, ρ₁, ?_⟩
  change negativity ρ₀ ≠ negativity ρ₁
  rw [h₀, h₁]
  exact central_negativity_upper_pos.ne

namespace NegativityHeatRange

private abbrev arena : Arena where
  signature := negativitySignature
  Law R := ∀ {r s Δ Q : ℝ}, 0 ≤ s → s ≤ r → r ≤ 1 → 0 < Δ →
    Δ * s / 2 ≤ Q → Q ≤ Δ * (r - s / 2) →
    let f := fun b : ℝ => max 0 (Real.sqrt (r ^ 2 + 4 * s * b) - 1) / 4
    {n : ℝ | ∃ ρ : TwoQubits, (∃ U : unitary TwoQubits,
      conjStarAlgAut ℂ _ U (supportedInput r) = ρ) ∧
      partialTraceRight ρ = biasedQubit s ∧ bathHeat Δ r ρ = Q ∧ R.readout () () ρ = n} =
    Set.Icc (f |r - 2 * Q / Δ|) (f (r - s))

private theorem rejected_law : ¬ arena.Law zeroNegativity := by
  intro h
  have hcent := h (r := 1) (s := 1 / 2) (Δ := 1) (Q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hend : (Real.sqrt 2 - 1) / 4 ∈
      Set.Icc (max 0 (Real.sqrt (1 ^ 2 + 4 * (1 / 2) * |1 - 2 * (1 / 2) / 1|) - 1) / 4)
        (max 0 (Real.sqrt (1 ^ 2 + 4 * (1 / 2) * (1 - 1 / 2)) - 1) / 4) := by
    have hsqrt : 0 ≤ Real.sqrt 2 - 1 := by linarith [central_negativity_upper_pos]
    norm_num [max_eq_right hsqrt, central_negativity_upper_pos.le]
  obtain ⟨ρ, _, _, _, heq⟩ := (Set.ext_iff.mp hcent _).mpr hend
  exact central_negativity_upper_pos.ne' heq.symm

def source_registration : Registration arena (type_of% @negativity_heat_range) where
  actual := actualNegativity
  bridge := Iff.rfl
  variation := ⟨@negativity_heat_range, zeroNegativity, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actualNegativity zeroNegativity rejected_law
  dependence := negativity_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@negativity_heat_range) (Realization negativitySignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum.NegativityHeatRange.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum.NegativityHeatRange.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ρ => negativity ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end NegativityHeatRange

namespace NegativityEq

private abbrev arena : Arena where
  signature := negativitySignature
  Law R := ∀ {r s : ℝ} {P : TwoQubits}, IsRankTwoProjection P →
    0 ≤ s → 0 ≤ r → r ≤ 1 →
    partialTraceRight (thermalSpectrumState r P) = biasedQubit s →
    let ρ := thermalSpectrumState r P
    R.readout () () ρ = max 0 (Real.sqrt (r ^ 2 + 4 * s * bathBlochRadius ρ) - 1) / 4

private theorem rejected_law : ¬ arena.Law zeroNegativity := by
  intro h
  obtain ⟨ρ, hU, hS, _, hN⟩ := central_negativity_upper_attained
  obtain ⟨P, hP, rfl⟩ := (supported_unitary_orbit_iff 1 ρ).1 hU
  have hzero := h hP (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) le_rfl hS
  have hactual := negativity_eq hP (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) le_rfl hS
  exact central_negativity_upper_pos.ne' (hN.symm.trans (hactual.trans hzero.symm))

def source_registration : Registration arena (type_of% @negativity_eq) where
  actual := actualNegativity
  bridge := Iff.rfl
  variation := ⟨@negativity_eq, zeroNegativity, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actualNegativity zeroNegativity rejected_law
  dependence := negativity_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@negativity_eq) (Realization negativitySignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum.NegativityEq.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum.NegativityEq.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ρ => negativity ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end NegativityEq

namespace PartialTransposeSpectrum

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => TwoQubits) (fun _ => Multiset ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ T => eigenvalues T) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r s : ℝ} {P : TwoQubits}, IsRankTwoProjection P →
    partialTraceRight (thermalSpectrumState r P) = biasedQubit s →
    let ρ := thermalSpectrumState r P
    let b := bathBlochRadius ρ
    let p := Real.sqrt (r ^ 2 + 4 * s * b)
    let q := Real.sqrt (r ^ 2 - 4 * s * b)
    R.readout () () (partialTranspose ρ) = {(1 + p) / 4, (1 - p) / 4, (1 + q) / 4, (1 - q) / 4}

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨P, hP, hS, _⟩ := signed_bias_witness (r := 0) (s := 0) (y := 0)
    (by norm_num) (by norm_num)
  have he := h hP hS
  change (0 : Multiset ℝ) = _ at he
  have hc := congrArg Multiset.card he
  simp [Multiset.insert_eq_cons] at hc

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨P₀, hP₀, hS₀, _⟩ := signed_bias_witness (r := 0) (s := 0) (y := 0)
    (by norm_num) (by norm_num)
  obtain ⟨P₁, hP₁, hS₁, _⟩ := signed_bias_witness (r := 1) (s := 0) (y := 0)
    (by norm_num) (by norm_num)
  have h₀ := partialTranspose_spectrum hP₀ hS₀
  have h₁ := partialTranspose_spectrum hP₁ hS₁
  norm_num at h₀ h₁
  refine ⟨(), partialTranspose (thermalSpectrumState 0 P₀),
    partialTranspose (thermalSpectrumState 1 P₁), ?_⟩
  change eigenvalues _ ≠ eigenvalues _
  rw [h₀, h₁]
  intro he
  have hm := congrArg (fun m : Multiset ℝ => (0 : ℝ) ∈ m) he
  norm_num at hm

def source_registration : Registration arena (type_of% @partialTranspose_spectrum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@partialTranspose_spectrum, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@partialTranspose_spectrum) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum.PartialTransposeSpectrum.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum.PartialTransposeSpectrum.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ T => eigenvalues T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end PartialTransposeSpectrum

end

end Reg.D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum
