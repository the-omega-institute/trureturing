import LeanInformationAuditInterface.Contract.Registration
import D5.S3.HilbertOperators.HilbertBasisRayleighGap
import Reg.Support.UniverseSingleReadout

/-! The weighted moment as an observation of the input vector in a fixed weighted basis. -/

open _root_.D5.S3.HilbertOperators.HilbertBasisRayleighGap
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open scoped ENNReal InnerProductSpace NNReal lp

namespace Reg.D5.S3.HilbertOperators.HilbertBasisRayleighGap

noncomputable section

abbrev Parameters :=
  Σ K : Type, Σ H : Type, Σ c : RCLike K, Σ n : NormedAddCommGroup H,
    Σ i : @InnerProductSpace K H c n.toSeminormedAddCommGroup,
      Σ _ : @HilbertBasis ℕ K c H n i, ℕ → ℝ≥0∞

abbrev signature : Signature :=
  UniverseSingleReadout.signature Parameters (fun p => p.2.1) (fun _ => ℝ≥0∞)

def readMoment (p : Parameters) (f : p.2.1) : ℝ≥0∞ :=
  match p with
  | ⟨K, H, c, n, i, e, w⟩ => @weightedMoment K H c n i e w f

def actual : Realization signature :=
  realize signature (fun _ p f => readMoment p f) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {𝕜 H : Type} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) (w : ℕ → ℝ≥0∞) (a b : ℝ≥0)
    (_hab : a ≤ b) (_hk : w k = (a : ℝ≥0∞))
    (_htail : ∀ i, k < i → (b : ℝ≥0∞) ≤ w i)
    (f : H) (_horth : ∀ i, i < k → ⟪e i, f⟫_𝕜 = 0),
    (a : ℝ≥0∞) * ‖f‖ₑ ^ 2 +
      ((b - a : ℝ≥0) : ℝ≥0∞) * ‖f - ⟪e k, f⟫_𝕜 • e k‖ₑ ^ 2 ≤
        R.readout () ⟨𝕜, H, inferInstance, inferInstance, inferInstance, e, w⟩ f ∧
    (a < b → (weightedMoment e w f ≤ (a : ℝ≥0∞) * ‖f‖ₑ ^ 2 ↔
      f = ⟪e k, f⟫_𝕜 • e k))

private def sampleBasis : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := default

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h sampleBasis 0 (fun _ => 1) 1 1 le_rfl rfl
    (fun _ _ => le_rfl) (sampleBasis 0) (fun _ hi => (Nat.not_lt_zero _ hi).elim)).1
  simp [rejected, realize, sampleBasis.orthonormal.enorm_eq_one] at hbad

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨ℝ, ℓ²(ℕ, ℝ), inferInstance, inferInstance, inferInstance, sampleBasis, fun _ => 1⟩, 0, sampleBasis 0, ?_⟩
  change weightedMoment sampleBasis (fun _ => 1) 0 ≠
    weightedMoment sampleBasis (fun _ => 1) (sampleBasis 0)
  have h := (rayleigh_gap sampleBasis 0 (fun _ => 1) 1 1 le_rfl rfl
    (fun _ _ => le_rfl) (sampleBasis 0) (fun _ hi => (Nat.not_lt_zero _ hi).elim)).1
  have hone : 1 ≤ weightedMoment sampleBasis (fun _ => 1) (sampleBasis 0) := by
    simpa [sampleBasis.orthonormal.enorm_eq_one] using h
  simpa [weightedMoment] using (zero_lt_one.trans_le hone).ne

def evidence : Registration arena (type_of% (@rayleigh_gap)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rayleigh_gap, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rayleigh_gap) (Realization signature) Unit Unit where
  unitName := `D5.S3.HilbertOperators.HilbertBasisRayleighGap.rayleigh_gap.audit
  realizationName := `Reg.D5.S3.HilbertOperators.HilbertBasisRayleighGap.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p f => readMoment p f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.HilbertBasisRayleighGap
    definition := none
    coordinates := #[0, 1, 5, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.HilbertOperators.HilbertBasisRayleighGap
