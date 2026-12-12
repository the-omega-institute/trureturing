import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthPairTail
import Reg.Support.SingleDependentReadout

/-! Escape registration for the closed coordinate pair tail readout. -/

open Set MeasureTheory LeanInformationAudit
open _root_.D5.S3.Topology.Measures.SphericalFourthTail
open _root_.D5.S3.Topology.Measures.SphericalFourthPairTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators

namespace Reg.D5.S3.Topology.Measures.SphericalFourthPairTail

noncomputable section

abbrev PairParameters := Σ d : ℕ, Σ _ : Fin d, Σ _ : Fin d, ℝ

abbrev pairSignature := _root_.Reg.Support.SingleDependentReadout.signature
  PairParameters (fun p => Measure (Fin p.1 → ℝ)) (fun _ => ℝ)

def pairActual : Realization pairSignature :=
  realize pairSignature (fun _ p μ => μ.real (pairEvent p.2.1 p.2.2.1 p.2.2.2))
    (fun e => nomatch e)

def pairConstantOne : Realization pairSignature :=
  realize pairSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev pairArena : Arena where
  signature := pairSignature
  Law R := ∀ {d : ℕ} {i j : Fin d}, i ≠ j → ∀ {t : ℝ}, 0 < t → t ≤ 1 →
    ∀ {c : ℝ}, c ∈ Icc (1/(d : ℝ)) 1 →
    (∃ r, PairBoundary d t c r) ∧
    ∀ r, PairBoundary d t c r →
      (∀ μ : Measure (Fin d → ℝ), SphereLaw μ →
        (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c → R.readout () ⟨d, i, j, t⟩ μ ≤ r / pairCount d) ∧
      (∃ (a b : Fin d → ℝ) (w : ℝ), (∑ l, (a l)^2) = 1 ∧ (∑ l, (b l)^2) = 1 ∧
        w ∈ Icc (0 : ℝ) 1 ∧
        let μ := orbitMix a b w
        SphereLaw μ ∧ SignInvariant μ ∧
          (d : ℝ) * (∫ x, (x i)^4 ∂μ) = c ∧ μ.real (pairEvent i j t) = r / pairCount d)

private theorem pairConstantOne_fails : ¬ pairArena.Law pairConstantOne := by
  intro law
  have distinct : (0 : Fin 2) ≠ 1 := by decide
  have positive : (0 : ℝ) < 1 := by norm_num
  have feasible : (1 : ℝ) ∈ Icc (1 / (2 : ℝ)) 1 := by norm_num
  have count : maxCount 2 1 = 1 := by
    classical
    rw [maxCount, Nat.findGreatest_eq_iff]
    refine ⟨by omega, by norm_num, ?_⟩
    intro n hn hn'
    have : n = 2 := by omega
    subst n
    norm_num
  have boundary : PairBoundary 2 1 1 0 := Or.inl ⟨by simp [count], rfl⟩
  obtain ⟨a, b, w, _, _, _, sphere, _, moment, _⟩ :=
    ((sharp_closed_pair_tail distinct positive le_rfl feasible).2 0 boundary).2
  have bad := ((law distinct positive le_rfl feasible).2 0 boundary).1 (orbitMix a b w) sphere moment
  change (1 : ℝ) ≤ 0 / pairCount 2 at bad
  norm_num at bad

private theorem pairDependence : ObservationalDependence pairSignature pairActual := by
  intro role
  have count : maxCount 2 (1/2) = 2 := by
    classical
    rw [maxCount, Nat.findGreatest_eq_iff]
    refine ⟨le_rfl, by norm_num, ?_⟩
    intro n hn hn'
    omega
  have uniform : PairBoundary 2 (1/2) (1/2) 2 := by
    unfold PairBoundary
    apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
    norm_num [count, plateauStart, upperEnergy, pairCount]
  have axis : PairBoundary 2 (1/2) 1 0 := by
    unfold PairBoundary
    apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
    norm_num [count, upperEnergy]
  have sharp (c : ℝ) (hc : c ∈ Icc (1 / (2 : ℝ)) 1) :=
    sharp_closed_pair_tail (i := (0 : Fin 2)) (j := 1) (by decide)
      (by norm_num : (0 : ℝ) < 1/2) (by norm_num) hc
  obtain ⟨a, b, w, _, _, _, _, _, _, hit⟩ :=
    ((sharp (1/2) (by norm_num)).2 2 uniform).2
  obtain ⟨a', b', w', _, _, _, _, _, _, miss⟩ :=
    ((sharp 1 (by norm_num)).2 0 axis).2
  refine ⟨⟨2, 0, 1, 1/2⟩, orbitMix a b w, orbitMix a' b' w', ?_⟩
  change (orbitMix a b w).real (pairEvent (0 : Fin 2) 1 (1/2)) ≠
    (orbitMix a' b' w').real (pairEvent (0 : Fin 2) 1 (1/2))
  rw [hit, miss]
  norm_num [pairCount]

def pairFamily : Registration pairArena (type_of% @sharp_closed_pair_tail) where
  actual := pairActual
  bridge := Iff.rfl
  variation := ⟨@sharp_closed_pair_tail, pairConstantOne, pairConstantOne_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity pairArena.Law pairActual
    pairConstantOne pairConstantOne_fails
  dependence := pairDependence

def pairAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_closed_pair_tail) (Realization pairSignature) Unit Unit where
  unitName := .str `D5.S3.Topology.Measures.SphericalFourthPairTail.sharp_closed_pair_tail "__information_unit"
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthPairTail.pairFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pairArena⟩
  objectArena := .source ⟨pairArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairArena ⟨pairFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSignature
    (fun _ p μ => μ.real (pairEvent p.2.1 p.2.2.1 p.2.2.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthPairTail
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "fn", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Topology.Measures.SphericalFourthPairTail
