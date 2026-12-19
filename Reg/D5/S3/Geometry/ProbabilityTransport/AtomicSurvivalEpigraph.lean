import D5.S3.Geometry.ProbabilityTransport.AtomicSurvivalEpigraph
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe how the knot error threshold constrains the finite epigraph. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.AtomicSurvivalEpigraph

open _root_.CostTransport.AtomicSurvivalEpigraph
open _root_.CostTransport.GlobalSurvivalQuantization
open _root_.CostTransport.ReciprocalMomentCorrection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory
open _root_.D5.S3.Analytic.Convexity.ExtendedFarkas (NNeg)
open scoped NNReal BigOperators Matrix

noncomputable section
universe u

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ e => e) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev epigraphArena : Arena where
  signature := signature
  Law O := ∀ {ι : Type u} [Fintype ι] (knots : Finset ℝ)
    (_zero_knot : (0 : ℝ) ∈ knots) (w : ι → ℝ) (m : ι → ℝ≥0)
    (_distinct : Function.Injective w) (_hm : ∀ i, m i ≠ 0)
    (_positive : ∀ i, 0 < w i) (_support_knots : ∀ i, w i ∈ knots) (R : ℝ → ℝ)
    (_affineOnGap : ∀ a ∈ knots, ∀ b ∈ knots, a ≤ b →
      (∀ x ∈ knots, x ≤ a ∨ b ≤ x) → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      R ((1-θ)*a+θ*b) = (1-θ)*R a + θ*R b)
    (_constantTail : ∀ b ∈ knots, (∀ x ∈ knots, x ≤ b) → ∀ t ≥ b, R t = R b)
    (Δ : ℝ≥0) (d pos neg e : ℝ),
    (∃ h ∈ feasible (atomicMeasure w m) Δ d pos neg,
      sSup ((fun t => |R t + correction (atomicMeasure w m) h t|) '' Set.Ici 0) ≤ e) ↔
    ∃ p n : ι → ℝ≥0, (∀ i, (p i : ℝ) + n i ≤ (Δ : ℝ) * m i) ∧
      (∑ i, ((p i : ℝ) - n i)) = d ∧ (∑ i, (p i : ℝ)) ≤ pos ∧
      (∑ i, (n i : ℝ)) ≤ neg ∧
      ∀ t ∈ knots, 0 ≤ t → |R t + ∑ i, ((p i : ℝ) - n i) * kernel t (w i)| ≤ O.readout () () e

private theorem threshold_rejected : ¬ (epigraphArena.{u}).Law rejected := by
  classical
  intro law
  let w : PEmpty.{u+1} → ℝ := fun i => nomatch i
  let m : PEmpty.{u+1} → ℝ≥0 := fun i => nomatch i
  let knots : Finset ℝ := {0}
  have h := law knots (by simp [knots]) w m (fun i => nomatch i) (fun i => nomatch i)
    (fun i => nomatch i) (fun i => nomatch i) (fun _ => 1)
    (by intros; ring) (by intros; rfl) 0 0 0 0 1
  have hzero : atomicMeasure w m = 0 := by
    ext s
    simp [atomicMeasure]
  have hleft : ∃ h ∈ feasible (atomicMeasure w m) 0 0 0 0,
      sSup ((fun t => |1 + correction (atomicMeasure w m) h t|) '' Set.Ici 0) ≤ (1 : ℝ) := by
    rw [hzero]
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp [feasible]
    · have img : ((fun t : ℝ => |1 + correction 0 (fun _ => 0) t|) '' Set.Ici 0) = {1} := by
        simp only [correction, integral_zero_measure, add_zero, abs_one]
        ext x
        constructor
        · rintro ⟨t, ht, rfl⟩
          simp
        · intro hx
          have : x = 1 := Set.mem_singleton_iff.mp hx
          exact ⟨0, Set.mem_Ici.mpr le_rfl, this.symm⟩
      rw [img, csSup_singleton]
  obtain ⟨p,n,_,_,_,_,ht⟩ := h.mp hleft
  have bad := ht 0 (by simp [knots]) le_rfl
  change |1 + ∑ i, ((p i : ℝ) - n i) * kernel 0 (w i)| ≤ (0 : ℝ) at bad
  norm_num at bad

def thresholdSource : Registration (epigraphArena.{u}) (type_of% @atomic_sup_epigraph.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@atomic_sup_epigraph, rejected, threshold_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    epigraphArena.Law actual rejected threshold_rejected
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def thresholdAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@atomic_sup_epigraph.{u}) (Realization signature) Unit Unit where
  unitName := `CostTransport.AtomicSurvivalEpigraph.atomic_sup_epigraph.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.AtomicSurvivalEpigraph.thresholdSource
  realizationSource := none
  generated := false
  arena := .source ⟨epigraphArena.{u}⟩
  objectArena := .source ⟨epigraphArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source epigraphArena.{u} ⟨thresholdSource.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ e => e) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.AtomicSurvivalEpigraph
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "body", "arg",
        "body", "arg", "arg", "arg", "arg", "body", "body", "body", "arg"]
      stateBinder := 17
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def rejectedMass : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun a => nomatch a)

private abbrev certificateArena : Arena where
  signature := signature
  Law O := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
    (knots : Finset ℝ) (_zero_knot : (0 : ℝ) ∈ knots) (w : ι → ℝ) (m : ι → ℝ≥0)
    (_distinct : Function.Injective w) (_hm : ∀ i, m i ≠ 0)
    (_positive : ∀ i, 0 < w i) (_support_knots : ∀ i, w i ∈ knots) (R : ℝ → ℝ)
    (_affineOnGap : ∀ a ∈ knots, ∀ b ∈ knots, a ≤ b →
      (∀ x ∈ knots, x ≤ a ∨ b ≤ x) → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      R ((1-θ)*a+θ*b) = (1-θ)*R a + θ*R b)
    (_constantTail : ∀ b ∈ knots, (∀ x ∈ knots, x ≤ b) → ∀ t ≥ b, R t = R b)
    (Δ : ℝ≥0) (d pos neg : ℝ) (_hf : (feasible (atomicMeasure w m) Δ d pos neg).Nonempty),
    let k := fun (t : NonnegativeKnot knots) i => kernel t.1 (w i)
    let cap := fun i => (Δ : ℝ) * m i
    let b := limits cap d pos neg (fun (t : NonnegativeKnot knots) => R t.1)
    let E := fun h => sSup ((fun t => |R t + correction (atomicMeasure w m) h t|) '' Set.Ici 0)
    ∃ h ∈ feasible (atomicMeasure w m) Δ (O.readout () () d) pos neg, ∃ y : Row ι (NonnegativeKnot knots) → NNeg ℝ,
      (∀ j, (∑ row, (y row).val * (-(coefficients k)ᵀ) j row) ≤ levelCost j) ∧
      E h = -(∑ row, (y row).val * b row) ∧
      (∀ f ∈ feasible (atomicMeasure w m) Δ d pos neg, E h ≤ E f) ∧
      ∀ y' : Row ι (NonnegativeKnot knots) → NNeg ℝ,
        (∀ j, (∑ row, (y' row).val * (-(coefficients k)ᵀ) j row) ≤ levelCost j) →
        -(∑ row, (y' row).val * b row) ≤ E h

private theorem signed_mass_rejected : ¬ (certificateArena.{u}).Law rejectedMass := by
  classical
  intro law
  let w : PEmpty.{u+1} → ℝ := fun i => nomatch i
  let m : PEmpty.{u+1} → ℝ≥0 := fun i => nomatch i
  let knots : Finset ℝ := {0}
  have hzero : atomicMeasure w m = 0 := by
    ext s
    simp [atomicMeasure]
  have hf : (feasible (atomicMeasure w m) 0 0 0 0).Nonempty := by
    rw [hzero]
    exact ⟨fun _ => 0, by simp [feasible]⟩
  obtain ⟨h, hh, _⟩ := law knots (by simp [knots]) w m (fun i => nomatch i)
    (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i) (fun _ => 0)
    (by intros; ring) (by intros; rfl) 0 0 0 0 hf
  change h ∈ feasible (atomicMeasure w m) 0 1 0 0 at hh
  have hmass := hh.2.2.1
  simp [hzero] at hmass

def massSource : Registration (certificateArena.{u}) (type_of% @atomic_lp_certificate.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@atomic_lp_certificate, rejectedMass, signed_mass_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    certificateArena.Law actual rejectedMass signed_mass_rejected
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def massAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@atomic_lp_certificate.{u}) (Realization signature) Unit Unit where
  unitName := `CostTransport.AtomicSurvivalEpigraph.atomic_lp_certificate.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.AtomicSurvivalEpigraph.massSource
  realizationSource := none
  generated := false
  arena := .source ⟨certificateArena.{u}⟩
  objectArena := .source ⟨certificateArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source certificateArena.{u} ⟨massSource.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => d) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.AtomicSurvivalEpigraph
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "fn", "arg", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.AtomicSurvivalEpigraph
