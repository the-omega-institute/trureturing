import D5.S3.LatticeGauge.KleinGrid.HoppingOperator
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the Hermitian forms of the hopping operators. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.LatticeGauge.KleinGrid.HoppingOperator

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.LatticeGauge.KleinGrid.HoppingOperator

/-- The weight with the constant real value `c` on all edges of `K_{n,m}`. -/
private def constWeight (n m : ℕ) (c : ℝ) : KleinWeight n m where
  hor _ _ := c
  ver _ _ := c
  hor_t _ _ := rfl
  ver_t _ _ := rfl
  hor_g _ _ := (Complex.conj_ofReal c).symm
  ver_g _ _ := rfl

/-- The constant function `1` on `K_{n,m}`. -/
private def constOne (n m : ℕ) : kleinSpace n m 1 1 :=
  ⟨fun _ _ => 1, fun _ _ => (one_mul 1).symm, fun _ _ => (one_mul 1).symm⟩

namespace GridHermitian

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ n : ℕ, Σ m : ℕ, Σ _ : KleinWeight n m, Σ h : ℂ, Σ κ : ℂ,
        kleinSpace n m h κ) (fun p => kleinSpace p.1 p.2.1 p.2.2.2.1 p.2.2.2.2.1) (fun _ => ℂ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ ⟨n, m, s, h, κ, f⟩ g => boxInner n m f (s.op h κ g)) (fun e => nomatch e)

/-- The inner product of `f` with the image of `g` is replaced by `1`. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n m : ℕ),
    (∀ (s : KleinWeight n m) (h κ : ℂ), ‖h‖ = 1 → ‖κ‖ = 1 → ∀ f g : kleinSpace n m h κ,
      R.readout () ⟨n, m, s, h, κ, f⟩ g = boxInner n m (s.op h κ f) g) ∧
    ∀ (s : TorusWeight n m) (h h' : ℂ), ‖h‖ = 1 → ‖h'‖ = 1 → ∀ f g : torusSpace n m h h',
      boxInner n m f (s.op h h' g) = boxInner n m (s.op h h' f) g

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := (law 1 1).1 (constWeight 1 1 0) 1 1 (by simp) (by simp) 0 0
  simp [rejected, realize, boxInner] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1, constWeight 1 1 1, 1, 1, constOne 1 1⟩, constOne 1 1, 0, ?_⟩
  simp only [actual, realize]
  norm_num [boxInner, constOne, constWeight, KleinWeight.op, hop]

noncomputable def source : Registration arena (type_of% @grid_hermitian) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@grid_hermitian, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@grid_hermitian)
    (Realization signature) Unit Unit where
  unitName := .str ``grid_hermitian "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ ⟨n, m, s, h, κ, f⟩ g =>
      boxInner n m f (s.op h κ g)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.HoppingOperator
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 7]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GridHermitian

end Reg.D5.S3.LatticeGauge.KleinGrid.HoppingOperator
