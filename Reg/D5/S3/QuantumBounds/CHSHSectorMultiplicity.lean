import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuantumBounds.CHSHSectorMultiplicity
import Reg.Support.UniverseSingleReadout

/-! Source observations for the CHSH trace and commutator sector laws. -/

set_option autoImplicit false

namespace Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity

open _root_.D5.S3.QuantumBounds.CHSHSectorMultiplicity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Matrix Module.End
open scoped Kronecker

noncomputable section
universe u v w

abbrev Indices := Σ m : Type u, Type v
abbrev ProductMatrix (p : Indices) := Matrix (p.1 × p.2) (p.1 × p.2) ℂ
abbrev ProductSubmodule (p : Indices) := Submodule ℂ ((p.1 × p.2) → ℂ)

abbrev TraceIndices := Σ m : Type u, Σ n : Type v, Σ _ : Fintype m, Fintype n
abbrev ObservableIndices :=
  Σ m : Type u, Σ n : Type v, Σ _ : Fintype m, Σ _ : Fintype n, Σ _ : DecidableEq m, DecidableEq n

abbrev ObservableSubmodule (p : ObservableIndices) := ProductSubmodule ⟨p.1, p.2.1⟩

abbrev EqualitySignature {P : Type w} (X : P → Type _) :=
  signature P X (fun p => X p → Prop)

def equalityActual {P : Type w} {X : P → Type _} :
    Realization (EqualitySignature X) :=
  realize (EqualitySignature X) (fun _ _ x y => x = y) (fun e => nomatch e)

private theorem equalityDependence {P : Type w} {X : P → Type _}
    (p : P) {x y : X p} (hne : x ≠ y) :
    ObservationalDependence (EqualitySignature X) equalityActual := by
  intro i
  refine ⟨p, x, y, ?_⟩
  intro h
  have hyx : y = x := Eq.mp (congrFun h x) rfl
  exact hne hyx.symm

abbrev dimensionSignature := EqualitySignature (fun _ : ObservableIndices.{u,v} => ℕ)
abbrev submoduleSignature :=
  signature ObservableIndices.{u,v} (fun p => Module.End ℂ ((p.1 × p.2.1) → ℂ))
    ObservableSubmodule

private def observeEndpoint (_ : Unit) (p : ObservableIndices.{u,v})
    (f : submoduleSignature.State p) : ObservableSubmodule p :=
  LinearMap.ker f

def submoduleActual : Realization submoduleSignature.{u,v} :=
  realize submoduleSignature observeEndpoint (fun e => nomatch e)

abbrev realEqualitySignature := EqualitySignature (fun _ : TraceIndices.{u,v} => ℝ)
abbrev spectrumSignature :=
  signature ObservableIndices.{u,v} (fun _ => Set ℝ) (fun _ => ℝ → Prop)

def bumpedDimension : Realization dimensionSignature.{u,v} :=
  realize dimensionSignature (fun _ _ k q => k + 1 = q) (fun e => nomatch e)

def submoduleRejected : Realization submoduleSignature.{u,v} :=
  realize submoduleSignature (fun _ _ _ => ⊤) (fun e => nomatch e)

def shiftedTrace : Realization realEqualitySignature.{u,v} :=
  realize realEqualitySignature (fun _ _ x y => x + 1 = y) (fun e => nomatch e)

def spectrumActual : Realization spectrumSignature.{u,v} :=
  realize spectrumSignature (fun _ _ U c => c ∈ U) (fun e => nomatch e)

def reportedSpectrum (x : ℝ) : Realization spectrumSignature.{u,v} :=
  realize spectrumSignature (fun _ _ _ c => c ∈ ({x} : Set ℝ)) (fun e => nomatch e)

private abbrev tracePoint : TraceIndices.{u,v} :=
  ⟨PUnit.{u+1}, PUnit.{v+1}, inferInstance, inferInstance⟩

private abbrev observablePoint : ObservableIndices.{u,v} :=
  ⟨PUnit.{u+1}, PUnit.{v+1}, inferInstance, inferInstance, inferInstance, inferInstance⟩

private theorem spectrumDependence :
    ObservationalDependence spectrumSignature.{u,v} spectrumActual.{u,v} := by
  intro i
  refine ⟨observablePoint, {0}, {1}, ?_⟩
  intro h
  have hz : (0 : ℝ) ∈ ({1} : Set ℝ) := Eq.mp (congrFun h 0) (Set.mem_singleton 0)
  norm_num at hz

private theorem oneObservable {i : Type u} [Fintype i] [DecidableEq i] :
    (1 : Matrix i i ℂ).IsHermitian ∧ (1 : Matrix i i ℂ) ^ 2 = 1 :=
  ⟨Matrix.isHermitian_one, one_pow _⟩

private theorem chshOnes {m : Type u} {n : Type v} [DecidableEq m] [DecidableEq n] :
    chsh (1 : Matrix m m ℂ) 1 (1 : Matrix n n ℂ) 1 =
      (2 : ℂ) • (1 : Matrix (m × n) (m × n) ℂ) := by
  simp only [chsh, one_kronecker_one, add_sub_cancel_right, two_smul]

private theorem areaOnes {m : Type u} {n : Type v}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    area (1 : Matrix m m ℂ) 1 (1 : Matrix n n ℂ) 1 = 0 := by
  change -(((1 : Matrix m m ℂ) * 1 - 1 * 1) ⊗ₖ
    ((1 : Matrix n n ℂ) * 1 - 1 * 1)) = 0
  simp

private abbrev unitMatrix.{z} : Matrix PUnit.{z+1} PUnit.{z+1} ℂ := 1


private theorem chshOnesSpectrum :
    spectrum ℝ (chsh unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}) = {2} := by
  let M := Matrix (PUnit.{u+1} × PUnit.{v+1}) (PUnit.{u+1} × PUnit.{v+1}) ℂ
  have h : algebraMap ℝ M 2 = (2 : ℂ) • (1 : M) := by
    rw [← Algebra.algebraMap_eq_smul_one, map_ofNat, map_ofNat]
  rw [chshOnes, ← h, spectrum.scalar_eq]

local notation "Good(" X ")" => (Matrix.IsHermitian X ∧ X ^ 2 = 1)

abbrev endpointArena : Arena where
  signature := submoduleSignature.{u,v}
  Law R := ∀ {m : Type u} {n : Type v}
    [fm : Fintype m] [fn : Fintype n] [dm : DecidableEq m] [dn : DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Good(A₀) → Good(A₁) → Good(B₀) → Good(B₁) →
    sector (area A₀ A₁ B₀ B₁) (-4) =
      R.readout () ⟨m, n, fm, fn, dm, dn⟩ (chsh A₀ A₁ B₀ B₁).toLin'

private theorem endpointRejectedLaw : ¬ endpointArena.{u,v}.Law submoduleRejected.{u,v} := by
  intro h
  have he := h unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable
  rw [areaOnes] at he
  have htop : (⊤ : ProductSubmodule ⟨PUnit.{u+1}, PUnit.{v+1}⟩) =
      sector (0 : ProductMatrix ⟨PUnit.{u+1}, PUnit.{v+1}⟩) (-4) :=
    he.symm
  have hv : (fun _ : PUnit.{u+1} × PUnit.{v+1} => (1 : ℂ)) ∈
      sector (0 : ProductMatrix ⟨PUnit.{u+1}, PUnit.{v+1}⟩) (-4) := by
    rw [← htop]
    trivial
  rw [mem_eigenspace_iff] at hv
  have hz := congrFun hv (PUnit.unit, PUnit.unit)
  norm_num at hz

def endpointFamily : Registration endpointArena.{u,v} (type_of% (@lowerEndpoint.{u,v})) where
  actual := submoduleActual.{u,v}
  bridge := Iff.rfl
  variation := ⟨@lowerEndpoint.{u,v}, submoduleRejected.{u,v}, endpointRejectedLaw⟩
  sensitivity := sensitivity _ submoduleActual.{u,v} submoduleRejected.{u,v} endpointRejectedLaw
  dependence := by
    intro i
    refine ⟨observablePoint, 1, 0, ?_⟩
    change LinearMap.ker 1 ≠ LinearMap.ker 0
    rw [Module.End.one_eq_id, LinearMap.ker_id, LinearMap.ker_zero]
    exact bot_ne_top

def endpointAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@lowerEndpoint.{u,v}) (Realization submoduleSignature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.endpointUnit
  realizationName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.endpointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena.{u,v}⟩
  objectArena := .source ⟨endpointArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena.{u,v} ⟨endpointFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize submoduleSignature.{u,v} observeEndpoint (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev dimensionArena : Arena where
  signature := dimensionSignature.{u,v}
  Law R := ∀ {m : Type u} {n : Type v}
    [fm : Fintype m] [fn : Fintype n] [dm : DecidableEq m] [dn : DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Good(A₀) → Good(A₁) → Good(B₀) → Good(B₁) →
    ∀ (r : ℂ), r ≠ 0 →
      R.readout () ⟨m, n, fm, fn, dm, dn⟩ (Module.finrank ℂ (sector (area A₀ A₁ B₀ B₁) (r ^ 2 - 4)))
        (Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) r) + Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) (-r)))

private theorem dimensionRejectedLaw : ¬ dimensionArena.{u,v}.Law bumpedDimension.{u,v} := by
  intro h
  have he := h unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable 1 one_ne_zero
  have he' := sectorDimension unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable 1 one_ne_zero
  change _ + 1 = _ at he
  exact Nat.succ_ne_self _ (he.trans he'.symm)

def dimensionFamily : Registration dimensionArena.{u,v} (type_of% (@sectorDimension.{u,v})) where
  actual := equalityActual
  bridge := Iff.rfl
  variation := ⟨@sectorDimension.{u,v}, bumpedDimension.{u,v}, dimensionRejectedLaw⟩
  sensitivity := sensitivity _ equalityActual bumpedDimension.{u,v} dimensionRejectedLaw
  dependence := equalityDependence observablePoint.{u,v} Nat.zero_ne_one

def dimensionAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sectorDimension.{u,v}) (Realization dimensionSignature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.dimensionUnit
  realizationName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.dimensionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨dimensionArena.{u,v}⟩
  objectArena := .source ⟨dimensionArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source dimensionArena.{u,v} ⟨dimensionFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dimensionSignature.{u,v} (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev balancedArena : Arena where
  signature := dimensionSignature.{u,v}
  Law R := ∀ {m : Type u} {n : Type v}
    [fm : Fintype m] [fn : Fintype n] [dm : DecidableEq m] [dn : DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Good(A₀) → Good(A₁) → Good(B₀) → Good(B₁) →
    ∀ (r : ℂ), r ≠ 0 → r ^ 2 ≠ 4 →
      R.readout () ⟨m, n, fm, fn, dm, dn⟩ (Module.finrank ℂ (sector (area A₀ A₁ B₀ B₁) (r ^ 2 - 4)))
        (2 * Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) r))

private theorem balancedRejectedLaw : ¬ balancedArena.{u,v}.Law bumpedDimension.{u,v} := by
  intro h
  have hr : (1 : ℂ) ^ 2 ≠ 4 := by norm_num
  have he := h unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable 1 one_ne_zero hr
  have he' := balancedSectorDimension unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable 1 one_ne_zero hr
  change _ + 1 = _ at he
  exact Nat.succ_ne_self _ (he.trans he'.symm)

def balancedFamily : Registration balancedArena.{u,v} (type_of% (@balancedSectorDimension.{u,v})) where
  actual := equalityActual
  bridge := Iff.rfl
  variation := ⟨@balancedSectorDimension.{u,v}, bumpedDimension.{u,v}, balancedRejectedLaw⟩
  sensitivity := sensitivity _ equalityActual bumpedDimension.{u,v} balancedRejectedLaw
  dependence := equalityDependence observablePoint.{u,v} Nat.zero_ne_one

def balancedAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@balancedSectorDimension.{u,v}) (Realization dimensionSignature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.balancedUnit
  realizationName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.balancedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨balancedArena.{u,v}⟩
  objectArena := .source ⟨balancedArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source balancedArena.{u,v} ⟨balancedFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dimensionSignature.{u,v} (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev boundsArena : Arena where
  signature := spectrumSignature.{u,v}
  Law R := ∀ {m : Type u} {n : Type v}
    [fm : Fintype m] [fn : Fintype n] [dm : DecidableEq m] [dn : DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Good(A₀) → Good(A₁) → Good(B₀) → Good(B₁) →
    ∀ {c : ℝ}, R.readout () ⟨m, n, fm, fn, dm, dn⟩ (spectrum ℝ (area A₀ A₁ B₀ B₁)) c →
      -4 ≤ c ∧ c ≤ 4

private theorem boundsRejectedLaw : ¬ boundsArena.{u,v}.Law (reportedSpectrum.{u,v} 5) := by
  intro h
  have hc : (5 : ℝ) ≤ 4 := (h unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable
    (c := 5) (Set.mem_singleton 5)).2
  norm_num at hc

def boundsFamily : Registration boundsArena.{u,v} (type_of% (@areaSpectrumBounds.{u,v})) where
  actual := spectrumActual.{u,v}
  bridge := Iff.rfl
  variation := ⟨@areaSpectrumBounds.{u,v}, (reportedSpectrum.{u,v} 5), boundsRejectedLaw⟩
  sensitivity := sensitivity _ spectrumActual.{u,v} (reportedSpectrum.{u,v} 5) boundsRejectedLaw
  dependence := spectrumDependence.{u,v}

def boundsAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@areaSpectrumBounds.{u,v}) (Realization spectrumSignature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.boundsUnit
  realizationName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.boundsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundsArena.{u,v}⟩
  objectArena := .source ⟨boundsArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundsArena.{u,v} ⟨boundsFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spectrumSignature.{u,v} (fun _ _ U c => c ∈ U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "domain", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev rootsArena : Arena where
  signature := spectrumSignature.{u,v}
  Law R := ∀ {m : Type u} {n : Type v}
    [fm : Fintype m] [fn : Fintype n] [dm : DecidableEq m] [dn : DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Good(A₀) → Good(A₁) → Good(B₀) → Good(B₁) →
    ∀ {c : ℝ}, R.readout () ⟨m, n, fm, fn, dm, dn⟩ (spectrum ℝ (area A₀ A₁ B₀ B₁)) c → -4 < c → c ≠ 0 →
      let r := Real.sqrt (4 + c)
      r ∈ spectrum ℝ (chsh A₀ A₁ B₀ B₁) ∧ -r ∈ spectrum ℝ (chsh A₀ A₁ B₀ B₁) ∧
        Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) (r : ℂ)) = Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) (-(r : ℂ))) ∧
        Module.finrank ℂ (sector (area A₀ A₁ B₀ B₁) (c : ℂ)) = 2 * Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) (r : ℂ))

private theorem rootsRejectedLaw : ¬ rootsArena.{u,v}.Law (reportedSpectrum.{u,v} 5) := by
  intro h
  have hc := h unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable
    (c := 5) (Set.mem_singleton 5) (by norm_num) (by norm_num)
  have hr : Real.sqrt (4 + 5) ∈ spectrum ℝ (chsh unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}) := hc.1
  have hs : Real.sqrt (4 + 5) = 3 := by rw [show (4 + 5 : ℝ) = 3 ^ 2 by norm_num]; norm_num
  rw [hs, chshOnesSpectrum] at hr
  norm_num at hr

def rootsFamily : Registration rootsArena.{u,v} (type_of% (@rootsOfArea.{u,v})) where
  actual := spectrumActual.{u,v}
  bridge := Iff.rfl
  variation := ⟨@rootsOfArea.{u,v}, (reportedSpectrum.{u,v} 5), rootsRejectedLaw⟩
  sensitivity := sensitivity _ spectrumActual.{u,v} (reportedSpectrum.{u,v} 5) rootsRejectedLaw
  dependence := spectrumDependence.{u,v}

def rootsAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rootsOfArea.{u,v}) (Realization spectrumSignature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.rootsUnit
  realizationName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.rootsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rootsArena.{u,v}⟩
  objectArena := .source ⟨rootsArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rootsArena.{u,v} ⟨rootsFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize spectrumSignature.{u,v} (fun _ _ U c => c ∈ U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "domain", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev zeroTraceArena : Arena where
  signature := realEqualitySignature.{u,v}
  Law R := ∀ {m : Type u} {n : Type v}
    [fm : Fintype m] [fn : Fintype n] [dm : DecidableEq m] [dn : DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Good(A₀) → Good(A₁) → Good(B₀) → Good(B₁) →
    R.readout () ⟨m, n, fm, fn⟩ ((chsh A₀ A₁ B₀ B₁).trace.re)
      (2 * ((Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) 2) : ℝ) -
      (Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) (-2)) : ℝ)))

private theorem zeroTraceRejectedLaw : ¬ zeroTraceArena.{u,v}.Law shiftedTrace.{u,v} := by
  intro h
  have he := h unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable
  have he' := zeroSectorTrace unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable
  change _ + 1 = _ at he
  linarith

def zeroTraceFamily : Registration zeroTraceArena.{u,v} (type_of% (@zeroSectorTrace.{u,v})) where
  actual := equalityActual
  bridge := Iff.rfl
  variation := ⟨@zeroSectorTrace.{u,v}, shiftedTrace.{u,v}, zeroTraceRejectedLaw⟩
  sensitivity := sensitivity _ equalityActual shiftedTrace.{u,v} zeroTraceRejectedLaw
  dependence := equalityDependence tracePoint.{u,v} (zero_ne_one : (0 : ℝ) ≠ 1)

def zeroTraceAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@zeroSectorTrace.{u,v}) (Realization realEqualitySignature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.zeroTraceUnit
  realizationName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.zeroTraceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨zeroTraceArena.{u,v}⟩
  objectArena := .source ⟨zeroTraceArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source zeroTraceArena.{u,v} ⟨zeroTraceFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize realEqualitySignature.{u,v} (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev twoPointArena : Arena where
  signature := dimensionSignature.{u,v}
  Law R := ∀ {m : Type u} {n : Type v}
    [fm : Fintype m] [fn : Fintype n] [dm : DecidableEq m] [dn : DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Good(A₀) → Good(A₁) → Good(B₀) → Good(B₁) →
    ∀ (N : ℝ), 0 < N → spectrum ℝ (area A₀ A₁ B₀ B₁) ⊆ {N, -N} →
      ∀ (s : ℝ), s ^ 2 = 4 + N ∨ s ^ 2 = 4 - N →
        R.readout () ⟨m, n, fm, fn, dm, dn⟩
          ((if s = 0 then 2 else 4) * Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) (s : ℂ)))
          (Fintype.card (m × n))

private theorem twoPointRejectedLaw : ¬ twoPointArena.{u,v}.Law bumpedDimension.{u,v} := by
  intro h
  let A : Matrix PEmpty.{u+1} PEmpty.{u+1} ℂ := 1
  let B : Matrix PUnit.{v+1} PUnit.{v+1} ℂ := 1
  have ha : A.IsHermitian ∧ A ^ 2 = 1 := oneObservable
  have hb : B.IsHermitian ∧ B ^ 2 = 1 := oneObservable
  have hC : spectrum ℝ (area A A B B) ⊆ {4, -4} := by
    rw [spectrum.of_subsingleton]
    exact Set.empty_subset _
  have he := h A A B B ha ha hb hb 4 (by norm_num) hC 0 (Or.inr (by norm_num))
  have he' := twoPointMultiplicity A A B B ha ha hb hb 4 (by norm_num) hC 0
    (Or.inr (by norm_num))
  change _ + 1 = _ at he
  exact Nat.succ_ne_self _ (he.trans he'.symm)

def twoPointFamily : Registration twoPointArena.{u,v} (type_of% (@twoPointMultiplicity.{u,v})) where
  actual := equalityActual
  bridge := Iff.rfl
  variation := ⟨@twoPointMultiplicity.{u,v}, bumpedDimension.{u,v}, twoPointRejectedLaw⟩
  sensitivity := sensitivity _ equalityActual bumpedDimension.{u,v} twoPointRejectedLaw
  dependence := equalityDependence observablePoint.{u,v} Nat.zero_ne_one

def twoPointAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@twoPointMultiplicity.{u,v}) (Realization dimensionSignature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.twoPointUnit
  realizationName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.twoPointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨twoPointArena.{u,v}⟩
  objectArena := .source ⟨twoPointArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source twoPointArena.{u,v} ⟨twoPointFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dimensionSignature.{u,v} (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev LocalMatrixIndices := Σ ι : Type u, Fintype ι

abbrev localAnticommuteSignature :=
  EqualitySignature (fun p : LocalMatrixIndices.{u} => Matrix p.1 p.1 ℂ)

def localAnticommuteRejected : Realization localAnticommuteSignature.{u} :=
  realize localAnticommuteSignature (fun _ _ _ M => (fun _ _ => (1 : ℂ)) = M)
    (fun e => nomatch e)

abbrev localAnticommuteArena : Arena where
  signature := localAnticommuteSignature.{u}
  Law R := ∀ {ι : Type u} [fi : Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ), X ^ 2 = 1 →
    R.readout () ⟨ι, fi⟩ (X * commutator X Y) (-(commutator X Y * X)) ∧
    X * commutator Y X = -(commutator Y X * X)

private theorem localAnticommuteRejectedLaw :
    ¬ localAnticommuteArena.{u}.Law localAnticommuteRejected.{u} := by
  intro h
  have he : (fun _ _ => (1 : ℂ)) = (0 : Matrix PUnit.{u+1} PUnit.{u+1} ℂ) := by
    simpa [localAnticommuteRejected, realize,
      _root_.D5.S3.QuantumBounds.CHSHSectorMultiplicity.commutator] using
      (h unitMatrix.{u} 0 (one_pow 2)).1
  exact one_ne_zero (congrFun (congrFun he PUnit.unit) PUnit.unit)

def localAnticommuteFamily :
    Registration localAnticommuteArena.{u} (type_of% (@local_anticommute.{u})) where
  actual := equalityActual
  bridge := Iff.rfl
  variation := ⟨@local_anticommute.{u}, localAnticommuteRejected, localAnticommuteRejectedLaw⟩
  sensitivity := sensitivity _ equalityActual localAnticommuteRejected localAnticommuteRejectedLaw
  dependence := equalityDependence (⟨PUnit.{u+1}, inferInstance⟩ : LocalMatrixIndices.{u})
    (x := 0) (y := unitMatrix.{u}) zero_ne_one

def localAnticommuteAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@local_anticommute.{u}) (Realization localAnticommuteSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.localAnticommuteUnit
  realizationName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.localAnticommuteFamily
  realizationSource := none
  generated := false
  arena := .source ⟨localAnticommuteArena.{u}⟩
  objectArena := .source ⟨localAnticommuteArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source localAnticommuteArena.{u} ⟨localAnticommuteFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize localAnticommuteSignature.{u}
    (fun _ _ M N => M = N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- Select the partially applied equality in the first conjunct and abstract its LHS.
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev liftedProductsSignature :=
  EqualitySignature (fun p : ObservableIndices.{u,v} => ProductMatrix ⟨p.1, p.2.1⟩)

def liftedProductsRejected : Realization liftedProductsSignature.{u,v} :=
  realize liftedProductsSignature (fun _ _ _ M => (fun _ _ => (1 : ℂ)) = M)
    (fun e => nomatch e)

abbrev liftedProductsArena : Arena where
  signature := liftedProductsSignature.{u,v}
  Law R := ∀ {m : Type u} {n : Type v}
    [fm : Fintype m] [fn : Fintype n] [dm : DecidableEq m] [dn : DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    R.readout () ⟨m, n, fm, fn, dm, dn⟩
      ((commutator A₀ A₁ ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ commutator B₀ B₁))
      (-(area A₀ A₁ B₀ B₁)) ∧
    ((1 : Matrix m m ℂ) ⊗ₖ commutator B₀ B₁) * (commutator A₀ A₁ ⊗ₖ (1 : Matrix n n ℂ)) =
      -(area A₀ A₁ B₀ B₁)

private theorem liftedProductsRejectedLaw :
    ¬ liftedProductsArena.{u,v}.Law liftedProductsRejected.{u,v} := by
  intro h
  have he := (h unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}).1
  rw [areaOnes, neg_zero] at he
  exact one_ne_zero (congrFun (congrFun he (PUnit.unit, PUnit.unit)) (PUnit.unit, PUnit.unit))

def liftedProductsFamily :
    Registration liftedProductsArena.{u,v} (type_of% (@lifted_products.{u,v})) where
  actual := equalityActual
  bridge := Iff.rfl
  variation := ⟨@lifted_products.{u,v}, liftedProductsRejected, liftedProductsRejectedLaw⟩
  sensitivity := sensitivity _ equalityActual liftedProductsRejected liftedProductsRejectedLaw
  dependence := equalityDependence observablePoint.{u,v} (x := 0) (y := 1) zero_ne_one

def liftedProductsAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@lifted_products.{u,v}) (Realization liftedProductsSignature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.liftedProductsUnit
  realizationName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.liftedProductsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨liftedProductsArena.{u,v}⟩
  objectArena := .source ⟨liftedProductsArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source liftedProductsArena.{u,v} ⟨liftedProductsFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize liftedProductsSignature.{u,v}
    (fun _ _ M N => M = N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity
