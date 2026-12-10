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
universe u v

abbrev Indices := Σ m : Type u, Type v
abbrev ProductMatrix (p : Indices) := Matrix (p.1 × p.2) (p.1 × p.2) ℂ
abbrev ProductSubmodule (p : Indices) := Submodule ℂ ((p.1 × p.2) → ℂ)

abbrev TraceIndices := Σ m : Type u, Σ n : Type v, Fintype m × Fintype n
abbrev traceSignature :=
  signature TraceIndices.{u,v} (fun p => ProductMatrix ⟨p.1, p.2.1⟩) (fun _ => ℂ)

def traceActual : Realization traceSignature.{u,v} :=
  realize traceSignature (fun _ p M => by
    letI := p.2.2.1
    letI := p.2.2.2
    exact M.trace) (fun e => nomatch e)

def traceRejected : Realization traceSignature.{u,v} :=
  realize traceSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev traceArena : Arena where
  signature := traceSignature.{u,v}
  Law R := ∀ {m : Type u} {n : Type v} [fm : Fintype m] [fn : Fintype n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
      R.readout () ⟨m, n, fm, fn⟩ (chsh A₀ A₁ B₀ B₁) =
        A₀.trace * (B₀.trace + B₁.trace) + A₁.trace * (B₀.trace - B₁.trace)

private theorem traceRejectedLaw : ¬ traceArena.{u,v}.Law traceRejected := by
  intro h
  let A : Matrix PUnit.{u+1} PUnit.{u+1} ℂ := 1
  let B : Matrix PUnit.{v+1} PUnit.{v+1} ℂ := 1
  have hh := h A A B B
  norm_num [A, B, traceRejected, realize, Matrix.trace_one] at hh

def traceFamily : Registration traceArena.{u,v} (type_of% (@traceLocal.{u,v})) where
  actual := traceActual
  bridge := Iff.rfl
  variation := ⟨@traceLocal.{u,v}, traceRejected, traceRejectedLaw⟩
  sensitivity := sensitivity _ traceActual traceRejected traceRejectedLaw
  dependence := by
    intro i
    refine ⟨⟨PUnit.{u+1}, PUnit.{v+1}, inferInstance, inferInstance⟩, 0, 1, ?_⟩
    simp [traceActual, realize, Matrix.trace_one]

def traceAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@traceLocal.{u,v}) (Realization (traceSignature.{u,v})) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.traceUnit
  realizationName := `Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity.traceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨traceArena.{u,v}⟩
  objectArena := .source ⟨traceArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source traceArena.{u,v} ⟨traceFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (traceSignature.{u,v}) traceActual.{u,v}.readout traceActual.{u,v}.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev ScalarSignature (T : Type) := signature Unit (fun _ => T) (fun _ => T)

def scalarActual (T : Type) : Realization (ScalarSignature T) :=
  realize (ScalarSignature T) (fun _ _ x => x) (fun e => nomatch e)

private theorem scalarDependence {T : Type} {x y : T} (h : x ≠ y) :
    ObservationalDependence (ScalarSignature T) (scalarActual T) :=
  fun _ => ⟨(), x, y, h⟩

def bumpedDimension : Realization (ScalarSignature ℕ) :=
  realize (ScalarSignature ℕ) (fun _ _ k => k + 1) (fun e => nomatch e)

abbrev submoduleSignature :=
  signature Indices.{u,v} ProductSubmodule ProductSubmodule

def submoduleActual : Realization submoduleSignature.{u,v} :=
  realize submoduleSignature (fun _ _ U => U) (fun e => nomatch e)

def submoduleRejected : Realization submoduleSignature.{u,v} :=
  realize submoduleSignature (fun _ _ _ => ⊤) (fun e => nomatch e)

def shiftedTrace : Realization (ScalarSignature ℝ) :=
  realize (ScalarSignature ℝ) (fun _ _ x => x + 1) (fun e => nomatch e)

def reportedSpectrum (x : ℝ) : Realization (ScalarSignature (Set ℝ)) :=
  realize (ScalarSignature (Set ℝ)) (fun _ _ _ => {x}) (fun e => nomatch e)

private theorem spectrumDependence :
    ObservationalDependence (ScalarSignature (Set ℝ)) (scalarActual (Set ℝ)) := by
  apply scalarDependence (x := ({0} : Set ℝ)) (y := {1})
  intro h
  have hz : (0 : ℝ) ∈ ({1} : Set ℝ) := h ▸ Set.mem_singleton 0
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

private abbrev unitMatrix.{w} : Matrix PUnit.{w+1} PUnit.{w+1} ℂ := 1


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
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Good(A₀) → Good(A₁) → Good(B₀) → Good(B₁) →
    R.readout () ⟨m, n⟩ (sector (area A₀ A₁ B₀ B₁) (-4)) = LinearMap.ker (chsh A₀ A₁ B₀ B₁).toLin'

private theorem endpointRejectedLaw : ¬ endpointArena.{u,v}.Law submoduleRejected.{u,v} := by
  intro h
  have he := h unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable
  have he' := lowerEndpoint unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable
  rw [areaOnes] at he'
  have htop : (⊤ : ProductSubmodule ⟨PUnit.{u+1}, PUnit.{v+1}⟩) =
      sector (0 : ProductMatrix ⟨PUnit.{u+1}, PUnit.{v+1}⟩) (-4) :=
    he.trans he'.symm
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
  variation := ⟨@lowerEndpoint.{u,v}, submoduleRejected, endpointRejectedLaw⟩
  sensitivity := sensitivity _ submoduleActual.{u,v} submoduleRejected.{u,v} endpointRejectedLaw
  dependence := by
    intro i
    exact ⟨⟨PUnit.{u+1}, PUnit.{v+1}⟩, ⊥, ⊤, bot_ne_top⟩

def endpointAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@lowerEndpoint.{u,v}) (Realization (submoduleSignature.{u,v})) Unit Unit where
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
  readout := some (realize (submoduleSignature.{u,v}) submoduleActual.{u,v}.readout submoduleActual.{u,v}.anchor)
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
        "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev dimensionArena : Arena where
  signature := ScalarSignature ℕ
  Law R := ∀ {m : Type u} {n : Type v}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Good(A₀) → Good(A₁) → Good(B₀) → Good(B₁) →
    ∀ (r : ℂ), r ≠ 0 →
      R.readout () () (Module.finrank ℂ (sector (area A₀ A₁ B₀ B₁) (r ^ 2 - 4))) =
        Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) r) + Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) (-r))

private theorem dimensionRejectedLaw : ¬ dimensionArena.{u,v}.Law bumpedDimension := by
  intro h
  have he := h unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable 1 one_ne_zero
  have he' := sectorDimension unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable 1 one_ne_zero
  change _ + 1 = _ at he
  exact Nat.succ_ne_self _ (he.trans he'.symm)

def dimensionFamily : Registration dimensionArena.{u,v} (type_of% (@sectorDimension.{u,v})) where
  actual := (scalarActual ℕ)
  bridge := Iff.rfl
  variation := ⟨@sectorDimension.{u,v}, bumpedDimension, dimensionRejectedLaw⟩
  sensitivity := sensitivity _ (scalarActual ℕ) bumpedDimension dimensionRejectedLaw
  dependence := scalarDependence Nat.zero_ne_one

def dimensionAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sectorDimension.{u,v}) (Realization (ScalarSignature ℕ)) Unit Unit where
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
  readout := some (realize (ScalarSignature ℕ) (scalarActual ℕ).readout (scalarActual ℕ).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev balancedArena : Arena where
  signature := ScalarSignature ℕ
  Law R := ∀ {m : Type u} {n : Type v}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Good(A₀) → Good(A₁) → Good(B₀) → Good(B₁) →
    ∀ (r : ℂ), r ≠ 0 → r ^ 2 ≠ 4 →
      R.readout () () (Module.finrank ℂ (sector (area A₀ A₁ B₀ B₁) (r ^ 2 - 4))) =
        2 * Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) r)

private theorem balancedRejectedLaw : ¬ balancedArena.{u,v}.Law bumpedDimension := by
  intro h
  have hr : (1 : ℂ) ^ 2 ≠ 4 := by norm_num
  have he := h unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable 1 one_ne_zero hr
  have he' := balancedSectorDimension unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable 1 one_ne_zero hr
  change _ + 1 = _ at he
  exact Nat.succ_ne_self _ (he.trans he'.symm)

def balancedFamily : Registration balancedArena.{u,v} (type_of% (@balancedSectorDimension.{u,v})) where
  actual := (scalarActual ℕ)
  bridge := Iff.rfl
  variation := ⟨@balancedSectorDimension.{u,v}, bumpedDimension, balancedRejectedLaw⟩
  sensitivity := sensitivity _ (scalarActual ℕ) bumpedDimension balancedRejectedLaw
  dependence := scalarDependence Nat.zero_ne_one

def balancedAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@balancedSectorDimension.{u,v}) (Realization (ScalarSignature ℕ)) Unit Unit where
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
  readout := some (realize (ScalarSignature ℕ) (scalarActual ℕ).readout (scalarActual ℕ).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev boundsArena : Arena where
  signature := ScalarSignature (Set ℝ)
  Law R := ∀ {m : Type u} {n : Type v}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Good(A₀) → Good(A₁) → Good(B₀) → Good(B₁) →
    ∀ {c : ℝ}, c ∈ R.readout () () (spectrum ℝ (area A₀ A₁ B₀ B₁)) →
      -4 ≤ c ∧ c ≤ 4

private theorem boundsRejectedLaw : ¬ boundsArena.{u,v}.Law (reportedSpectrum 5) := by
  intro h
  have hc : (5 : ℝ) ≤ 4 := (h unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable
    (c := 5) (Set.mem_singleton 5)).2
  norm_num at hc

def boundsFamily : Registration boundsArena.{u,v} (type_of% (@areaSpectrumBounds.{u,v})) where
  actual := (scalarActual (Set ℝ))
  bridge := Iff.rfl
  variation := ⟨@areaSpectrumBounds.{u,v}, (reportedSpectrum 5), boundsRejectedLaw⟩
  sensitivity := sensitivity _ (scalarActual (Set ℝ)) (reportedSpectrum 5) boundsRejectedLaw
  dependence := spectrumDependence

def boundsAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@areaSpectrumBounds.{u,v}) (Realization (ScalarSignature (Set ℝ))) Unit Unit where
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
  readout := some (realize (ScalarSignature (Set ℝ)) (scalarActual (Set ℝ)).readout (scalarActual (Set ℝ)).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev rootsArena : Arena where
  signature := ScalarSignature (Set ℝ)
  Law R := ∀ {m : Type u} {n : Type v}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Good(A₀) → Good(A₁) → Good(B₀) → Good(B₁) →
    ∀ {c : ℝ}, c ∈ R.readout () () (spectrum ℝ (area A₀ A₁ B₀ B₁)) → -4 < c → c ≠ 0 →
      let r := Real.sqrt (4 + c)
      r ∈ spectrum ℝ (chsh A₀ A₁ B₀ B₁) ∧ -r ∈ spectrum ℝ (chsh A₀ A₁ B₀ B₁) ∧
        Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) (r : ℂ)) = Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) (-(r : ℂ))) ∧
        Module.finrank ℂ (sector (area A₀ A₁ B₀ B₁) (c : ℂ)) = 2 * Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) (r : ℂ))

private theorem rootsRejectedLaw : ¬ rootsArena.{u,v}.Law (reportedSpectrum 5) := by
  intro h
  have hc := h unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable
    (c := 5) (Set.mem_singleton 5) (by norm_num) (by norm_num)
  have hr : Real.sqrt (4 + 5) ∈ spectrum ℝ (chsh unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}) := hc.1
  have hs : Real.sqrt (4 + 5) = 3 := by rw [show (4 + 5 : ℝ) = 3 ^ 2 by norm_num]; norm_num
  rw [hs, chshOnesSpectrum] at hr
  norm_num at hr

def rootsFamily : Registration rootsArena.{u,v} (type_of% (@rootsOfArea.{u,v})) where
  actual := (scalarActual (Set ℝ))
  bridge := Iff.rfl
  variation := ⟨@rootsOfArea.{u,v}, (reportedSpectrum 5), rootsRejectedLaw⟩
  sensitivity := sensitivity _ (scalarActual (Set ℝ)) (reportedSpectrum 5) rootsRejectedLaw
  dependence := spectrumDependence

def rootsAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rootsOfArea.{u,v}) (Realization (ScalarSignature (Set ℝ))) Unit Unit where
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
  readout := some (realize (ScalarSignature (Set ℝ)) (scalarActual (Set ℝ)).readout (scalarActual (Set ℝ)).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev zeroTraceArena : Arena where
  signature := ScalarSignature ℝ
  Law R := ∀ {m : Type u} {n : Type v}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Good(A₀) → Good(A₁) → Good(B₀) → Good(B₁) →
    R.readout () () ((chsh A₀ A₁ B₀ B₁).trace.re) = 2 * ((Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) 2) : ℝ) -
      (Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) (-2)) : ℝ))

private theorem zeroTraceRejectedLaw : ¬ zeroTraceArena.{u,v}.Law shiftedTrace := by
  intro h
  have he := h unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable
  have he' := zeroSectorTrace unitMatrix.{u} unitMatrix.{u} unitMatrix.{v} unitMatrix.{v}
    oneObservable oneObservable oneObservable oneObservable
  change _ + 1 = _ at he
  linarith

def zeroTraceFamily : Registration zeroTraceArena.{u,v} (type_of% (@zeroSectorTrace.{u,v})) where
  actual := (scalarActual ℝ)
  bridge := Iff.rfl
  variation := ⟨@zeroSectorTrace.{u,v}, shiftedTrace, zeroTraceRejectedLaw⟩
  sensitivity := sensitivity _ (scalarActual ℝ) shiftedTrace zeroTraceRejectedLaw
  dependence := scalarDependence (zero_ne_one : (0 : ℝ) ≠ 1)

def zeroTraceAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@zeroSectorTrace.{u,v}) (Realization (ScalarSignature ℝ)) Unit Unit where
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
  readout := some (realize (ScalarSignature ℝ) (scalarActual ℝ).readout (scalarActual ℝ).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev twoPointArena : Arena where
  signature := ScalarSignature ℕ
  Law R := ∀ {m : Type u} {n : Type v}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ),
    Good(A₀) → Good(A₁) → Good(B₀) → Good(B₁) →
    ∀ (N : ℝ), 0 < N → spectrum ℝ (area A₀ A₁ B₀ B₁) ⊆ {N, -N} →
      ∀ (s : ℝ), s ^ 2 = 4 + N ∨ s ^ 2 = 4 - N →
        (if s = 0 then 2 else 4) * R.readout () () (Module.finrank ℂ (sector (chsh A₀ A₁ B₀ B₁) (s : ℂ))) =
          Fintype.card (m × n)

private theorem twoPointRejectedLaw : ¬ twoPointArena.{u,v}.Law bumpedDimension := by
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
  rw [ite_eq_left (rfl : (0 : ℝ) = 0)] at he he'
  change 2 * (_ + 1) = _ at he
  change 2 * _ = _ at he'
  exact Nat.succ_ne_self _ (Nat.mul_left_cancel (by decide : 0 < 2) (he.trans he'.symm))

def twoPointFamily : Registration twoPointArena.{u,v} (type_of% (@twoPointMultiplicity.{u,v})) where
  actual := (scalarActual ℕ)
  bridge := Iff.rfl
  variation := ⟨@twoPointMultiplicity.{u,v}, bumpedDimension, twoPointRejectedLaw⟩
  sensitivity := sensitivity _ (scalarActual ℕ) bumpedDimension twoPointRejectedLaw
  dependence := scalarDependence Nat.zero_ne_one

def twoPointAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@twoPointMultiplicity.{u,v}) (Realization (ScalarSignature ℕ)) Unit Unit where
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
  readout := some (realize (ScalarSignature ℕ) (scalarActual ℕ).readout (scalarActual ℕ).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CHSHSectorMultiplicity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.QuantumBounds.CHSHSectorMultiplicity

