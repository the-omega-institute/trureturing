import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE

/-! Source-bound readouts for the mixed mode identity and its exterior-square rank consequences. -/

namespace Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
open _root_.D5.S3.VertexAlgebra.LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open scoped VertexOperator

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w z

private abbrev ZeroSpace := ULift.{u} (Fin 0) → ℂ

/-- The zero space supplies a fiber for testing changes to the readouts. -/
private def zeroVertexAlgebra : StateFieldVertexAlgebra (ZeroSpace.{u}) where
  stateField := 0
  vacuum := 0
  translation := 0
  vacuum_field := by
    apply VertexOperator.ext
    intro x
    apply HahnModule.ext
    funext n
    exact Subsingleton.elim _ _
  creation _ := Subsingleton.elim _ _
  creativity _ _ _ := Subsingleton.elim _ _
  translation_vacuum := Subsingleton.elim _ _
  covariance _ _ := Subsingleton.elim _ _
  locality _ _ := ⟨0, by
    funext p q
    exact Subsingleton.elim _ _⟩
  borcherds _ _ _ _ _ _ := by
    dsimp
    refine ⟨?_, ?_, ?_, Subsingleton.elim _ _⟩
    all_goals
      change Set.Finite (Function.support _)
      rw [show Function.support _ = ∅ from Set.eq_empty_iff_forall_notMem.mpr
        (fun _ h => h (Subsingleton.elim _ _))]
      exact Set.finite_empty

private def zeroOPE {R : Type z} [AddCommGroup R] [Module ℂ R] :
    LocalOPE (Q := ZeroSpace.{w}) zeroVertexAlgebra.{u}
      (0 : LinearMap.BilinForm ℂ (ZeroSpace.{v})) 0
      (0 : (⋀[ℂ]^2 ZeroSpace.{v}) →ₗ[ℂ] R) where
  iP := 0
  iQ := 0
  iR := 0
  π := 0
  conformal := 0
  C := 0
  project_primary _ := Subsingleton.elim _ _
  project_vacuum := Subsingleton.elim _ _
  ope_two _ _ := Subsingleton.elim _ _
  ope_one _ _ := Subsingleton.elim _ _
  ope_zero _ _ := Subsingleton.elim _ _
  primary_commutator_vacuum _ := Subsingleton.elim _ _
  translation_mode _ _ _ := Subsingleton.elim _ _
  conformal_translation _ := Subsingleton.elim _ _
  conformal_weight _ := Subsingleton.elim _ _
  project_translation _ := Subsingleton.elim _ _
  normal_left_zero _ _ _ := Subsingleton.elim _ _
  normal_right_tail _ _ _ _ := Subsingleton.elim _ _

private theorem zeroSymm : (0 : LinearMap.BilinForm ℂ ZeroSpace.{v}).IsSymm :=
  ⟨fun _ _ => rfl⟩

private theorem zeroNondegenerate :
    (0 : LinearMap.BilinForm ℂ ZeroSpace.{v}).Nondegenerate :=
  ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

abbrev ModuleParams := Σ P : Type v, Σ group : AddCommGroup P, @Module ℂ P _ group.toAddCommMonoid

abbrev EndAt (p : ModuleParams.{v}) := @LinearMap ℂ ℂ _ _ (RingHom.id ℂ)
  p.1 p.1 p.2.1.toAddCommMonoid p.2.1.toAddCommMonoid p.2.2 p.2.2

abbrev WedgeMapAt (p : ModuleParams.{v}) := by
  letI := p.2.1
  letI := p.2.2
  exact (⋀[ℂ]^2 p.1) →ₗ[ℂ] Module.End ℂ p.1

abbrev BilinAt (p : ModuleParams.{v}) := by
  letI := p.2.1
  letI := p.2.2
  exact LinearMap.BilinForm ℂ p.1

abbrev equalitySignature (X : ModuleParams.{v} → Type v) :=
  signature ModuleParams.{v} X (fun p => X p → Prop)

def equalityReadout (X : ModuleParams.{v} → Type v) : Realization (equalitySignature X) :=
  realize _ (fun _ _ x y => x = y) (fun e => nomatch e)

def rejectedEquality (X : ModuleParams.{v} → Type v) : Realization (equalitySignature X) :=
  realize _ (fun _ _ x y => x ≠ y) (fun e => nomatch e)

/-- The readout compares the projected weight-five mode with the corrected commutator. -/
abbrev mixedArena : Arena where
  signature := equalitySignature EndAt.{v}
  Law r := ∀ {V : Type u} {P : Type v} {Q : Type w} {R : Type z}
    [AddCommGroup V] [Module ℂ V] [group : AddCommGroup P] [scalars : Module ℂ P]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    {F : StateFieldVertexAlgebra V} {s : LinearMap.BilinForm ℂ P}
    {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
    (H : LocalOPE (Q := Q) F s B D) (_hs : s.IsSymm) (a b : P),
    r.readout () ⟨P, group, scalars⟩ (H.weightFiveAction (D (wedge a b)))
      (H.primaryAction a * H.primaryAction b - H.primaryAction b * H.primaryAction a -
        (2 / 25 : ℂ) • H.primaryAction (B (wedge a b)) -
        (3 / 8 : ℂ) • W s (wedge a b))

private theorem mixedRejected :
    ¬ mixedArena.{u,v,w,z}.Law (rejectedEquality EndAt.{v}) :=
  fun h => h (zeroOPE (R := ZeroSpace.{z})) zeroSymm 0 0 (Subsingleton.elim _ _)

private theorem endDependence : ObservationalDependence _ (equalityReadout EndAt.{v}) := by
  intro i
  let p : ModuleParams.{v} := ⟨ULift.{v} ℂ, inferInstance, inferInstance⟩
  refine ⟨p, 0, LinearMap.id, ?_⟩
  intro h
  have he : (LinearMap.id : EndAt p) = 0 := Eq.mp (congrFun h 0) rfl
  exact one_ne_zero (congrArg (fun f : EndAt p => (f (ULift.up 1)).down) he)

def mixedSource :
    Registration mixedArena.{u,v,w,z} (type_of% @LocalOPE.mixed_primary_ope.{u,v,w,z}) where
  actual := equalityReadout EndAt
  bridge := Iff.rfl
  variation := ⟨@LocalOPE.mixed_primary_ope, rejectedEquality EndAt, mixedRejected⟩
  sensitivity := sensitivity _ _ _ mixedRejected
  dependence := endDependence

/-- The readout compares two whole maps out of the exterior square. -/
def factorLaw (r : Realization (equalitySignature WedgeMapAt.{v})) : Prop :=
  ∀ {V : Type u} {P : Type v} {Q : Type w} {R : Type z}
    [AddCommGroup V] [Module ℂ V] [group : AddCommGroup P] [scalars : Module ℂ P]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    {F : StateFieldVertexAlgebra V} {s : LinearMap.BilinForm ℂ P}
    {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
    (H : LocalOPE (Q := Q) F s B D) (_hs : s.IsSymm),
    r.readout () ⟨P, group, scalars⟩ ((3 / 8 : ℂ) • W s)
      (H.jacobiDefect + (23 / 25 : ℂ) • H.primaryAction.comp B + -(H.weightFiveAction.comp D))

abbrev factorArena : Arena where
  signature := equalitySignature WedgeMapAt.{v}
  Law := factorLaw.{u,v,w,z}

private theorem factorRejected :
    ¬ factorArena.{u,v,w,z}.Law (rejectedEquality WedgeMapAt.{v}) :=
  fun h => h (zeroOPE (R := ZeroSpace.{z})) zeroSymm (Subsingleton.elim _ _)

private abbrev PairSpace := ULift.{v} (Fin 2) → ℂ
private abbrev pairParams : ModuleParams.{v} := ⟨PairSpace.{v}, inferInstance, inferInstance⟩
private def pairForm : BilinAt pairParams.{v} := dotProductBilin ℂ ℂ

private theorem pairFormNondegenerate : pairForm.{v}.Nondegenerate := by
  constructor
  · intro a h
    exact dotProduct_eq_zero a h
  · intro a h
    exact dotProduct_eq_zero a fun b => (dotProduct_comm a b).trans (h b)

private def pairWedge : ⋀[ℂ]^2 PairSpace.{v} :=
  wedge (Pi.single (ULift.up 0) 1) (Pi.single (ULift.up 1) 1)

private theorem pairWedgeNonzero : pairWedge.{v} ≠ 0 := by
  intro h
  let a : PairSpace.{v} := Pi.single (ULift.up 0) 1
  let b : PairSpace.{v} := Pi.single (ULift.up 1) 1
  have ha := congrArg (fun x => W pairForm x b (ULift.up 0)) h
  change W pairForm (wedge a b) b (ULift.up 0) = W pairForm 0 b (ULift.up 0) at ha
  rw [W_wedge_apply] at ha
  have hb : pairForm b b = 1 := by
    change dotProduct b (Pi.single (ULift.up 1) 1) = 1
    rw [dotProduct_single_one]
    simp [b]
  have h10 : (ULift.up (1 : Fin 2) : ULift.{v} (Fin 2)) ≠ ULift.up 0 := by decide
  simp [hb, a, b, Ne.symm h10] at ha
  exact one_ne_zero (show (1 : ℂ) = 0 from ha)

private theorem wedgeMapDependence :
    ObservationalDependence _ (equalityReadout WedgeMapAt.{v}) := by
  intro i
  refine ⟨pairParams, 0, W pairForm, ?_⟩
  intro h
  have he : (W pairForm : WedgeMapAt pairParams) = 0 := Eq.mp (congrFun h 0) rfl
  apply pairWedgeNonzero.{v}
  apply W_injective pairForm pairFormNondegenerate
  simp [he]

def factorSource :
    Registration factorArena.{u,v,w,z}
      (type_of% @LocalOPE.mixed_primary_factorization.{u,v,w,z}) where
  actual := equalityReadout WedgeMapAt
  bridge := Iff.rfl
  variation := ⟨@LocalOPE.mixed_primary_factorization, rejectedEquality WedgeMapAt, factorRejected⟩
  sensitivity := sensitivity _ _ _ factorRejected
  dependence := wedgeMapDependence

abbrev wedgeSignature := signature ModuleParams.{v} BilinAt WedgeMapAt

def wedgeReadout : Realization wedgeSignature.{v} :=
  realize _ (fun _ p s => @W p.1 p.2.1 p.2.2 s) (fun e => nomatch e)

def rejectedWedge : Realization wedgeSignature.{v} :=
  realize _ (fun _ p _ => by
    letI := p.2.1
    letI := p.2.2
    exact 0) (fun e => nomatch e)

abbrev wedgeArena : Arena where
  signature := wedgeSignature.{v}
  Law r := ∀ {P : Type v} [group : AddCommGroup P] [scalars : Module ℂ P]
    [FiniteDimensional ℂ P] (s : LinearMap.BilinForm ℂ P) (_hn : s.Nondegenerate),
    Function.Injective (r.readout () ⟨P, group, scalars⟩ s)

private theorem wedgeRejected : ¬ wedgeArena.{v}.Law rejectedWedge :=
  fun h => pairWedgeNonzero.{v} (h pairForm pairFormNondegenerate (a₁ := pairWedge)
    (a₂ := 0) rfl)

def wedgeSource : Registration wedgeArena.{v} (type_of% @W_injective.{v}) where
  actual := wedgeReadout
  bridge := Iff.rfl
  variation := ⟨@W_injective, rejectedWedge, wedgeRejected⟩
  sensitivity := sensitivity _ _ _ wedgeRejected
  dependence := by
    intro i
    refine ⟨pairParams, 0, pairForm, ?_⟩
    intro h
    change W 0 = W pairForm at h
    have hzero : W (0 : BilinAt pairParams) = 0 := by
      apply wedge_ext
      intro a b
      apply LinearMap.ext
      intro x
      rw [W_wedge_apply]
      simp
    rw [hzero] at h
    apply pairWedgeNonzero.{v}
    apply W_injective pairForm pairFormNondegenerate
    simp [← h]

abbrev natComparison := signature Unit (fun _ => ℕ) (fun _ => ℕ → Prop)

def rankReadout : Realization natComparison :=
  realize _ (fun _ _ m n => m ≤ n) (fun e => nomatch e)

def rejectedRank : Realization natComparison :=
  realize _ (fun _ _ m n => m < n) (fun e => nomatch e)

/-- The readout compares the dimension deficit with the rank of the Jacobi defect. -/
abbrev rankArena : Arena where
  signature := natComparison
  Law r := ∀ {V : Type u} {P : Type v} {Q : Type w} {R : Type z}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    {F : StateFieldVertexAlgebra V} {s : LinearMap.BilinForm ℂ P}
    {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
    (H : LocalOPE (Q := Q) F s B D) [FiniteDimensional ℂ P] [FiniteDimensional ℂ R]
    (_hs : s.IsSymm) (_hn : s.Nondegenerate),
    r.readout () () ((Module.finrank ℂ P).choose 2 - Module.finrank ℂ P - Module.finrank ℂ R)
      (Module.finrank ℂ (LinearMap.range H.jacobiDefect))

private theorem rankRejected : ¬ rankArena.{u,v,w,z}.Law rejectedRank := by
  intro h
  have hb := h (zeroOPE (R := ZeroSpace.{z})) zeroSymm zeroNondegenerate
  change _ < Module.finrank ℂ (LinearMap.range (zeroOPE (R := ZeroSpace.{z})).jacobiDefect) at hb
  rw [Module.finrank_eq_zero_of_subsingleton (R := ℂ)
    (M := LinearMap.range (zeroOPE (R := ZeroSpace.{z})).jacobiDefect)] at hb
  exact Nat.not_lt_zero _ hb

def rankSource :
    Registration rankArena.{u,v,w,z} (type_of% @LocalOPE.jacobi_rank_bound.{u,v,w,z}) where
  actual := rankReadout
  bridge := Iff.rfl
  variation := ⟨@LocalOPE.jacobi_rank_bound, rejectedRank, rankRejected⟩
  sensitivity := sensitivity _ _ _ rankRejected
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    intro h
    exact Nat.not_succ_le_zero _ (Eq.mp (congrFun h 0) (Nat.le_refl 0))

def dimensionReadout : Realization natComparison :=
  realize _ (fun _ _ m n => m = n) (fun e => nomatch e)

def rejectedDimension : Realization natComparison :=
  realize _ (fun _ _ _ _ => True) (fun e => nomatch e)

/-- The weight-three dimension test is necessary before applying the numerical bound. -/
abbrev c48Arena : Arena where
  signature := natComparison
  Law r := ∀ {V : Type u} {P : Type v} {Q : Type w} {R : Type z}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    {F : StateFieldVertexAlgebra V} {s : LinearMap.BilinForm ℂ P}
    {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}
    (H : LocalOPE (Q := Q) F s B D) [FiniteDimensional ℂ P] [FiniteDimensional ℂ R]
    (_hs : s.IsSymm) (_hn : s.Nondegenerate)
    (_hp : r.readout () () (Module.finrank ℂ P) 42987519)
    (_hr : Module.finrank ℂ R = 8463511703277),
    915499818703125 ≤ Module.finrank ℂ (LinearMap.range H.jacobiDefect)

private theorem c48Rejected : ¬ c48Arena.{u,v,w,z}.Law rejectedDimension := by
  intro h
  let R := ULift.{z} (Fin 8463511703277) → ℂ
  have hr : Module.finrank ℂ R = 8463511703277 := by simp [R]
  have hb := h (zeroOPE (R := R)) zeroSymm zeroNondegenerate True.intro hr
  rw [Module.finrank_eq_zero_of_subsingleton] at hb
  omega

def c48Source : Registration c48Arena.{u,v,w,z} (type_of% @LocalOPE.jacobi_rank_c48.{u,v,w,z}) where
  actual := dimensionReadout
  bridge := Iff.rfl
  variation := ⟨@LocalOPE.jacobi_rank_c48, rejectedDimension, c48Rejected⟩
  sensitivity := sensitivity _ _ _ c48Rejected
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    intro h
    exact Nat.one_ne_zero (Eq.mp (congrFun h 0) rfl)

def mixedRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@LocalOPE.mixed_primary_ope.{u,v,w,z})
      (Realization (equalitySignature EndAt.{v})) Unit Unit := {
  unitName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.mixedUnit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.mixedSource
  realizationSource := none
  generated := false
  arena := .source ⟨mixedArena⟩
  objectArena := .source ⟨mixedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source mixedArena ⟨mixedSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (equalitySignature EndAt.{v})
    (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def factorRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@LocalOPE.mixed_primary_factorization.{u,v,w,z})
      (Realization (equalitySignature WedgeMapAt.{v})) Unit Unit := {
  unitName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.factorUnit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.factorSource
  realizationSource := none
  generated := false
  arena := .source ⟨factorArena⟩
  objectArena := .source ⟨factorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source factorArena ⟨factorSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (equalitySignature WedgeMapAt.{v})
    (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def rankRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@LocalOPE.jacobi_rank_bound.{u,v,w,z}) (Realization natComparison) Unit Unit := {
  unitName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.rankUnit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.rankSource
  realizationSource := none
  generated := false
  arena := .source ⟨rankArena⟩
  objectArena := .source ⟨rankArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rankArena ⟨rankSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize natComparison (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def c48Registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@LocalOPE.jacobi_rank_c48.{u,v,w,z}) (Realization natComparison) Unit Unit := {
  unitName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.c48Unit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.c48Source
  realizationSource := none
  generated := false
  arena := .source ⟨c48Arena⟩
  objectArena := .source ⟨c48Arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source c48Arena ⟨c48Source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize natComparison (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "domain", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def wedgeRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@W_injective.{v}) (Realization wedgeSignature.{v}) Unit Unit := {
  unitName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.wedgeUnit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.wedgeSource
  realizationSource := none
  generated := false
  arena := .source ⟨wedgeArena⟩
  objectArena := .source ⟨wedgeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source wedgeArena ⟨wedgeSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wedgeSignature (fun _ p s => @W p.1 p.2.1 p.2.2 s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
