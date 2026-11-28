import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.PositiveKernels.KernelRowRank
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Order.ULift

/-! Source-bound observations of sampled Gram products and ranks.

The left-null intervention adds the all-ones vector to the sampled product. It fails on
a singleton sample of the zero kernel. The right-null intervention replaces the right
multiplication map in the universal law with the zero map. On the constant-one kernel
sampled twice, the two original kernels coincide. Selecting just the first row gives
a nonzero row combination. The rank interventions add one to the reported rank and fail on
the empty sample. Singleton matrices distinguish each actual readout within a fixed
parameter fiber.
-/

namespace Reg.D5.S3.Geometry.PositiveKernels.KernelRowRank

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix OmegaMath.KernelRowRank
open scoped BigOperators

set_option autoImplicit false

noncomputable section

private local instance liftStar.{u} : StarRing (ULift.{u} ℝ) := starRingOfComm

private local instance liftTrivialStar.{u} : TrivialStar (ULift.{u} ℝ) := ⟨fun _ => rfl⟩

private local instance liftStarOrdered.{u} : StarOrderedRing (ULift.{u} ℝ) :=
  .of_nonneg_iff' (fun {a b} h z =>
    show z.down + a.down ≤ z.down + b.down from
      add_le_add_right (show a.down ≤ b.down from h) z.down)
    (fun r => by
      refine ⟨fun hr => ⟨⟨√r.down⟩, ULift.ext (Real.mul_self_sqrt hr).symm⟩, ?_⟩
      rintro ⟨s, rfl⟩
      exact mul_self_nonneg s.down)

private abbrev point.{x} : ULift.{x} Unit := ⟨()⟩

private def embedding.{f,e} : ULift.{f} ℝ →+* ULift.{e} ℝ :=
  (RingHom.id ℝ).ulift

private theorem zeroExtensions.{x,f,e} (n : ℕ) (p : Fin n → ULift.{x} Unit) :
    ∀ t ∉ Set.range p, (0 : Matrix (Fin n) (Fin n) (ULift.{f} ℝ)).rank < n →
      let _q : Fin (n + 1) → ULift.{x} Unit := Fin.cons t p
      (Matrix.of fun _ _ : Fin (n + 1) => embedding.{f,e} (0 : ULift.{f} ℝ)).PosSemidef := by
  intro t _ _
  rw [map_zero]
  exact
    (Matrix.PosSemidef.zero : (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) (ULift.{e} ℝ)).PosSemidef)

private abbrev rankSignature.{u} : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ R : Type u, Σ _ : Field R, ℕ)
    (fun p => Matrix (Fin p.2.2) (Fin p.2.2) p.1) (fun _ => ℕ)

private def rankActual.{u} : Realization rankSignature.{u} :=
  realize rankSignature (fun _ p M => letI := p.2.1; M.rank) (fun a => nomatch a)

private def rankShifted.{u} : Realization rankSignature.{u} :=
  realize rankSignature (fun _ p M => letI := p.2.1; M.rank.succ) (fun a => nomatch a)

private theorem rankDependence.{u} : ObservationalDependence rankSignature.{u} rankActual := by
  intro i
  refine ⟨⟨ULift.{u} ℝ, inferInstance, 1⟩, 1, 0, ?_⟩
  change (1 : Matrix (Fin 1) (Fin 1) (ULift.{u} ℝ)).rank ≠
    (0 : Matrix (Fin 1) (Fin 1) (ULift.{u} ℝ)).rank
  simp [Matrix.rank_one, Matrix.rank_zero]

namespace LeftNullspace

private abbrev signature.{u} : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ R : Type u, Σ _ : Field R, Σ n : ℕ, Fin n → R)
    (fun p => Matrix (Fin p.2.2.1) (Fin p.2.2.1) p.1) (fun p => Fin p.2.2.1 → p.1)

private def actual.{u} : Realization signature.{u} :=
  realize signature (fun _ p M => letI := p.2.1; p.2.2.2 ᵥ* M) (fun a => nomatch a)

private def shifted.{u} : Realization signature.{u} :=
  realize signature (fun _ p M => letI := p.2.1; p.2.2.2 ᵥ* M + 1) (fun a => nomatch a)

private abbrev arena.{x,f,e} : Arena where
  signature := signature.{f}
  Law r := ∀ {X : Type x} {F : Type f} {E : Type e} [fF : Field F] [Field E]
      [PartialOrder E] [StarRing E] [StarOrderedRing E] {K : X → X → F}
      (g : F →+* E) {n : ℕ} (p : Fin n → X)
      (_hpsd : ∀ t ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
        let q : Fin (n + 1) → X := Fin.cons t p
        (Matrix.of fun i j => g (K (q i) (q j))).PosSemidef)
      (a : Fin n → F),
    r.readout () ⟨F, fF, n, a⟩ (Matrix.of fun i j => K (p i) (p j)) = 0 ↔
      ∑ i, a i • K (p i) = 0

private theorem shifted_fails.{x,f,e} : ¬ arena.{x,f,e}.Law shifted := by
  intro h
  let p : Fin 1 → ULift.{x} Unit := fun _ => point
  have obs := (h (K := fun _ _ => 0) embedding.{f,e} p
    (zeroExtensions.{x,f,e} 1 p) (0 : Fin 1 → ULift.{f} ℝ)).2 (by simp)
  change 0 ᵥ* (0 : Matrix (Fin 1) (Fin 1) (ULift.{f} ℝ)) + 1 = 0 at obs
  simp at obs

private theorem dependence.{u} : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨⟨ULift.{u} ℝ, inferInstance, 1, 1⟩, 1, 0, ?_⟩
  change (1 : Fin 1 → ULift.{u} ℝ) ᵥ* (1 : Matrix (Fin 1) (Fin 1) (ULift.{u} ℝ)) ≠
      1 ᵥ* (0 : Matrix (Fin 1) (Fin 1) (ULift.{u} ℝ))
  simp

def family.{x,f,e} : Registration arena.{x,f,e} (type_of% @vecMul_eq_zero_iff.{x,f,e}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@vecMul_eq_zero_iff.{x,f,e}, shifted, shifted_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ shifted_fails
  dependence := dependence

def audit.{x,f,e} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@vecMul_eq_zero_iff.{x,f,e}) (Realization signature.{f}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.KernelRowRank.LeftNullspace.unit
  realizationName := `Reg.D5.S3.Geometry.PositiveKernels.KernelRowRank.LeftNullspace.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{x,f,e}⟩
  objectArena := .source ⟨arena.{x,f,e}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{x,f,e} ⟨family.{x,f,e}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{f} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.KernelRowRank
    definition := none
    coordinates := #[1, 10, 13]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LeftNullspace

namespace RightNullspace

private abbrev signature.{u} : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ R : Type u, Σ _ : Field R, ℕ)
    (fun p => Matrix (Fin p.2.2) (Fin p.2.2) p.1)
    (fun p => letI := p.2.1; (Fin p.2.2 → p.1) →ₗ[p.1] (Fin p.2.2 → p.1))

private def actual.{u} : Realization signature.{u} :=
  realize signature (fun _ p M => letI := p.2.1; M.mulVecLin) (fun a => nomatch a)

private def erased.{u} : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.2.1; 0) (fun a => nomatch a)

private abbrev arena.{x,f,e} : Arena where
  signature := signature.{f}
  Law r := ∀ {X : Type x} {F : Type f} {E : Type e} [fF : Field F] [Field E]
      [PartialOrder E] [StarRing E] [StarOrderedRing E] {K : X → X → F}
      (g : F →+* E) {n : ℕ} (p : Fin n → X)
      (_hpsd : ∀ t ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
        let q : Fin (n + 1) → X := Fin.cons t p
        (Matrix.of fun i j => g (K (q i) (q j))).PosSemidef),
    (∀ a : Fin n → F, r.readout () ⟨F, fF, n⟩ (Matrix.of fun i j => K (p i) (p j)) a = 0 ↔
      ∑ i, a i • K (p i) = 0) ↔
    LinearMap.ker (Matrix.of fun i j => K (p i) (p j)).mulVecLin =
      LinearMap.ker (Matrix.of fun i j => K (p i) (p j))ᵀ.mulVecLin

private theorem erased_fails.{x,f,e} : ¬ arena.{x,f,e}.Law erased := by
  intro h
  let p : Fin 2 → ULift.{x} Bool := fun _ => ⟨false⟩
  let K : ULift.{x} Bool → ULift.{x} Bool → ULift.{f} ℝ := fun _ _ => 1
  have hpsd (t : ULift.{x} Bool) : let q : Fin 3 → ULift.{x} Bool := Fin.cons t p
      (Matrix.of fun i j => embedding.{f,e} (K (q i) (q j))).PosSemidef := by
    simp only [K, map_one]
    simpa [Matrix.vecMulVec, star_trivial] using
      (Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin 3 => (1 : ULift.{e} ℝ)))
  have hall := (h (K := K) embedding.{f,e} p (fun t _ _ => hpsd t)).2 rfl
  have obs := (hall (Fin.cons 1 0)).1 (by rfl)
  have hpoint := congrFun obs (⟨true⟩ : ULift.{x} Bool)
  simp [K, Fin.sum_univ_succ] at hpoint

private theorem dependence.{u} : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨⟨ULift.{u} ℝ, inferInstance, 1⟩, 1, 0, ?_⟩
  change (1 : Matrix (Fin 1) (Fin 1) (ULift.{u} ℝ)).mulVecLin ≠
    (0 : Matrix (Fin 1) (Fin 1) (ULift.{u} ℝ)).mulVecLin
  intro h
  have hone := DFunLike.congr_fun h 1
  simp at hone

def family.{x,f,e} :
    Registration arena.{x,f,e} (type_of% @mulVec_zero_iff_row_relation_iff_ker_eq.{x,f,e}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mulVec_zero_iff_row_relation_iff_ker_eq.{x,f,e}, erased, erased_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ erased_fails
  dependence := dependence

def audit.{x,f,e} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mulVec_zero_iff_row_relation_iff_ker_eq.{x,f,e}) (Realization signature.{f}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.KernelRowRank.RightNullspace.unit
  realizationName := `Reg.D5.S3.Geometry.PositiveKernels.KernelRowRank.RightNullspace.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{x,f,e}⟩
  objectArena := .source ⟨arena.{x,f,e}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{x,f,e} ⟨family.{x,f,e}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{f} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.KernelRowRank
    definition := none
    coordinates := #[1, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RightNullspace

namespace Rank

private abbrev arena.{x,f,e} : Arena where
  signature := rankSignature.{f}
  Law r := ∀ {X : Type x} {F : Type f} {E : Type e} [fF : Field F] [Field E]
      [PartialOrder E] [StarRing E] [StarOrderedRing E] {K : X → X → F}
      (g : F →+* E) {n : ℕ} (p : Fin n → X)
      (_hpsd : ∀ t ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
        let q : Fin (n + 1) → X := Fin.cons t p
        (Matrix.of fun i j => g (K (q i) (q j))).PosSemidef),
    r.readout () ⟨F, fF, n⟩ (Matrix.of fun i j => K (p i) (p j)) =
      Module.finrank F (Submodule.span F (Set.range fun i => K (p i)))

private theorem shifted_fails.{x,f,e} : ¬ arena.{x,f,e}.Law rankShifted := by
  intro h
  let p : Fin 0 → ULift.{x} Unit := fun _ => point
  have obs := h (K := fun _ _ => 0) embedding.{f,e} p (zeroExtensions.{x,f,e} 0 p)
  have original := rank_eq_finrank_span (K := fun _ _ => 0)
    embedding.{f,e} p (zeroExtensions.{x,f,e} 0 p)
  rw [← original] at obs
  change (0 : Matrix (Fin 0) (Fin 0) (ULift.{f} ℝ)).rank.succ =
    (0 : Matrix (Fin 0) (Fin 0) (ULift.{f} ℝ)).rank at obs
  exact (Nat.ne_of_gt (Nat.lt_succ_self _)) obs

def family.{x,f,e} :
    Registration arena.{x,f,e} (type_of% @rank_eq_finrank_span.{x,f,e}) where
  actual := rankActual
  bridge := Iff.rfl
  variation := ⟨@rank_eq_finrank_span.{x,f,e}, rankShifted, shifted_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ shifted_fails
  dependence := rankDependence

def audit.{x,f,e} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_eq_finrank_span.{x,f,e}) (Realization rankSignature.{f}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.KernelRowRank.Rank.unit
  realizationName := `Reg.D5.S3.Geometry.PositiveKernels.KernelRowRank.Rank.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{x,f,e}⟩
  objectArena := .source ⟨arena.{x,f,e}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{x,f,e} ⟨family.{x,f,e}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature.{f} rankActual.readout rankActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.KernelRowRank
    definition := none
    coordinates := #[1, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rank

namespace MappedRank

private abbrev arena.{x,f,e} : Arena where
  signature := rankSignature.{e}
  Law r := ∀ {X : Type x} {F : Type f} {E : Type e} [Field F] [fE : Field E]
      [PartialOrder E] [StarRing E] [StarOrderedRing E] {K : X → X → F}
      (g : F →+* E) {n : ℕ} (p : Fin n → X)
      (_hpsd : ∀ t ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
        let q : Fin (n + 1) → X := Fin.cons t p
        (Matrix.of fun i j => g (K (q i) (q j))).PosSemidef),
    r.readout () ⟨E, fE, n⟩ (Matrix.of fun i j => g (K (p i) (p j))) =
      Module.finrank F (Submodule.span F (Set.range fun i => K (p i)))

private theorem shifted_fails.{x,f,e} : ¬ arena.{x,f,e}.Law rankShifted := by
  intro h
  let p : Fin 0 → ULift.{x} Unit := fun _ => point
  have obs := h (K := fun _ _ => 0) embedding.{f,e} p (zeroExtensions.{x,f,e} 0 p)
  have original := rank_map_eq_finrank_span (K := fun _ _ => 0)
    embedding.{f,e} p (zeroExtensions.{x,f,e} 0 p)
  rw [← original] at obs
  change (0 : Matrix (Fin 0) (Fin 0) (ULift.{e} ℝ)).rank.succ =
    (0 : Matrix (Fin 0) (Fin 0) (ULift.{e} ℝ)).rank at obs
  exact (Nat.ne_of_gt (Nat.lt_succ_self _)) obs

def family.{x,f,e} :
    Registration arena.{x,f,e} (type_of% @rank_map_eq_finrank_span.{x,f,e}) where
  actual := rankActual
  bridge := Iff.rfl
  variation := ⟨@rank_map_eq_finrank_span.{x,f,e}, rankShifted, shifted_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ shifted_fails
  dependence := rankDependence

def audit.{x,f,e} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_map_eq_finrank_span.{x,f,e}) (Realization rankSignature.{e}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.KernelRowRank.MappedRank.unit
  realizationName := `Reg.D5.S3.Geometry.PositiveKernels.KernelRowRank.MappedRank.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{x,f,e}⟩
  objectArena := .source ⟨arena.{x,f,e}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{x,f,e} ⟨family.{x,f,e}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature.{e} rankActual.readout rankActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.KernelRowRank
    definition := none
    coordinates := #[2, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MappedRank

namespace Independent

private abbrev arena.{x,f,e} : Arena where
  signature := rankSignature.{f}
  Law r := ∀ {X : Type x} {F : Type f} {E : Type e} [fF : Field F] [Field E]
      [PartialOrder E] [StarRing E] [StarOrderedRing E] {K : X → X → F}
      (g : F →+* E) {n : ℕ} (p : Fin n → X)
      (_hpsd : ∀ t ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
        let q : Fin (n + 1) → X := Fin.cons t p
        (Matrix.of fun i j => g (K (q i) (q j))).PosSemidef),
    LinearIndependent F (fun i => K (p i)) ↔
      r.readout () ⟨F, fF, n⟩ (Matrix.of fun i j => K (p i) (p j)) = n

private theorem shifted_fails.{x,f,e} : ¬ arena.{x,f,e}.Law rankShifted := by
  intro h
  let p : Fin 0 → ULift.{x} Unit := fun _ => point
  have obs := (h (K := fun _ _ => 0) embedding.{f,e} p
    (zeroExtensions.{x,f,e} 0 p)).1 linearIndependent_empty_type
  change (0 : Matrix (Fin 0) (Fin 0) (ULift.{f} ℝ)).rank.succ = 0 at obs
  exact Nat.succ_ne_zero _ obs

def family.{x,f,e} :
    Registration arena.{x,f,e} (type_of% @linearIndependent_iff_rank_eq.{x,f,e}) where
  actual := rankActual
  bridge := Iff.rfl
  variation := ⟨@linearIndependent_iff_rank_eq.{x,f,e}, rankShifted, shifted_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ shifted_fails
  dependence := rankDependence

def audit.{x,f,e} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@linearIndependent_iff_rank_eq.{x,f,e}) (Realization rankSignature.{f}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.KernelRowRank.Independent.unit
  realizationName := `Reg.D5.S3.Geometry.PositiveKernels.KernelRowRank.Independent.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{x,f,e}⟩
  objectArena := .source ⟨arena.{x,f,e}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{x,f,e} ⟨family.{x,f,e}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature.{f} rankActual.readout rankActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.KernelRowRank
    definition := none
    coordinates := #[1, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Independent

namespace MappedIndependent

private abbrev arena.{x,f,e} : Arena where
  signature := rankSignature.{e}
  Law r := ∀ {X : Type x} {F : Type f} {E : Type e} [Field F] [fE : Field E]
      [PartialOrder E] [StarRing E] [StarOrderedRing E] {K : X → X → F}
      (g : F →+* E) {n : ℕ} (p : Fin n → X)
      (_hpsd : ∀ t ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
        let q : Fin (n + 1) → X := Fin.cons t p
        (Matrix.of fun i j => g (K (q i) (q j))).PosSemidef),
    LinearIndependent F (fun i => K (p i)) ↔
      r.readout () ⟨E, fE, n⟩ (Matrix.of fun i j => g (K (p i) (p j))) = n

private theorem shifted_fails.{x,f,e} : ¬ arena.{x,f,e}.Law rankShifted := by
  intro h
  let p : Fin 0 → ULift.{x} Unit := fun _ => point
  have obs := (h (K := fun _ _ => 0) embedding.{f,e} p
    (zeroExtensions.{x,f,e} 0 p)).1 linearIndependent_empty_type
  change (0 : Matrix (Fin 0) (Fin 0) (ULift.{e} ℝ)).rank.succ = 0 at obs
  exact Nat.succ_ne_zero _ obs

def family.{x,f,e} :
    Registration arena.{x,f,e} (type_of% @linearIndependent_iff_rank_map_eq.{x,f,e}) where
  actual := rankActual
  bridge := Iff.rfl
  variation := ⟨@linearIndependent_iff_rank_map_eq.{x,f,e}, rankShifted, shifted_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ shifted_fails
  dependence := rankDependence

def audit.{x,f,e} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@linearIndependent_iff_rank_map_eq.{x,f,e}) (Realization rankSignature.{e}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.KernelRowRank.MappedIndependent.unit
  realizationName := `Reg.D5.S3.Geometry.PositiveKernels.KernelRowRank.MappedIndependent.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{x,f,e}⟩
  objectArena := .source ⟨arena.{x,f,e}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{x,f,e} ⟨family.{x,f,e}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature.{e} rankActual.readout rankActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.KernelRowRank
    definition := none
    coordinates := #[2, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MappedIndependent

end

end Reg.D5.S3.Geometry.PositiveKernels.KernelRowRank
