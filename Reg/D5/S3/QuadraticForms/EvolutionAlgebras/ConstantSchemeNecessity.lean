import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.ConstantSchemeNecessity
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.Rat.Defs

/-! Source-bound observations of the scalar exponent and the order of the central subgroup. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.ConstantSchemeNecessity
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints (Aut)

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.ConstantSchemeNecessity

open Polynomial Function

universe u v w

noncomputable section

private abbrev Product (R : Type*) [CommRing R] (ι : Type*) (n : ℕ) :=
  MultilinearMap R (fun _ : Fin (n + 1) => ι → R) (ι → R)

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev scalarArena : Arena where
  signature := signature
  Law A := ∀ {R : Type u} {ι : Type v} [CommRing R] {n : ℕ}
    [Fintype ι] [DecidableEq ι] (μ : Product R ι n) (_hn : n ≠ 0) (i₀ : ι),
    Injective (scalarAut μ) ∧
    (scalarAut μ).range ≤ Subgroup.center (Aut μ) ∧
    ∀ f : Aut μ, f ∈ (scalarAut μ).range ↔
      let a := f.val (Pi.single i₀ 1) i₀
      a ^ (A.readout () () n) = 1 ∧
      ∀ i j, f.val (Pi.single j 1) i = if i = j then a else 0

private theorem scalarRejected : ¬ scalarArena.{u,v}.Law rejected := by
  intro h
  let R := ULift.{u} ℚ
  let ι := PUnit.{v + 1}
  let μ : Product R ι 1 := 0
  have htwo : (2 : R) ≠ 0 := fun he =>
    (by norm_num : (2 : ℚ) ≠ 0) (congrArg ULift.down he)
  let f : Aut μ := ⟨LinearEquiv.smulOfUnit (Units.mk0 2 htwo), by simp [μ, Aut]⟩
  let i₀ : ι := PUnit.unit
  have hmem : f ∈ (scalarAut μ).range := by
    apply (h μ one_ne_zero i₀).2.2 f |>.mpr
    refine ⟨pow_zero _, fun i j => ?_⟩
    rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀]
    simp
  have he := ((scalarAut_closedCentral μ one_ne_zero i₀).2.2 f).mp hmem |>.1
  change ((2 : R) * (Pi.single i₀ 1 : ι → R) i₀) ^ 1 = 1 at he
  have : (2 : R) = 1 := by simpa using he
  exact (by norm_num : (2 : ℚ) ≠ 1) (congrArg ULift.down this)

def scalarEvidence : Registration scalarArena.{u,v} (type_of% @scalarAut_closedCentral.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scalarAut_closedCentral.{u,v}, rejected, scalarRejected.{u,v}⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity scalarArena.{u,v}.Law
    actual rejected scalarRejected.{u,v}
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def scalarRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@scalarAut_closedCentral.{u,v}) (Realization signature) Type Unit where
  unitName := `D5.S3.QuadraticForms.EvolutionAlgebras.ConstantSchemeNecessity.scalarAut_closedCentral.__information_unit
  realizationName := ``scalarEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨scalarArena.{u,v}⟩
  objectArena := .source ⟨scalarArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scalarArena.{u,v} ⟨scalarEvidence.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.ConstantSchemeNecessity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev necessityArena : Arena where
  signature := signature
  Law A := ∀ {K : Type u} [Field K] {ι : Type v}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} (_hn : n ≠ 0)
    {H : Type w} [Group H] [Fintype H] {μ : Product K ι n} (ρ : H →* Aut μ)
    (_hfaithful : Injective ρ) (_hconst : HasConstantPoints μ ρ),
    (X ^ n - 1 : K[X]).Splits ∧ (X ^ n - 1 : K[X]).Separable ∧
    ∃ ζ : K, IsPrimitiveRoot ζ n ∧
      ∃ C : Subgroup H, C ≤ Subgroup.center H ∧ IsCyclic C ∧ Nat.card C = A.readout () () n

private def unitProduct (R : Type u) [CommRing R] : Product R PUnit.{v + 1} 1 :=
  (MultilinearMap.mkPiRing R _ 1).compLinearMap (fun _ => LinearMap.proj PUnit.unit)

private theorem unitProduct_apply {R : Type u} [CommRing R]
    (x : Fin 2 → PUnit.{v + 1} → R) :
    unitProduct R x PUnit.unit = x 0 PUnit.unit * x 1 PUnit.unit := by
  simp [unitProduct, MultilinearMap.mkPiRing_apply, Fin.prod_univ_two]

private theorem extendUnitProduct {K R : Type u} [Field K] [CommRing R] [Algebra K R] :
    extendProduct (unitProduct.{u,v} K) R = unitProduct R := by
  ext x i
  have hi : i = PUnit.unit := Subsingleton.elim _ _
  subst i
  simp [extendProduct, unitProduct_apply, MultilinearMap.mkPiRing_apply, Fin.prod_univ_two]

private theorem unitAutUnique {R : Type u} [CommRing R] :
    Subsingleton (Aut (unitProduct.{u,v} R)) := by
  refine ⟨fun f g => ?_⟩
  suffices ∀ f : Aut (unitProduct.{u,v} R), f = 1 by rw [this f, this g]
  intro f
  let z := f.val (fun _ => 1) PUnit.unit
  have hscalar (x : PUnit.{v + 1} → R) :
      f.val x PUnit.unit = x PUnit.unit * z := by
    have hx : x = x PUnit.unit • (fun _ => 1 : PUnit.{v + 1} → R) := by
      funext i
      rw [Subsingleton.elim i PUnit.unit]
      simp
    conv_lhs => rw [hx, f.val.map_smul]
    rfl
  have hidem : z = z * z := by
    have hp := congrFun (f.prop (fun _ _ => 1)) PUnit.unit
    have ho : unitProduct R (fun _ _ => 1 : Fin 2 → PUnit.{v + 1} → R) =
        (fun _ => 1) := by ext i; cases i; simp [unitProduct_apply]
    rw [ho, unitProduct_apply] at hp
    exact hp
  have hunit : z = 1 := by
    obtain ⟨x, hx⟩ := f.val.surjective (fun _ => 1)
    have hp : x PUnit.unit * z = 1 := (hscalar x).symm.trans (congrFun hx _)
    calc
      z = (x PUnit.unit * z) * z := by rw [hp, one_mul]
      _ = x PUnit.unit * z := by rw [mul_assoc, ← hidem]
      _ = 1 := hp
  apply Subtype.ext
  ext x i
  rw [Subsingleton.elim i PUnit.unit]
  simpa [hunit] using hscalar x

private theorem unitConstantPoints (K : Type u) [Field K] :
    HasConstantPoints (unitProduct.{u,v} K)
      (1 : PUnit.{w + 1} →* Aut (unitProduct.{u,v} K)) := by
  intro R _ _
  rw [extendUnitProduct]
  have : Subsingleton (Aut (unitProduct.{u,v} R)) := unitAutUnique
  have : Subsingleton {q : PUnit.{w + 1} → R // CompleteOrthogonalIdempotents q} := by
    refine ⟨fun q r => Subtype.ext (funext fun g => ?_)⟩
    rw [Subsingleton.elim g PUnit.unit]
    exact (CompleteOrthogonalIdempotents.unique_iff.mp q.prop).trans
      (CompleteOrthogonalIdempotents.unique_iff.mp r.prop).symm
  let q₁ : {q : PUnit.{w + 1} → R // CompleteOrthogonalIdempotents q} :=
    ⟨1, CompleteOrthogonalIdempotents.unique_iff.mpr rfl⟩
  refine ⟨⟨fun _ => 1, fun _ => q₁, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩, fun q i j => ?_⟩
  rw [Subsingleton.elim q q₁]
  cases i
  cases j
  simp [q₁]

private theorem necessityRejected : ¬ necessityArena.{u,v,w}.Law rejected := by
  intro h
  let K := ULift.{u} ℚ
  let ρ : PUnit.{w + 1} →* Aut (unitProduct.{u,v} K) := 1
  obtain ⟨_, _, _, _, C, _, _, hC⟩ :=
    h one_ne_zero ρ (fun _ _ _ => Subsingleton.elim _ _) (unitConstantPoints K)
  exact (Nat.ne_of_gt (Nat.card_pos (α := C))) hC

def necessityEvidence :
    Registration necessityArena.{u,v,w} (type_of% @constant_points_necessary.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@constant_points_necessary.{u,v,w}, rejected, necessityRejected.{u,v,w}⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity necessityArena.{u,v,w}.Law
    actual rejected necessityRejected.{u,v,w}
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def necessityRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@constant_points_necessary.{u,v,w}) (Realization signature) Type Unit where
  unitName := `D5.S3.QuadraticForms.EvolutionAlgebras.ConstantSchemeNecessity.constant_points_necessary.__information_unit
  realizationName := ``necessityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨necessityArena.{u,v,w}⟩
  objectArena := .source ⟨necessityArena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source necessityArena.{u,v,w} ⟨necessityEvidence.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.ConstantSchemeNecessity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "body", "arg", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.ConstantSchemeNecessity
