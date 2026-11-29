import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.ScaledWeightedPairedDigraph
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Ring.ULift

/-! Source observation of the constant products at tagged natural basis vectors. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.ScaledWeightedPairedDigraph

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints
  (Coordinates naturalBasis)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.ScaledWeightedPairedDigraph

noncomputable section

abbrev Inputs.{r,v} := Σ R : Type r, Σ V : Type v, Σ _ : CommRing R,
  Σ _ : V → V → R, Σ _ : V → Rˣ, Σ _ : ℕ, Fintype V

abbrev signature.{r,v} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{r,v} (fun p => p.2.1 ⊕ p.2.1)
    (fun p => Coordinates p.1 p.2.1)

def actual.{r,v} : Realization signature.{r,v} :=
  realize signature (fun _ p i =>
    letI := p.2.2.1
    letI := p.2.2.2.2.2.2
    product p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 (fun _ => naturalBasis i))
    (fun a => nomatch a)

def rejected.{r,v} : Realization signature.{r,v} :=
  realize signature (fun _ p _ => letI := p.2.2.1; 0) (fun a => nomatch a)

abbrev arena.{r,v} : Arena where
  signature := signature.{r,v}
  Law A := ∀ {R : Type r} {V : Type v} [ring : CommRing R]
    {w : V → V → R} {d : V → Rˣ} {m : ℕ} [finite : Fintype V] (_hm : 0 < m) (i : V ⊕ V),
    A.readout () ⟨R, V, ring, w, d, m, finite⟩ i = productBasis w d i

private abbrev TestRing.{r} := ULift.{r} ℤ
private abbrev TestVertices.{v} := ULift.{v} Bool

private abbrev testInputs.{r,v} : Inputs.{r,v} :=
  ⟨TestRing, TestVertices, inferInstance, fun _ _ => 0, fun _ => 1, 1, inferInstance⟩

open Classical in
private theorem basis_inr_coord.{r,v} (x y : TestVertices.{v}) :
    productBasis (R := TestRing.{r}) (fun _ _ => 0) (fun _ => 1) (.inr x) (.inl y) =
      if y = x then 1 else 0 := by
  classical
  unfold productBasis
  rw [Module.Basis.unitsSMul_apply]
  change (1 : TestRing.{r}) * _ = _
  rw [one_mul]
  rw [_root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra.coeff_fe]
  by_cases h : y = x <;> simp [h]

private theorem rejectedLaw.{r,v} : ¬ arena.{r,v}.Law rejected.{r,v} := by
  intro law
  let x : TestVertices.{v} := ⟨false⟩
  have h := congr_fun (law (R := TestRing.{r}) (w := fun _ _ => 0) (d := fun _ => 1)
    Nat.one_pos (.inr x)) (.inl x)
  change (0 : TestRing.{r}) = _ at h
  rw [basis_inr_coord] at h
  simp at h

private theorem depends.{r,v} :
    ObservationalDependence signature.{r,v} actual.{r,v} := by
  intro role
  let x : TestVertices.{v} := ⟨false⟩
  let y : TestVertices.{v} := ⟨true⟩
  refine ⟨testInputs, .inr x, .inr y, fun he => ?_⟩
  change product (R := TestRing.{r}) (fun _ _ => 0) (fun _ => 1) 1
      (fun _ => naturalBasis (.inr x)) =
    product (fun _ _ => 0) (fun _ => 1) 1 (fun _ => naturalBasis (.inr y)) at he
  rw [product_constant Nat.one_pos, product_constant Nat.one_pos] at he
  have h := congr_fun he (.inl x)
  rw [basis_inr_coord, basis_inr_coord] at h
  simp [show x ≠ y by decide] at h

def evidence.{r,v} : Registration arena.{r,v} (type_of% @product_constant.{r,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@product_constant, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedLaw
  dependence := depends

def registration.{r,v} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@product_constant.{r,v}) (Realization signature.{r,v}) Unit Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.ScaledWeightedPairedDigraph.product_constant |>.str
      "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.ScaledWeightedPairedDigraph
    definition := none
    coordinates := #[0, 1, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Action

open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra (pairedPerm)

def Inputs.{r,v} := Σ R : Type r, Σ V : Type v, Σ _ : CommRing R,
  Σ E : V → V → Prop, Σ w : V → V → R, Σ d : V → Rˣ, Σ m : ℕ,
  Σ _ : Parameters E w d m, Coordinates R V

abbrev signature.{r,v} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{r,v} (fun p => p.2.1 ⊕ p.2.1)
    (fun p => p.1)

private def observe.{r,v} (p : Inputs.{r,v}) : (p.2.1 ⊕ p.2.1) → p.1 :=
  match p with
  | ⟨_, _, ring, _, _, _, _, t, x⟩ => fun i =>
    letI := ring
    actionLinear t x (pairedPerm t.perm.val i)

def actual.{r,v} : Realization signature.{r,v} :=
  realize signature (fun _ => observe) (fun a => nomatch a)

def rejected.{r,v} : Realization signature.{r,v} :=
  realize signature (fun _ p _ => letI := p.2.2.1; 0) (fun a => nomatch a)

abbrev arena.{r,v} : Arena where
  signature := signature.{r,v}
  Law A := ∀ {R : Type r} {V : Type v} [ring : CommRing R] {E : V → V → Prop}
    {w : V → V → R} {d : V → Rˣ} {m : ℕ} (t : Parameters E w d m)
    (x : Coordinates R V) (i : V ⊕ V),
    A.readout () ⟨R, V, ring, E, w, d, m, t, x⟩ i =
      (↑(Sum.elim t.phase t.phase i) : R) * x i

private def testPhase.{r,v} :
    Parameters (fun (_ _ : TestVertices.{v}) => False)
      (fun _ _ => (0 : TestRing.{r})) (fun _ => 1) 2 where
  perm := 1
  phase := fun _ => 1
  phase_pow := by simp
  weight_mul_phase := by simp

private def testVector.{r,v} (i : TestVertices.{v} ⊕ TestVertices.{v}) : TestRing.{r} :=
  Sum.elim (fun _ => 1) (fun _ => 0) i

private theorem rejectedLaw.{r,v} : ¬ arena.{r,v}.Law rejected.{r,v} := by
  intro h
  have he := h testPhase.{r,v} testVector (.inl ⟨false⟩)
  change (0 : TestRing.{r}) = 1 * 1 at he
  simp at he

private theorem depends.{r,v} :
    ObservationalDependence signature.{r,v} actual.{r,v} := by
  intro role
  let i : TestVertices.{v} ⊕ TestVertices.{v} := .inl ⟨false⟩
  let j : TestVertices.{v} ⊕ TestVertices.{v} := .inr ⟨false⟩
  refine ⟨⟨TestRing, TestVertices, inferInstance, fun _ _ => False, fun _ _ => 0, fun _ => 1,
    2, testPhase, testVector⟩, i, j, fun he => ?_⟩
  change actionLinear testPhase.{r,v} testVector (pairedPerm testPhase.perm.val i) =
    actionLinear testPhase.{r,v} testVector (pairedPerm testPhase.perm.val j) at he
  rw [actionLinear_apply, actionLinear_apply] at he
  change (1 : TestRing.{r}) * 1 = 1 * 0 at he
  simp at he

def evidence.{r,v} : Registration arena.{r,v} (type_of% @actionLinear_apply.{r,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actionLinear_apply, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedLaw
  dependence := depends

def registration.{r,v} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@actionLinear_apply.{r,v}) (Realization signature.{r,v}) Unit Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.ScaledWeightedPairedDigraph.actionLinear_apply |>.str
      "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.ScaledWeightedPairedDigraph
    definition := none
    coordinates := #[0, 1, 3, 4, 5, 6, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Action

end

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.ScaledWeightedPairedDigraph
