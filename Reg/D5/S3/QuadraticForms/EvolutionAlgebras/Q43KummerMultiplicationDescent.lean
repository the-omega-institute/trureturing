import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.Q43KummerMultiplicationDescent
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Ring.ULift
import Mathlib.Algebra.Group.PUnit

/-! The fibre point read by evaluating the multiplication map. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.Q43KummerMultiplicationDescent

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.Q43KummerMultiplicationDescent
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.KummerFibreRealization (mulFibre)
open Polynomial
open scoped Polynomial TensorProduct

noncomputable section

universe k q t

set_option linter.checkUnivs false in
abbrev Inputs :=
  Σ (K : Type k) (Q : Type q) (ringK : CommRing K) (group : Group Q) (m : ℕ)
    (S : Type t) (ringS : CommRing S) (alg : letI := ringK; letI := ringS; Algebra K S)
    (s : letI := ringK; Q → Kˣ)
    (_ : letI := ringK; letI := group; AffineMultiplication m s) (i _j : Q),
    letI := ringK; letI := ringS; letI := alg; FibreAlgebra m (s i) →ₐ[K] S

set_option linter.checkUnivs false in
abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{k,q,t}
    (fun ⟨K, _, ringK, _, m, S, ringS, alg, s, _, _, j, _⟩ =>
      letI := ringK; letI := ringS; letI := alg; FibreAlgebra m (s j) →ₐ[K] S)
    (fun ⟨K, _, ringK, group, m, S, ringS, alg, s, _, i, j, _⟩ =>
      letI := ringK; letI := group; letI := ringS; letI := alg
      FibreAlgebra m (s (i * j)) →ₐ[K] S)

def actual : Realization signature.{k,q,t} :=
  realize signature
    (fun _ ⟨_, _, ringK, group, _, _, ringS, alg, _, M, i, j, f⟩ g =>
      letI := ringK; letI := group; letI := ringS; letI := alg
      (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp (M i j))
    (fun e => nomatch e)

def rejected : Realization signature.{k,q,t} :=
  realize signature (fun _ p g => Classical.choice ⟨actual.readout () p g⟩)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev arena : Arena where
  signature := signature.{k,q,t}
  Law A := ∀ {K : Type k} {Q : Type q} [a : CommRing K] [b : Group Q] {m : ℕ}
    {S : Type t} [c : CommRing S] [d : Algebra K S] {s : Q → Kˣ}
    {M : AffineMultiplication m s} {hm : 1 < m} {hs : s 1 = 1} [_e : Nontrivial K]
    (h : Laws M hm hs) {i j : Q} (f : FibreAlgebra m (s i) →ₐ[K] S)
    (g : FibreAlgebra m (s j) →ₐ[K] S),
    fibreEquiv hm (A.readout () ⟨K, Q, a, b, m, S, c, d, s, M, i, j, f⟩ g) =
      mulFibre (descend h) (algebraMap K S) (fibreEquiv hm f) (fibreEquiv hm g)

section NormalizedExample

variable {R G : Type*} [CommRing R] [Group G]

private abbrev testConstant : G → Rˣ := fun _ => 1
private abbrev A (R : Type*) [CommRing R] := FibreAlgebra 3 (1 : Rˣ)
private abbrev z : A R := AdjoinRoot.root (X ^ (3 - 1) - C (1 : R))

private theorem z_sq : (z : A R) ^ 2 = 1 := by
  have h := AdjoinRoot.eval₂_root (X ^ (3 - 1) - C (1 : R))
  simpa only [z, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eval₂_one, map_one, sub_eq_zero]
    using h

private def testMul : AffineMultiplication 3 (testConstant : G → Rˣ) :=
  fun _ _ =>
    AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) ((z : A R) ⊗ₜ[R] z) (by
      have h : (((z : A R) ⊗ₜ[R] z) : A R ⊗[R] A R) ^ 2 = 1 := by
        rw [Algebra.TensorProduct.tmul_pow, z_sq, Algebra.TensorProduct.one_def]
      simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
      change (((z : A R) ⊗ₜ[R] z) : A R ⊗[R] A R) ^ 2 = (Algebra.ofId R _) 1
      rw [map_one, h])

private theorem fibreEquiv_val {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    {a : Kˣ} {m : ℕ} (hm : 1 < m) (f : FibreAlgebra m a →ₐ[K] B) :
    ((fibreEquiv hm f).val : B) = f (AdjoinRoot.root _) := by
  unfold fibreEquiv
  exact IsUnit.unit_spec _

private theorem testProduct {B : Type*} [CommRing B] [Algebra R B]
    {i j : G} (x : FibrePoint 3 (testConstant (R := R) i) B)
    (y : FibrePoint 3 (testConstant (R := R) j) B) :
    (productPoint testMul (by decide) x y).val = x.val * y.val := by
  apply Units.ext
  rw [productPoint, fibreEquiv_val, AlgHom.comp_apply, testMul, AdjoinRoot.liftAlgHom_root]
  change Algebra.TensorProduct.lift (R := R) (S := R) ((fibreEquiv (by decide : 1 < 3)).symm x)
    ((fibreEquiv (by decide : 1 < 3)).symm y) (fun _ _ => Commute.all _ _)
    ((z : A R) ⊗ₜ[R] z) = _
  rw [Algebra.TensorProduct.lift_tmul]
  change (AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) x.val.val _) z *
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) y.val.val _) z = _
  simp only [z, Units.val_one, AdjoinRoot.liftAlgHom_root, Units.val_mul]

private theorem testLaw : Laws (testMul (R := R) (G := G)) (by decide) rfl where
  equivariant x y a b ha hb := by
    simp only [testProduct, scale]
    ac_rfl
  assoc x y z := by simp only [testProduct, mul_assoc]
  one_left x := by simp [testProduct, identityPoint]
  one_right x := by simp [testProduct, identityPoint]

end NormalizedExample

private abbrev TestK := ULift.{k} ℤ
private abbrev TestS := ULift.{t} ℤ
private abbrev TestQ := PUnit.{q+1}

private abbrev testAlgebra : Algebra TestK.{k} TestS.{t} :=
  (ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom).toAlgebra

attribute [local instance] testAlgebra

private def negative : TestS.{t}ˣ :=
  Units.mkOfMulEqOne (-1) (-1) (by simp)

private def testOne : A TestK.{k} →ₐ[TestK.{k}] TestS.{t} :=
  (fibreEquiv (by decide)).symm ⟨1, by simp⟩

private def testNeg : A TestK.{k} →ₐ[TestK.{k}] TestS.{t} :=
  (fibreEquiv (by decide)).symm ⟨negative, Units.ext (by
    change (-1 : TestS.{t}) ^ 2 = _
    simp)⟩

private def sample : Inputs.{k,q,t} :=
  ⟨TestK, TestQ, inferInstance, inferInstance, 3, TestS, inferInstance, testAlgebra,
    testConstant, testMul, 1, 1, testOne⟩

private abbrev evalTest :=
  fibreEquiv (K := TestK.{k}) (S := TestS.{t}) (m := 3) (a := 1) (by decide)

private theorem sample_actual (g : A TestK.{k} →ₐ[TestK.{k}] TestS.{t}) :
    (evalTest (actual.readout () sample.{k,q,t} g)).val = (evalTest g).val := by
  have hp := testProduct (R := TestK.{k}) (B := TestS.{t})
    (i := (1 : TestQ.{q})) (j := 1) (evalTest testOne) (evalTest g)
  simp only [productPoint, evalTest, Equiv.symm_apply_apply, testOne, Equiv.apply_symm_apply,
    Subtype.coe_mk, one_mul] at hp
  exact hp

private theorem sample_eval_ne :
    evalTest (actual.readout () sample.{k,q,t} testNeg) ≠
      evalTest (actual.readout () sample testOne) := by
  intro h
  have h' := congrArg Subtype.val h
  rw [sample_actual, sample_actual] at h'
  unfold evalTest at h'
  rw [testNeg, testOne, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
  exact (by decide : (-1 : ℤ) ≠ 1)
    (congrArg (fun x : TestS.{t}ˣ => x.val.down) h')

private theorem rejectedLaw : ¬ arena.{k,q,t}.Law rejected := by
  intro law
  let h := testLaw (R := TestK.{k}) (G := TestQ.{q})
  have hn := law h (i := 1) (j := 1) testOne testNeg
  have ho := law h (i := 1) (j := 1) testOne testOne
  have he := (fibre_mul.{k,q,t} h (q := 1) (r := 1) testOne testNeg).trans hn.symm
  have he' := ho.trans (fibre_mul.{k,q,t} h (q := 1) (r := 1) testOne testOne).symm
  exact sample_eval_ne (he.trans he')

def evidence : Registration arena.{k,q,t} (type_of% @fibre_mul.{k,q,t}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fibre_mul.{k,q,t}, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedLaw
  dependence := fun _ => ⟨sample, testNeg, testOne, fun h => sample_eval_ne (congrArg evalTest h)⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@fibre_mul.{k,q,t}) (Realization signature.{k,q,t}) Type Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.Q43KummerMultiplicationDescent.fibre_mul
      |>.str "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{k,q,t}⟩
  objectArena := .source ⟨arena.{k,q,t}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{k,q,t} ⟨evidence.{k,q,t}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.Q43KummerMultiplicationDescent
    definition := none
    coordinates := #[0, 1, 4, 5, 8, 9, 14, 15, 16]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg"]
      stateBinder := 17
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.Q43KummerMultiplicationDescent
