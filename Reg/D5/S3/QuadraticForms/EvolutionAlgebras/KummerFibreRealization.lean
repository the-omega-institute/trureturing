import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.KummerFibreRealization
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Ring.ULift
import Mathlib.Algebra.Group.PUnit

/-! The coefficient-map observation of the explicit Kummer lift. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.KummerFibreRealization

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.CayleyDigraph.Subdivision (Vertex)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints (Coordinates)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.KummerFibreRealization

noncomputable section

universe k s t q

structure Observation where
  K : Type k
  S : Type s
  T : Type t
  Q : Type q
  [ringK : CommRing K]
  [ringS : CommRing S]
  [ringT : CommRing T]
  [group : Group Q]
  m : ℕ
  code : Option Q → ℕ
  data : Data K Q m
  φ : K →+* S
  [finite : Finite Q]
  hm : 2 ≤ m
  f : S →+* T
  label : Q
  z : data.Fibre φ label
  x : Coordinates S (Vertex code)

attribute [instance] Observation.ringK Observation.ringS Observation.ringT
  Observation.group Observation.finite

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Observation.{k,s,t,q}
    (fun p => Vertex p.code ⊕ Vertex p.code) Observation.T

def actual : Realization signature.{k,s,t,q} :=
  realize signature (fun _ p i => p.f ((lift p.data p.φ p.hm p.label p.z).val p.x i))
    (fun e => nomatch e)

def rejected : Realization signature.{k,s,t,q} :=
  realize signature (fun _ p _ => (0 : p.T)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{k,s,t,q}
  Law A := ∀ {K : Type k} {S : Type s} {T : Type t} {Q : Type q}
    [_ringK : CommRing K] [_ringS : CommRing S] [_ringT : CommRing T] [_group : Group Q]
    {m : ℕ} {code : Option Q → ℕ} (D : Data K Q m) (φ : K →+* S) [_finite : Finite Q]
    (hm : 2 ≤ m) (f : S →+* T) {a : Q} (z : D.Fibre φ a)
    (x : Coordinates S (Vertex code)) (i : Vertex code ⊕ Vertex code),
    A.readout () ⟨K, S, T, Q, m, code, D, φ, hm, f, a, z, x⟩ i =
      (lift D (f.comp φ) hm a (mapFibre D φ f z)).val (f ∘ x) i

private def test : Observation.{k,s,t,q} where
  K := ULift.{k} ℤ
  S := ULift.{s} ℤ
  T := ULift.{t} ℤ
  Q := PUnit.{q+1}
  m := 2
  code := fun _ => 0
  data := ⟨fun _ => 1, fun _ _ => 1, rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ _ => rfl, fun _ _ => by simp⟩
  φ := (ULift.ringEquiv.symm.toRingHom).comp ULift.ringEquiv.toRingHom
  hm := le_rfl
  f := (ULift.ringEquiv.symm.toRingHom).comp ULift.ringEquiv.toRingHom
  label := 1
  z := ⟨1, by simp⟩
  x := Sum.elim (fun _ => 1) (fun _ => 0)

set_option maxHeartbeats 700000 in
-- Reducing the concrete observation unfolds the coefficient rings in test.
private theorem test_inl :
    actual.{k,s,t,q}.readout () test (.inl (.core 1)) = 1 := by
  change test.f (ScaledWeightedPairedDigraph.actionLinear
    (liftParameters test.data test.φ test.label test.z) test.x _) = 1
  rw [show (Sum.inl (.core (1 : test.Q)) : Vertex test.code ⊕ Vertex test.code) =
    PairedDigraphEvolutionAlgebra.pairedPerm
      (liftParameters (code := test.code) test.data test.φ test.label test.z).perm.val
      (.inl (.core 1)) by rfl, ScaledWeightedPairedDigraph.actionLinear_apply]
  change test.f ((test.z.val * Units.map test.φ (test.data.c 1 1)).val * 1) = 1
  rw [test.data.one_left, map_one, mul_one, mul_one, show test.z.val = 1 from rfl]
  exact map_one test.f

private theorem test_inr :
    actual.{k,s,t,q}.readout () test (.inr (.core 1)) = 0 := by
  change test.f (ScaledWeightedPairedDigraph.actionLinear
    (liftParameters test.data test.φ test.label test.z) test.x _) = 0
  rw [show (Sum.inr (.core (1 : test.Q)) : Vertex test.code ⊕ Vertex test.code) =
    PairedDigraphEvolutionAlgebra.pairedPerm
      (liftParameters (code := test.code) test.data test.φ test.label test.z).perm.val
      (.inr (.core 1)) by rfl, ScaledWeightedPairedDigraph.actionLinear_apply]
  change test.f (_ * (0 : test.S)) = 0
  rw [mul_zero, map_zero]

private theorem rejectedLaw : ¬ arena.{k,s,t,q}.Law rejected.{k,s,t,q} := by
  intro law
  have h := law test.data test.φ test.hm test.f test.z test.x (.inl (.core 1))
  have hactual := lift_natural test.data test.φ test.hm test.f test.z test.x (.inl (.core 1))
  change (0 : test.T) = _ at h
  have he : actual.{k,s,t,q}.readout () test (.inl (.core 1)) = 0 := hactual.trans h.symm
  rw [test_inl] at he
  exact (show (1 : ULift.{t} ℤ) ≠ 0 from one_ne_zero) he

private theorem depends : ObservationalDependence signature.{k,s,t,q} actual.{k,s,t,q} := by
  rintro ⟨⟩
  refine ⟨test, .inl (.core 1), .inr (.core 1), fun h => ?_⟩
  rw [test_inl, test_inr] at h
  exact (show (1 : ULift.{t} ℤ) ≠ 0 from one_ne_zero) h

def evidence : Registration arena.{k,s,t,q} (type_of% @lift_natural.{k,s,t,q}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@lift_natural, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedLaw
  dependence := depends

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@lift_natural.{k,s,t,q}) (Realization signature.{k,s,t,q}) Unit Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.KummerFibreRealization.lift_natural |>.str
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
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.KummerFibreRealization
    definition := none
    coordinates := #[0, 1, 2, 3, 8, 9, 10, 11, 13, 14, 15, 16, 17]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 18
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.KummerFibreRealization
