import D5.S3.Topology.Antipodal.PairedSphereChains
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.Support.PairedSphereChainsInducedWitnesses

open CategoryTheory HomologicalComplex AlgebraicTopology Metric Module CategoryTheory.Limits
open _root_.PairedSphereChains
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support

noncomputable section

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private abbrev TestSphere := TopCat.of (UnitSphere Line)
private abbrev flip : TestSphere ⟶ TestSphere := antipode Line

private def pole : UnitSphere Line :=
  ⟨EuclideanSpace.basisFun (Fin 1) ℝ 0, by simp⟩

private abbrev testPair : Chain TestSphere 0 := pair flip (pointChain pole)

private theorem degreeZeroCycle {X : TopCat.{0}} (z : Chain X 0) : boundary z = 0 := by
  simp [boundary, prev]

private theorem testClass_ne_zero : cycleClass testPair (degreeZeroCycle testPair) ≠ 0 := by
  have hdim : finrank ℝ Line = 1 := by
    simp [finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis]
  have hcomponents : ZerothHomotopy.mk (flip pole) ≠ ZerothHomotopy.mk pole :=
    TauCeti.zerothHomotopy_mk_neg_ne hdim pole
  simpa only [cycleClass, ChainComplex.next_nat_zero] using
    point_pair_nonzero flip pole hcomponents

private theorem zeroClass {X : TopCat.{0}} (hz : boundary (0 : Chain X 0) = 0) :
    cycleClass (0 : Chain X 0) hz = 0 := by
  change (chains.obj X).liftCycles 0 _ rfl hz ≫ (chains.obj X).homologyπ 0 = 0
  have hl : (chains.obj X).liftCycles 0 _ rfl hz = 0 := by
    rw [← cancel_mono ((chains.obj X).iCycles 0), liftCycles_i, zero_comp]
  rw [hl, zero_comp]

private theorem identityClass {X : TopCat.{0}} (z : Chain X 0) :
    cycleClass z (degreeZeroCycle z) ≫ homologyMap (chains.map (𝟙 X)) 0 =
      cycleClass z (degreeZeroCycle z) := by
  rw [← push_class (𝟙 X) z (degreeZeroCycle z)]
  generalize hz : push (𝟙 X) z = c
  rw [push_id] at hz
  subst c
  rfl

private theorem testPair_ne_zero : testPair ≠ 0 := by
  intro hp
  apply testClass_ne_zero
  have h : ∀ (z : Chain TestSphere 0) (hz : boundary z = 0),
      z = 0 → cycleClass z hz = 0 := by
    intro z hz heq
    subst z
    exact zeroClass hz
  exact h _ _ hp

namespace PushClass

-- The source law supplies the cycle proof when forming the input class.

private abbrev Params := Σ X : TopCat.{0}, Σ Y : TopCat.{0}, Σ _ : ℕ, X ⟶ Y

abbrev signature : Signature :=
  UniverseSingleReadout.signature Params
    (fun ⟨X, _, n, _⟩ => coeff ⟶ (chains.obj X).homology n)
    (fun ⟨_, Y, n, _⟩ => coeff ⟶ (chains.obj Y).homology n)

def actual : Realization signature :=
  realize signature (fun _ ⟨_, _, n, f⟩ c => c ≫ homologyMap (chains.map f) n)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev law (model : Realization signature) : Prop :=
  ∀ {X Y : TopCat.{0}} {n : ℕ} (f : X ⟶ Y)
    (z : Chain X n) (hz : boundary z = 0),
    cycleClass (push f z) (by rw [push_bound, hz]; exact zero_comp) =
      model.readout () ⟨X, Y, n, f⟩ (cycleClass z hz)

theorem rejects_zero : ¬ law rejected := by
  intro h
  have hAtTest := h (𝟙 TestSphere) testPair (degreeZeroCycle testPair)
  change cycleClass (push (𝟙 TestSphere) testPair) (degreeZeroCycle _) = 0 at hAtTest
  rw [push_class (𝟙 TestSphere) testPair (degreeZeroCycle testPair), identityClass] at hAtTest
  exact testClass_ne_zero hAtTest

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨TestSphere, TestSphere, 0, 𝟙 TestSphere⟩,
    cycleClass testPair (degreeZeroCycle testPair),
    cycleClass (0 : Chain TestSphere 0) (degreeZeroCycle 0), ?_⟩
  change cycleClass testPair (degreeZeroCycle testPair) ≫
      homologyMap (chains.map (𝟙 TestSphere)) 0 ≠
    cycleClass (0 : Chain TestSphere 0) (degreeZeroCycle 0) ≫
      homologyMap (chains.map (𝟙 TestSphere)) 0
  simpa only [identityClass, zeroClass, zero_comp] using
    testClass_ne_zero

end PushClass

namespace PairFixed

private abbrev Params := Σ X : TopCat.{0}, Σ _ : X ⟶ X, ℕ

abbrev signature : Signature :=
  UniverseSingleReadout.signature Params
    (fun ⟨X, _, n⟩ => Chain X n)
    (fun ⟨X, _, n⟩ => Chain X n)

def actual : Realization signature :=
  realize signature (fun _ ⟨_, a, _⟩ z => push a z) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev law (model : Realization signature) : Prop :=
  ∀ {X : TopCat.{0}} (a : X ⟶ X) (_ha : a ≫ a = 𝟙 X)
    {n : ℕ} (z : Chain X n), model.readout () ⟨X, a, n⟩ (pair a z) = pair a z

theorem rejects_zero : ¬ law rejected := by
  intro h
  exact testPair_ne_zero (h flip (antipode_involutive Line) (pointChain pole)).symm

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨TestSphere, flip, 0⟩, testPair, pair flip 0, ?_⟩
  change push flip testPair ≠ push flip (pair flip 0)
  rw [pair_fixed flip (antipode_involutive Line),
    pair_fixed flip (antipode_involutive Line)]
  have hzero : pair flip (0 : Chain TestSphere 0) = 0 := by
    simp [PairedSphereChains.pair, push]
  rw [hzero]
  exact testPair_ne_zero

end PairFixed

namespace PairMap

private abbrev Params := Σ X : TopCat.{0}, Σ Y : TopCat.{0}, Σ _ : X ⟶ Y, ℕ

abbrev signature : Signature :=
  UniverseSingleReadout.signature Params
    (fun ⟨X, _, _, n⟩ => Chain X n)
    (fun ⟨_, Y, _, n⟩ => Chain Y n)

def actual : Realization signature :=
  realize signature (fun _ ⟨_, _, f, _⟩ z => push f z) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev law (model : Realization signature) : Prop :=
  ∀ {X Y : TopCat.{0}} (a : X ⟶ X) (b : Y ⟶ Y) (f : X ⟶ Y)
    (_h : a ≫ f = f ≫ b) {n : ℕ} (z : Chain X n),
    model.readout () ⟨X, Y, f, n⟩ (pair a z) = pair b (push f z)

theorem rejects_zero : ¬ law rejected := by
  intro h
  have heq : 0 = pair flip (push (𝟙 TestSphere) (pointChain pole)) :=
    h flip flip (𝟙 TestSphere) (by simp) (pointChain pole)
  exact testPair_ne_zero (by simpa only [push_id] using heq.symm)

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨TestSphere, TestSphere, 𝟙 TestSphere, 0⟩, testPair, pair flip 0, ?_⟩
  change push (𝟙 TestSphere) testPair ≠ push (𝟙 TestSphere) (pair flip 0)
  rw [push_id, push_id]
  have hzero : pair flip (0 : Chain TestSphere 0) = 0 := by
    simp [PairedSphereChains.pair, push]
  rw [hzero]
  exact testPair_ne_zero

end PairMap

end

end Reg.Support.PairedSphereChainsInducedWitnesses
