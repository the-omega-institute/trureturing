import D5.S3.Topology.Antipodal.PairedSphereChains
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.Support.PairedSphere.PointWitnesses

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology
open _root_.PairedSphereChains (coeff chains Chain push push_id pointChain pointChain_push)
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev twoPoints : TopCat.{0} := @TopCat.of Bool ⊥

private theorem coeff_id_ne_zero : (𝟙 coeff) ≠ 0 := by
  intro h
  have hv := congrArg (fun f : coeff ⟶ coeff => f (1 : ZMod 2)) h
  exact one_ne_zero hv

private theorem pointChain_ne_zero {X : TopCat.{0}} (x : X) : pointChain x ≠ 0 := by
  intro h
  let W := TopCat.toSSet.obj X
  let probe : (W.chainComplex coeff).X 0 ⟶ coeff :=
    Sigma.desc (fun _ : W _⦋0⦌ => 𝟙 coeff)
  have hp := congrArg (fun g : Chain X 0 => g ≫ probe) h
  change Sigma.ι (fun _ : W _⦋0⦌ => coeff) (TopCat.toSSetObj₀Equiv.symm x) ≫
    Sigma.desc (fun _ : W _⦋0⦌ => 𝟙 coeff) = 0 ≫
    Sigma.desc (fun _ : W _⦋0⦌ => 𝟙 coeff) at hp
  rw [Sigma.ι_comp_desc, zero_comp] at hp
  exact coeff_id_ne_zero hp

private theorem pointChain_ne {X : TopCat.{0}} {x y : X} (hxy : x ≠ y) :
    pointChain x ≠ pointChain y := by
  classical
  intro h
  let W := TopCat.toSSet.obj X
  let v := TopCat.toSSetObj₀Equiv.symm x
  let probe : (W.chainComplex coeff).X 0 ⟶ coeff :=
    Sigma.desc (fun w : W _⦋0⦌ => if w = v then 𝟙 coeff else 0)
  have hv : TopCat.toSSetObj₀Equiv.symm y ≠ v :=
    fun he => hxy (TopCat.toSSetObj₀Equiv.symm.injective he).symm
  have hp := congrArg (fun g : Chain X 0 => g ≫ probe) h
  change Sigma.ι (fun _ : W _⦋0⦌ => coeff) v ≫
    Sigma.desc (fun w : W _⦋0⦌ => if w = v then 𝟙 coeff else 0) =
    Sigma.ι (fun _ : W _⦋0⦌ => coeff) (TopCat.toSSetObj₀Equiv.symm y) ≫
    Sigma.desc (fun w : W _⦋0⦌ => if w = v then 𝟙 coeff else 0) at hp
  rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc, ite_eq_left rfl, ite_eq_right hv] at hp
  exact coeff_id_ne_zero hp

namespace PointChainPush

private abbrev Params := Σ X : TopCat.{0}, Σ Y : TopCat.{0}, X ⟶ Y

abbrev signature : Signature :=
  UniverseSingleReadout.signature Params (fun p => p.1) (fun p => Chain p.2.1 0)

def actual : Realization signature :=
  realize signature (fun _ p x => pointChain (p.2.2 x)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev law (model : Realization signature) : Prop :=
  ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X),
    push f (pointChain x) = model.readout () ⟨X, Y, f⟩ x

set_option maxHeartbeats 800000 in
theorem rejects : ¬ law rejected := by
  intro h
  have hz : push (𝟙 twoPoints) (pointChain (X := twoPoints) false) = 0 := h (𝟙 twoPoints) false
  rw [push_id] at hz
  exact pointChain_ne_zero (X := twoPoints) false hz

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨twoPoints, twoPoints, 𝟙 twoPoints⟩, false, true, ?_⟩
  change pointChain (X := twoPoints) false ≠ pointChain (X := twoPoints) true
  exact pointChain_ne (X := twoPoints) (show (false : Bool) ≠ true by decide)

end PointChainPush

namespace PointPairNonzero

private abbrev Params := Σ X : TopCat.{0}, X ⟶ X

abbrev signature : Signature :=
  UniverseSingleReadout.signature Params (fun p => p.1) (fun p => Chain p.1 0)

def actual : Realization signature :=
  realize signature (fun _ p x => pointChain x + pointChain x ≫ (chains.map p.2).f 0)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev law (model : Realization signature) : Prop :=
  ∀ {X : TopCat.{0}} (a : X ⟶ X) (x : X)
      (_hxy : ZerothHomotopy.mk (a x) ≠ ZerothHomotopy.mk x),
    let z := model.readout () ⟨X, a⟩ x
    (chains.obj X).liftCycles z 0 (by simp) (by simp) ≫ (chains.obj X).homologyπ 0 ≠ 0

private def constantTrue : twoPoints ⟶ twoPoints :=
  TopCat.ofHom ⟨fun _ => true, continuous_const⟩

private theorem components_distinct :
    ZerothHomotopy.mk (constantTrue false) ≠ ZerothHomotopy.mk (false : twoPoints) := by
  let : DiscreteTopology twoPoints := discreteTopology_bot Bool
  intro h
  have joined : Joined (true : twoPoints) (false : twoPoints) := Quotient.exact h
  have ht : (true : twoPoints) ∈ pathComponent (true : twoPoints) := Joined.refl _
  have hp := (isPathConnected_pathComponent (x := (true : twoPoints))).isConnected.isPreconnected
  exact Bool.noConfusion (hp.subsingleton ht joined)

theorem rejects : ¬ law rejected := by
  intro h
  have hz := h constantTrue false components_distinct
  change (chains.obj twoPoints).liftCycles 0 0 (by simp) (by simp) ≫
    (chains.obj twoPoints).homologyπ 0 ≠ 0 at hz
  apply hz
  have hLift : (chains.obj twoPoints).liftCycles (0 : Chain twoPoints 0) 0 (by simp) (by simp) = 0 := by
    rw [← cancel_mono ((chains.obj twoPoints).iCycles 0), liftCycles_i, zero_comp]
  rw [hLift, zero_comp]

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨twoPoints, constantTrue⟩, false, true, ?_⟩
  change pointChain (X := twoPoints) false + push constantTrue (pointChain (X := twoPoints) false) ≠
    pointChain (X := twoPoints) true + push constantTrue (pointChain (X := twoPoints) true)
  rw [pointChain_push, pointChain_push]
  change pointChain (X := twoPoints) false + pointChain (X := twoPoints) true ≠
    pointChain (X := twoPoints) true + pointChain (X := twoPoints) true
  intro h
  exact pointChain_ne (X := twoPoints) (show (false : Bool) ≠ true by decide) (add_right_cancel h)

end PointPairNonzero

namespace PointPairAugmentationZero

abbrev signature : Signature :=
  UniverseSingleReadout.signature TopCat.{0} (fun X => X) (fun X => Chain X 0)

def actual : Realization signature :=
  realize signature (fun _ _ x => pointChain x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev law (model : Realization signature) : Prop :=
  ∀ {X : TopCat.{0}} (x y : X),
    let z := model.readout () X x + pointChain y
    (chains.obj X).liftCycles z 0 (by simp) (by simp) ≫
      (chains.obj X).homologyπ 0 ≫ X.singularHomology₀ε coeff = 0

set_option maxHeartbeats 800000 in
theorem rejects : ¬ law rejected := by
  intro h
  have hz := h (X := twoPoints) false true
  change (chains.obj twoPoints).liftCycles (0 + pointChain (X := twoPoints) true) 0
    (by simp) (by simp) ≫ (chains.obj twoPoints).homologyπ 0 ≫
      twoPoints.singularHomology₀ε coeff = 0 at hz
  have hchain : (0 : Chain twoPoints 0) + pointChain (X := twoPoints) true =
      pointChain (X := twoPoints) true := zero_add _
  have hLift : (chains.obj twoPoints).liftCycles (0 + pointChain (X := twoPoints) true) 0
      (by simp) (by simp) =
      (chains.obj twoPoints).liftCycles (pointChain (X := twoPoints) true) 0 (by simp) (by simp) := by
    rw [← cancel_mono ((chains.obj twoPoints).iCycles 0), liftCycles_i, liftCycles_i, hchain]
  rw [hLift, ← Category.assoc] at hz
  change TauCeti.singularHomology₀Section coeff (true : twoPoints) ≫
    twoPoints.singularHomology₀ε coeff = 0 at hz
  rw [TauCeti.singularHomology₀Section_singularHomology₀ε] at hz
  exact coeff_id_ne_zero hz

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨twoPoints, false, true, ?_⟩
  exact pointChain_ne (X := twoPoints) (show (false : Bool) ≠ true by decide)

end PointPairAugmentationZero

end
end Reg.Support.PairedSphere.PointWitnesses
