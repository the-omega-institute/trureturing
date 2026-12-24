import D5.S3.Topology.Antipodal.PairedSphereChains
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.Support.PairedSphere.MapChainWitnesses

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology
open _root_.PairedSphereChains (Coeff coeff Chain push push_id
  prev boundary pointChain)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Simplicial

noncomputable section

private theorem coeff_id_ne_zero : 𝟙 coeff ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg (fun f : coeff ⟶ coeff => f (1 : ZMod 2)) h)

namespace DoubleZero

-- Select the second occurrence of the input morphism in the doubled sum.

universe u

private abbrev TestModule : Coeff.{u} :=
  ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))

private theorem test_id_ne_zero : 𝟙 (TestModule.{u}) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg (fun (f : TestModule ⟶ TestModule) =>
    (f (ULift.up (1 : ZMod 2))).down) h)

abbrev signature : Signature :=
  UniverseSingleReadout.signature (Σ _ : Coeff.{u}, Coeff.{u}) (fun p => p.1 ⟶ p.2)
    (fun p => p.1 ⟶ p.2)

def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ x => x) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => 0) (fun e => nomatch e)

abbrev law (R : Realization signature.{u}) : Prop :=
  ∀ {A B : Coeff.{u}} (x : A ⟶ B), x + R.readout () ⟨A, B⟩ x = 0

theorem rejects_zero : ¬ law.{u} rejected.{u} := by
  intro law
  exact test_id_ne_zero.{u} (by simpa only [rejected, realize, add_zero] using law (𝟙 TestModule.{u}))

theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  rintro ⟨⟩
  exact ⟨⟨TestModule.{u}, TestModule.{u}⟩, 𝟙 TestModule.{u}, 0, test_id_ne_zero.{u}⟩

end DoubleZero

namespace PushId

abbrev signature : Signature :=
  UniverseSingleReadout.signature (Σ _ : TopCat.{0}, ℕ) (fun p => Chain p.1 p.2)
    (fun p => Chain p.1 p.2)

def actual : Realization signature :=
  realize signature (fun _ p z => push (𝟙 p.1) z) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev law (R : Realization signature) : Prop :=
  ∀ {X : TopCat.{0}} {n : ℕ} (z : Chain X n), R.readout () ⟨X, n⟩ z = z

private theorem point_chain_ne_zero {X : TopCat.{0}} (x : X) :
    pointChain x ≠ 0 := by
  intro h
  let σ := TopCat.toSSetObj₀Equiv.symm x
  let read := Sigma.desc (fun _ : (TopCat.toSSet.obj X) _⦋0⦌ => 𝟙 coeff)
  have hread := congrArg (fun z : Chain X 0 => z ≫ read) h
  exact coeff_id_ne_zero (by
    change Sigma.ι (fun _ => coeff) σ ≫ read = 0 ≫ read at hread
    simpa only [read, Sigma.ι_comp_desc, zero_comp] using hread)

theorem rejects_zero : ¬ law rejected := by
  intro law
  have h := law (X := TopCat.of PUnit.{1}) (n := 0) (pointChain PUnit.unit)
  exact point_chain_ne_zero (X := TopCat.of PUnit.{1}) PUnit.unit h.symm

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨TopCat.of PUnit, 0⟩, pointChain PUnit.unit, 0, ?_⟩
  change push (𝟙 (TopCat.of PUnit)) (pointChain PUnit.unit) ≠ push (𝟙 (TopCat.of PUnit)) 0
  simpa only [push_id] using point_chain_ne_zero (X := TopCat.of PUnit) PUnit.unit

end PushId

namespace PushBound

private abbrev I := TopCat.I.{0}
private abbrev SI := TopCat.toSSet.obj I

private def edge : SI _⦋1⦌ := SSet.yonedaEquiv SSet.stdSimplex.toSSetObjI

private def edgeChain : Chain I 1 := SI.ιChainComplex edge

private theorem face_zero :
    SI.δ (0 : Fin 2) edge = TopCat.toSSetObj₀Equiv.symm (1 : I) := by
  rw [edge, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
    SSet.stdSimplex.δ_zero_toSSetObjI, SSet.yonedaEquiv_const]

private theorem face_one :
    SI.δ (1 : Fin 2) edge = TopCat.toSSetObj₀Equiv.symm (0 : I) := by
  rw [edge, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
    SSet.stdSimplex.δ_one_toSSetObjI, SSet.yonedaEquiv_const]

-- Project the boundary to its endpoint at one in the singular zero-chain coproduct.
private theorem edge_boundary_ne_zero : boundary edgeChain ≠ 0 := by
  classical
  intro h
  change SI.ιChainComplex edge ≫ (SI.chainComplex coeff).d 1 (prev 1) = 0 at h
  rw [show prev 1 = 0 from ChainComplex.next_nat_succ 0] at h
  rw [SSet.ιChainComplex_d, Fin.sum_univ_two, face_zero, face_one] at h
  let p : (SI.chainComplex coeff).X 0 ⟶ coeff :=
    Sigma.desc (fun v : SI _⦋0⦌ => if v = TopCat.toSSetObj₀Equiv.symm (1 : I) then 𝟙 coeff else 0)
  have h01 : TopCat.toSSetObj₀Equiv.symm (0 : I) ≠ TopCat.toSSetObj₀Equiv.symm (1 : I) := by
    intro hh
    have h0 := congrArg (fun t : I => (t.down : ℝ)) (TopCat.toSSetObj₀Equiv.symm.injective hh)
    exact zero_ne_one h0
  have ht := congrArg (fun z : coeff ⟶ (SI.chainComplex coeff).X 0 => z ≫ p) h
  have hid : 𝟙 coeff = 0 := by
    rw [Preadditive.add_comp, Preadditive.zsmul_comp, Preadditive.zsmul_comp,
      SSet.ιChainComplex, SSet.ιChainComplex, zero_comp] at ht
    simpa [p, h01] using ht
  exact coeff_id_ne_zero hid

private abbrev Parameters := Σ X : TopCat.{0}, Σ Y : TopCat.{0}, Σ _ : X ⟶ Y, ℕ

private abbrev State (p : Parameters) := Chain p.1 p.2.2.2
private abbrev Output (p : Parameters) := Chain p.2.1 (prev p.2.2.2)

abbrev signature : Signature := UniverseSingleReadout.signature Parameters State Output

def actual : Realization signature :=
  realize signature (fun _ p z => boundary (push p.2.2.1 z)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev law (R : Realization signature) : Prop :=
  ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} (z : Chain X n),
    R.readout () ⟨X, Y, f, n⟩ z = push f (boundary z)

theorem rejects_zero : ¬ law rejected := by
  intro law
  have h : 0 = push (𝟙 I) (boundary edgeChain) := law (𝟙 I) (n := 1) edgeChain
  rw [push_id] at h
  exact edge_boundary_ne_zero h.symm

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨I, I, 𝟙 I, 1⟩, edgeChain, 0, ?_⟩
  change boundary (push (𝟙 I) edgeChain) ≠ boundary (push (𝟙 I) (0 : Chain I 1))
  rw [push_id, push_id, show boundary (0 : Chain I 1) = 0 from zero_comp]
  exact edge_boundary_ne_zero

end PushBound

end
end Reg.Support.PairedSphere.MapChainWitnesses
