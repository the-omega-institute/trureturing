import D5.S3.Topology.Antipodal.PairedSphereChains
import Reg.Support.UniverseSingleReadout

/-! Witnesses for four source audits of paired sphere chains. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.Support.PairedSphere.ExtensionWitnesses

open _root_.PairedSphereChains (UnitSphere)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

namespace Antipode

open CategoryTheory
open _root_.PairedSphereChains (antipode antipode_involutive)

private abbrev Params := Σ E : Type, NormedAddCommGroup E

private abbrev Obj (p : Params) :=
  letI := p.2
  TopCat.of (UnitSphere p.1)

private abbrev End (p : Params) := Obj p ⟶ Obj p

abbrev signature := UniverseSingleReadout.signature Params End End

def actual : Realization signature :=
  realize signature (fun _ p g =>
    letI := p.2
    antipode p.1 ≫ g) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ =>
    letI := p.2
    antipode p.1) (fun e => nomatch e)

abbrev law (R : Realization signature) : Prop :=
  ∀ (E : Type) [ne : NormedAddCommGroup E],
    R.readout () ⟨E, ne⟩ (antipode E) = 𝟙 (TopCat.of (UnitSphere E))

private theorem antipode_real_ne_id :
    antipode ℝ ≠ 𝟙 (TopCat.of (UnitSphere ℝ)) := by
  intro h
  let one : UnitSphere ℝ := ⟨1, by simp⟩
  have h' := congrArg (fun f : TopCat.of (UnitSphere ℝ) ⟶ TopCat.of (UnitSphere ℝ) =>
    ((f one : UnitSphere ℝ) : ℝ)) h
  change -(1 : ℝ) = 1 at h'
  norm_num at h'

theorem rejected_law : ¬ law rejected := by
  intro h
  exact antipode_real_ne_id (h ℝ)

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨ℝ, inferInstance⟩, 𝟙 _, antipode ℝ, ?_⟩
  change antipode ℝ ≫ 𝟙 _ ≠ antipode ℝ ≫ antipode ℝ
  rw [Category.comp_id, antipode_involutive]
  exact antipode_real_ne_id

end Antipode

namespace IntervalBoundary

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open _root_.PairedSphereChains (Chain chains coeff push)
open _root_.HopfStiefelChains (lower lower_push)
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
private theorem interval_boundary_ne_zero :
    let edge : Chain TopCat.I 1 :=
      (TopCat.toSSet.obj TopCat.I).ιChainComplex (SSet.yonedaEquiv SSet.stdSimplex.toSSetObjI)
    lower 0 edge ≠ 0 := by
  classical
  intro edge
  let T := TopCat.toSSet.obj TopCat.I
  let e := SSet.yonedaEquiv SSet.stdSimplex.toSSetObjI
  let v₀ : T _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm 0
  let v₁ : T _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm 1
  have h₀ : T.δ (0 : Fin 2) e = v₁ := by
    simp only [e, ← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_toSSetObjI,
      SSet.yonedaEquiv_const, v₁, T]
  have h₁ : T.δ (1 : Fin 2) e = v₀ := by
    simp only [e, ← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_toSSetObjI,
      SSet.yonedaEquiv_const, v₀, T]
  have hne : v₀ ≠ v₁ := by
    intro h
    have h' : (0 : TopCat.I) = 1 := TopCat.toSSetObj₀Equiv.symm.injective h
    exact zero_ne_one (congrArg (fun x : TopCat.I => ((x.down : unitInterval) : ℝ)) h')
  let probe : (chains.obj TopCat.I).X 0 ⟶ coeff :=
    Sigma.desc (fun v : T _⦋0⦌ => if v = v₁ then 𝟙 coeff else 0)
  intro h
  change T.ιChainComplex e ≫ (T.chainComplex coeff).d 1 0 = 0 at h
  rw [SSet.ιChainComplex_d, Fin.sum_univ_two, h₀, h₁] at h
  have h' := congrArg (fun c : Chain TopCat.I 0 => c ≫ probe) h
  rw [Preadditive.add_comp, Preadditive.zsmul_comp, Preadditive.zsmul_comp] at h'
  have hid : 𝟙 coeff = 0 := by
    simp only [Fin.val_zero, pow_zero, one_smul, zero_comp, SSet.ιChainComplex, probe] at h'
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc, ite_eq_left rfl, ite_eq_right hne,
      smul_zero, add_zero] at h'
    exact h'
  exact one_ne_zero (congrArg (fun f : coeff ⟶ coeff => f (1 : ZMod 2)) hid)

private abbrev Params := Σ X : TopCat.{0}, Σ Y : TopCat.{0}, Σ _ : X ⟶ Y, ℕ

abbrev signature := UniverseSingleReadout.signature Params
  (fun p => Chain p.1 (p.2.2.2 + 1)) (fun p => Chain p.2.1 p.2.2.2)

def actual : Realization signature :=
  realize signature (fun _ p z => lower p.2.2.2 (push p.2.2.1 z)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev law (R : Realization signature) : Prop :=
  ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (i : ℕ) (z : Chain X (i + 1)),
    R.readout () ⟨X, Y, f, i⟩ z = push f (lower i z)

private abbrev edge : Chain TopCat.I 1 :=
  (TopCat.toSSet.obj TopCat.I).ιChainComplex (SSet.yonedaEquiv SSet.stdSimplex.toSSetObjI)

theorem rejected_law : ¬ law rejected := by
  intro h
  have he : (0 : Chain TopCat.I 0) = push (𝟙 TopCat.I) (lower 0 edge) := h (𝟙 _) 0 edge
  rw [_root_.PairedSphereChains.push_id] at he
  exact interval_boundary_ne_zero he.symm

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨TopCat.I, TopCat.I, 𝟙 _, 0⟩, edge, 0, ?_⟩
  change lower 0 (push (𝟙 TopCat.I) edge) ≠ lower 0 (push (𝟙 TopCat.I) 0)
  simp only [_root_.PairedSphereChains.push_id]
  simpa only [lower, zero_comp] using interval_boundary_ne_zero

end IntervalBoundary

namespace SphereFixture

open CategoryTheory Metric
open _root_.PairedSphereChains (antipode)
open _root_.HopfStiefelChains (equatorEmbedding)

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private def basis : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun (Fin 2) ℝ
private def pole : UnitSphere Plane := ⟨basis (Fin.last 1), by simp⟩
private abbrev W := (ℝ ∙ (pole : Plane))ᗮ

private def eqBasis : OrthonormalBasis (Fin 1) ℝ W := basis.orthogonalLast
private def point : UnitSphere W := ⟨eqBasis 0, by simp⟩

private theorem eqFinrank : Module.finrank ℝ W = 1 := by
  simp [Module.finrank_eq_card_basis eqBasis.toBasis]

private theorem image_ne_antipode :
    antipode Plane (equatorEmbedding pole point) ≠ equatorEmbedding pole point := by
  intro h
  let y := equatorEmbedding pole point
  have hn : ‖(y : Plane)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hneg : -(y : Plane) = (y : Plane) := by
    exact congrArg Subtype.val h
  have hz : (y : Plane) = 0 := by
    have hadd := congrArg (fun x : Plane => x + (y : Plane)) hneg
    have hs : (2 : ℝ) • (y : Plane) = 0 := by
      simpa only [two_smul, neg_add_cancel] using hadd.symm
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

end SphereFixture

namespace EquatorFlip

open CategoryTheory
open _root_.PairedSphereChains (antipode)
open _root_.HopfStiefelChains (equatorEmbedding equator_embedding_flip)
open SphereFixture

private abbrev Params :=
  Σ E : Type, Σ _ne : NormedAddCommGroup E, Σ _ : InnerProductSpace ℝ E, UnitSphere E

private abbrev Sphere (p : Params) :=
  letI := p.2.1
  TopCat.of (UnitSphere p.1)

private abbrev Equator (p : Params) :=
  letI := p.2.1
  letI := p.2.2.1
  TopCat.of (UnitSphere (ℝ ∙ (p.2.2.2 : p.1))ᗮ)

abbrev signature := UniverseSingleReadout.signature Params
  (fun p => Sphere p ⟶ Sphere p) (fun p => Equator p ⟶ Sphere p)

def actual : Realization signature :=
  realize signature (fun _ p f =>
    letI := p.2.1
    letI := p.2.2.1
    equatorEmbedding p.2.2.2 ≫ f) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ =>
    letI := p.2.1
    letI := p.2.2.1
    equatorEmbedding p.2.2.2) (fun e => nomatch e)

abbrev law (R : Realization signature) : Prop :=
  ∀ {E : Type} [ne : NormedAddCommGroup E] [ip : InnerProductSpace ℝ E]
    (p : UnitSphere E),
    antipode (ℝ ∙ (p : E))ᗮ ≫ equatorEmbedding p = R.readout () ⟨E, ne, ip, p⟩ (antipode E)

private theorem embedding_ne_composite :
    equatorEmbedding pole ≠ equatorEmbedding pole ≫ antipode Plane := by
  intro h
  apply image_ne_antipode
  exact (congrArg (fun f : TopCat.of (UnitSphere W) ⟶ TopCat.of (UnitSphere Plane) =>
    f point) h).symm

theorem rejected_law : ¬ law rejected := by
  intro h
  apply embedding_ne_composite
  exact (h pole).symm.trans (equator_embedding_flip pole)

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨Plane, inferInstance, inferInstance, pole⟩, 𝟙 _, antipode Plane, ?_⟩
  change equatorEmbedding pole ≫ 𝟙 _ ≠ equatorEmbedding pole ≫ antipode Plane
  rw [Category.comp_id]
  exact embedding_ne_composite

end EquatorFlip

namespace PairedExtension

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open _root_.PairedSphereChains
  (Chain chains coeff antipode boundary cycleClass pair pointChain pointChain_push point_pair_nonzero prev push)
open _root_.HopfStiefelChains (lower equatorEmbedding sphere_extend_paired)
open SphereFixture
open scoped Simplicial

private abbrev Params := Σ E : Type, Σ _ : NormedAddCommGroup E, ℕ

private abbrev Sphere (p : Params) :=
  letI := p.2.1
  TopCat.of (UnitSphere p.1)

abbrev signature := UniverseSingleReadout.signature Params
  (fun p => Chain (Sphere p) (p.2.2 + 1)) (fun p => Chain (Sphere p) p.2.2)

def actual : Realization signature :=
  realize signature (fun _ p u => lower p.2.2 u) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev law (R : Realization signature) : Prop :=
  ∀ {E : Type} [ne : NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : UnitSphere E) (n : ℕ)
    (c : Chain (TopCat.of (UnitSphere (ℝ ∙ (p : E))ᗮ)) n)
    (hc : boundary (pair (antipode (ℝ ∙ (p : E))ᗮ) c) = 0)
    (_hne : cycleClass (pair (antipode (ℝ ∙ (p : E))ᗮ) c) hc ≠ 0),
    ∃ u : Chain (TopCat.of (UnitSphere E)) (n + 1),
      R.readout () ⟨E, ne, n⟩ u = pair (antipode E) (push (equatorEmbedding p) c) ∧
      ∃ hza : boundary (pair (antipode E) u) = 0,
        cycleClass (pair (antipode E) u) hza ≠ 0

private abbrev baseChain : Chain (TopCat.of (UnitSphere W)) 0 := pointChain point

private theorem baseCycle : boundary (pair (antipode W) baseChain) = 0 := by
  simp [boundary, prev]

private theorem baseClass_ne_zero : cycleClass (pair (antipode W) baseChain) baseCycle ≠ 0 := by
  have h : ZerothHomotopy.mk (antipode W point) ≠ ZerothHomotopy.mk point :=
    TauCeti.zerothHomotopy_mk_neg_ne eqFinrank point
  simpa only [cycleClass, ChainComplex.next_nat_zero] using point_pair_nonzero (antipode W) point h

set_option backward.isDefEq.respectTransparency false in
private theorem baseBoundary_ne_zero :
    pair (antipode Plane) (push (equatorEmbedding pole) baseChain) ≠ 0 := by
  classical
  rw [pointChain_push]
  change pointChain (equatorEmbedding pole point) +
    push (antipode Plane) (pointChain (equatorEmbedding pole point)) ≠ 0
  rw [pointChain_push]
  let S := TopCat.of (UnitSphere Plane)
  let a : S := equatorEmbedding pole point
  let b : S := antipode Plane a
  let T := TopCat.toSSet.obj S
  let x : T _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm a
  let y : T _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm b
  have hne : y ≠ x := fun h => image_ne_antipode (TopCat.toSSetObj₀Equiv.symm.injective h)
  let probe : (chains.obj S).X 0 ⟶ coeff :=
    Sigma.desc (fun v : T _⦋0⦌ => if v = x then 𝟙 coeff else 0)
  intro h
  change T.ιChainComplex x + T.ιChainComplex y = 0 at h
  have h' := congrArg (fun c : Chain S 0 => c ≫ probe) h
  rw [Preadditive.add_comp, zero_comp] at h'
  simp only [SSet.ιChainComplex, probe] at h'
  rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc, ite_eq_left rfl, ite_eq_right hne, add_zero] at h'
  exact one_ne_zero (congrArg (fun f : coeff ⟶ coeff => f (1 : ZMod 2)) h')

theorem rejected_law : ¬ law rejected := by
  intro h
  obtain ⟨_, hboundary, _, _⟩ := h pole 0 baseChain baseCycle baseClass_ne_zero
  exact baseBoundary_ne_zero hboundary.symm

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  obtain ⟨u, hu, _, _⟩ := sphere_extend_paired pole 0 baseChain baseCycle baseClass_ne_zero
  refine ⟨⟨Plane, inferInstance, 0⟩, u, 0, ?_⟩
  change lower 0 u ≠ lower 0 (0 : Chain (TopCat.of (UnitSphere Plane)) 1)
  rw [hu]
  simpa only [lower, zero_comp] using baseBoundary_ne_zero

end PairedExtension

end
end Reg.Support.PairedSphere.ExtensionWitnesses
