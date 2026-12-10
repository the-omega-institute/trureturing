import D5.S3.Topology.Antipodal.PairedSphereChains
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Metric Module
open scoped Simplicial
open _root_.PairedSphereChains
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.Support.PairedSphere.AdditiveWitnesses

noncomputable section

private abbrev X := TopCat.of Unit

private def p : Chain X 0 := pointChain ()

private theorem p_cycle : boundary p = 0 := by
  simp [boundary, prev]

private theorem p_class_ne : cycleClass p p_cycle ≠ 0 := by
  intro h
  have h' := congrArg (fun c => c ≫ X.singularHomology₀ε coeff) h
  change TauCeti.singularHomology₀Section coeff () ≫ X.singularHomology₀ε coeff = 0 ≫ X.singularHomology₀ε coeff at h'
  rw [TauCeti.singularHomology₀Section_singularHomology₀ε, zero_comp] at h'
  exact one_ne_zero (congrArg (fun f : coeff ⟶ coeff => f (1 : ZMod 2)) h')

namespace Push

private theorem p_ne : p ≠ 0 := by
  intro h
  apply p_class_ne
  have hl : (chains.obj X).liftCycles p _ rfl p_cycle = 0 := by
    rw [← cancel_mono ((chains.obj X).iCycles 0), liftCycles_i, zero_comp, h]
  simp only [cycleClass, hl, zero_comp]

private abbrev Params := Σ X : TopCat.{0}, Σ Y : TopCat.{0}, Σ _ : X ⟶ Y, ℕ

abbrev signature : Signature :=
  UniverseSingleReadout.signature Params
    (fun p => Chain p.1 p.2.2.2)
    (fun p => Chain p.2.1 p.2.2.2)

def actual : Realization signature :=
  realize signature (fun _ q z => push q.2.2.1 z) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A B : TopCat.{0}} (f : A ⟶ B) {n : ℕ} (x y : Chain A n),
    push f (x + y) = R.readout () ⟨A, B, f, n⟩ x + push f y

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h' := h (𝟙 X) p 0
  change push (𝟙 X) (p + 0) = 0 + push (𝟙 X) 0 at h'
  rw [add_zero, push_id, push_id, add_zero] at h'
  exact p_ne h'

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨X, X, 𝟙 X, 0⟩, p, 0, ?_⟩
  change push (𝟙 X) p ≠ push (𝟙 X) 0
  simpa only [push_id] using p_ne

end Push

namespace Boundary

private abbrev S := TopCat.toSSet.obj X
private def σ (n : ℕ) : S _⦋n⦌ :=
  (X.toSSetObjEquiv _).symm (ContinuousMap.const _ ())
private def g (n : ℕ) : Chain X n := S.ιChainComplex (σ n)

private theorem g_ne (n : ℕ) : g n ≠ 0 := by
  intro h
  let ε : (S.chainComplex coeff).X n ⟶ coeff := Sigma.desc (fun _ => 𝟙 coeff)
  have hh := congrArg (fun t => t ≫ ε) h
  have hi : 𝟙 coeff = 0 := by
    change S.ιChainComplex (σ n) ≫ ε = 0 ≫ ε at hh
    simpa only [SSet.ιChainComplex, ε, Sigma.ι_comp_desc, zero_comp] using hh
  exact one_ne_zero (congrArg (fun f : coeff ⟶ coeff => f (1 : ZMod 2)) hi)

private theorem face_eq (i : Fin 3) : S.δ i (σ 2) = σ 1 := by
  apply (X.toSSetObjEquiv _).injective
  ext t

private theorem g_two_boundary : boundary (g 2) ≠ 0 := by
  have h := SSet.ιChainComplex_d (R := coeff) S (σ 2)
  change g 2 ≫ (chains.obj X).d 2 1 = _ at h
  have hneg : -(g 1) = g 1 := by
    have h : (-1 : ZMod 2) = 1 := by decide
    rw [← neg_one_smul (ZMod 2), h, one_smul]
  rw [Fin.sum_univ_three] at h
  simp only [face_eq] at h
  change g 2 ≫ (chains.obj X).d 2 1 =
    (-1 : ℤ) ^ (0 : Fin 3).val • g 1 + (-1 : ℤ) ^ (1 : Fin 3).val • g 1 +
      (-1 : ℤ) ^ (2 : Fin 3).val • g 1 at h
  norm_num [hneg, double_zero] at h
  intro hz
  have hp : prev 2 = 1 := ComplexShape.next_eq' _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl)
  unfold boundary at hz
  rw [hp] at hz
  exact g_ne 1 (h.symm.trans hz)

private abbrev Params := Σ _ : TopCat.{0}, ℕ

abbrev signature : Signature :=
  UniverseSingleReadout.signature Params
    (fun q => Chain q.1 q.2)
    (fun q => Chain q.1 (prev q.2))

def actual : Realization signature :=
  realize signature (fun _ _ z => boundary z) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : TopCat.{0}} {n : ℕ} (x y : Chain A n),
    boundary (x + y) = R.readout () ⟨A, n⟩ x + boundary y

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h' := h (g 2) 0
  change boundary (g 2 + 0) = 0 + boundary (0 : Chain X 2) at h'
  rw [add_zero, zero_add] at h'
  exact g_two_boundary (h'.trans (by simp [boundary]))

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨X, 2⟩, g 2, 0, ?_⟩
  change boundary (g 2) ≠ boundary (0 : Chain X 2)
  simpa only [boundary, zero_comp] using g_two_boundary

end Boundary

namespace Class

private abbrev Params := Σ _ : TopCat.{0}, ℕ
private abbrev Class (q : Params) := coeff ⟶ (chains.obj q.1).homology q.2

abbrev signature : Signature :=
  UniverseSingleReadout.signature Params Class (fun q => Class q → Class q)

def actual : Realization signature :=
  realize signature (fun _ _ a b => a + b) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : TopCat.{0}} {n : ℕ} (x y : Chain A n)
    (hx : boundary x = 0) (hy : boundary y = 0),
    cycleClass (x + y) (by rw [boundary_add, hx, hy, add_zero]) =
      R.readout () ⟨A, n⟩ (cycleClass x hx) (cycleClass y hy)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h' := h p 0 p_cycle (by simp [boundary])
  change cycleClass (p + 0) _ = 0 at h'
  exact p_class_ne (by simpa only [add_zero] using h')

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨X, 0⟩, cycleClass p p_cycle, 0, ?_⟩
  intro h
  have h' := congrFun h 0
  change cycleClass p p_cycle + 0 = 0 + 0 at h'
  exact p_class_ne (by simpa only [add_zero] using h')

end Class

end
end Reg.Support.PairedSphere.AdditiveWitnesses
