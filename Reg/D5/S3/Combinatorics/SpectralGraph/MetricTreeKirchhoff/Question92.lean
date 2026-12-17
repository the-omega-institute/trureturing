import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Question92
import Mathlib.Combinatorics.SimpleGraph.Star
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound observation of the actual metric distance between graph points. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Question92

open Pineda42339 PinedaMetric SimpleGraph Set
open scoped Sym2
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

structure Parameters where
  V : Type u
  G : SimpleGraph V
  w : Sym2 V → ℝ
  finite : Fintype V
  ht : G.IsTree
  q : Realization ht w

attribute [instance] Parameters.finite

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters.{u}
    (fun p => Realization p.ht p.w) (fun _ => ℝ)

def actual : Realization signature.{u} :=
  realize signature (fun _ a p => dist p a.q) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ a p => dist p a.q + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    [Fintype V] [DecidableRel G.Adj] (ht : G.IsTree)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {D : ℝ} (hD : 0 < D)
    (γ : Icc 0 D → PinedaMetric.Realization ht w) (hγ : Isometry γ)
    (hbound : ∀ P Q : PinedaMetric.Realization ht w, dist P Q ≤ D)
    (hbranch : ∀ v, 3 ≤ G.degree v → vertex ht w v ∈ range γ)
    {ev : ℝ} (hfirst : IsLeast (l2PositiveSpectrum ht hw) ev)
    {f : GraphL2 G w} (U : KirchhoffDomain ht hw f) (hf : f ≠ 0)
    (hOp : kirchhoffLaplacian ht hw ⟨f,⟨U⟩⟩ = ev • f)
    (p q : PinedaMetric.Realization ht w)
    (hp : ∀ r, U.value r ≤ U.value p) (hq : ∀ r, U.value q ≤ U.value r),
    R.readout () ⟨V,G,w,inferInstance,ht,q⟩ p =
      Metric.diam (univ : Set (PinedaMetric.Realization ht w))

private abbrev V0 := ULift.{u} Bool
private abbrev a : V0.{u} := ⟨false⟩
private abbrev b : V0.{u} := ⟨true⟩
private abbrev G0 := starGraph a.{u}
private abbrev ht0 : G0.{u}.IsTree := isTree_starGraph a.{u}
private abbrev w0 : Sym2 V0.{u} → ℝ := fun _ => 1
private theorem hw0 : ∀ e ∈ G0.{u}.edgeSet, 0 < w0 e := by
  intro e he
  exact zero_lt_one
private theorem hab : G0.{u}.Adj a b := by
  simp [starGraph_adj]
private abbrev γ0 : Icc (0 : ℝ) 1 → PinedaMetric.Realization ht0.{u} w0 :=
  edge ht0 w0 hab

private theorem hbound0 (p q : PinedaMetric.Realization ht0.{u} w0) : dist p q ≤ 1 := by
  apply realization_diameter_bound ht0 w0 hw0 1 (by norm_num)
  intro x y
  by_cases he : x = y
  · subst y
    simp
  · have hxy : G0.{u}.Adj x y := by
      refine starGraph_adj.mpr ⟨he,?_⟩
      rcases x with ⟨x⟩
      rcases y with ⟨y⟩
      cases x <;> cases y <;> simp_all [a]
    rw [d_adj ht0 w0 hxy]

private theorem hbranch0 (v : V0.{u}) (hv : 3 ≤ G0.{u}.degree v) :
    vertex ht0 w0 v ∈ range γ0 := by
  exfalso
  by_cases h : v = a
  · subst v
    rw [degree_starGraph_center] at hv
    simp at hv
  · rw [degree_starGraph_of_ne_center h] at hv
    omega

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hγ : Isometry γ0.{u} := edge_isometry ht0 w0 hw0 hab
  obtain ⟨ev,hev⟩ := diametral_tree_exists_first_l2_eigenvalue
    ht0 (w := w0) hw0 (by norm_num : (0 : ℝ) < 1) γ0 hγ hbound0 hbranch0
  obtain ⟨_,f,U,hf,hop⟩ := hev.1
  have hOp : kirchhoffLaplacian ht0 (w := w0) hw0 ⟨f,⟨U⟩⟩ = ev • f :=
    (U.kirchhoffLaplacian_eq ht0 hw0).trans hop
  obtain ⟨p,q,hp,hq⟩ := U.exists_global_extrema ⟨a,b,hab⟩
  have hgood := first_l2_kirchhoff_eigenfunction_all_extrema ht0 (w := w0) hw0
    (by norm_num : (0 : ℝ) < 1) γ0 hγ hbound0 hbranch0 hev U hf hOp p q hp hq
  have hbad := h ht0 hw0 (by norm_num : (0 : ℝ) < 1) γ0 hγ hbound0 hbranch0
    hev U hf hOp p q hp hq
  change dist p q + 1 = Metric.diam (univ : Set (PinedaMetric.Realization ht0 w0)) at hbad
  linarith

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  let p : Parameters.{u} := ⟨V0,G0,w0,inferInstance,ht0,vertex ht0 w0 a⟩
  refine ⟨p,vertex ht0 w0 a,vertex ht0 w0 b,?_⟩
  change dist (vertex ht0 w0 a) (vertex ht0 w0 a) ≠
    dist (vertex ht0 w0 b) (vertex ht0 w0 a)
  rw [_root_.dist_self, vertex_dist ht0 w0 hw0, d_adj ht0 w0 hab.symm]
  exact zero_ne_one

def family : _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily.Registration arena.{u}
    (type_of% @first_l2_kirchhoff_eigenfunction_all_extrema.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@first_l2_kirchhoff_eigenfunction_all_extrema.{u},rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@first_l2_kirchhoff_eigenfunction_all_extrema.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Pineda42339.first_l2_kirchhoff_eigenfunction_all_extrema.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Question92.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a p => dist p a.q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Question92
    definition := none
    coordinates := #[0,1,2,3,5,20]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body",
        "body","body","body","body","body","body","body","body",
        "body","body","body","body","body","body","body","fn","arg"]
      stateBinder := 19
      functionOperand := false
      stateOperand := some #["fn","arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end Reg.D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Question92
