import D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial MonoidalCategory

namespace Reg.D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
open _root_.Reg.Support

noncomputable section

private abbrev Coeff := ModuleCat.of (ZMod 2) (ZMod 2)

private abbrev Parameters := Σ X : SSet.{0}, Σ Y : SSet.{0}, Σ Z : SSet.{0},
  Σ _ : X ⊗ Y ⟶ Z, X _⦋0⦌

private abbrev State (p : Parameters) := p.2.1 _⦋0⦌
private abbrev Output (p : Parameters) := SimpChain p.2.2.1 0

private abbrev signature : Signature := UniverseSingleReadout.signature Parameters State Output

private def actual : Realization signature :=
  realize signature (fun _ p y =>
    p.2.2.1.ιChainComplex (p.2.2.2.1.app (Opposite.op ⦋0⦌) (p.2.2.2.2, y)))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (x : X _⦋0⦌) (y : Y _⦋0⦌),
    shuffleProduct F 0 0 (X.ιChainComplex x) (Y.ιChainComplex y) =
      R.readout () ⟨X, Y, Z, F, x⟩ y

private abbrev twoPoints : SSet.{0} := (Functor.const _).obj Bool

private def pickRight : twoPoints ⊗ twoPoints ⟶ twoPoints where
  app _ := ↾fun x => x.2

private abbrev twoPointParameters : Parameters :=
  ⟨twoPoints, twoPoints, twoPoints, pickRight, false⟩

private def detectsTrue : (twoPoints.chainComplex Coeff).X 0 ⟶ Coeff :=
  Sigma.desc (fun x : twoPoints _⦋0⦌ =>
    cond (show Bool from x) (𝟙 Coeff) 0)

private theorem detectsTrue_on_vertex (x : Bool) :
    twoPoints.ιChainComplex (n := 0) x ≫ detectsTrue =
      cond (show Bool from x) (𝟙 Coeff) 0 :=
  Sigma.ι_comp_desc _ _

private theorem id_ne_zero : (𝟙 Coeff) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : Coeff ⟶ Coeff => f.hom 1) h
  exact one_ne_zero h1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hx := h pickRight false true
  rw [shuffle_product_vertex] at hx
  change twoPoints.ιChainComplex (n := 0) true = 0 at hx
  have hcomp := congrArg (fun f : SimpChain twoPoints 0 => f ≫ detectsTrue) hx
  apply id_ne_zero
  rw [zero_comp, detectsTrue_on_vertex] at hcomp
  exact hcomp

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨twoPointParameters, true, false, ?_⟩
  change twoPoints.ιChainComplex (n := 0) true ≠ twoPoints.ιChainComplex (n := 0) false
  intro h
  have hcomp := congrArg (fun f : SimpChain twoPoints 0 => f ≫ detectsTrue) h
  apply id_ne_zero
  rw [detectsTrue_on_vertex, detectsTrue_on_vertex] at hcomp
  exact hcomp

def vertexSource : Registration arena (type_of% @shuffle_product_vertex) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shuffle_product_vertex, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def vertexAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shuffle_product_vertex) (Realization signature) Unit Unit where
  unitName := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.shuffle_product_vertex.audit
  realizationName := `Reg.D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.vertexSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨vertexSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p y =>
    p.2.2.1.ιChainComplex (p.2.2.2.1.app (Opposite.op ⦋0⦌) (p.2.2.2.2, y)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private theorem zero_left_product {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (p q : ℕ)
    (v : SimpChain Y q) : shuffleProduct F p q 0 v = 0 := by
  have h := shuffle_product_add_left F p q 0 0 v
  rw [zero_add] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

private theorem zero_right_product {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (p q : ℕ)
    (u : SimpChain X p) : shuffleProduct F p q u 0 = 0 := by
  have h := shuffle_product_add_right F p q u 0 0
  rw [zero_add] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

private abbrev leftVertex : SimpChain twoPoints 0 := twoPoints.ιChainComplex false
private abbrev rightVertex : SimpChain twoPoints 0 := twoPoints.ιChainComplex true

private theorem vertex_product_ne_zero : shuffleProduct pickRight 0 0 leftVertex rightVertex ≠ 0 := by
  rw [shuffle_product_vertex]
  intro h
  change twoPoints.ιChainComplex (n := 0) true = 0 at h
  have hcomp := congrArg (fun f : SimpChain twoPoints 0 => f ≫ detectsTrue) h
  rw [zero_comp, detectsTrue_on_vertex] at hcomp
  exact id_ne_zero hcomp

namespace AddLeft

private abbrev Parameters := Σ X : SSet.{0}, Σ Y : SSet.{0}, Σ Z : SSet.{0},
  Σ _ : X ⊗ Y ⟶ Z, Σ p : ℕ, Σ _q : ℕ, Σ _ : SimpChain X p, SimpChain X p

private abbrev State (p : Parameters) := SimpChain p.2.1 p.2.2.2.2.2.1
private abbrev Output (p : Parameters) := SimpChain p.2.2.1 (p.2.2.2.2.1 + p.2.2.2.2.2.1)
private abbrev signature : Signature := UniverseSingleReadout.signature Parameters State Output

private def product (p : Parameters) (v : State p) : Output p :=
  shuffleProduct p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 (p.2.2.2.2.2.2.1 + p.2.2.2.2.2.2.2) v

private def actual : Realization signature :=
  realize signature (fun _ p v => product p v) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (p q : ℕ) (u u' : SimpChain X p) (v : SimpChain Y q),
    R.readout () ⟨X, Y, Z, F, p, q, u, u'⟩ v =
      shuffleProduct F p q u v + shuffleProduct F p q u' v

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h pickRight 0 0 leftVertex 0 rightVertex
  change 0 = shuffleProduct pickRight 0 0 leftVertex rightVertex + shuffleProduct pickRight 0 0 0 rightVertex at hzero
  simp only [zero_left_product, add_zero] at hzero
  exact vertex_product_ne_zero hzero.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨twoPoints, twoPoints, twoPoints, pickRight, 0, 0, leftVertex, 0⟩, rightVertex, 0, ?_⟩
  change (fun v => shuffleProduct pickRight 0 0 (leftVertex + 0) v) rightVertex ≠
    (fun v => shuffleProduct pickRight 0 0 (leftVertex + 0) v) 0
  simpa only [add_zero, zero_right_product] using vertex_product_ne_zero

def source : Registration arena (type_of% @shuffle_product_add_left) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shuffle_product_add_left, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shuffle_product_add_left) (Realization signature) Unit Unit where
  unitName := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.shuffle_product_add_left.audit
  realizationName := `Reg.D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.AddLeft.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p v => product p v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AddLeft

namespace AddRight

private abbrev Parameters := Σ X : SSet.{0}, Σ Y : SSet.{0}, Σ Z : SSet.{0},
  Σ _ : X ⊗ Y ⟶ Z, Σ p : ℕ, Σ q : ℕ, Σ _ : SimpChain X p, SimpChain Y q

private abbrev State (p : Parameters) := SimpChain p.2.1 p.2.2.2.2.2.1
private abbrev Output (p : Parameters) := SimpChain p.2.2.1 (p.2.2.2.2.1 + p.2.2.2.2.2.1)
private abbrev signature : Signature := UniverseSingleReadout.signature Parameters State Output

private def product (p : Parameters) (v' : State p) : Output p :=
  shuffleProduct p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 (p.2.2.2.2.2.2.2 + v')

private def actual : Realization signature :=
  realize signature (fun _ p v' => product p v') (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (p q : ℕ) (u : SimpChain X p) (v v' : SimpChain Y q),
    R.readout () ⟨X, Y, Z, F, p, q, u, v⟩ v' =
      shuffleProduct F p q u v + shuffleProduct F p q u v'

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h pickRight 0 0 leftVertex 0 rightVertex
  change 0 = shuffleProduct pickRight 0 0 leftVertex 0 + shuffleProduct pickRight 0 0 leftVertex rightVertex at hzero
  simp only [zero_right_product, zero_add] at hzero
  exact vertex_product_ne_zero hzero.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨twoPoints, twoPoints, twoPoints, pickRight, 0, 0, leftVertex, 0⟩, rightVertex, 0, ?_⟩
  change (fun v' => shuffleProduct pickRight 0 0 leftVertex (0 + v')) rightVertex ≠
    (fun v' => shuffleProduct pickRight 0 0 leftVertex (0 + v')) 0
  simpa only [zero_add, zero_right_product] using vertex_product_ne_zero

def source : Registration arena (type_of% @shuffle_product_add_right) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shuffle_product_add_right, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shuffle_product_add_right) (Realization signature) Unit Unit where
  unitName := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.shuffle_product_add_right.audit
  realizationName := `Reg.D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.AddRight.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p v' => product p v') (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AddRight

namespace Naturality

private abbrev Parameters := Σ X : SSet.{0}, Σ Y : SSet.{0}, Σ Z : SSet.{0},
  Σ _ : X ⊗ Y ⟶ Z, Σ _ : Z ⟶ Z, Σ p : ℕ, Σ _ : ℕ, SimpChain X p

private abbrev State (r : Parameters) := SimpChain r.2.1 r.2.2.2.2.2.2.1
private abbrev Output (r : Parameters) :=
  SimpChain r.2.2.1 (r.2.2.2.2.2.1 + r.2.2.2.2.2.2.1)

private abbrev signature : Signature := UniverseSingleReadout.signature Parameters State Output

private def actual : Realization signature :=
  realize signature (fun _ ⟨_, _, _, F, a, p, q, u⟩ v =>
    shuffleProduct F p q u v ≫ (SSet.chainComplexMap a Coeff).f (p + q))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z)
    (f : X ⟶ X) (g : Y ⟶ Y) (a : Z ⟶ Z)
    (_ : (f ⊗ₘ g) ≫ F = F ≫ a) (p q : ℕ)
    (u : SimpChain X p) (v : SimpChain Y q),
    shuffleProduct F p q (u ≫ (SSet.chainComplexMap f Coeff).f p)
      (v ≫ (SSet.chainComplexMap g Coeff).f q) =
      R.readout () ⟨X, Y, Z, F, a, p, q, u⟩ v

private def flip : twoPoints ⟶ twoPoints where
  app _ := ↾Bool.not

private theorem commute : ((𝟙 twoPoints) ⊗ₘ flip) ≫ pickRight = pickRight ≫ flip := by
  ext j : 1
  rfl

private abbrev vertex (x : Bool) : SimpChain twoPoints 0 :=
  twoPoints.ιChainComplex (n := 0) x

private abbrev testParameters : Parameters :=
  ⟨twoPoints, twoPoints, twoPoints, pickRight, flip, 0, 0, vertex false⟩

private theorem actual_on_vertex (x : Bool) :
    actual.readout () testParameters (vertex x) = vertex (!x) := by
  change shuffleProduct pickRight 0 0 (vertex false) (vertex x) ≫
    (SSet.chainComplexMap flip Coeff).f 0 = _
  rw [shuffle_product_vertex, SSet.ι_chainComplexMap_f]
  rfl

private theorem actual_on_zero : actual.readout () testParameters 0 = 0 := by
  have h := shuffle_product_add_right pickRight 0 0 (vertex false)
    (0 : SimpChain twoPoints 0) 0
  simp only [add_zero] at h
  have hzero : shuffleProduct pickRight 0 0 (vertex false) (0 : SimpChain twoPoints 0) = 0 :=
    add_left_cancel (h.symm.trans (add_zero _).symm)
  change shuffleProduct pickRight 0 0 (vertex false) 0 ≫
    (SSet.chainComplexMap flip Coeff).f 0 = _
  rw [hzero, zero_comp]

private theorem actual_nonzero : actual.readout () testParameters (vertex false) ≠ 0 := by
  rw [actual_on_vertex]
  intro h
  have hcomp := congrArg (fun f : SimpChain twoPoints 0 => f ≫ detectsTrue) h
  apply id_ne_zero
  rw [detectsTrue_on_vertex, zero_comp] at hcomp
  exact hcomp

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  apply actual_nonzero
  have hbad := h pickRight (𝟙 twoPoints) flip flip commute 0 0 (vertex false) (vertex false)
  have hgood := shuffle_product_natural pickRight (𝟙 twoPoints) flip flip commute 0 0
    (vertex false) (vertex false)
  exact hgood.symm.trans hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨testParameters, vertex false, 0, ?_⟩
  rw [actual_on_zero]
  exact actual_nonzero

def source : Registration arena (type_of% @shuffle_product_natural) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shuffle_product_natural, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shuffle_product_natural) (Realization signature) Unit Unit where
  unitName := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.shuffle_product_natural.audit
  realizationName := `Reg.D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.Naturality.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ⟨_, _, _, F, a, p, q, u⟩ v =>
    shuffleProduct F p q u v ≫ (SSet.chainComplexMap a Coeff).f (p + q))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
    definition := none
    coordinates := #[0, 1, 2, 3, 6, 8, 9, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Naturality

end

namespace Boundary

noncomputable section

private abbrev C := ModuleCat.of (ZMod 2) (ZMod 2)
private abbrev I : SSet.{0} := Δ[1]
private abbrev P : SSet.{0} := (Functor.const _).obj Unit
private def edge : I _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
private def a : I _⦋0⦌ := I.δ (0 : Fin 2) edge
private def b : I _⦋0⦌ := I.δ (1 : Fin 2) edge
private theorem ab_ne : a ≠ b := by
  intro h
  have hh := congrArg (fun x : I _⦋0⦌ => x 0) h
  change (1 : Fin 2) = 0 at hh
  exact (by decide : (1 : Fin 2) ≠ 0) hh
private abbrev u : SimpChain I 1 := I.ιChainComplex edge
private abbrev point (n : ℕ) : SimpChain P n := P.ιChainComplex ()
private def left : I ⊗ P ⟶ I where
  app _ := ↾fun x => x.1
private def right : P ⊗ I ⟶ I where
  app _ := ↾fun x => x.2
private theorem bd : u ≫ (I.chainComplex C).d 1 0 = I.ιChainComplex a + I.ιChainComplex b := by
  rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul]
  change (I.ιChainComplex a : SimpChain I 0) + (-1 : ℤ) • (I.ιChainComplex b : SimpChain I 0) = _
  rw [← Int.cast_smul_eq_zsmul (ZMod 2)]
  rw [show ((-1 : ℤ) : ZMod 2) = 1 by decide, one_smul]
private def detector {n : ℕ} (x : I _⦋n⦌) : (I.chainComplex C).X n ⟶ C :=
  Sigma.desc (fun y : I _⦋n⦌ => if y = x then 𝟙 C else 0)
private theorem id_ne_zero : (𝟙 C) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : C ⟶ C => f.hom 1) h
  exact one_ne_zero h1
private theorem sum_ne_zero : I.ιChainComplex a + I.ιChainComplex b ≠ (0 : SimpChain I 0) := by
  intro h
  have hc := congrArg (fun f : SimpChain I 0 => f ≫ detector a) h
  rw [Preadditive.add_comp, zero_comp] at hc
  change (Sigma.ι (fun _ : I _⦋0⦌ => C) a ≫ detector a) + (Sigma.ι (fun _ : I _⦋0⦌ => C) b ≫ detector a) = 0 at hc
  unfold detector at hc
  rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc, ite_eq_left rfl, ite_eq_right ab_ne.symm, add_zero] at hc
  exact id_ne_zero hc
private theorem left_nonzero : shuffleProduct left 1 0 u (point 0) ≫ (I.chainComplex C).d 1 0 ≠ 0 := by
  rw [shuffle_product_boundary_left, bd, shuffle_product_add_left, shuffle_product_vertex, shuffle_product_vertex]
  exact sum_ne_zero
private theorem right_nonzero : shuffleProduct right 0 1 (point 0) u ≫ (I.chainComplex C).d (0+1) (0+0) ≠ 0 := by
  rw [shuffle_product_boundary_right (q := 0), bd, shuffle_product_add_right, shuffle_product_vertex, shuffle_product_vertex]
  exact sum_ne_zero

private theorem zero_left {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (p q : ℕ)
    (v : SimpChain Y q) : shuffleProduct F p q (0 : SimpChain X p) v = 0 := by
  have h := shuffle_product_add_left F p q 0 0 v
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem zero_right {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (p q : ℕ)
    (u : SimpChain X p) : shuffleProduct F p q u (0 : SimpChain Y q) = 0 := by
  have h := shuffle_product_add_right F p q u 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

namespace Left
private abbrev Parameters := Σ X : SSet.{0}, Σ Y : SSet.{0}, Σ Z : SSet.{0},
  Σ _ : X ⊗ Y ⟶ Z, Σ _ : ℕ, SimpChain Y 0
private abbrev State (t : Parameters) := SimpChain t.1 (t.2.2.2.2.1 + 1)
private abbrev Output (t : Parameters) := SimpChain t.2.2.1 t.2.2.2.2.1
private abbrev signature : Signature := UniverseSingleReadout.signature Parameters State Output
private def actual : Realization signature :=
  realize signature (fun _ ⟨_X, _Y, Z, F, n, v⟩ x => shuffleProduct F (n + 1) 0 x v ≫ (Z.chainComplex C).d (n + 1) n) (fun e => nomatch e)
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (n : ℕ)
    (u : SimpChain X (n + 1)) (v : SimpChain Y 0),
    R.readout () ⟨X, Y, Z, F, n, v⟩ u = shuffleProduct F n 0 (u ≫ (X.chainComplex C).d (n + 1) n) v
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h left 0 u (point 0)
  have hh := shuffle_product_boundary_left left 0 u (point 0)
  exact left_nonzero (hh.trans hz.symm)
private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨I, P, I, left, 0, point 0⟩, u, 0, ?_⟩
  change shuffleProduct left 1 0 u (point 0) ≫ (I.chainComplex C).d 1 0 ≠ shuffleProduct left 1 0 (0 : SimpChain I 1) (point 0) ≫ (I.chainComplex C).d 1 0
  rw [zero_left, zero_comp]
  exact left_nonzero
def source : Registration arena (type_of% @shuffle_product_boundary_left) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shuffle_product_boundary_left, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shuffle_product_boundary_left) (Realization signature) Unit Unit where
  unitName := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.shuffle_product_boundary_left.audit
  realizationName := `Reg.D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.Boundary.Left.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ⟨_X, _Y, Z, F, n, v⟩ x => shuffleProduct F (n + 1) 0 x v ≫ (Z.chainComplex C).d (n + 1) n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Left

namespace Right
private abbrev Parameters := Σ X : SSet.{0}, Σ Y : SSet.{0}, Σ Z : SSet.{0},
  Σ _ : X ⊗ Y ⟶ Z, Σ _ : ℕ, SimpChain X 0
private abbrev State (t : Parameters) := SimpChain t.2.1 (t.2.2.2.2.1 + 1)
private abbrev Output (t : Parameters) := SimpChain t.2.2.1 (0 + t.2.2.2.2.1)
private abbrev signature : Signature := UniverseSingleReadout.signature Parameters State Output
private def actual : Realization signature :=
  realize signature (fun _ ⟨_X, _Y, Z, F, n, v⟩ x => shuffleProduct F 0 (n + 1) v x ≫ (Z.chainComplex C).d (0 + (n + 1)) (0 + n)) (fun e => nomatch e)
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (n : ℕ)
    (u : SimpChain X 0) (v : SimpChain Y (n + 1)),
    R.readout () ⟨X, Y, Z, F, n, u⟩ v = shuffleProduct F 0 n u (v ≫ (Y.chainComplex C).d (n + 1) n)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h right 0 (point 0) u
  have hh := shuffle_product_boundary_right right 0 (point 0) u
  exact right_nonzero (hh.trans hz.symm)
private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨P, I, I, right, 0, point 0⟩, u, 0, ?_⟩
  change shuffleProduct right 0 1 (point 0) u ≫ (I.chainComplex C).d (0+1) (0+0) ≠ shuffleProduct right 0 1 (point 0) (0 : SimpChain I 1) ≫ (I.chainComplex C).d (0+1) (0+0)
  rw [zero_right, zero_comp]
  exact right_nonzero
def source : Registration arena (type_of% @shuffle_product_boundary_right) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shuffle_product_boundary_right, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shuffle_product_boundary_right) (Realization signature) Unit Unit where
  unitName := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.shuffle_product_boundary_right.audit
  realizationName := `Reg.D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.Boundary.Right.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ⟨_X, _Y, Z, F, n, v⟩ x => shuffleProduct F 0 (n + 1) v x ≫ (Z.chainComplex C).d (0 + (n + 1)) (0 + n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Right

namespace Positive

private abbrev Square : SSet.{0} := I ⊗ I
private def cornerValue (xy : I _⦋0⦌ × I _⦋0⦌) : C ⟶ C :=
  @ite _ (xy = (a, a)) (Classical.propDecidable _) (𝟙 C) 0
private def cornerDetector : (Square.chainComplex C).X 0 ⟶ C :=
  Sigma.desc (fun xy : Square _⦋0⦌ => cornerValue xy)
private theorem corner_coefficient (xy : Square _⦋0⦌) :
    Square.ιChainComplex xy ≫ cornerDetector = cornerValue xy :=
  Sigma.ι_comp_desc _ _

private theorem corner_product_nonzero :
    shuffleProduct (𝟙 Square) 0 0
      (I.ιChainComplex a + I.ιChainComplex b)
      (I.ιChainComplex a + I.ιChainComplex b) ≠ 0 := by
  classical
  rw [shuffle_product_add_left, shuffle_product_add_right, shuffle_product_add_right]
  simp only [shuffle_product_vertex]
  intro h
  have hc := congrArg (fun f : SimpChain Square 0 => f ≫ cornerDetector) h
  change ((Square.ιChainComplex (a, a) + Square.ιChainComplex (a, b)) +
    (Square.ιChainComplex (b, a) + Square.ιChainComplex (b, b))) ≫ cornerDetector =
      0 ≫ cornerDetector at hc
  have h₁ : ((a, b) : I _⦋0⦌ × I _⦋0⦌) ≠ (a, a) := fun h => ab_ne.symm (congrArg Prod.snd h)
  have h₂ : ((b, a) : I _⦋0⦌ × I _⦋0⦌) ≠ (a, a) := fun h => ab_ne.symm (congrArg Prod.fst h)
  have h₃ : ((b, b) : I _⦋0⦌ × I _⦋0⦌) ≠ (a, a) := fun h => ab_ne.symm (congrArg Prod.fst h)
  rw [Preadditive.add_comp, Preadditive.add_comp, Preadditive.add_comp, zero_comp] at hc
  rw [corner_coefficient (a, a), corner_coefficient (a, b),
    corner_coefficient (b, a), corner_coefficient (b, b)] at hc
  unfold cornerValue at hc
  rw [ite_eq_left (rfl : ((a, a) : I _⦋0⦌ × I _⦋0⦌) = (a, a)), ite_eq_right h₁,
    ite_eq_right h₂, ite_eq_right h₃, add_zero, add_zero, add_zero] at hc
  exact id_ne_zero hc

private theorem summand_nonzero :
    shuffleProduct (𝟙 Square) 1 0 u (u ≫ (I.chainComplex C).d 1 0) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : SimpChain Square 1 => f ≫ (Square.chainComplex C).d 1 0) h
  rw [shuffle_product_boundary_left, zero_comp, bd] at hc
  exact corner_product_nonzero hc

private abbrev Parameters := Σ X : SSet.{0}, Σ Y : SSet.{0}, Σ Z : SSet.{0},
  Σ _ : X ⊗ Y ⟶ Z, Σ p : ℕ, Σ _ : ℕ, SimpChain X (p + 1)
private abbrev State (t : Parameters) := SimpChain t.2.1 (t.2.2.2.2.2.1 + 1)
private abbrev Output (t : Parameters) := SimpChain t.2.2.1 (t.2.2.2.2.1 + 1 + t.2.2.2.2.2.1)
private abbrev signature : Signature := UniverseSingleReadout.signature Parameters State Output
private def actual : Realization signature :=
  realize signature (fun _ ⟨_X, Y, _Z, F, p, q, u⟩ v =>
    shuffleProduct F (p + 1) q u (v ≫ (Y.chainComplex C).d (q + 1) q)) (fun e => nomatch e)
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (p q : ℕ)
    (u : SimpChain X (p + 1)) (v : SimpChain Y (q + 1)),
    shuffleProduct F (p + 1) (q + 1) u v ≫
      (Z.chainComplex C).d (p + 1 + (q + 1)) (p + 1 + q) =
    (Nat.succ_add p q).symm ▸
      shuffleProduct F p (q + 1) (u ≫ (X.chainComplex C).d (p + 1) p) v +
    R.readout () ⟨X, Y, Z, F, p, q, u⟩ v
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h (𝟙 Square) 0 0 u u
  have hh := shuffle_product_boundary (𝟙 Square) 0 0 u u
  simp only [rejected, realize] at hz
  exact summand_nonzero (add_left_cancel (hh.symm.trans hz))
private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨I, I, Square, 𝟙 Square, 0, 0, u⟩, u, 0, ?_⟩
  change shuffleProduct (𝟙 Square) 1 0 u (u ≫ (I.chainComplex C).d 1 0) ≠
    shuffleProduct (𝟙 Square) 1 0 u ((0 : SimpChain I 1) ≫ (I.chainComplex C).d 1 0)
  rw [zero_comp, zero_right]
  exact summand_nonzero
def source : Registration arena (type_of% @shuffle_product_boundary) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shuffle_product_boundary, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shuffle_product_boundary) (Realization signature) Unit Unit where
  unitName := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.shuffle_product_boundary.audit
  realizationName := `Reg.D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct.Boundary.Positive.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ⟨_X, Y, _Z, F, p, q, u⟩ v =>
    shuffleProduct F (p + 1) q u (v ≫ (Y.chainComplex C).d (q + 1) q)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Positive

end
end Boundary

end Reg.D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
