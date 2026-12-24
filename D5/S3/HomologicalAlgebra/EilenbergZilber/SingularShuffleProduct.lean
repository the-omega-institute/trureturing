/- GID: D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct
   generality: G
   mirror-B: D5/B/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct
   mirror-E: none(waiver:kernel-checked-chain-algebra)
   anchors: []
   utility: none
   digest: The Eilenberg–Zilber shuffle specializes to mod-two singular chain products with naturality, additivity and boundary formulas. -/

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Data.ZMod.Basic
import D5.S3.HomologicalAlgebra.EilenbergZilber.Bisimplicial
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology
open scoped Simplicial MonoidalCategory

namespace D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct

private abbrev Coeff := ModuleCat (ZMod 2)

private abbrev coeff : Coeff := ModuleCat.of (ZMod 2) (ZMod 2)

open D5.S3.HomologicalAlgebra.EilenbergZilber (BisimplicialObject Shuffle)
open D5.S3.HomologicalAlgebra.EilenbergZilber.BisimplicialObject

private noncomputable abbrev copow (A : Type) := ∐ (fun _ : A => coeff)

private noncomputable abbrev generator {A : Type} (x : A) : coeff ⟶ copow A :=
  Sigma.ι (fun _ : A => coeff) x

private noncomputable def componentMap {A B : Type} (f : A → B) : copow A ⟶ copow B :=
  Sigma.desc (fun x => generator (f x))

@[simp] private theorem generator_componentMap {A B : Type} (f : A → B) (x : A) :
    generator x ≫ componentMap f = generator (f x) := by
  exact Sigma.ι_comp_desc _ _

private theorem componentMap_id (A : Type) : componentMap (fun x : A => x) = 𝟙 _ := by
  apply Sigma.hom_ext
  intro x
  simp only [generator_componentMap, Category.comp_id]

private theorem componentMap_comp {A B C : Type} (f : A → B) (g : B → C) :
    componentMap f ≫ componentMap g = componentMap (g ∘ f) := by
  apply Sigma.hom_ext
  intro x
  simp only [← Category.assoc, generator_componentMap, Function.comp_apply]

private noncomputable def rows (X Y : SSet.{0}) (p : SimplexCategoryᵒᵖ) :
    SimplicialObject Coeff where
  obj q := copow (X.obj p × Y.obj q)
  map g := componentMap (fun t => (t.1, Y.map g t.2))
  map_id q := by
    rw [CategoryTheory.Functor.map_id]
    exact componentMap_id _
  map_comp f g := by
    rw [componentMap_comp]
    congr
    funext ⟨x, y⟩
    rw [CategoryTheory.Functor.map_comp]
    rfl

private noncomputable def inputBisim (X Y : SSet.{0}) : BisimplicialObject Coeff where
  obj := rows X Y
  map f :=
    { app := fun _ => componentMap (fun t => (X.map f t.1, t.2))
      naturality := by
        intro p q g
        change componentMap _ ≫ componentMap _ = componentMap _ ≫ componentMap _
        rw [componentMap_comp, componentMap_comp]
        rfl }
  map_id p := by
    ext q : 1
    change componentMap _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id]
    exact componentMap_id _
  map_comp f g := by
    ext q : 1
    change componentMap _ = componentMap _ ≫ componentMap _
    rw [componentMap_comp]
    congr
    funext ⟨x, y⟩
    rw [CategoryTheory.Functor.map_comp]
    rfl

private noncomputable def coproductPair
    {A B : Type} (u : coeff ⟶ copow A) (v : coeff ⟶ copow B) : coeff ⟶ copow (A × B) :=
  u ≫ Sigma.desc fun x : A => v ≫ Sigma.desc fun y : B => generator (x, y)

@[simp] private theorem generator_coproductPair {A B : Type} (x : A) (y : B) :
    coproductPair (generator x) (generator y) = generator (x, y) := by
  rw [coproductPair, Sigma.ι_comp_desc, Sigma.ι_comp_desc]

private theorem coproductPair_add_left {A B : Type}
    (u u' : coeff ⟶ copow A) (v : coeff ⟶ copow B) :
    coproductPair (u + u') v = coproductPair u v + coproductPair u' v := by
  simp only [coproductPair, Preadditive.add_comp]

private theorem coproductPair_add_right {A B : Type}
    (u : coeff ⟶ copow A) (v v' : coeff ⟶ copow B) :
    coproductPair u (v + v') = coproductPair u v + coproductPair u v' := by
  dsimp only [coproductPair]
  rw [← Preadditive.comp_add]
  congr 1
  apply Sigma.hom_ext
  intro x
  rw [Sigma.ι_comp_desc, Preadditive.comp_add, Sigma.ι_comp_desc, Sigma.ι_comp_desc,
    Preadditive.add_comp]

private theorem coproductPair_map {A B A' B' : Type} (f : A → A') (g : B → B')
    (u : coeff ⟶ copow A) (v : coeff ⟶ copow B) :
    coproductPair u v ≫ componentMap (fun t => (f t.1, g t.2)) =
      coproductPair (u ≫ componentMap f) (v ≫ componentMap g) := by
  dsimp only [coproductPair]
  rw [Category.assoc, Category.assoc]
  congr 1
  apply Sigma.hom_ext
  intro x
  rw [← Category.assoc, ← Category.assoc, generator_componentMap,
    Sigma.ι_comp_desc, Sigma.ι_comp_desc, Category.assoc, Category.assoc]
  congr 1
  apply Sigma.hom_ext
  intro y
  rw [← Category.assoc, ← Category.assoc, generator_componentMap,
    Sigma.ι_comp_desc, Sigma.ι_comp_desc, generator_componentMap]

private noncomputable def diagonalTo {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) :
    diag.obj (inputBisim X Y) ⟶ Z ⋙ (sigmaConst.obj coeff) where
  app j := componentMap (F.app j)
  naturality := by
    intro i j g
    change (componentMap _ ≫ componentMap _) ≫ componentMap _ = componentMap _ ≫ _
    rw [Category.assoc, componentMap_comp, componentMap_comp]
    apply Sigma.hom_ext
    intro x
    rw [generator_componentMap]
    rw [← Category.assoc, generator_componentMap]
    change generator (F.app j ((X ⊗ Y).map g x)) = generator (F.app i x) ≫ _
    have h := NatTrans.naturality_apply F g x
    rw [h]
    change generator (Z.map g (F.app i x)) =
      generator (F.app i x) ≫ Sigma.map' (Z.map g) (fun _ => 𝟙 coeff)
    rw [Sigma.ι_comp_map', Category.id_comp]

abbrev SimpChain (X : SSet.{0}) (n : ℕ) := coeff ⟶ (X.chainComplex coeff).X n

noncomputable abbrev shuffleProduct {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (p q : ℕ)
    (u : SimpChain X p) (v : SimpChain Y q) : SimpChain Z (p + q) :=
  coproductPair u v ≫ ezComponent (inputBisim X Y) p q ≫
    (diagonalTo F).app (Opposite.op ⦋p + q⦌)

@[reassoc] private theorem vertical_coproduct {X Y : SSet.{0}} (p q : ℕ)
    (u : SimpChain X (p + 1)) (v : SimpChain Y q) (k : Fin (p + 2)) :
    coproductPair u v ≫ ((inputBisim X Y).map (SimplexCategory.δ k).op).app (Opposite.op ⦋q⦌) =
      coproductPair (u ≫ (sigmaConst.obj coeff).map (X.map (SimplexCategory.δ k).op)) v := by
  change coproductPair u v ≫ componentMap (fun t => (X.map (SimplexCategory.δ k).op t.1, t.2)) = _
  rw [coproductPair_map (X.map (SimplexCategory.δ k).op) (fun t => t) u v, componentMap_id, Category.comp_id]
  congr 1

@[reassoc] private theorem horizontal_coproduct {X Y : SSet.{0}} (p q : ℕ)
    (u : SimpChain X p) (v : SimpChain Y (q + 1)) (k : Fin (q + 2)) :
    coproductPair u v ≫ ((inputBisim X Y).obj (Opposite.op ⦋p⦌)).map (SimplexCategory.δ k).op =
      coproductPair u (v ≫ (sigmaConst.obj coeff).map (Y.map (SimplexCategory.δ k).op)) := by
  change coproductPair u v ≫ componentMap (fun t => (t.1, Y.map (SimplexCategory.δ k).op t.2)) = _
  rw [coproductPair_map (fun t => t) (Y.map (SimplexCategory.δ k).op) u v, componentMap_id, Category.comp_id]
  congr 1

private noncomputable def pairLeftHom {A B : Type} (v : coeff ⟶ copow B) :
    (coeff ⟶ copow A) →+ (coeff ⟶ copow (A × B)) where
  toFun u := coproductPair u v
  map_zero' := by simp only [coproductPair, zero_comp]
  map_add' := fun u u' => coproductPair_add_left u u' v

private noncomputable def pairRightHom {A B : Type} (u : coeff ⟶ copow A) :
    (coeff ⟶ copow B) →+ (coeff ⟶ copow (A × B)) where
  toFun v := coproductPair u v
  map_zero' := by
    dsimp only [coproductPair]
    suffices h : Sigma.desc (fun x : A => (0 : coeff ⟶ copow B) ≫
        Sigma.desc (fun y : B => generator (x, y))) = 0 by rw [h, comp_zero]
    apply Sigma.hom_ext
    intro x
    rw [Sigma.ι_comp_desc, zero_comp, comp_zero]
  map_add' := fun v v' => coproductPair_add_right u v v'

private theorem int_neg_one_zsmul {A B : Coeff} (k : ℕ) (z : A ⟶ B) :
    ((-1 : ℤ) ^ k) • z = z := by
  rw [← Int.cast_smul_eq_zsmul (ZMod 2)]
  push_cast
  rw [show (-1 : ZMod 2) = 1 by decide, one_pow, one_smul]

private theorem faces_mod_two (X : SSet.{0}) (n : ℕ) :
    (X.chainComplex coeff).d (n + 1) n =
      ∑ k : Fin (n + 2), (sigmaConst.obj coeff).map (X.map (SimplexCategory.δ k).op) := by
  change ((alternatingFaceMapComplex Coeff).obj (X ⋙ sigmaConst.obj coeff)).d (n + 1) n = _
  rw [alternatingFaceMapComplex_obj_d]
  simp only [AlternatingFaceMapComplex.objD, SimplicialObject.δ, CategoryTheory.Functor.comp_map,
    int_neg_one_zsmul]

private theorem cast_comp_component {K L : ChainComplex Coeff ℕ}
    (F : K ⟶ L) {i j : ℕ} (h : i = j) (u : coeff ⟶ K.X i) :
    (h ▸ (u ≫ F.f i) : coeff ⟶ L.X j) = u ≫ eqToHom (congrArg K.X h) ≫ F.f j := by
  subst j
  simp

theorem shuffle_product_boundary {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (p q : ℕ)
    (u : SimpChain X (p + 1)) (v : SimpChain Y (q + 1)) :
    shuffleProduct F (p + 1) (q + 1) u v ≫
      (Z.chainComplex coeff).d (p + 1 + (q + 1)) (p + 1 + q) =
    (Nat.succ_add p q).symm ▸
      shuffleProduct F p (q + 1) (u ≫ (X.chainComplex coeff).d (p + 1) p) v +
    shuffleProduct F (p + 1) q u (v ≫ (Y.chainComplex coeff).d (q + 1) q) := by
  let W := inputBisim X Y
  let D : (alternatingFaceMapComplex Coeff).obj (diag.obj W) ⟶
      (alternatingFaceMapComplex Coeff).obj (Z ⋙ sigmaConst.obj coeff) :=
    (alternatingFaceMapComplex Coeff).map (diagonalTo F)
  let a : coeff ⟶ (W.obj (Opposite.op ⦋p + 1⦌)).obj (Opposite.op ⦋q + 1⦌) := coproductPair u v
  let j := p + 1 + q
  let i := p + 1 + (q + 1)
  have hi : (ComplexShape.down ℕ).Rel i j := by rfl
  change (a ≫ ezComponent W (p + 1) (q + 1) ≫ D.f i) ≫
      ((alternatingFaceMapComplex Coeff).obj (Z ⋙ sigmaConst.obj coeff)).d i j = _
  rw [Category.assoc, Category.assoc, D.comm i j, ← Category.assoc]
  have h := ezComponent_boundary W (p + 1) (q + 1) j hi
  simp only [eqToHom_refl, Category.id_comp] at h
  calc
    _ = a ≫ (W.ezComponent (p + 1) (q + 1) ≫
        ((alternatingFaceMapComplex Coeff).obj (diag.obj W)).d (p + 1 + (q + 1)) j) ≫ D.f j := by
      simp only [Category.assoc, i]
    _ = _ := by
      rw [h]
      simp only [Preadditive.comp_add, Preadditive.comp_sum, Preadditive.add_comp,
        Preadditive.sum_comp, int_neg_one_zsmul]
      rw [faces_mod_two X p, faces_mod_two Y q, Preadditive.comp_sum, Preadditive.comp_sum]
      change _ =
        ((show p + (q + 1) = j from (Nat.succ_add p q).symm) ▸
          ((pairLeftHom v) (∑ k, u ≫ (sigmaConst.obj coeff).map (X.map (SimplexCategory.δ k).op)) ≫
            ezComponent W p (q + 1) ≫ D.f (p + (q + 1))) : SimpChain Z j) +
        ((pairRightHom u) (∑ k, v ≫ (sigmaConst.obj coeff).map (Y.map (SimplexCategory.δ k).op)) ≫
          ezComponent W (p + 1) q ≫ D.f j : SimpChain Z j)
      rw [map_sum, map_sum]
      simp only [Preadditive.sum_comp, Category.comp_id]
      congr 1
      · rw [← Preadditive.sum_comp, ← Category.assoc, cast_comp_component D]
        simp only [Preadditive.sum_comp]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Category.assoc]
        dsimp only [a, W, pairLeftHom, AddMonoidHom.coe_mk]
        rw [vertical_coproduct_assoc p (q + 1) u v k]
        rfl
      · apply Finset.sum_congr rfl
        intro k _
        simp only [Category.assoc]
        dsimp only [a, W, pairRightHom, AddMonoidHom.coe_mk]
        rw [horizontal_coproduct_assoc (p + 1) q u v k]
        rfl

theorem shuffle_product_boundary_left {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (p : ℕ)
    (u : SimpChain X (p + 1)) (v : SimpChain Y 0) :
    shuffleProduct F (p + 1) 0 u v ≫ (Z.chainComplex coeff).d (p + 1) p =
      shuffleProduct F p 0 (u ≫ (X.chainComplex coeff).d (p + 1) p) v := by
  let W := inputBisim X Y
  let D : (alternatingFaceMapComplex Coeff).obj (diag.obj W) ⟶
      (alternatingFaceMapComplex Coeff).obj (Z ⋙ sigmaConst.obj coeff) :=
    (alternatingFaceMapComplex Coeff).map (diagonalTo F)
  let a : coeff ⟶ (W.obj (Opposite.op ⦋p + 1⦌)).obj (Opposite.op ⦋0⦌) := coproductPair u v
  have hi : (ComplexShape.down ℕ).Rel (p + 1 + 0) p := by rfl
  change (a ≫ ezComponent W (p + 1) 0 ≫ D.f (p + 1)) ≫
    ((alternatingFaceMapComplex Coeff).obj (Z ⋙ sigmaConst.obj coeff)).d (p + 1) p = _
  rw [Category.assoc, Category.assoc, D.comm (p + 1) p]
  have h := ezComponent_boundary W (p + 1) 0 p hi
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, add_zero] at h
  rw [← Category.assoc (ezComponent W (p + 1) 0), h]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, int_neg_one_zsmul]
  rw [faces_mod_two X p, Preadditive.comp_sum]
  change _ = (pairLeftHom v) (∑ k, u ≫ (sigmaConst.obj coeff).map (X.map (SimplexCategory.δ k).op)) ≫
    ezComponent W p 0 ≫ D.f p
  rw [map_sum]
  simp only [Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Category.assoc]
  dsimp only [a, W, pairLeftHom, AddMonoidHom.coe_mk]
  rw [vertical_coproduct_assoc p 0 u v k]
  rfl

theorem shuffle_product_boundary_right {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (q : ℕ)
    (u : SimpChain X 0) (v : SimpChain Y (q + 1)) :
    shuffleProduct F 0 (q + 1) u v ≫ (Z.chainComplex coeff).d (0 + (q + 1)) (0 + q) =
      shuffleProduct F 0 q u (v ≫ (Y.chainComplex coeff).d (q + 1) q) := by
  let W := inputBisim X Y
  let D : (alternatingFaceMapComplex Coeff).obj (diag.obj W) ⟶
      (alternatingFaceMapComplex Coeff).obj (Z ⋙ sigmaConst.obj coeff) :=
    (alternatingFaceMapComplex Coeff).map (diagonalTo F)
  let a : coeff ⟶ (W.obj (Opposite.op ⦋0⦌)).obj (Opposite.op ⦋q + 1⦌) := coproductPair u v
  have hi : (ComplexShape.down ℕ).Rel (0 + (q + 1)) (0 + q) := by rfl
  have h := ezComponent_boundary W 0 (q + 1) (0 + q) hi
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, zero_add, pow_zero, one_zsmul] at h
  have hb : (a ≫ ezComponent W 0 (q + 1) ≫ D.f (0 + (q + 1))) ≫
      ((alternatingFaceMapComplex Coeff).obj (Z ⋙ sigmaConst.obj coeff)).d (0 + (q + 1)) (0 + q) =
      shuffleProduct F 0 q u (v ≫ (Y.chainComplex coeff).d (q + 1) q) := by
    rw [Category.assoc, Category.assoc, D.comm (0 + (q + 1)) (0 + q)]
    rw [← Category.assoc (ezComponent W 0 (q + 1)), h]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, int_neg_one_zsmul]
    rw [faces_mod_two Y q, Preadditive.comp_sum]
    change _ = (pairRightHom u) (∑ k, v ≫ (sigmaConst.obj coeff).map (Y.map (SimplexCategory.δ k).op)) ≫
      ezComponent W 0 q ≫ D.f (0 + q)
    rw [map_sum]
    simp only [Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Category.assoc]
    dsimp only [a, W, pairRightHom, AddMonoidHom.coe_mk]
    rw [horizontal_coproduct_assoc 0 q u v k]
    rfl
  exact hb

private theorem shuffle_as_sum {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (p q : ℕ)
    (u : SimpChain X p) (v : SimpChain Y q) :
    shuffleProduct F p q u v =
      ∑ μ : Shuffle p q, coproductPair u v ≫ componentMap (fun (t : X _⦋p⦌ × Y _⦋q⦌) =>
        F.app (Opposite.op ⦋p + q⦌)
          (X.map (shuffleFstHom μ).op t.1, Y.map (shuffleSndHom μ).op t.2)) := by
  dsimp only [shuffleProduct, ezComponent, diagonalTo]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro μ _
  simp only [Shuffle.sign, int_neg_one_zsmul, Category.assoc]
  change coproductPair u v ≫ componentMap _ ≫ componentMap _ ≫ componentMap _ = _
  rw [componentMap_comp, componentMap_comp]
  rfl

theorem shuffle_product_add_left {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (p q : ℕ)
    (u u' : SimpChain X p) (v : SimpChain Y q) :
    shuffleProduct F p q (u + u') v = shuffleProduct F p q u v + shuffleProduct F p q u' v := by
  dsimp only [shuffleProduct]
  rw [coproductPair_add_left u u' v, Preadditive.add_comp]

theorem shuffle_product_add_right {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (p q : ℕ)
    (u : SimpChain X p) (v v' : SimpChain Y q) :
    shuffleProduct F p q u (v + v') = shuffleProduct F p q u v + shuffleProduct F p q u v' := by
  dsimp only [shuffleProduct]
  rw [coproductPair_add_right u v v', Preadditive.add_comp]

private theorem degree_map {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) :
    (SSet.chainComplexMap f coeff).f n = componentMap (f.app (Opposite.op ⦋n⦌)) := by
  apply Sigma.hom_ext
  intro x
  change X.ιChainComplex x ≫ (SSet.chainComplexMap f coeff).f n =
    generator x ≫ componentMap (f.app (Opposite.op ⦋n⦌))
  rw [SSet.ι_chainComplexMap_f, generator_componentMap]
  rfl

theorem shuffle_product_natural {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z)
    (f : X ⟶ X) (g : Y ⟶ Y) (a : Z ⟶ Z)
    (hF : (f ⊗ₘ g) ≫ F = F ≫ a) (p q : ℕ)
    (u : SimpChain X p) (v : SimpChain Y q) :
    shuffleProduct F p q (u ≫ (SSet.chainComplexMap f coeff).f p)
      (v ≫ (SSet.chainComplexMap g coeff).f q) =
      shuffleProduct F p q u v ≫ (SSet.chainComplexMap a coeff).f (p + q) := by
  rw [degree_map, degree_map, degree_map, shuffle_as_sum, shuffle_as_sum, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro μ _
  rw [← coproductPair_map (f.app _) (g.app _) u v, Category.assoc, Category.assoc,
    componentMap_comp, componentMap_comp]
  congr 2
  funext t
  dsimp only [Function.comp_apply]
  have hf := NatTrans.naturality_apply f (shuffleFstHom μ).op t.1
  have hg := NatTrans.naturality_apply g (shuffleSndHom μ).op t.2
  rw [← hf, ← hg]
  have hh := congrArg (fun h : X ⊗ Y ⟶ Z => h.app (Opposite.op ⦋p + q⦌)
    (X.map (shuffleFstHom μ).op t.1, Y.map (shuffleSndHom μ).op t.2)) hF
  exact hh

theorem shuffle_product_vertex {X Y Z : SSet.{0}} (F : X ⊗ Y ⟶ Z) (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    shuffleProduct F 0 0 (X.ιChainComplex x) (Y.ιChainComplex y) =
      Z.ιChainComplex (F.app (Opposite.op ⦋0⦌) (x, y)) := by
  rw [shuffle_as_sum, Fintype.sum_unique]
  change coproductPair (generator x) (generator y) ≫ componentMap _ = _
  rw [generator_coproductPair, generator_componentMap]
  have hf : shuffleFstHom (default : Shuffle 0 0) = 𝟙 _ := Subsingleton.elim _ _
  have hg : shuffleSndHom (default : Shuffle 0 0) = 𝟙 _ := Subsingleton.elim _ _
  rw [hf, hg]
  change generator (F.app (Opposite.op ⦋0⦌)
      (X.map (𝟙 _) x, Y.map (𝟙 _) y)) = _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

end D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
