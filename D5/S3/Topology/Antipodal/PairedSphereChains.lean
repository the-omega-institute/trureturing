/- GID: D5/S3/Topology/Antipodal/PairedSphereChains
   generality: G
   mirror-B: D5/B/S3/Topology/Antipodal/PairedSphereChains
   mirror-E: none(waiver:non-computational-content)
   anchors: []
   utility: none
   digest: Antipodally paired singular cycles give a sphere suspension step and an obstruction to even nonzero tangent fields. -/

import D5.S3.Topology.TauCeti.AlgebraicTopology.Singular.Sphere
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Metric Module
open scoped Simplicial

/-!
A mod-two chain and its antipodal image cancel under an even map.
The same filled equator gives a nonzero top class and its exact lower boundary.
-/

namespace PairedSphereChains

section

abbrev Coeff := ModuleCat (ZMod 2)

abbrev coeff : Coeff := ModuleCat.of (ZMod 2) (ZMod 2)

noncomputable abbrev chains := (singularChainComplexFunctor Coeff).obj coeff

theorem double_zero {A B : Coeff} (x : A ⟶ B) : x + x = 0 := by
  calc
    x + x = ((1 : ZMod 2) + 1) • x := by rw [add_smul, one_smul]
    _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

private theorem even_map_kills_paired_chain {X Y : TopCat.{0}} (a : X ⟶ X) (f : X ⟶ Y)
    (hf : a ≫ f = f) (n : ℕ) (c : coeff ⟶ (chains.obj X).X n) :
    (c + c ≫ (chains.map a).f n) ≫ (chains.map f).f n = 0 := by
  have hmap : (chains.map a).f n ≫ (chains.map f).f n = (chains.map f).f n := by
    rw [← HomologicalComplex.comp_f, ← Functor.map_comp, hf]
  rw [Preadditive.add_comp, Category.assoc, hmap, double_zero]

private theorem not_homotopic_id_of_paired_cycle {X : TopCat.{0}} (a f : X ⟶ X)
    (hf : a ≫ f = f) (n m : ℕ) (hn : (ComplexShape.down ℕ).next n = m)
    (c : coeff ⟶ (chains.obj X).X n)
    (hc : (c + c ≫ (chains.map a).f n) ≫ (chains.obj X).d n m = 0)
    (hne : (chains.obj X).liftCycles (c + c ≫ (chains.map a).f n) m hn hc ≫
      (chains.obj X).homologyπ n ≠ 0) :
    IsEmpty (TopCat.Homotopy f (𝟙 X)) := by
  let p := c + c ≫ (chains.map a).f n
  let z := (chains.obj X).liftCycles p m hn hc
  refine ⟨fun h => hne ?_⟩
  have hφ : homologyMap (chains.map f) n = 𝟙 _ := by
    have heq := h.congr_homologyMap_singularChainComplexFunctor coeff n
    change homologyMap (chains.map f) n = homologyMap (chains.map (𝟙 X)) n at heq
    rw [CategoryTheory.Functor.map_id, homologyMap_id] at heq
    exact heq
  have hz : z ≫ cyclesMap (chains.map f) n = 0 := by
    rw [← cancel_mono ((chains.obj X).iCycles n)]
    simp only [Category.assoc, cyclesMap_i, liftCycles_i_assoc, Limits.zero_comp, z, p]
    exact even_map_kills_paired_chain a f hf n c
  change z ≫ (chains.obj X).homologyπ n = 0
  calc
    _ = z ≫ (chains.obj X).homologyπ n ≫ homologyMap (chains.map f) n := by
      rw [hφ, Category.comp_id]
    _ = 0 := by rw [homologyπ_naturality, ← Category.assoc, hz, Limits.zero_comp]

private noncomputable abbrev simpChains (X : SSet.{0}) := X.chainComplex coeff

private theorem neg_eq_self_mod_two {A B : Coeff} (x : A ⟶ B) : -x = x := by
  have h : (-1 : ZMod 2) = 1 := by decide
  rw [← neg_one_smul (ZMod 2) x, h, one_smul]

/-- The singular Mayer–Vietoris boundary of a cycle obtained by two fillings
is the common boundary, with coefficients in characteristic two. -/
private theorem mayerVietorisδ_of_paired_fillings
    {T U V W : SSet.{0}} {t : T ⟶ U} {l : T ⟶ V} {r : U ⟶ W} {b : V ⟶ W}
    (sq : IsPushout t l r b) [Mono t]
    (n m k : ℕ) (hm : m + 1 = n) (hk : (ComplexShape.down ℕ).next m = k)
    (z : coeff ⟶ (simpChains T).X m) (u : coeff ⟶ (simpChains U).X n)
    (v : coeff ⟶ (simpChains V).X n)
    (hz : z ≫ (simpChains T).d m k = 0)
    (hu : u ≫ (simpChains U).d n m = z ≫ (SSet.chainComplexMap t coeff).f m)
    (hv : v ≫ (simpChains V).d n m = z ≫ (SSet.chainComplexMap l coeff).f m)
    (c : coeff ⟶ (simpChains W).X n)
    (hc : c = u ≫ (SSet.chainComplexMap r coeff).f n +
      v ≫ (SSet.chainComplexMap b coeff).f n)
    (hcycle : c ≫ (simpChains W).d n m = 0) :
    (simpChains W).liftCycles c m (ComplexShape.next_eq' _ hm) hcycle ≫
      (simpChains W).homologyπ n ≫ SSet.mayerVietorisδ coeff sq n m hm =
    (simpChains T).liftCycles z k hk hz ≫ (simpChains T).homologyπ m := by
  let S := (sq.map ((SSet.chainComplexFunctor Coeff).obj coeff)).shortComplex
  let w : coeff ⟶ (simpChains U ⊞ simpChains V).X n :=
    u ≫ (biprod.inl : simpChains U ⟶ simpChains U ⊞ simpChains V).f n +
      v ≫ (biprod.inr : simpChains V ⟶ simpChains U ⊞ simpChains V).f n
  have hg : w ≫ S.g.f n = c := by
    change w ≫ (biprod.desc (SSet.chainComplexMap r coeff) (SSet.chainComplexMap b coeff)).f n = c
    rw [hc]
    dsimp only [w]
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, biprod_inl_desc_f, biprod_inr_desc_f]
  have hf : z ≫ S.f.f m = w ≫ S.X₂.d n m := by
    change z ≫ (biprod.lift (SSet.chainComplexMap t coeff) (-SSet.chainComplexMap l coeff)).f m =
      w ≫ (simpChains U ⊞ simpChains V).d n m
    apply HomologicalComplex.biprodX_ext_to
    · rw [Category.assoc, Category.assoc,
        ← (biprod.fst : simpChains U ⊞ simpChains V ⟶ simpChains U).comm,
        ← Category.assoc]
      dsimp only [w]
      simp only [biprod_lift_fst_f, Preadditive.add_comp, Category.assoc,
        biprod_inl_fst_f_assoc, biprod_inr_fst_f_assoc, zero_comp, comp_zero, add_zero, hu]
    · rw [Category.assoc, Category.assoc,
        ← (biprod.snd : simpChains U ⊞ simpChains V ⟶ simpChains V).comm,
        ← Category.assoc]
      dsimp only [w]
      simp only [biprod_lift_snd_f, neg_f_apply, neg_eq_self_mod_two, Preadditive.add_comp,
        Category.assoc, biprod_inl_snd_f_assoc, biprod_inr_snd_f_assoc, zero_comp, comp_zero,
        zero_add, hv]
  exact (SSet.shortExact_mayerVietorisShortComplex coeff sq).δ_eq n m hm c hcycle w hg z hf k hk

/-- A cycle of positive degree fills in any contractible space. -/
private theorem exists_filling_in_contractible {U : TopCat.{0}} [ContractibleSpace U]
    (n : ℕ) {k : ℕ} (hk : (ComplexShape.down ℕ).next (n + 1) = k)
    (z : coeff ⟶ (chains.obj U).X (n + 1)) (hz : z ≫ (chains.obj U).d (n + 1) k = 0) :
    ∃ c : coeff ⟶ (chains.obj U).X (n + 2), c ≫ (chains.obj U).d (n + 2) (n + 1) = z := by
  have hzero : IsZero ((chains.obj U).homology (n + 1)) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace coeff U (Nat.succ_ne_zero n)
  have hp : (ComplexShape.down ℕ).prev (n + 1) = n + 2 :=
    ComplexShape.prev_eq' _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl)
  have hs : ((chains.obj U).sc' (n + 2) (n + 1) k).Exact :=
    ((chains.obj U).exactAt_iff' (n + 2) (n + 1) k hp hk).mp (((chains.obj U).exactAt_iff_isZero_homology (n + 1)).mpr hzero)
  have : Projective coeff := inferInstanceAs (Projective (ModuleCat.of (ZMod 2) (ZMod 2)))
  exact ⟨hs.liftFromProjective z hz, hs.liftFromProjective_comp z hz⟩

/-- An augmented zero-cycle fills in any contractible space. -/
private theorem exists_zero_filling_in_contractible {U : TopCat.{0}} [ContractibleSpace U]
    (z : coeff ⟶ (chains.obj U).X 0)
    (hz : z ≫ (chains.obj U).d 0 ((ComplexShape.down ℕ).next 0) = 0)
    (hAug : (chains.obj U).liftCycles z _ rfl hz ≫
      (chains.obj U).homologyπ 0 ≫ U.singularHomology₀ε coeff = 0) :
    ∃ c : coeff ⟶ (chains.obj U).X 1, c ≫ (chains.obj U).d 1 0 = z := by
  let K := chains.obj U
  let zz := K.liftCycles z _ rfl hz
  let S := ShortComplex.mk (K.toCycles 1 0) (K.homologyπ 0) (K.toCycles_comp_homologyπ 1 0)
  have hprev : (ComplexShape.down ℕ).prev 0 = 1 :=
    ComplexShape.prev_eq' _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
  have hs : S.Exact := S.exact_of_g_is_cokernel (K.homologyIsCokernel 1 0 hprev)
  have hzero : zz ≫ S.g = 0 := by
    change zz ≫ K.homologyπ 0 = 0
    let e : K.homology 0 ⟶ coeff := U.singularHomology₀ε coeff
    have : Mono e := inferInstanceAs (Mono (U.singularHomology₀ε coeff))
    rw [← cancel_mono e, Category.assoc, zero_comp]
    exact hAug
  have : Projective coeff := inferInstanceAs (Projective (ModuleCat.of (ZMod 2) (ZMod 2)))
  refine ⟨hs.liftFromProjective zz hzero, ?_⟩
  have hh := hs.liftFromProjective_comp zz hzero
  change hs.liftFromProjective zz hzero ≫ K.toCycles 1 0 = zz at hh
  simpa only [Category.assoc, toCycles_i, liftCycles_i, zz] using
    congrArg (fun f => f ≫ K.iCycles 0) hh

abbrev Chain (X : TopCat.{0}) (n : ℕ) := coeff ⟶ (chains.obj X).X n

noncomputable abbrev prev (n : ℕ) := (ComplexShape.down ℕ).next n

noncomputable abbrev push {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} (z : Chain X n) :
    Chain Y n := z ≫ (chains.map f).f n

noncomputable abbrev boundary {X : TopCat.{0}} {n : ℕ} (z : Chain X n) : Chain X (prev n) :=
  z ≫ (chains.obj X).d n (prev n)

noncomputable abbrev cycleClass {X : TopCat.{0}} {n : ℕ} (z : Chain X n)
    (hz : boundary z = 0) : coeff ⟶ (chains.obj X).homology n :=
  (chains.obj X).liftCycles z _ rfl hz ≫ (chains.obj X).homologyπ n

noncomputable abbrev pair {X : TopCat.{0}} (a : X ⟶ X) {n : ℕ} (z : Chain X n) :=
  z + push a z

private def HasPairedClass {X : TopCat.{0}} (a : X ⟶ X) (n : ℕ) : Prop :=
  ∃ z : Chain X n, ∃ hz : boundary (pair a z) = 0, cycleClass (pair a z) hz ≠ 0

private theorem push_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {n : ℕ} (z : Chain X n) : push g (push f z) = push (f ≫ g) z := by
  simp only [push, CategoryTheory.Functor.map_comp, HomologicalComplex.comp_f, Category.assoc]

theorem push_id {X : TopCat.{0}} {n : ℕ} (z : Chain X n) : push (𝟙 X) z = z := by
  simp only [push, CategoryTheory.Functor.map_id, HomologicalComplex.id_f, Category.comp_id]

theorem push_bound {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} (z : Chain X n) :
    boundary (push f z) = push f (boundary z) := by
  simp only [boundary, push, Category.assoc, HomologicalComplex.Hom.comm]

theorem push_class {X Y : TopCat.{0}} {n : ℕ} (f : X ⟶ Y)
    (z : Chain X n) (hz : boundary z = 0) :
    cycleClass (push f z) (by rw [push_bound, hz]; exact zero_comp) =
      cycleClass z hz ≫ homologyMap (chains.map f) n := by
  simp only [cycleClass, Category.assoc, homologyπ_naturality, liftCycles_comp_cyclesMap_assoc, push]

theorem boundary_add {X : TopCat.{0}} {n : ℕ} (x y : Chain X n) :
    boundary (x + y) = boundary x + boundary y :=
  Preadditive.add_comp _ _ _ _ _ _

theorem push_add {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} (x y : Chain X n) :
    push f (x + y) = push f x + push f y :=
  Preadditive.add_comp _ _ _ _ _ _

theorem class_add {X : TopCat.{0}} {n : ℕ} (x y : Chain X n)
    (hx : boundary x = 0) (hy : boundary y = 0) :
    cycleClass (x + y) (by rw [boundary_add, hx, hy, add_zero]) =
      cycleClass x hx + cycleClass y hy := by
  have hxy : boundary (x + y) = 0 := by rw [boundary_add, hx, hy, add_zero]
  have hl : (chains.obj X).liftCycles (x + y) _ rfl hxy =
    (chains.obj X).liftCycles x _ rfl hx + (chains.obj X).liftCycles y _ rfl hy := by
    rw [← cancel_mono ((chains.obj X).iCycles n), Preadditive.add_comp]
    simp only [liftCycles_i]
  simp only [cycleClass, hl, Preadditive.add_comp]

theorem pair_fixed {X : TopCat.{0}} (a : X ⟶ X) (ha : a ≫ a = 𝟙 X)
    {n : ℕ} (z : Chain X n) : push a (pair a z) = pair a z := by
  rw [pair, push_add, push_comp, ha, push_id, add_comm]

theorem pair_map {X Y : TopCat.{0}} (a : X ⟶ X) (b : Y ⟶ Y) (f : X ⟶ Y)
    (h : a ≫ f = f ≫ b) {n : ℕ} (z : Chain X n) :
    push f (pair a z) = pair b (push f z) := by
  rw [pair, pair, push_add, push_comp, push_comp, h]

end

end PairedSphereChains

namespace PairedSphereChains

section
set_option backward.isDefEq.respectTransparency false

noncomputable abbrev pointChain {X : TopCat.{0}} (x : X) :
    coeff ⟶ (chains.obj X).X 0 :=
  (TopCat.toSSet.obj X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x)

private theorem zero_degree_boundary {X : TopCat.{0}} (z : coeff ⟶ (chains.obj X).X 0) :
    z ≫ (chains.obj X).d 0 0 = 0 := by simp

theorem pointChain_push {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X) :
    push f (pointChain x) = pointChain (f x) := by
  change _ ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) coeff).f 0 = _
  rw [pointChain, SSet.ι_chainComplexMap_f, TauCeti.TopCat.toSSet_map_app_toSSetObj₀Equiv_symm]

private theorem point_pair_class {X : TopCat.{0}} (x y : X) :
    let z := pointChain x + pointChain y
    (chains.obj X).liftCycles z 0 (by simp) (zero_degree_boundary z) ≫
      (chains.obj X).homologyπ 0 =
        TauCeti.singularHomology₀Section coeff x + TauCeti.singularHomology₀Section coeff y := by
  dsimp
  have hl : (chains.obj X).liftCycles (pointChain x + pointChain y) 0 (by simp)
      (zero_degree_boundary _) =
    (chains.obj X).liftCycles (pointChain x) 0 (by simp) (zero_degree_boundary _) +
      (chains.obj X).liftCycles (pointChain y) 0 (by simp) (zero_degree_boundary _) := by
    rw [← cancel_mono ((chains.obj X).iCycles 0), Preadditive.add_comp]
    simp only [liftCycles_i]
  rw [hl, Preadditive.add_comp]
  rfl

/-- The pair of a point and its image under the antipodal map is an
augmented cycle. It has nonzero class if those points are in distinct components. -/
theorem point_pair_nonzero {X : TopCat.{0}} (a : X ⟶ X) (x : X)
    (hxy : ZerothHomotopy.mk (a x) ≠ ZerothHomotopy.mk x) :
    let z := pointChain x + pointChain x ≫ (chains.map a).f 0
    (chains.obj X).liftCycles z 0 (by simp) (zero_degree_boundary z) ≫
      (chains.obj X).homologyπ 0 ≠ 0 := by
  dsimp only
  change ((chains.obj X).liftCycles (pointChain x + push a (pointChain x)) 0
    (by simp) (zero_degree_boundary _) ≫ (chains.obj X).homologyπ 0) ≠ 0
  simp only [pointChain_push, point_pair_class]
  intro heq
  classical
  let probe : (∐ (fun _ : ZerothHomotopy X => coeff)) ⟶ coeff :=
    Sigma.desc (fun q => if q = ZerothHomotopy.mk x then 𝟙 coeff else 0)
  have hprobe := congrArg (fun g => g ≫ (X.singularHomology₀Iso coeff).hom ≫ probe) heq
  have hId : 𝟙 coeff ≠ 0 := by
    intro h
    have hh := congrArg (fun f : coeff ⟶ coeff => f (1 : ZMod 2)) h
    exact one_ne_zero hh
  apply hId
  simpa only [Preadditive.add_comp, zero_comp, TauCeti.singularHomology₀Section_singularHomology₀Iso_hom_assoc,
    probe, Sigma.ι_comp_desc, ite_true, ite_eq_right hxy, add_zero] using hprobe

theorem point_pair_augmentation_zero {X : TopCat.{0}} (x y : X) :
    let z := pointChain x + pointChain y
    (chains.obj X).liftCycles z 0 (by simp) (zero_degree_boundary z) ≫
      (chains.obj X).homologyπ 0 ≫ X.singularHomology₀ε coeff = 0 := by
  dsimp
  rw [← Category.assoc, point_pair_class, Preadditive.add_comp,
    TauCeti.singularHomology₀Section_singularHomology₀ε,
    TauCeti.singularHomology₀Section_singularHomology₀ε, double_zero]

end

end PairedSphereChains

namespace PairedSphereChains

section
open TopCat

private noncomputable abbrev SC (W : SSet.{0}) := W.chainComplex coeff
private noncomputable abbrev small {X : TopCat.{0}} (U V : Set X) :=
  X.smallSingularSubcomplex ![U, V]

private noncomputable abbrev intoU {X : TopCat.{0}} (U V : Set X) :
    toSSet.obj (TopCat.of ↥(U ∩ V)) ⟶ toSSet.obj (TopCat.of ↥U) :=
  toSSet.map (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left))

private noncomputable abbrev intoV {X : TopCat.{0}} (U V : Set X) :
    toSSet.obj (TopCat.of ↥(U ∩ V)) ⟶ toSSet.obj (TopCat.of ↥V) :=
  toSSet.map (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right))

private noncomputable abbrev fromU {X : TopCat.{0}} (U V : Set X) :=
  toSmallSingularSubcomplex ![U, V] (Matrix.cons_val_zero U ![V]).superset

private noncomputable abbrev fromV {X : TopCat.{0}} (U V : Set X) :=
  toSmallSingularSubcomplex ![U, V]
    ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset

/-- The sum of two filling chains gives a nonzero absolute homology class
whenever its common boundary has nonzero class on the open intersection. -/
private theorem nonzero_class_of_open_cover_fillings {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (m k : ℕ) (hk : (ComplexShape.down ℕ).next m = k)
    (z : coeff ⟶ (SC (toSSet.obj (TopCat.of ↥(U ∩ V)))).X m)
    (u : coeff ⟶ (SC (toSSet.obj (TopCat.of ↥U))).X (m + 1))
    (v : coeff ⟶ (SC (toSSet.obj (TopCat.of ↥V))).X (m + 1))
    (hz : z ≫ (SC (toSSet.obj (TopCat.of ↥(U ∩ V)))).d m k = 0)
    (hu : u ≫ (SC (toSSet.obj (TopCat.of ↥U))).d (m + 1) m =
      z ≫ (SSet.chainComplexMap (intoU U V) coeff).f m)
    (hv : v ≫ (SC (toSSet.obj (TopCat.of ↥V))).d (m + 1) m =
      z ≫ (SSet.chainComplexMap (intoV U V) coeff).f m)
    (c : coeff ⟶ (SC (small U V).toSSet).X (m + 1))
    (hc : c = u ≫ (SSet.chainComplexMap (fromU U V) coeff).f (m + 1) +
      v ≫ (SSet.chainComplexMap (fromV U V) coeff).f (m + 1))
    (hcycle : c ≫ (SC (small U V).toSSet).d (m + 1) m = 0)
    (hne : (SC (toSSet.obj (TopCat.of ↥(U ∩ V)))).liftCycles z k hk hz ≫
      (SC (toSSet.obj (TopCat.of ↥(U ∩ V)))).homologyπ m ≠ 0) :
    (SC (small U V).toSSet).liftCycles c m (ComplexShape.next_eq' _
      (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl)) hcycle ≫
      (SC (small U V).toSSet).homologyπ (m + 1) ≫
      SSet.homologyMap (small U V).ι coeff (m + 1) ≠ 0 := by
  intro h
  apply hne
  have hδ := mayerVietorisδ_of_paired_fillings
    (isPushout_toSSet_inter_smallSingularSubcomplex U V)
    (m + 1) m k rfl hk z u v hz hu hv c hc hcycle
  rw [← hδ, ← homologyMap_ι_comp_mayerVietorisδ coeff hU hV hUV (m + 1) m rfl]
  have hcomp := congrArg
    (fun q => q ≫ mayerVietorisδ coeff hU hV hUV (m + 1) m rfl) h
  simpa only [Category.assoc, zero_comp] using hcomp

private theorem simplicial_map_comp {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SSet.chainComplexMap (f ≫ g) coeff = SSet.chainComplexMap f coeff ≫ SSet.chainComplexMap g coeff :=
  ((SSet.chainComplexFunctor Coeff).obj coeff).map_comp f g

set_option backward.isDefEq.respectTransparency false in
/-- The two fillings give a cycle in the full space with the same nonzero class. -/
private theorem ambient_cycleClass_of_open_cover_fillings {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (m : ℕ) (z : Chain (TopCat.of ↥(U ∩ V)) m)
    (u : Chain (TopCat.of ↥U) (m + 1)) (v : Chain (TopCat.of ↥V) (m + 1))
    (hz : boundary z = 0)
    (hu : u ≫ (chains.obj (TopCat.of ↥U)).d (m + 1) m =
      z ≫ (SSet.chainComplexMap (intoU U V) coeff).f m)
    (hv : v ≫ (chains.obj (TopCat.of ↥V)).d (m + 1) m =
      z ≫ (SSet.chainComplexMap (intoV U V) coeff).f m)
    (hne : cycleClass z hz ≠ 0) :
    let jU := TopCat.ofHom (ContinuousMap.subtypeVal U)
    let jV := TopCat.ofHom (ContinuousMap.subtypeVal V)
    let za := push jU u + push jV v
    ∃ hza : boundary za = 0, cycleClass za hza ≠ 0 := by
  dsimp only
  let c : coeff ⟶ (SC (small U V).toSSet).X (m + 1) :=
    u ≫ (SSet.chainComplexMap (fromU U V) coeff).f (m + 1) +
    v ≫ (SSet.chainComplexMap (fromV U V) coeff).f (m + 1)
  change u ≫ ((toSSet.obj (TopCat.of ↥U)).chainComplex coeff).d (m + 1) m =
    z ≫ (SSet.chainComplexMap (intoU U V) coeff).f m at hu
  change v ≫ ((toSSet.obj (TopCat.of ↥V)).chainComplex coeff).d (m + 1) m =
    z ≫ (SSet.chainComplexMap (intoV U V) coeff).f m at hv
  have hs : c ≫ (SC (small U V).toSSet).d (m + 1) m = 0 := by
    dsimp only [c]
    rw [Preadditive.add_comp, Category.assoc, Category.assoc,
      HomologicalComplex.Hom.comm, HomologicalComplex.Hom.comm,
      ← Category.assoc, ← Category.assoc, hu, hv, Category.assoc, Category.assoc,
      ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
      ← simplicial_map_comp, ← simplicial_map_comp,
      (isPushout_toSSet_inter_smallSingularSubcomplex U V).w]
    generalize (z ≫ (SSet.chainComplexMap (intoV U V ≫ fromV U V) coeff).f m) = q
    calc
      q + q = ((1 : ZMod 2) + 1) • q := by rw [add_smul, one_smul]
      _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  let i := SSet.chainComplexMap (small U V).ι coeff
  have hi : c ≫ i.f (m + 1) =
      push (TopCat.ofHom (ContinuousMap.subtypeVal U)) u +
        push (TopCat.ofHom (ContinuousMap.subtypeVal V)) v := by
    dsimp only [c, i, push]
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, ← HomologicalComplex.comp_f,
      ← HomologicalComplex.comp_f, ← simplicial_map_comp, ← simplicial_map_comp,
      toSmallSingularSubcomplex_ι, toSmallSingularSubcomplex_ι]
    rfl
  have ha : boundary (c ≫ i.f (m + 1)) = 0 := by
    change (c ≫ i.f (m + 1)) ≫ ((toSSet.obj X).chainComplex coeff).d
      (m + 1) ((ComplexShape.down ℕ).next (m + 1)) = 0
    rw [ChainComplex.next_nat_succ, Category.assoc, HomologicalComplex.Hom.comm,
      ← Category.assoc, hs, zero_comp]
  have hn := nonzero_class_of_open_cover_fillings hU hV hUV m (prev m) rfl
    z u v hz hu hv c rfl hs hne
  have hclass : cycleClass (c ≫ i.f (m + 1)) ha =
      (SC (small U V).toSSet).liftCycles c m (ChainComplex.next_nat_succ m) hs ≫
        (SC (small U V).toSSet).homologyπ (m + 1) ≫
        SSet.homologyMap (small U V).ι coeff (m + 1) := by
    let L := (toSSet.obj X).chainComplex coeff
    change L.liftCycles (c ≫ i.f (m + 1)) _ rfl ha ≫ L.homologyπ (m + 1) =
      _ ≫ _ ≫ homologyMap i (m + 1)
    rw [homologyπ_naturality, ← Category.assoc]
    congr 1
    rw [← cancel_mono (L.iCycles (m + 1)), liftCycles_i, Category.assoc]
    dsimp only [L]
    rw [cyclesMap_i, liftCycles_i_assoc]
  rw [← hi]
  exact ⟨ha, hclass ▸ hn⟩

end

end PairedSphereChains

namespace PairedSphereChains

section

variable {E : Type} [NormedAddCommGroup E]

abbrev UnitSphere (E : Type) [NormedAddCommGroup E] := sphere (0 : E) 1

noncomputable def antipode (E : Type) [NormedAddCommGroup E] :
    TopCat.of (UnitSphere E) ⟶ TopCat.of (UnitSphere E) :=
  TopCat.ofHom ⟨fun x => -x, continuous_subtype_val.neg.subtype_mk _⟩

private abbrev puncture (p : UnitSphere E) : Set (UnitSphere E) := {p}ᶜ

private abbrev punctures (p : UnitSphere E) := puncture p ∩ puncture (-p)

private theorem neg_mem_puncture_neg (p : UnitSphere E) {x : UnitSphere E}
    (hx : x ∈ puncture p) : -x ∈ puncture (-p) := by
  simpa only [puncture, Set.mem_compl_iff, Set.mem_singleton_iff, neg_inj] using hx

private theorem neg_mem_punctures (p : UnitSphere E) {x : UnitSphere E}
    (hx : x ∈ punctures p) : -x ∈ punctures p := by
  rcases hx with ⟨h₁, h₂⟩
  constructor
  · simpa only [neg_neg] using neg_mem_puncture_neg (-p) h₂
  · exact neg_mem_puncture_neg p h₁

private noncomputable def flipHemisphere (p : UnitSphere E) :
    TopCat.of ↥(puncture p) ⟶ TopCat.of ↥(puncture (-p)) :=
  TopCat.ofHom ⟨(fun x : ↥(puncture p) => ⟨-x.1, neg_mem_puncture_neg p x.2⟩),
    ((antipode E).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private noncomputable def flipIntersection (p : UnitSphere E) :
    TopCat.of ↥(punctures p) ⟶ TopCat.of ↥(punctures p) :=
  TopCat.ofHom ⟨(fun x : ↥(punctures p) => ⟨-x.1, neg_mem_punctures p x.2⟩),
    ((antipode E).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem antipode_involutive (E : Type) [NormedAddCommGroup E] :
    antipode E ≫ antipode E = 𝟙 _ := by
  ext x
  change - -(x : E) = (x : E)
  exact neg_neg _

private theorem flipIntersection_involutive (p : UnitSphere E) :
    flipIntersection p ≫ flipIntersection p = 𝟙 _ := by
  ext x
  change - -(x.1 : E) = (x.1 : E)
  exact neg_neg _

private theorem flipHemisphere_comp_inclusion (p : UnitSphere E) :
    flipHemisphere p ≫ TopCat.ofHom (ContinuousMap.subtypeVal (puncture (-p))) =
      TopCat.ofHom (ContinuousMap.subtypeVal (puncture p)) ≫ antipode E := by
  rfl

private theorem flipIntersection_comp_inclusion (p : UnitSphere E) :
    flipIntersection p ≫ TopCat.ofHom (ContinuousMap.inclusion
      (Set.inter_subset_right (s := puncture p) (t := puncture (-p)))) =
    TopCat.ofHom (ContinuousMap.inclusion
      (Set.inter_subset_left (s := puncture p) (t := puncture (-p)))) ≫ flipHemisphere p := by
  rfl

variable [InnerProductSpace ℝ E]

private noncomputable def equatorIncl (p : UnitSphere E) :
    TopCat.of (UnitSphere (ℝ ∙ (p : E))ᗮ) ⟶ TopCat.of ↥(punctures p) :=
  TopCat.ofHom ((TauCeti.equatorHomotopyEquiv p).symm.toFun)

private theorem equatorIncl_flip (p : UnitSphere E) :
    antipode (ℝ ∙ (p : E))ᗮ ≫ equatorIncl p = equatorIncl p ≫ flipIntersection p := by
  ext x
  change (((TauCeti.equatorHomotopyEquiv p).symm (-x) : UnitSphere E) : E) =
    -(((TauCeti.equatorHomotopyEquiv p).symm x : UnitSphere E) : E)
  simp only [TauCeti.coe_equatorHomotopyEquiv_symm_apply, coe_neg_sphere, Submodule.coe_neg]

end

end PairedSphereChains

namespace HopfStiefelChains

section

open PairedSphereChains

noncomputable abbrev lower {X : TopCat.{0}} (i : ℕ) (z : Chain X (i + 1)) : Chain X i :=
  z ≫ (chains.obj X).d (i + 1) i

theorem lower_push {X Y : TopCat.{0}} (f : X ⟶ Y) (i : ℕ) (z : Chain X (i + 1)) :
    lower i (push f z) = push f (lower i z) := by
  simp only [lower, push, Category.assoc, HomologicalComplex.Hom.comm]

end

end HopfStiefelChains

namespace HopfStiefelChains

section
set_option backward.isDefEq.respectTransparency false

open PairedSphereChains

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev S (E : Type) [NormedAddCommGroup E] := TopCat.of (UnitSphere E)

private noncomputable def homology {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :=
  homologyMap (chains.map f) n

private theorem homology_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    homology (f ≫ g) n = homology f n ≫ homology g n := by
  simp only [homology, CategoryTheory.Functor.map_comp, homologyMap_comp]

private theorem equator_homology_nonzero (p : UnitSphere E) (n : ℕ)
    (z : Chain (S (ℝ ∙ (p : E))ᗮ) n) (hz : boundary z = 0)
    (hne : cycleClass z hz ≠ 0) :
    cycleClass (push (equatorIncl p) z) (by rw [push_bound, hz]; exact zero_comp) ≠ 0 := by
  let j := equatorIncl p
  let r := TopCat.ofHom (TauCeti.equatorHomotopyEquiv p).toFun
  have hcomp : homology (j ≫ r) n = 𝟙 _ := by
    have H : TopCat.Homotopy (j ≫ r) (𝟙 _) := (TauCeti.equatorHomotopyEquiv p).right_inv.some
    change homologyMap (chains.map (j ≫ r)) n = 𝟙 _
    have heq := H.congr_homologyMap_singularChainComplexFunctor coeff n
    change homologyMap (chains.map (j ≫ r)) n =
      homologyMap (chains.map (𝟙 _)) n at heq
    rw [CategoryTheory.Functor.map_id, homologyMap_id] at heq
    exact heq
  rw [push_class (equatorIncl p) z hz]
  intro h
  apply hne
  calc
    _ = (cycleClass z hz ≫ homology j n) ≫ homology r n := by
      rw [Category.assoc, ← homology_comp, hcomp, Category.comp_id]
    _ = 0 := by
      change (cycleClass z hz ≫ homologyMap (chains.map (equatorIncl p)) n) ≫ homology r n = 0
      rw [h, zero_comp]

/-- At degree zero, the image of a paired cycle in a contractible space
has zero augmentation. At positive degree, contractibility fills any cycle. -/
private theorem fill_pair {X U : TopCat.{0}} [ContractibleSpace U]
    (a : X ⟶ X) (j : X ⟶ U) (n : ℕ) (c : Chain X n)
    (hc : boundary (PairedSphereChains.pair a c) = 0) :
    ∃ u : Chain U (n + 1),
      u ≫ (chains.obj U).d (n + 1) n = push j (PairedSphereChains.pair a c) := by
  cases n with
  | zero =>
    have hZ (z : Chain X 0) : boundary z = 0 := by
      dsimp only [boundary, prev]
      simp
    have hz : boundary (push j (PairedSphereChains.pair a c)) = 0 := by
      rw [push_bound, hc]
      exact zero_comp
    refine exists_zero_filling_in_contractible (push j (PairedSphereChains.pair a c)) hz ?_
    change cycleClass (push j (PairedSphereChains.pair a c)) hz ≫ U.singularHomology₀ε coeff = 0
    rw [push_class j (PairedSphereChains.pair a c) hc]
    have hNat (V W : TopCat.{0}) (f : V ⟶ W) :
        homologyMap (chains.map f) 0 ≫ W.singularHomology₀ε coeff = V.singularHomology₀ε coeff :=
      TauCeti.singularHomologyMap_singularHomology₀ε coeff f
    rw [Category.assoc, hNat]
    change cycleClass (c + push a c) hc ≫ X.singularHomology₀ε coeff = 0
    rw [class_add c (push a c) (hZ _) (hZ _), push_class a c (hZ c), Preadditive.add_comp]
    simp only [Category.assoc, hNat]
    exact double_zero _
  | succ n =>
    apply exists_filling_in_contractible n rfl
    change boundary (push j (PairedSphereChains.pair a c)) = 0
    rw [push_bound, hc]
    exact zero_comp

noncomputable def equatorEmbedding (p : UnitSphere E) :
    S (ℝ ∙ (p : E))ᗮ ⟶ S E :=
  equatorIncl p ≫ TopCat.ofHom (ContinuousMap.subtypeVal (punctures p))

theorem equator_embedding_flip (p : UnitSphere E) :
    antipode (ℝ ∙ (p : E))ᗮ ≫ equatorEmbedding p = equatorEmbedding p ≫ antipode E := by
  rw [equatorEmbedding, ← Category.assoc, equatorIncl_flip, Category.assoc,
    Category.assoc]
  rfl

theorem sphere_extend_paired (p : UnitSphere E) (n : ℕ)
    (c : Chain (S (ℝ ∙ (p : E))ᗮ) n)
    (hc : boundary (PairedSphereChains.pair (antipode (ℝ ∙ (p : E))ᗮ) c) = 0)
    (hne : cycleClass (PairedSphereChains.pair (antipode (ℝ ∙ (p : E))ᗮ) c) hc ≠ 0) :
    ∃ u : Chain (S E) (n + 1),
      lower n u = PairedSphereChains.pair (antipode E) (push (equatorEmbedding p) c) ∧
      ∃ hza : boundary (PairedSphereChains.pair (antipode E) u) = 0,
        cycleClass (PairedSphereChains.pair (antipode E) u) hza ≠ 0 := by
  let a := antipode (ℝ ∙ (p : E))ᗮ
  let j := equatorIncl p
  let U := puncture p
  let V := puncture (-p)
  let intoU : TopCat.of ↥(punctures p) ⟶ TopCat.of ↥U :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)
  let intoV : TopCat.of ↥(punctures p) ⟶ TopCat.of ↥V :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)
  let jU : TopCat.of ↥U ⟶ S E := TopCat.ofHom (ContinuousMap.subtypeVal U)
  let jV : TopCat.of ↥V ⟶ S E := TopCat.ofHom (ContinuousMap.subtypeVal V)
  let z := push j (PairedSphereChains.pair a c)
  have hz : boundary z = 0 := by
    change boundary (push j (PairedSphereChains.pair a c)) = 0
    rw [push_bound, hc]
    exact zero_comp
  have hzne : cycleClass z hz ≠ 0 := equator_homology_nonzero p n _ hc hne
  have hfixed : push (flipIntersection p) z = z := by
    change push (flipIntersection p) (push j (PairedSphereChains.pair a c)) = push j (PairedSphereChains.pair a c)
    rw [pair_map a _ j (equatorIncl_flip p),
      pair_fixed _ (flipIntersection_involutive p)]
  have : ContractibleSpace ↥U := TauCeti.contractibleSpace_sphere_compl_singleton p
  obtain ⟨u, hu⟩ := fill_pair a (j ≫ intoU) n c hc
  rw [← push_comp] at hu
  change u ≫ (chains.obj (TopCat.of ↥U)).d (n + 1) n = push intoU z at hu
  let v := push (flipHemisphere p) u
  have hv : v ≫ (chains.obj (TopCat.of ↥V)).d (n + 1) n = push intoV z := by
    change (u ≫ (chains.map (flipHemisphere p)).f (n + 1)) ≫
      (chains.obj (TopCat.of ↥V)).d (n + 1) n = push intoV z
    rw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc]
    change push (flipHemisphere p) (u ≫ (chains.obj (TopCat.of ↥U)).d (n + 1) n) = _
    rw [hu, push_comp]
    have hFlip : intoU ≫ flipHemisphere p = flipIntersection p ≫ intoV :=
      (flipIntersection_comp_inclusion p).symm
    rw [hFlip, ← push_comp, hfixed]
  have : HasUniqueDiv E := .of_isTorsionFree ℝ E
  have hsum := ambient_cycleClass_of_open_cover_fillings (X := S E) (U := U) (V := V)
    isOpen_compl_singleton isOpen_compl_singleton
    (TauCeti.compl_singleton_union_compl_singleton_neg one_ne_zero p)
    n z u v hz hu hv hzne
  change ∃ hza : boundary (push jU u + push jV v) = 0,
    cycleClass (push jU u + push jV v) hza ≠ 0 at hsum
  have heq : push jV v = push (antipode E) (push jU u) := by
    change push jV (push (flipHemisphere p) u) = push (antipode E) (push jU u)
    rw [push_comp, push_comp]
    exact congrArg (fun f => push f u) (flipHemisphere_comp_inclusion p)
  rw [heq] at hsum
  obtain ⟨hza, hzna⟩ := hsum
  refine ⟨push jU u, ?_, hza, hzna⟩
  rw [lower_push]
  change lower n u = push intoU z at hu
  rw [hu]
  dsimp only [z]
  rw [push_comp, push_comp]
  have hJ : j ≫ intoU ≫ jU = equatorEmbedding p := rfl
  rw [hJ, pair_map a (antipode E) (equatorEmbedding p) (equator_embedding_flip p)]

end

end HopfStiefelChains

namespace PairedSphereChains

section
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev S (E : Type) [NormedAddCommGroup E] := TopCat.of (UnitSphere E)

private theorem sphere_paired_succ (p : UnitSphere E) (n : ℕ)
    (h : HasPairedClass (antipode (ℝ ∙ (p : E))ᗮ) n) :
    HasPairedClass (antipode E) (n + 1) := by
  obtain ⟨c, hc, hne⟩ := h
  obtain ⟨u, _, hcycle, hnonzero⟩ :=
    HopfStiefelChains.sphere_extend_paired p n c hc hne
  exact ⟨u, hcycle, hnonzero⟩

private theorem sphere_paired_zero (b : OrthonormalBasis (Fin 1) ℝ E) :
    HasPairedClass (antipode E) 0 := by
  let p : UnitSphere E := ⟨b 0, by simp⟩
  have hr : finrank ℝ E = 1 := by simp [finrank_eq_card_basis b.toBasis]
  have hp : ZerothHomotopy.mk (antipode E p) ≠ ZerothHomotopy.mk p :=
    TauCeti.zerothHomotopy_mk_neg_ne hr p
  let z := pair (antipode E) (pointChain p)
  have hz : boundary z = 0 := by simp [boundary, prev]
  refine ⟨pointChain p, hz, ?_⟩
  have h := point_pair_nonzero (antipode E) p hp
  simpa only [cycleClass, ChainComplex.next_nat_zero] using h

private theorem sphere_has_paired_class (n : ℕ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E) : HasPairedClass (antipode E) n := by
  induction n generalizing E with
  | zero => exact sphere_paired_zero b
  | succ n ih =>
    let p : UnitSphere E := ⟨b (Fin.last (n + 1)), by simp⟩
    exact sphere_paired_succ p n (ih _ b.orthogonalLast)

/-- An even self-map of the unit sphere cannot be homotopic to the identity. -/
private theorem not_homotopic_id_of_even_sphere {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ E)
    (f : S E ⟶ S E) (hf : ∀ x : UnitSphere E, f (-x) = f x) :
    IsEmpty (TopCat.Homotopy f (𝟙 (S E))) := by
  have hEq : antipode E ≫ f = f := by
    ext x
    exact congrArg Subtype.val (hf x)
  obtain ⟨z, hz, hne⟩ := sphere_has_paired_class n E b
  exact not_homotopic_id_of_paired_cycle (antipode E) f hEq n _ rfl z hz hne

end

end PairedSphereChains

namespace PairedSphereChains

section
open NormedSpace
open scoped unitInterval RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An even continuous tangent field on a finite-dimensional unit sphere has a zero. -/
private theorem even_tangent_has_zero {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ E)
    (f : C(UnitSphere E, E)) (heven : ∀ x, f (-x) = f x)
    (htangent : ∀ x : UnitSphere E, ⟪f x, (x : E)⟫ = 0) :
    ∃ x : UnitSphere E, f x = 0 := by
  classical
  by_contra! h0
  let g := TauCeti.normalizeToSphere f f.continuous h0
  let ι : C(UnitSphere E, E) := ⟨Subtype.val, continuous_subtype_val⟩
  let H := ContinuousMap.Homotopy.affine f ι
  have hline (q : I × UnitSphere E) :
      H q = (1 - (q.1 : ℝ)) • f q.2 + (q.1 : ℝ) • (q.2 : E) := by
    dsimp only [H]
    rw [ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply_module]
    rfl
  have hH (q : I × UnitSphere E) : H q ≠ 0 := by
    intro h
    have hn : ‖(q.2 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2.2
    have hinner := congrArg (fun y : E => ⟪y, (q.2 : E)⟫) h
    rw [hline, inner_add_left, real_inner_smul_left, real_inner_smul_left, htangent,
      real_inner_self_eq_norm_sq, hn] at hinner
    have ht : (q.1 : ℝ) = 0 := by simpa using hinner
    have hzero : f q.2 = 0 := by simpa [hline, ht] using h
    exact h0 q.2 hzero
  have hmap : ∀ x : UnitSphere E, TopCat.ofHom g (-x) = TopCat.ofHom g x := by
    intro x
    apply Subtype.ext
    change normalize (f (-x)) = normalize (f x)
    rw [heven]
  have hblocked := not_homotopic_id_of_even_sphere b (TopCat.ofHom g) hmap
  have hhom : TopCat.Homotopy (TopCat.ofHom g) (𝟙 (TopCat.of (UnitSphere E))) := by
    refine ⟨TauCeti.normalizeToSphere H H.continuous hH, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      change normalize (H (0, x)) = normalize (f x)
      rw [show H (0, x) = f x from H.map_zero_left x]
    · intro x
      apply Subtype.ext
      change normalize (H (1, x)) = (x : E)
      rw [show H (1, x) = (x : E) from H.map_one_left x]
      exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.2)
  exact hblocked.false hhom

theorem even_tangent_three_sphere_has_zero
    (f : C(UnitSphere (EuclideanSpace ℝ (Fin 4)), EuclideanSpace ℝ (Fin 4)))
    (heven : ∀ x, f (-x) = f x)
    (htangent : ∀ x : UnitSphere (EuclideanSpace ℝ (Fin 4)),
      ⟪f x, (x : EuclideanSpace ℝ (Fin 4))⟫ = 0) :
    ∃ x : UnitSphere (EuclideanSpace ℝ (Fin 4)), f x = 0 :=
  even_tangent_has_zero (EuclideanSpace.basisFun (Fin 4) ℝ : OrthonormalBasis (Fin (3 + 1)) ℝ _)
    f heven htangent

#print axioms even_tangent_three_sphere_has_zero

end

end PairedSphereChains
