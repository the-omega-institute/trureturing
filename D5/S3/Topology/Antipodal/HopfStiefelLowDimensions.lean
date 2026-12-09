/- GID: D5/S3/Topology/Antipodal/HopfStiefelLowDimensions
   generality: G
   mirror-B: D5/B/S3/Topology/Antipodal/HopfStiefelLowDimensions
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The two low-dimensional Hopf–Stiefel obstructions for a five-dimensional factor. -/

import D5.S3.Topology.Antipodal.PairedSphereChains
import D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
import D5.S3.Topology.SphereHomologyAllDegrees
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Metric Module NormedSpace

namespace D5.S3.Topology.Antipodal.HopfStiefelLowDimensions

open PairedSphereChains
open HopfStiefelChains (lower lower_push equatorEmbedding equator_embedding_flip sphere_extend_paired)
open D5.S3.HomologicalAlgebra.EilenbergZilber.SingularShuffleProduct
open D5.S3.Topology.SphereHomologyAllDegrees (isZero_reducedHomology_sphere)

private theorem lower_add {X : TopCat.{0}} (i : ℕ) (x y : Chain X (i + 1)) :
    lower i (x + y) = lower i x + lower i y :=
  Preadditive.add_comp _ _ _ _ _ _

private theorem lower_pair {X : TopCat.{0}} (a : X ⟶ X) (i : ℕ) (z : Chain X (i + 1)) :
    lower i (PairedSphereChains.pair a z) = PairedSphereChains.pair a (lower i z) := by
  rw [PairedSphereChains.pair, PairedSphereChains.pair, lower_add, lower_push]

private theorem pair_add {X : TopCat.{0}} (a : X ⟶ X) {i : ℕ} (x y : Chain X i) :
    PairedSphereChains.pair a (x + y) = PairedSphereChains.pair a x + PairedSphereChains.pair a y := by
  rw [PairedSphereChains.pair, PairedSphereChains.pair, PairedSphereChains.pair, push_add]
  abel

private theorem pair_pair_zero {X : TopCat.{0}} (a : X ⟶ X) (ha : a ≫ a = 𝟙 X)
    {i : ℕ} (z : Chain X i) : PairedSphereChains.pair a (PairedSphereChains.pair a z) = 0 := by
  rw [PairedSphereChains.pair, pair_fixed a ha, double_zero]

private def ChainTower {X : TopCat.{0}} (a : X ⟶ X) (d : ℕ) (c : ∀ i, Chain X i) : Prop :=
  ∀ i < d, lower i (c (i + 1)) = PairedSphereChains.pair a (c i)

private theorem cycle_of_lower_zero {X : TopCat.{0}} (i : ℕ) {c : Chain X (i + 1)}
    (h : lower i c = 0) : boundary c = 0 := by
  change c ≫ (chains.obj X).d (i + 1) ((ComplexShape.down ℕ).next (i + 1)) = 0
  rw [ChainComplex.next_nat_succ]
  exact h

/-- Match two antipodal towers below their top degree. Each remainder is a cycle
after adding the antipodal sum of the previous chain lift. -/
private theorem compare_towers {X : TopCat.{0}} (a : X ⟶ X) (ha : a ≫ a = 𝟙 X)
    (d : ℕ) (x y : ∀ i, Chain X i) (hx : ChainTower a d x) (hy : ChainTower a d y)
    (hbottom : ∃ u : Chain X 1, lower 0 u = x 0 + y 0)
    (hfill : ∀ i, 0 < i → i < d → ∀ z : Chain X i, boundary z = 0 →
      ∃ u : Chain X (i + 1), lower i u = z) :
    ∀ i, 0 < i → i ≤ d → ∃ u : Chain X i, boundary (x i + y i + PairedSphereChains.pair a u) = 0 := by
  have cancel (i : ℕ) (hi : i < d) (v : Chain X i) (u : Chain X (i + 1))
      (hu : lower i u = x i + y i + PairedSphereChains.pair a v) :
      boundary (x (i + 1) + y (i + 1) + PairedSphereChains.pair a u) = 0 := by
    apply cycle_of_lower_zero i
    rw [lower_add, lower_add, hx i hi, hy i hi, lower_pair, ← pair_add a (x i) (y i), hu,
      pair_add a (x i + y i) (PairedSphereChains.pair a v), pair_pair_zero a ha, add_zero, double_zero]
  intro i hi hid
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : i = 0
    · subst i
      obtain ⟨u, hu⟩ := hbottom
      refine ⟨u, cancel 0 (by omega) 0 u ?_⟩
      simpa only [PairedSphereChains.pair, push, zero_comp, add_zero] using hu
    · obtain ⟨v, hv⟩ := ih (by omega) (by omega)
      obtain ⟨u, hu⟩ := hfill i (by omega) (by omega) _ hv
      exact ⟨u, cancel i (by omega) v u hu⟩

private abbrev SphereSpace (E : Type) [NormedAddCommGroup E] :=
  TopCat.of (UnitSphere E)

private theorem sphere_canonical_tower :
    ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
      OrthonormalBasis (Fin (n + 1)) ℝ E →
      ∃ c : (i : ℕ) → Chain (SphereSpace E) i, ChainTower (antipode E) n c ∧
        (∃ x : SphereSpace E, c 0 = pointChain x) ∧
        ∃ hz : boundary (PairedSphereChains.pair (antipode E) (c n)) = 0,
          cycleClass (PairedSphereChains.pair (antipode E) (c n)) hz ≠ 0
  | 0, E, _, _, b => by
    let p : UnitSphere E := ⟨b 0, by simp⟩
    have hr : finrank ℝ E = 1 := by simp [finrank_eq_card_basis b.toBasis]
    have hp : ZerothHomotopy.mk (antipode E p) ≠ ZerothHomotopy.mk p :=
      TauCeti.zerothHomotopy_mk_neg_ne hr p
    let z := PairedSphereChains.pair (antipode E) (pointChain p)
    have hz : boundary z = 0 := by simp [boundary, prev]
    let c : ∀ i, Chain (SphereSpace E) i
      | 0 => pointChain p
      | _ + 1 => 0
    refine ⟨c, fun _ h => (Nat.not_lt_zero _ h).elim, ⟨p, rfl⟩, hz, ?_⟩
    have h := point_pair_nonzero (antipode E) p hp
    simpa only [cycleClass, ChainComplex.next_nat_zero, c] using h
  | n + 1, E, _, _, b => by
    let p : UnitSphere E := ⟨b (Fin.last (n + 1)), by simp⟩
    obtain ⟨c, hTower, ⟨x, hbase⟩, hc, hne⟩ :=
      sphere_canonical_tower n _ b.orthogonalLast
    obtain ⟨u, hu, huc, hune⟩ := sphere_extend_paired p n (c n) hc hne
    let j := equatorEmbedding p
    let d : ∀ i, Chain (SphereSpace E) i := fun i =>
      if hi : n + 1 = i then hi ▸ u else push j (c i)
    have dTop : d (n + 1) = u := by simp [d]
    have dLow {i : ℕ} (hi : i < n + 1) : d i = push j (c i) := by
      have h : n + 1 ≠ i := by omega
      simp only [d, dite_eq_right h]
    refine ⟨d, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h : i = n
      · subst i
        rw [dTop, dLow (by omega)]
        exact hu
      · rw [dLow (by omega : i + 1 < n + 1), dLow hi, lower_push, hTower i (by omega)]
        exact pair_map _ _ j (equator_embedding_flip p) (c i)
    · refine ⟨j x, ?_⟩
      rw [dLow (by omega), hbase, pointChain_push]
    · simpa only [dTop] using (show ∃ hz, cycleClass (PairedSphereChains.pair (antipode E) u) hz ≠ 0
        from ⟨huc, hune⟩)

/-- Vanishing of the ordinary class over the coefficient field provides a chain lift. -/
private theorem fill_of_zero_class {X : TopCat.{0}} (n : ℕ) (z : Chain X n)
    (hz : boundary z = 0) (hzero : cycleClass z hz = 0) :
    ∃ c : Chain X (n + 1), lower n c = z := by
  let K := chains.obj X
  let zz := K.liftCycles z _ rfl hz
  let S := ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n) (K.toCycles_comp_homologyπ (n + 1) n)
  have hs : S.Exact := S.exact_of_g_is_cokernel (K.homologyIsCokernel (n + 1) n (ChainComplex.prev ℕ n))
  have hp : Projective coeff := inferInstanceAs (Projective (ModuleCat.of (ZMod 2) (ZMod 2)))
  refine ⟨hs.liftFromProjective zz hzero, ?_⟩
  have hh := hs.liftFromProjective_comp zz hzero
  change hs.liftFromProjective zz hzero ≫ K.toCycles (n + 1) n = zz at hh
  simpa only [Category.assoc, toCycles_i, liftCycles_i, zz, lower] using
    congrArg (fun f => f ≫ K.iCycles n) hh

private theorem mapped_class_pair_eq_zero {X : TopCat.{0}} (a : X ⟶ X) {n : ℕ}
    (ha : homologyMap (chains.map a) n = 𝟙 _)
    (z : Chain X n) (hz : boundary z = 0) (hpair : boundary (PairedSphereChains.pair a z) = 0) :
    cycleClass (PairedSphereChains.pair a z) hpair = 0 := by
  have hzero : boundary (push a z) = 0 := by rw [push_bound, hz]; exact zero_comp
  change cycleClass (z + push a z) hpair = 0
  rw [class_add z (push a z) hz hzero, push_class a z hz, ha, Category.comp_id, double_zero]

private theorem tower_cannot_extend {X : TopCat.{0}} (a : X ⟶ X) (ha : a ≫ a = 𝟙 X)
    (d : ℕ) (hd : 0 < d) (x y : ∀ i, Chain X i)
    (hx : ChainTower a (d + 1) x) (hy : ChainTower a d y)
    (hbottom : ∃ u : Chain X 1, lower 0 u = x 0 + y 0)
    (hfill : ∀ i, 0 < i → i < d → ∀ z : Chain X i, boundary z = 0 →
      ∃ u : Chain X (i + 1), lower i u = z)
    (hact : homologyMap (chains.map a) d = 𝟙 _)
    (hcycle : boundary (PairedSphereChains.pair a (y d)) = 0)
    (hne : cycleClass (PairedSphereChains.pair a (y d)) hcycle ≠ 0) : False := by
  obtain ⟨w, hw⟩ := compare_towers a ha d x y (fun i hi => hx i (by omega)) hy hbottom hfill d hd le_rfl
  let z := x d + y d + PairedSphereChains.pair a w
  have hpair : boundary (PairedSphereChains.pair a z) = 0 := by
    have hz : boundary z = 0 := hw
    change boundary (z + push a z) = 0
    rw [boundary_add, push_bound, hz, zero_add]
    exact zero_comp
  obtain ⟨v, hv⟩ := fill_of_zero_class d _ hpair (mapped_class_pair_eq_zero a hact z hw hpair)
  apply hne
  apply (chains.obj X).liftCycles_homologyπ_eq_zero_of_boundary
    (PairedSphereChains.pair a (y d)) (prev d) rfl (x (d + 1) + v)
  change _ = lower d (x (d + 1) + v)
  rw [lower_add, hx d (by omega), hv]
  dsimp only [z]
  rw [pair_add, pair_add, pair_pair_zero a ha, add_zero, ← add_assoc, double_zero, zero_add]

private theorem mono_coeff_eq_id (f : coeff ⟶ coeff) [Mono f] : f = 𝟙 coeff := by
  let l : ZMod 2 →ₗ[ZMod 2] ZMod 2 := f.hom
  have hinj : Function.Injective l := (ModuleCat.mono_iff_injective f).mp inferInstance
  have hne : l (1 : ZMod 2) ≠ 0 := by
    intro hh
    exact one_ne_zero (hinj (hh.trans (map_zero l).symm))
  have hcases : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have hf : l (1 : ZMod 2) = 1 := hcases _ hne
  apply ModuleCat.hom_ext
  change l = LinearMap.id
  apply LinearMap.ext
  intro z
  change l z = z
  calc
    l z = l (z • (1 : ZMod 2)) := by rw [smul_eq_mul, mul_one]
    _ = z • l (1 : ZMod 2) := l.map_smul z _
    _ = z := by rw [hf, smul_eq_mul, mul_one]

private theorem involution_fixes_top_class {X : TopCat.{0}} (a : X ⟶ X) (n : ℕ)
    (ha : a ≫ a = 𝟙 X) (e : (chains.obj X).homology n ≅ coeff) :
    homologyMap (chains.map a) n = 𝟙 _ := by
  let α := homologyMap (chains.map a) n
  have hα : α ≫ α = 𝟙 _ := by
    dsimp only [α]
    rw [← homologyMap_comp, ← CategoryTheory.Functor.map_comp, ha,
      CategoryTheory.Functor.map_id, homologyMap_id]
  have : IsIso α := ⟨⟨α, hα, hα⟩⟩
  have hh : e.inv ≫ α ≫ e.hom = 𝟙 coeff := mono_coeff_eq_id _
  rw [← cancel_epi e.inv, ← cancel_mono e.hom]
  simpa only [Category.assoc, Category.id_comp, e.inv_hom_id] using hh

/-- The antipodal chain recurrence cannot run beyond the dimension of a sphere
when the degree-zero term is the chain of a single point. -/
private theorem sphere_no_longer_tower {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin (d + 1)) ℝ E) (hd : 0 < d)
    (x : (i : ℕ) → Chain (TopCat.of (UnitSphere E)) i)
    (hx : ChainTower (antipode E) (d + 1) x)
    (hx0 : ∃ p : UnitSphere E, x 0 = pointChain p) : False := by
  let X := TopCat.of (UnitSphere E)
  obtain ⟨y, hy, ⟨q, hq⟩, hcycle, hne⟩ := sphere_canonical_tower d E b
  obtain ⟨p, hp⟩ := hx0
  have hbottom : ∃ u : Chain X 1, lower 0 u = x 0 + y 0 := by
    rw [hp, hq]
    let z : Chain X 0 := pointChain p + pointChain q
    have hz : boundary z = 0 := by simp [boundary, prev]
    apply fill_of_zero_class 0 z hz
    let e : (chains.obj X).homology 0 ⟶ coeff := X.singularHomology₀ε coeff
    have hr : (1 : Cardinal) < Module.rank ℝ E := by
      rw [rank_eq_card_basis b.toBasis, Fintype.card_fin]
      exact_mod_cast (by omega : 1 < d + 1)
    have : PathConnectedSpace X :=
      isPathConnected_iff_pathConnectedSpace.mp
        (isPathConnected_sphere hr 0 (by norm_num : (0 : ℝ) ≤ 1))
    have : Mono e := inferInstanceAs (Mono (X.singularHomology₀ε coeff))
    rw [← cancel_mono e, zero_comp]
    simpa only [cycleClass, ChainComplex.next_nat_zero, Category.assoc, z, e] using
      point_pair_augmentation_zero p q
  have hfill (i : ℕ) (hi : 0 < i) (hil : i < d) (z : Chain X i) (hz : boundary z = 0) :
      ∃ u : Chain X (i + 1), lower i u = z := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    have hv := isZero_reducedHomology_sphere coeff b (j + 1) (by omega)
    have hzero : IsZero ((chains.obj X).homology (j + 1)) :=
      hv.of_iso ((TauCeti.reducedSingularHomologySuccIso coeff j).app X).symm
    exact fill_of_zero_class (j + 1) z hz (hzero.eq_of_tgt _ _)
  have hact : homologyMap (chains.map (antipode E)) d = 𝟙 _ := by
    apply involution_fixes_top_class _ d (antipode_involutive E)
    cases d with
    | zero => omega
    | succ j =>
      exact ((TauCeti.reducedSingularHomologySuccIso coeff j).app X).symm ≪≫
        TauCeti.reducedSingularHomologySphereIso coeff b
  exact tower_cannot_extend (antipode E) (antipode_involutive E) d hd x y hx hy hbottom hfill hact hcycle hne

/-- The boundaries required of the image of a product of two antipodal towers. -/
private structure AxialGrid {Z : TopCat.{0}} (a : Z ⟶ Z) (p q : ℕ) where
  chain : ∀ i j : ℕ, Chain Z (i + j)
  left : ∀ i < p, lower i (chain (i + 1) 0) = PairedSphereChains.pair a (chain i 0)
  right : ∀ j < q, lower (0 + j) (chain 0 (j + 1)) = PairedSphereChains.pair a (chain 0 j)
  square : ∀ i < p, ∀ j < q, lower (i + 1 + j) (chain (i + 1) (j + 1)) =
    PairedSphereChains.pair a ((Nat.succ_add i j).symm ▸ chain i (j + 1) + chain (i + 1) j)

private theorem AxialGrid.tower24 {Z : TopCat.{0}} (a : Z ⟶ Z)
    (g : AxialGrid a 2 4) :
    ∃ c : (i : ℕ) → Chain Z i, ChainTower a 6 c ∧ c 0 = g.chain 0 0 := by
  let c : (k : ℕ) → Chain Z k
    | 0 => g.chain 0 0
    | 1 => g.chain 1 0
    | 2 => g.chain 2 0
    | 3 => g.chain 0 3 + g.chain 1 2 + g.chain 2 1
    | 4 => g.chain 0 4 + g.chain 2 2
    | 5 => g.chain 1 4 + g.chain 2 3
    | 6 => g.chain 2 4
    | _ => 0
  refine ⟨c, ?_, rfl⟩
  intro i hi
  interval_cases i
  · exact g.left 0 (by decide)
  · exact g.left 1 (by decide)
  · change lower 2 (g.chain 0 3 + g.chain 1 2 + g.chain 2 1) = PairedSphereChains.pair a (g.chain 2 0)
    rw [lower_add, lower_add, g.right 2 (by decide), g.square 0 (by decide) 1 (by decide),
      g.square 1 (by decide) 0 (by decide)]
    rw [← pair_add, ← pair_add]
    congr 1
    calc
      _ = g.chain 2 0 + (g.chain 0 2 + g.chain 0 2) + (g.chain 1 1 + g.chain 1 1) := by abel
      _ = _ := by simp only [double_zero, add_zero]
  · change lower 3 (g.chain 0 4 + g.chain 2 2) = PairedSphereChains.pair a (g.chain 0 3 + g.chain 1 2 + g.chain 2 1)
    rw [lower_add, g.right 3 (by decide), g.square 1 (by decide) 1 (by decide), ← pair_add]
    apply congrArg (PairedSphereChains.pair a)
    abel
  · change lower 4 (g.chain 1 4 + g.chain 2 3) = PairedSphereChains.pair a (g.chain 0 4 + g.chain 2 2)
    rw [lower_add, g.square 0 (by decide) 3 (by decide), g.square 1 (by decide) 2 (by decide)]
    rw [← pair_add]
    congr 1
    calc
      _ = (g.chain 0 4 + g.chain 2 2) + (g.chain 1 3 + g.chain 1 3) := by abel
      _ = _ := by simp only [double_zero, add_zero]
  · exact g.square 1 (by decide) 3 (by decide)

private theorem AxialGrid.tower34 {Z : TopCat.{0}} (a : Z ⟶ Z)
    (g : AxialGrid a 3 4) :
    ∃ c : (i : ℕ) → Chain Z i, ChainTower a 7 c ∧ c 0 = g.chain 0 0 := by
  let c : (k : ℕ) → Chain Z k
    | 0 => g.chain 0 0
    | 1 => g.chain 1 0
    | 2 => g.chain 2 0
    | 3 => g.chain 3 0
    | 4 => g.chain 0 4 + g.chain 1 3 + g.chain 2 2 + g.chain 3 1
    | 5 => g.chain 1 4 + g.chain 3 2
    | 6 => g.chain 2 4 + g.chain 3 3
    | 7 => g.chain 3 4
    | _ => 0
  refine ⟨c, ?_, rfl⟩
  intro i hi
  interval_cases i
  · exact g.left 0 (by decide)
  · exact g.left 1 (by decide)
  · exact g.left 2 (by decide)
  · change lower 3 (g.chain 0 4 + g.chain 1 3 + g.chain 2 2 + g.chain 3 1) = PairedSphereChains.pair a (g.chain 3 0)
    rw [lower_add, lower_add, lower_add, g.right 3 (by decide),
      g.square 0 (by decide) 2 (by decide), g.square 1 (by decide) 1 (by decide),
      g.square 2 (by decide) 0 (by decide)]
    rw [← pair_add, ← pair_add, ← pair_add]
    congr 1
    calc
      _ = g.chain 3 0 + (g.chain 0 3 + g.chain 0 3) + (g.chain 1 2 + g.chain 1 2) + (g.chain 2 1 + g.chain 2 1) := by abel
      _ = _ := by simp only [double_zero, add_zero]
  · change lower 4 (g.chain 1 4 + g.chain 3 2) = PairedSphereChains.pair a (g.chain 0 4 + g.chain 1 3 + g.chain 2 2 + g.chain 3 1)
    rw [lower_add, g.square 0 (by decide) 3 (by decide), g.square 2 (by decide) 1 (by decide), ← pair_add]
    apply congrArg (PairedSphereChains.pair a)
    abel
  · change lower 5 (g.chain 2 4 + g.chain 3 3) = PairedSphereChains.pair a (g.chain 1 4 + g.chain 3 2)
    rw [lower_add, g.square 1 (by decide) 3 (by decide), g.square 2 (by decide) 2 (by decide)]
    rw [← pair_add]
    congr 1
    calc
      _ = (g.chain 1 4 + g.chain 3 2) + (g.chain 2 3 + g.chain 2 3) := by abel
      _ = _ := by simp only [double_zero, add_zero]
  · exact g.square 2 (by decide) 3 (by decide)

open scoped Simplicial MonoidalCategory

private noncomputable def singProduct {X Y Z : TopCat.{0}} (F : C(X × Y, Z)) :
    TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj Y ⟶ TopCat.toSSet.obj Z where
  app n := ↾fun s => ULift.up (TopCat.ofHom (F.comp (s.1.down.hom.prodMk s.2.down.hom)))
  naturality := by
    intro i j g
    ext s
    rfl

private theorem singProduct_axial {X Y Z : TopCat.{0}} (F : C(X × Y, Z))
    (f : X ⟶ X) (g : Y ⟶ Y) (a : Z ⟶ Z)
    (hF : ∀ x : X, ∀ y : Y, F (f x, g y) = a (F (x, y))) :
    (TopCat.toSSet.map f ⊗ₘ TopCat.toSSet.map g) ≫ singProduct F =
      singProduct F ≫ TopCat.toSSet.map a := by
  ext n : 1
  apply ConcreteCategory.ext_apply
  intro s
  apply ULift.ext
  change (_ : SimplexCategory.toTop.obj n.unop ⟶ Z) = _
  apply ConcreteCategory.ext_apply
  intro x
  exact hF _ _

private theorem singProduct_vertex {X Y Z : TopCat.{0}} (F : C(X × Y, Z)) (x : X) (y : Y) :
    (singProduct F).app (Opposite.op ⦋0⦌)
      (TopCat.toSSetObj₀Equiv.symm x, TopCat.toSSetObj₀Equiv.symm y) =
      TopCat.toSSetObj₀Equiv.symm (F (x,y)) := by
  rfl

private noncomputable abbrev geometricProduct {X Y Z : TopCat.{0}} (F : C(X × Y, Z))
    (i j : ℕ) (u : Chain X i) (v : Chain Y j) : Chain Z (i + j) :=
  shuffleProduct (singProduct F) i j u v

private theorem geometric_pair_left {X Y Z : TopCat.{0}} (F : C(X × Y, Z))
    (f : X ⟶ X) (a : Z ⟶ Z) (hF : ∀ x : X, ∀ y : Y, F (f x, y) = a (F (x,y)))
    (i j : ℕ) (u : Chain X i) (v : Chain Y j) :
    geometricProduct F i j (PairedSphereChains.pair f u) v = PairedSphereChains.pair a (geometricProduct F i j u v) := by
  have h := shuffle_product_natural (singProduct F) (TopCat.toSSet.map f)
    (TopCat.toSSet.map (𝟙 Y)) (TopCat.toSSet.map a)
    (singProduct_axial F f (𝟙 Y) a hF) i j u v
  change geometricProduct F i j (push f u) (push (𝟙 Y) v) =
    push a (geometricProduct F i j u v) at h
  rw [push_id] at h
  change geometricProduct F i j (u + push f u) v = _
  have hs := shuffle_product_add_left (singProduct F) i j u (push f u) v
  change geometricProduct F i j (u + push f u) v =
    geometricProduct F i j u v + geometricProduct F i j (push f u) v at hs
  rw [hs, h]

private theorem geometric_pair_right {X Y Z : TopCat.{0}} (F : C(X × Y, Z))
    (g : Y ⟶ Y) (a : Z ⟶ Z) (hF : ∀ x : X, ∀ y : Y, F (x, g y) = a (F (x,y)))
    (i j : ℕ) (u : Chain X i) (v : Chain Y j) :
    geometricProduct F i j u (PairedSphereChains.pair g v) = PairedSphereChains.pair a (geometricProduct F i j u v) := by
  have h := shuffle_product_natural (singProduct F) (TopCat.toSSet.map (𝟙 X))
    (TopCat.toSSet.map g) (TopCat.toSSet.map a)
    (singProduct_axial F (𝟙 X) g a hF) i j u v
  change geometricProduct F i j (push (𝟙 X) u) (push g v) =
    push a (geometricProduct F i j u v) at h
  rw [push_id] at h
  change geometricProduct F i j u (v + push g v) = _
  have hs := shuffle_product_add_right (singProduct F) i j u v (push g v)
  change geometricProduct F i j u (v + push g v) =
    geometricProduct F i j u v + geometricProduct F i j u (push g v) at hs
  rw [hs, h]

private theorem pair_transport {Z : TopCat.{0}} (a : Z ⟶ Z) {i j : ℕ}
    (h : i = j) (x : Chain Z i) :
    (h ▸ PairedSphereChains.pair a x : Chain Z j) = PairedSphereChains.pair a (h ▸ x) := by subst j; rfl

/-- Applying a separately equivariant map to the chain products of two
antipodal towers gives the grid boundary relations. -/
private noncomputable def axialGrid {X Y Z : TopCat.{0}} (F : C(X × Y, Z))
    (f : X ⟶ X) (g : Y ⟶ Y) (a : Z ⟶ Z)
    (hf : ∀ x : X, ∀ y : Y, F (f x, y) = a (F (x,y)))
    (hg : ∀ x : X, ∀ y : Y, F (x, g y) = a (F (x,y)))
    (p q : ℕ) (u : (i : ℕ) → Chain X i) (v : (j : ℕ) → Chain Y j)
    (hu : ChainTower f p u) (hv : ChainTower g q v) : AxialGrid a p q where
  chain i j := geometricProduct F i j (u i) (v j)
  left i hi := by
    have h := shuffle_product_boundary_left (singProduct F) i (u (i + 1)) (v 0)
    change lower i (geometricProduct F (i + 1) 0 (u (i + 1)) (v 0)) =
      geometricProduct F i 0 (lower i (u (i + 1))) (v 0) at h
    rw [h, hu i hi, geometric_pair_left F f a hf]
  right j hj := by
    have h := shuffle_product_boundary_right (singProduct F) j (u 0) (v (j + 1))
    change lower (0 + j) (geometricProduct F 0 (j + 1) (u 0) (v (j + 1))) =
      geometricProduct F 0 j (u 0) (lower j (v (j + 1))) at h
    rw [h, hv j hj, geometric_pair_right F g a hg]
  square i hi j hj := by
    have h := shuffle_product_boundary (singProduct F) i j (u (i + 1)) (v (j + 1))
    change lower (i + 1 + j) (geometricProduct F (i + 1) (j + 1) (u (i + 1)) (v (j + 1))) =
      ((Nat.succ_add i j).symm ▸ geometricProduct F i (j + 1) (lower i (u (i + 1))) (v (j + 1))) +
      geometricProduct F (i + 1) j (u (i + 1)) (lower j (v (j + 1))) at h
    rw [h, hu i hi, hv j hj, geometric_pair_left F f a hf, geometric_pair_right F g a hg,
      pair_transport, ← pair_add]

private theorem geometric_vertex {X Y Z : TopCat.{0}} (F : C(X × Y, Z)) (x : X) (y : Y) :
    geometricProduct F 0 0 (pointChain x) (pointChain y) = pointChain (F (x,y)) := by
  have h := shuffle_product_vertex (singProduct F)
    (TopCat.toSSetObj₀Equiv.symm x) (TopCat.toSSetObj₀Equiv.symm y)
  rw [singProduct_vertex F x y] at h
  exact h

set_option backward.isDefEq.respectTransparency true in
private theorem separately_odd_spheres_from_transfer {p q d : ℕ}
    {E H K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (bE : OrthonormalBasis (Fin (p + 1)) ℝ E) (bH : OrthonormalBasis (Fin (q + 1)) ℝ H)
    (bK : OrthonormalBasis (Fin (d + 1)) ℝ K) (hd : 0 < d)
    (transfer : ∀ (g : AxialGrid (antipode K) p q),
      ∃ c : (i : ℕ) → Chain (TopCat.of (UnitSphere K)) i,
        ChainTower (antipode K) (d + 1) c ∧ c 0 = g.chain 0 0)
    (F : C(UnitSphere E × UnitSphere H, UnitSphere K))
    (hf : ∀ x y, F (-x,y) = -F (x,y)) (hg : ∀ x y, F (x,-y) = -F (x,y)) : False := by
  obtain ⟨u, hu, ⟨x, hx⟩, _⟩ := sphere_canonical_tower p E bE
  obtain ⟨v, hv, ⟨y, hy⟩, _⟩ := sphere_canonical_tower q H bH
  let G : AxialGrid (antipode K) p q :=
    axialGrid (X := TopCat.of (UnitSphere E)) (Y := TopCat.of (UnitSphere H))
      (Z := TopCat.of (UnitSphere K)) F (antipode E) (antipode H) (antipode K) hf hg p q u v hu hv
  obtain ⟨c, hc, h0⟩ := transfer G
  refine sphere_no_longer_tower bK hd c hc ⟨F (x,y), h0.trans ?_⟩
  let P := geometricProduct (X := TopCat.of (UnitSphere E)) (Y := TopCat.of (UnitSphere H))
    (Z := TopCat.of (UnitSphere K)) F 0 0
  have hh : P (u 0) (v 0) = P (pointChain x) (pointChain y) := congrArg₂ P hx hy
  exact hh.trans (geometric_vertex (X := TopCat.of (UnitSphere E))
    (Y := TopCat.of (UnitSphere H)) (Z := TopCat.of (UnitSphere K)) F x y)

private theorem separates_odd_245_impossible
    (F : C(UnitSphere (EuclideanSpace ℝ (Fin 3)) × UnitSphere (EuclideanSpace ℝ (Fin 5)),
      UnitSphere (EuclideanSpace ℝ (Fin 6))))
    (hf : ∀ x y, F (-x,y) = -F (x,y)) (hg : ∀ x y, F (x,-y) = -F (x,y)) : False :=
  separately_odd_spheres_from_transfer (p := 2) (q := 4) (d := 5)
    (EuclideanSpace.basisFun (Fin 3) ℝ) (EuclideanSpace.basisFun (Fin 5) ℝ)
    (EuclideanSpace.basisFun (Fin 6) ℝ) (by decide) (fun g => g.tower24 _) F hf hg

private theorem separates_odd_346_impossible
    (F : C(UnitSphere (EuclideanSpace ℝ (Fin 4)) × UnitSphere (EuclideanSpace ℝ (Fin 5)),
      UnitSphere (EuclideanSpace ℝ (Fin 7))))
    (hf : ∀ x y, F (-x,y) = -F (x,y)) (hg : ∀ x y, F (x,-y) = -F (x,y)) : False :=
  separately_odd_spheres_from_transfer (p := 3) (q := 4) (d := 6)
    (EuclideanSpace.basisFun (Fin 4) ℝ) (EuclideanSpace.basisFun (Fin 5) ℝ)
    (EuclideanSpace.basisFun (Fin 7) ℝ) (by decide) (fun g => g.tower34 _) F hf hg


/-- A bilinear map of the given dimensions vanishes on a pair of nonzero inputs. -/
def ProductZeroObstruction (a b k : ℕ) : Prop :=
  ∀ B : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] EuclideanSpace ℝ (Fin b) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin k), ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ B x y = 0

private abbrev RealCoordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem bilinear_continuous {a b k : ℕ}
    (B : RealCoordinates a →ₗ[ℝ] RealCoordinates b →ₗ[ℝ] RealCoordinates k) :
    Continuous fun zw : RealCoordinates a × RealCoordinates b => B zw.1 zw.2 := by
  let e := EuclideanSpace.basisFun (Fin a) ℝ
  have h (zw : RealCoordinates a × RealCoordinates b) :
      B zw.1 zw.2 = ∑ i : Fin a, zw.1 i • B (e i) zw.2 := by
    calc
      B zw.1 zw.2 = B (∑ i, (e.toBasis.repr zw.1 i) • e.toBasis i) zw.2 := by
        rw [e.toBasis.sum_repr]
      _ = _ := by
        simp [e, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          EuclideanSpace.basisFun_toBasis]
  simp_rw [h]
  exact continuous_finsetSum _ (fun i _ => ((EuclideanSpace.proj i).continuous.comp continuous_fst).smul
    ((B (e i)).continuous_of_finiteDimensional.comp continuous_snd))

private theorem obstruction_from_spheres {a b k : ℕ}
    (hSphere : ∀ (F : C(UnitSphere (RealCoordinates a) × UnitSphere (RealCoordinates b),
          UnitSphere (RealCoordinates k))),
        (∀ x y, F (-x,y) = -F (x,y)) → (∀ x y, F (x,-y) = -F (x,y)) → False) :
    ProductZeroObstruction a b k := by
  intro B
  by_contra! h
  let G : UnitSphere (RealCoordinates a) × UnitSphere (RealCoordinates b) → RealCoordinates k :=
    fun xy => B xy.1.1 xy.2.1
  have hG : Continuous G := (bilinear_continuous B).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have h0 (xy : UnitSphere (RealCoordinates a) × UnitSphere (RealCoordinates b)) : G xy ≠ 0 := by
    have hx : (xy.1 : RealCoordinates a) ≠ 0 := by
      have hn := mem_sphere_zero_iff_norm.mp xy.1.property
      intro hh
      rw [hh, norm_zero] at hn
      exact zero_ne_one hn
    have hy : (xy.2 : RealCoordinates b) ≠ 0 := by
      have hn := mem_sphere_zero_iff_norm.mp xy.2.property
      intro hh
      rw [hh, norm_zero] at hn
      exact zero_ne_one hn
    exact h _ _ hx hy
  let F := TauCeti.normalizeToSphere G hG h0
  apply hSphere F
  · intro x y
    apply Subtype.ext
    change normalize (B (-(x : RealCoordinates a)) y.1) =
      -normalize (B x.1 y.1)
    simp
  · intro x y
    apply Subtype.ext
    change normalize (B x.1 (-(y : RealCoordinates b))) =
      -normalize (B x.1 y.1)
    simp

/-- Every real bilinear map from dimensions three and five to dimension six
vanishes at two nonzero inputs. -/
theorem product_zero_obstruction_3_5_6 :
    let evaluate := fun B : RealCoordinates 3 →ₗ[ℝ] RealCoordinates 5 →ₗ[ℝ] RealCoordinates 6 =>
      fun x y => B x y
    ∀ B, ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ evaluate B x y = 0 :=
  obstruction_from_spheres separates_odd_245_impossible

/-- Every real bilinear map from dimensions four and five to dimension seven
vanishes at two nonzero inputs. -/
theorem product_zero_obstruction_4_5_7 :
    let evaluate := fun B : RealCoordinates 4 →ₗ[ℝ] RealCoordinates 5 →ₗ[ℝ] RealCoordinates 7 =>
      fun x y => B x y
    ∀ B, ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ evaluate B x y = 0 :=
  obstruction_from_spheres separates_odd_346_impossible


end D5.S3.Topology.Antipodal.HopfStiefelLowDimensions
