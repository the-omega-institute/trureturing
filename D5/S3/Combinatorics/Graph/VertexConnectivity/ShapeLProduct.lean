/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLProduct
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/ShapeLProduct
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [lake/module/D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL]
   utility: none
   digest: A regular shape (L) product graph with a six-vertex separating set. -/

import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL

/-!
# Product witnesses for shape (L)

Two copies of a triangle times a clique have six common boundary vertices.
Each boundary vertex joins the fiber of its triangle coordinate in both copies.
The two copies are separated by deleting the boundary.
-/

set_option autoImplicit false

universe u

namespace D5.S3.Combinatorics.Graph.VertexConnectivity

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility (connectivity_le_cut vertexConnectivity)

private abbrev ProductVertex (s : ℕ) := ULift.{u} (Fin 2) × Fin 3 × Fin s
private abbrev BoundaryVertex := Fin 3 × Fin 2
private abbrev EvenDegreeVertex (s : ℕ) := ProductVertex.{u} s ⊕ BoundaryVertex

variable {s : ℕ}

private def productAdj : (EvenDegreeVertex.{u} s) → (EvenDegreeVertex.{u} s) → Prop
  | .inl x, .inl y => x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2
  | .inl x, .inr z => x.2.1 = z.1
  | .inr z, .inl x => x.2.1 = z.1
  | .inr _, .inr _ => False

private def productGraph : SimpleGraph (EvenDegreeVertex.{u} s) where
  Adj := productAdj
  symm.symm := by
    intro x y h
    cases x <;> cases y
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    · exact h
    · exact h
    · exact h
  loopless.irrefl := by
    intro x
    cases x with
    | inl x => exact fun h => h.2.1 rfl
    | inr _ => exact id

private instance productDecidableRel : DecidableRel (productAdj.{u} (s := s)) :=
  fun x y => match x, y with
  | .inl x, .inl y =>
    inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2))
  | .inl x, .inr z => inferInstanceAs (Decidable (x.2.1 = z.1))
  | .inr z, .inl x => inferInstanceAs (Decidable (x.2.1 = z.1))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

private instance productDecidableAdj : DecidableRel (productGraph.{u} (s := s)).Adj :=
  productDecidableRel

private def productSide : Finset (EvenDegreeVertex.{u} s) :=
  univ.filter fun v => v.isLeft = true

@[simp] private theorem product_mem_U (x : ProductVertex.{u} s) : .inl x ∈ productSide := by
  simp [productSide]

@[simp] private theorem boundary_not_mem_U (z : BoundaryVertex) :
    .inr z ∉ productSide.{u} (s := s) := by
  simp [productSide]

private theorem mem_U_iff (v : EvenDegreeVertex.{u} s) :
    v ∈ productSide ↔ ∃ x : ProductVertex.{u} s, v = .inl x := by
  cases v <;> simp

private theorem not_mem_U_iff (v : EvenDegreeVertex.{u} s) :
    v ∉ productSide ↔ ∃ z : BoundaryVertex, v = .inr z := by
  cases v <;> simp

private def productIso (copies : Equiv.Perm (ULift.{u} (Fin 2))) (p : Equiv.Perm (Fin 3))
    (q : Equiv.Perm (Fin s)) (b : Equiv.Perm (Fin 2)) :
    productGraph.{u} (s := s) ≃g productGraph.{u} (s := s) where
  toEquiv := Equiv.sumCongr (Equiv.prodCongr copies (Equiv.prodCongr p q)) (Equiv.prodCongr p b)
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [productGraph, productAdj]

private theorem product_internal_trans (u v x y : ProductVertex.{u} s)
    (huv : productAdj (.inl u) (.inl v)) (hxy : productAdj (.inl x) (.inl y)) :
    ∃ f : productGraph.{u} (s := s) ≃g productGraph.{u} (s := s),
      f (.inl u) = .inl x ∧ f (.inl v) = .inl y := by
  obtain ⟨huv₀, huv₁, huv₂⟩ := huv
  obtain ⟨hxy₀, hxy₁, hxy₂⟩ := hxy
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair ![u.2.1, v.2.1] ![x.2.1, y.2.1]
    (Matrix.injective_pair_iff_ne.mpr huv₁) (Matrix.injective_pair_iff_ne.mpr hxy₁)
  obtain ⟨q, hq⟩ := Equiv.Perm.exists_extending_pair ![u.2.2, v.2.2] ![x.2.2, y.2.2]
    (Matrix.injective_pair_iff_ne.mpr huv₂) (Matrix.injective_pair_iff_ne.mpr hxy₂)
  have hp₁ : p u.2.1 = x.2.1 := hp 0
  have hp₂ : p v.2.1 = y.2.1 := hp 1
  have hq₁ : q u.2.2 = x.2.2 := hq 0
  have hq₂ : q v.2.2 = y.2.2 := hq 1
  refine ⟨productIso (Equiv.swap u.1 x.1) p q (Equiv.refl _), ?_, ?_⟩
  · change Sum.inl (Equiv.swap u.1 x.1 u.1, p u.2.1, q u.2.2) = Sum.inl x
    simp [hp₁, hq₁]
  · change Sum.inl (Equiv.swap u.1 x.1 v.1, p v.2.1, q v.2.2) = Sum.inl y
    simp [← huv₀, hxy₀, hp₂, hq₂]

private theorem product_cross_trans (u x : ProductVertex.{u} s) (w z : BoundaryVertex)
    (huw : productAdj (.inl u) (.inr w)) (hxz : productAdj (.inl x) (.inr z)) :
    ∃ f : productGraph.{u} (s := s) ≃g productGraph.{u} (s := s),
      f (.inl u) = .inl x ∧ f (.inr w) = .inr z := by
  change u.2.1 = w.1 at huw
  change x.2.1 = z.1 at hxz
  let p := Equiv.swap u.2.1 x.2.1
  refine ⟨productIso (Equiv.swap u.1 x.1) p (Equiv.swap u.2.2 x.2.2)
    (Equiv.swap w.2 z.2), ?_, ?_⟩
  · change Sum.inl (Equiv.swap u.1 x.1 u.1, p u.2.1, Equiv.swap u.2.2 x.2.2 u.2.2) = Sum.inl x
    simp [p]
  · change Sum.inr (p w.1, Equiv.swap w.2 z.2 w.2) = Sum.inr z
    simp [p, ← huw, hxz]

private abbrev commonNeighborCount (x y : EvenDegreeVertex.{u} s) : ℕ :=
  (productGraph.neighborFinset x ∩ productGraph.neighborFinset y).card

private theorem commonNeighborCount_map (f : productGraph.{u} (s := s) ≃g productGraph.{u} (s := s))
    (x y : EvenDegreeVertex.{u} s) : commonNeighborCount x y = commonNeighborCount (f x) (f y) := by
  apply card_equiv f.toEquiv
  intro z
  change z ∈ _ ↔ f z ∈ _
  simp only [mem_inter, mem_neighborFinset, f.map_adj_iff]

private theorem product_internal_commonNeighbors (x y : ProductVertex.{u} s)
    (hxy : productAdj (.inl x) (.inl y)) : commonNeighborCount (.inl x) (.inl y) = s - 2 := by
  obtain ⟨hcopy, hcolor, hcoord⟩ := hxy
  let colors := ((univ : Finset (Fin 3)).erase x.2.1).erase y.2.1
  let coords := ((univ : Finset (Fin s)).erase x.2.2).erase y.2.2
  have hcommon : productGraph.neighborFinset (.inl x) ∩ productGraph.neighborFinset (.inl y) =
      (({x.1} ×ˢ (colors ×ˢ coords)).disjSum ∅) := by
    ext z
    cases z with
    | inl z =>
      simp only [mem_inter, mem_neighborFinset, inl_mem_disjSum, mem_product, mem_singleton,
        colors, coords, mem_erase, mem_univ, and_true]
      change (x.1 = z.1 ∧ x.2.1 ≠ z.2.1 ∧ x.2.2 ≠ z.2.2) ∧
        (y.1 = z.1 ∧ y.2.1 ≠ z.2.1 ∧ y.2.2 ≠ z.2.2) ↔ _
      rw [← hcopy]
      simp only [eq_comm (a := x.1), ne_comm (a := x.2.1), ne_comm (a := y.2.1),
        ne_comm (a := x.2.2), ne_comm (a := y.2.2)]
      tauto
    | inr z =>
      simp only [mem_inter, mem_neighborFinset, inr_mem_disjSum, notMem_empty, iff_false]
      change ¬ (x.2.1 = z.1 ∧ y.2.1 = z.1)
      exact fun ⟨hx, hy⟩ => hcolor (hx.trans hy.symm)
  change (productGraph.neighborFinset (.inl x) ∩ productGraph.neighborFinset (.inl y)).card = _
  rw [hcommon, card_disjSum, card_empty, add_zero, card_product, card_singleton, one_mul,
    card_product]
  have hcolors : colors.card = 1 := by
    simp [colors, card_erase_of_mem (show y.2.1 ∈ (univ : Finset (Fin 3)).erase x.2.1 by
      simp [hcolor.symm]), card_erase_of_mem (mem_univ _)]
  have hcoords : coords.card = s - 2 := by
    simp [coords, card_erase_of_mem (show y.2.2 ∈ (univ : Finset (Fin s)).erase x.2.2 by
      simp [hcoord.symm]), card_erase_of_mem (mem_univ _), Nat.sub_sub]
  rw [hcolors, hcoords, one_mul]

private theorem product_cross_commonNeighbors (x : ProductVertex.{u} s) (z : BoundaryVertex)
    (hxz : productAdj (.inl x) (.inr z)) : commonNeighborCount (.inl x) (.inr z) = 0 := by
  change x.2.1 = z.1 at hxz
  apply card_eq_zero.mpr
  ext w
  simp only [mem_inter, mem_neighborFinset, notMem_empty, iff_false]
  cases w with
  | inl w =>
    change ¬ ((x.1 = w.1 ∧ x.2.1 ≠ w.2.1 ∧ x.2.2 ≠ w.2.2) ∧ w.2.1 = z.1)
    exact fun ⟨hw, hcolor⟩ => hw.2.1 (hxz.trans hcolor.symm)
  | inr _ => exact fun h => h.2

private theorem product_has_internal_neighbor (hs : 2 ≤ s) (x : ProductVertex.{u} s) :
    ∃ y : ProductVertex.{u} s, productAdj (.inl x) (.inl y) := by
  have : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr hs
  obtain ⟨i, hi⟩ := exists_ne x.2.1
  obtain ⟨j, hj⟩ := exists_ne x.2.2
  exact ⟨(x.1, i, j), rfl, hi.symm, hj.symm⟩

private theorem productSide_iff (hs : 3 ≤ s) (x : EvenDegreeVertex.{u} s) :
    x ∈ productSide ↔ ∃ y, productGraph.Adj x y ∧ commonNeighborCount x y = s - 2 := by
  cases x with
  | inl x =>
    obtain ⟨y, hxy⟩ := product_has_internal_neighbor (by omega) x
    exact ⟨fun _ => ⟨.inl y, hxy, product_internal_commonNeighbors x y hxy⟩,
      fun _ => product_mem_U x⟩
  | inr z =>
    refine ⟨fun h => (boundary_not_mem_U z h).elim, ?_⟩
    rintro ⟨y, hzy, hcount⟩
    cases y with
    | inl y =>
      have hzero := product_cross_commonNeighbors y z hzy
      have heq : commonNeighborCount (.inr z) (.inl y) = commonNeighborCount (.inl y) (.inr z) :=
        congrArg Finset.card (inter_comm _ _)
      omega
    | inr _ => exact hzy.elim

private abbrev productZero (hs : 0 < s) : ProductVertex.{u} s := (⟨0⟩, 0, ⟨0, hs⟩)
private abbrev boundaryZero : BoundaryVertex := (0, 0)

private theorem product_shape (hs : 3 ≤ s) : ShapeL (productGraph.{u} (s := s)) productSide := by
  constructor
  · intro f x
    simp only [productSide_iff hs]
    constructor
    · rintro ⟨y, hxy, hcount⟩
      refine ⟨f.symm y, f.map_adj_iff.mp (by simpa using hxy), ?_⟩
      have hmap := commonNeighborCount_map f x (f.symm y)
      simpa only [RelIso.apply_symm_apply] using hmap.trans
        (show commonNeighborCount (f x) (f (f.symm y)) = s - 2 by simpa using hcount)
    · rintro ⟨y, hxy, hcount⟩
      exact ⟨f y, f.map_adj_iff.mpr hxy, (commonNeighborCount_map f x y).symm.trans hcount⟩
  · intro x y h
    by_cases hx : x ∈ productSide
    · obtain ⟨x, rfl⟩ := (mem_U_iff x).mp hx
      obtain ⟨y, rfl⟩ := (mem_U_iff y).mp (h.mp hx)
      refine ⟨productIso (Equiv.swap x.1 y.1) (Equiv.swap x.2.1 y.2.1)
        (Equiv.swap x.2.2 y.2.2) (Equiv.refl _), ?_⟩
      change Sum.inl (Equiv.swap x.1 y.1 x.1, Equiv.swap x.2.1 y.2.1 x.2.1,
        Equiv.swap x.2.2 y.2.2 x.2.2) = Sum.inl y
      simp
    · obtain ⟨x, rfl⟩ := (not_mem_U_iff x).mp hx
      obtain ⟨y, rfl⟩ := (not_mem_U_iff y).mp (fun hy => hx (h.mpr hy))
      refine ⟨productIso (Equiv.refl _) (Equiv.swap x.1 y.1) (Equiv.refl _)
        (Equiv.swap x.2 y.2), ?_⟩
      change Sum.inr (Equiv.swap x.1 y.1 x.1, Equiv.swap x.2 y.2 x.2) = Sum.inr y
      simp
  · intro x y hx hy
    obtain ⟨_, rfl⟩ := (not_mem_U_iff x).mp hx
    obtain ⟨_, rfl⟩ := (not_mem_U_iff y).mp hy
    exact id
  · let x := productZero (s := s) (by omega)
    obtain ⟨y, hxy⟩ := product_has_internal_neighbor (by omega) x
    exact ⟨.inl x, product_mem_U _, .inl y, product_mem_U _, hxy⟩
  · exact ⟨.inl (productZero (by omega)), product_mem_U _, .inr boundaryZero,
      boundary_not_mem_U _, rfl⟩
  · intro u v x y hu hv hx hy huv hxy
    obtain ⟨u, rfl⟩ := (mem_U_iff u).mp hu
    obtain ⟨v, rfl⟩ := (mem_U_iff v).mp hv
    obtain ⟨x, rfl⟩ := (mem_U_iff x).mp hx
    obtain ⟨y, rfl⟩ := (mem_U_iff y).mp hy
    obtain ⟨f, hf⟩ := product_internal_trans u v x y huv hxy
    exact ⟨f, Or.inl hf⟩
  · intro u w x z hu hw hx hz huw hxz
    obtain ⟨u, rfl⟩ := (mem_U_iff u).mp hu
    obtain ⟨w, rfl⟩ := (not_mem_U_iff w).mp hw
    obtain ⟨x, rfl⟩ := (mem_U_iff x).mp hx
    obtain ⟨z, rfl⟩ := (not_mem_U_iff z).mp hz
    exact product_cross_trans u x w z huw hxz

private theorem product_connected (hs : 2 ≤ s) : (productGraph.{u} (s := s)).Connected := by
  have : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.mpr hs
  refine (connected_iff_exists_forall_reachable (G := productGraph)).mpr ⟨.inr boundaryZero, ?_⟩
  have hproduct (x : ProductVertex.{u} s) :
      productGraph.Reachable (.inr boundaryZero) (.inl x) := by
    by_cases hlabel : x.2.1 = 0
    · have hadj : productGraph.Adj (.inr boundaryZero) (.inl x) := hlabel
      exact hadj.reachable
    · obtain ⟨j, hj⟩ := exists_ne x.2.2
      let y : ProductVertex.{u} s := (x.1, 0, j)
      exact (show productGraph.Adj (.inr boundaryZero) (.inl y) from rfl).reachable.trans
        (show productGraph.Adj (.inl y) (.inl x) from ⟨rfl, Ne.symm hlabel, hj⟩).reachable
  rintro (x | z)
  · exact hproduct x
  · let x : ProductVertex.{u} s := (⟨0⟩, z.1, ⟨0, by omega⟩)
    exact (hproduct x).trans
      (show productGraph.Adj (.inl x) (.inr z) from rfl).reachable

private theorem product_regular (hs : 0 < s) :
    ∀ v, (productGraph.{u} (s := s)).degree v = 2 * s := by
  rintro (x | z)
  · let colors := (univ : Finset (Fin 3)).erase x.2.1
    let coords := (univ : Finset (Fin s)).erase x.2.2
    have hN : productGraph.neighborFinset (.inl x) =
        ({x.1} ×ˢ (colors ×ˢ coords)).disjSum ({x.2.1} ×ˢ univ) := by
      ext v
      cases v with
      | inl v =>
        simp only [mem_neighborFinset, inl_mem_disjSum, mem_product, mem_singleton, colors,
          coords, mem_erase, mem_univ, and_true]
        change (x.1 = v.1 ∧ x.2.1 ≠ v.2.1 ∧ x.2.2 ≠ v.2.2) ↔ _
        rw [eq_comm (a := x.1), ne_comm (a := x.2.1), ne_comm (a := x.2.2)]
      | inr v =>
        simp only [mem_neighborFinset, inr_mem_disjSum, mem_product, mem_singleton, mem_univ,
          and_true]
        exact eq_comm
    rw [← card_neighborFinset_eq_degree, hN, card_disjSum]
    have hcolors : colors.card = 2 := by simp [colors, card_erase_of_mem (mem_univ _)]
    have hcoords : coords.card = s - 1 := by simp [coords, card_erase_of_mem (mem_univ _)]
    simp only [card_product, card_singleton, one_mul, hcolors, hcoords, card_univ, Fintype.card_fin]
    omega
  · have hN : (productGraph.{u} (s := s)).neighborFinset (.inr z) =
        (univ ×ˢ ({z.1} ×ˢ univ)).disjSum ∅ := by
      ext v
      cases v with
      | inl v =>
        simp only [mem_neighborFinset, inl_mem_disjSum, mem_product, mem_univ, mem_singleton,
          true_and, and_true]
        rfl
      | inr v =>
        simp only [mem_neighborFinset, inr_mem_disjSum, notMem_empty, iff_false]
        exact id
    rw [← card_neighborFinset_eq_degree, hN, card_disjSum]
    simp

private theorem product_cut (hs : 0 < s) : vertexConnectivity (productGraph.{u} (s := s)) ≤ 6 := by
  let A : Finset (EvenDegreeVertex.{u} s) :=
    ({(⟨0⟩ : ULift (Fin 2))} ×ˢ (univ ×ˢ univ)).disjSum ∅
  let W : Finset (EvenDegreeVertex.{u} s) := (∅ : Finset (ProductVertex s)).disjSum univ
  have hA : A.Nonempty := ⟨.inl (productZero hs), by simp [A, productZero]⟩
  have hfar : (opposite productGraph A).Nonempty := by
    refine ⟨.inl (⟨1⟩, 0, ⟨0, hs⟩), mem_opposite.mpr ?_⟩
    rw [mem_closure]
    rintro (h | ⟨a, ha, h⟩)
    · simp [A] at h
    · cases a with
      | inl a =>
        have ha₀ : a.1 = ⟨0⟩ := by
          simpa only [A, inl_mem_disjSum, mem_product, mem_singleton, mem_univ, and_true] using ha
        have hadj : a.1 = ⟨1⟩ := h.1
        exact (by decide : (⟨0⟩ : ULift (Fin 2)) ≠ ⟨1⟩) (ha₀.symm.trans hadj)
      | inr a => simp [A] at ha
  have hb : boundary productGraph A = W := by
    ext v
    rw [mem_boundary]
    cases v with
    | inl v =>
      simp only [W, inl_mem_disjSum, notMem_empty, iff_false]
      rintro ⟨hv, a, ha, hadj⟩
      cases a with
      | inl a =>
        have ha₀ : a.1 = ⟨0⟩ := by
          simpa only [A, inl_mem_disjSum, mem_product, mem_singleton, mem_univ, and_true] using ha
        have hv₀ : v.1 = ⟨0⟩ := (show a.1 = v.1 from hadj.1).symm.trans ha₀
        exact hv (by
          simpa only [A, inl_mem_disjSum, mem_product, mem_singleton, mem_univ, and_true]
            using hv₀)
      | inr a => simp [A] at ha
    | inr z =>
      simp only [W, inr_mem_disjSum, mem_univ, iff_true]
      exact ⟨by simp [A], .inl (⟨0⟩, z.1, ⟨0, hs⟩), by simp [A], rfl⟩
  have hcard : W.card = 6 := by simp [W]
  have hle := connectivity_le_cut productGraph (hb ▸ boundary_separates hA hfar)
  simpa only [hcard] using hle

/-- Two copies of the categorical product of a triangle and an `s`-vertex clique,
attached to six boundary vertices, give a connected `2 * s`-regular shape (L) graph
with vertex connectivity at most six. -/
theorem exists_product_shapeL {s : ℕ} (hs : 3 ≤ s) :
    ∃ (G : SimpleGraph ((ULift.{u} (Fin 2) × Fin 3 × Fin s) ⊕ (Fin 3 × Fin 2)))
      (U : Finset ((ULift.{u} (Fin 2) × Fin 3 × Fin s) ⊕ (Fin 3 × Fin 2)))
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 2 * s) ∧ vertexConnectivity G ≤ 6 := by
  exact ⟨productGraph, productSide, productDecidableAdj, product_shape hs,
    product_connected (by omega), product_regular (by omega), product_cut (by omega)⟩

end D5.S3.Combinatorics.Graph.VertexConnectivity
