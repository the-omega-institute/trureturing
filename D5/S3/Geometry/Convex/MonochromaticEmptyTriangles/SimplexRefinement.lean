/- GID: D5/S3/Geometry/Convex/MonochromaticEmptyTriangles/SimplexRefinement
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Hull]
   utility: none
   digest: A nested edge chain refines a three-vertex cell and retains the outer incidences. -/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all D5.S3.Geometry.Convex.MonochromaticEmptyTriangles.SlopeGeometry
import all D5.S3.Geometry.Convex.MonochromaticEmptyTriangles.AnchoredFans
import all D5.S3.Geometry.Convex.MonochromaticEmptyTriangles.SimplexChains

/-! A nested edge chain refines a three-vertex cell and retains the outer incidences. -/

namespace OrderTriangle

open SlopeFan

private noncomputable def vertices (v : Fin 3 → Pt) : Finset Pt := by
  classical
  exact Finset.univ.image v

@[simp] private theorem mem_vertices {v : Fin 3 → Pt} {x : Pt} :
    x ∈ vertices v ↔ ∃ j, v j = x := by
  classical
  simp [vertices]

@[simp] private theorem coe_vertices (v : Fin 3 → Pt) : (vertices v : Set Pt) = Set.range v := by
  ext x
  exact mem_vertices

private theorem vertices_card {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v) : (vertices v).card = 3 := by
  classical
  rw [vertices, Finset.card_image_of_injective _ hv.injective]
  simp

@[simp] private theorem mem_child_vertices {v : Fin 3 → Pt} {q : InteriorWeights} {i : Fin 3} {x : Pt} :
    x ∈ vertices (child v q i) ↔ x = location v q ∨ ∃ j, j ≠ i ∧ v j = x := by
  rw [mem_vertices]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j = i
    · left
      simpa [child, hji] using hj.symm
    · right
      exact ⟨j, hji, by simpa [child, hji] using hj⟩
  · rintro (rfl | ⟨j, hji, hj⟩)
    · exact ⟨i, by simp [child]⟩
    · exact ⟨j, by simpa [child, hji] using hj⟩

private theorem child_vertices_injective {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) : Function.Injective (fun i => vertices (child v q i)) := by
  intro i j h
  by_contra hij
  have hm : v i ∈ vertices (child v q j) := mem_child_vertices.mpr (Or.inr ⟨i, hij, rfl⟩)
  change vertices (child v q i) = vertices (child v q j) at h
  rw [← h] at hm
  exact (vertex_mem_child_iff hv q i i).mp
    (subset_convexHull ℝ _ (coe_vertices _ ▸ hm : v i ∈ Set.range (child v q i))) rfl

private noncomputable def children (v : Fin 3 → Pt) (q : InteriorWeights) : Finset (Finset Pt) := by
  classical
  exact Finset.univ.image (fun i => vertices (child v q i))

@[simp] private theorem mem_children {v : Fin 3 → Pt} {q : InteriorWeights} {T : Finset Pt} :
    T ∈ children v q ↔ ∃ i, vertices (child v q i) = T := by
  classical
  simp [children]

private theorem children_card {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v) (q : InteriorWeights) :
    (children v q).card = 3 := by
  classical
  rw [children, Finset.card_image_of_injective _ (child_vertices_injective hv q)]
  simp

private theorem children_cover {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) {p : Pt} (hp : p ∈ convexHull ℝ (vertices v : Set Pt)) :
    ∃ C ∈ children v q, p ∈ convexHull ℝ (C : Set Pt) := by
  rw [coe_vertices, child_hulls_cover hv q] at hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  exact ⟨_, mem_children.mpr ⟨i, rfl⟩, coe_vertices _ ▸ hi⟩

private theorem point_on_segment_eq_endpoint {X : Finset Pt} (hX : GeneralCloud X) {a b p : Pt}
    (ha : a ∈ X) (hb : b ∈ X) (hp : p ∈ X) (hab : a ≠ b)
    (hs : p ∈ segment ℝ a b) : p = a ∨ p = b := by
  by_contra! he
  apply hX ha hb hp hab he.1.symm he.2.symm
  have hspan : p ∈ affineSpan ℝ ({a, b} : Set Pt) :=
    convexHull_subset_affineSpan _ (segment_subset_convexHull (by simp) (by simp) hs)
  have hc := collinear_insert_of_mem_affineSpan_pair hspan
  exact hc.subset (by intro x hx; simpa only [Set.mem_insert_iff, Set.mem_singleton_iff,
    or_left_comm, or_comm, or_assoc] using hx)

private theorem children_separate {X : Finset Pt} (hX : GeneralCloud X) {v : Fin 3 → Pt}
    (hv : AffineIndependent ℝ v) (q : InteriorWeights)
    (hvertices : vertices v ⊆ X) (hq : location v q ∈ X)
    {C D : Finset Pt} (hC : C ∈ children v q) (hD : D ∈ children v q) (hne : C ≠ D)
    {p : Pt} (hp : p ∈ X) (hpC : p ∈ convexHull ℝ (C : Set Pt))
    (hpD : p ∈ convexHull ℝ (D : Set Pt)) : p ∈ C ∧ p ∈ D := by
  obtain ⟨i, rfl⟩ := mem_children.mp hC
  obtain ⟨j, rfl⟩ := mem_children.mp hD
  have hij : i ≠ j := fun h => hne (congrArg (fun k => vertices (child v q k)) h)
  obtain ⟨k, hki, hkj⟩ := third_index i j hij
  rw [coe_vertices] at hpC hpD
  have hs := child_intersection_segment hv q hij hki hkj hpC hpD
  rcases point_on_segment_eq_endpoint hX hq (hvertices (mem_vertices.mpr ⟨k, rfl⟩))
    hp (center_not_vertex hv q k) hs with rfl | rfl
  · exact ⟨mem_child_vertices.mpr (Or.inl rfl), mem_child_vertices.mpr (Or.inl rfl)⟩
  · exact ⟨mem_child_vertices.mpr (Or.inr ⟨k, hki, rfl⟩),
      mem_child_vertices.mpr (Or.inr ⟨k, hkj, rfl⟩)⟩

private theorem child_hull_uses_old_vertices {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) (i : Fin 3) {p : Pt} (hp : p ∈ vertices v)
    (hpC : p ∈ convexHull ℝ (vertices (child v q i) : Set Pt)) :
    p ∈ vertices (child v q i) := by
  obtain ⟨j, rfl⟩ := mem_vertices.mp hp
  rw [coe_vertices] at hpC
  exact mem_child_vertices.mpr (Or.inr ⟨j, (vertex_mem_child_iff hv q i j).mp hpC, rfl⟩)

private noncomputable def splitCells (cells : Finset (Finset Pt)) (v : Fin 3 → Pt)
    (q : InteriorWeights) : Finset (Finset Pt) := by
  classical
  exact cells.erase (vertices v) ∪ children v q

private theorem split_cell_cover {X R B : Finset Pt} {A : Set Pt}
    (hX : GeneralCloud X) (hR : R ⊆ X) (hB : B ⊆ R)
    (D : CellCover X R B A) {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (hparent : vertices v ∈ D.cells) (q : InteriorWeights)
    (hqR : location v q ∈ R) (hqB : location v q ∉ B)
    (hanchor : ∀ i, ∃ j, j ≠ i ∧ v j ∈ A) :
    ∃ E : CellCover X R (insert (location v q) B) A,
      E.cells = splitCells D.cells v q ∧ E.cells.card = D.cells.card + 2 := by
  classical
  let old := D.cells.erase (vertices v)
  let K := children v q
  let cells := splitCells D.cells v q
  have hOld (C : Finset Pt) (hC : C ∈ old) : C ∈ D.cells := (Finset.mem_erase.mp hC).2
  have hOld_ne (C : Finset Pt) (hC : C ∈ old) : C ≠ vertices v := (Finset.mem_erase.mp hC).1
  have hPrim : vertices v ⊆ X := (D.vertices _ hparent).trans (hB.trans hR)
  have hCenters (C : Finset Pt) (hC : C ∈ K) : location v q ∈ C := by
    obtain ⟨i, rfl⟩ := mem_children.mp hC
    exact mem_child_vertices.mpr (Or.inl rfl)
  have hdisj : Disjoint old K := Finset.disjoint_left.mpr fun C hC hCK =>
    hqB (D.vertices C (hOld C hC) (hCenters C hCK))
  have hnewcount : cells.card = D.cells.card + 2 := by
    change (old ∪ K).card = D.cells.card + 2
    rw [Finset.card_union_of_disjoint hdisj]
    have hco : old.card = D.cells.card - 1 := Finset.card_erase_of_mem hparent
    have hck : K.card = 3 := children_card hv q
    have hpos : 0 < D.cells.card := Finset.card_pos.mpr ⟨_, hparent⟩
    omega
  have hnew_vertices (C : Finset Pt) (hc : C ∈ K) : C ⊆ insert (location v q) B := by
    obtain ⟨i, rfl⟩ := mem_children.mp hc
    intro x hx
    rcases mem_child_vertices.mp hx with he | ⟨j, _, rfl⟩
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert_of_mem (D.vertices _ hparent (mem_vertices.mpr ⟨j, rfl⟩))
  have hmix {C E : Finset Pt} (hc : C ∈ old) (he : E ∈ K) {p : Pt} (hp : p ∈ X)
      (hpC : p ∈ convexHull ℝ (C : Set Pt)) (hpE : p ∈ convexHull ℝ (E : Set Pt)) : p ∈ C ∧ p ∈ E := by
    obtain ⟨i, rfl⟩ := mem_children.mp he
    have hmem' : p ∈ convexHull ℝ (Set.range v) := child_hull_subset q i (coe_vertices _ ▸ hpE)
    have hmem := D.separate C (hOld C hc) (vertices v) hparent (hOld_ne C hc) p hp hpC
      (coe_vertices _ ▸ hmem')
    exact ⟨hmem.1, child_hull_uses_old_vertices hv q i hmem.2 hpE⟩
  refine ⟨⟨cells, ?_, ?_, ?_, ?_, ?_⟩, rfl, hnewcount⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · exact (D.vertices C (hOld C hC)).trans (Finset.subset_insert _ _)
    · exact hnew_vertices C hC
  · intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · exact D.card_three C (hOld C hC)
    · obtain ⟨i, rfl⟩ := mem_children.mp hC
      exact vertices_card (child_independent hv q i)
  · intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · exact D.incident C (hOld C hC)
    · obtain ⟨i, rfl⟩ := mem_children.mp hC
      obtain ⟨j, hji, hjA⟩ := hanchor i
      exact ⟨v j, mem_child_vertices.mpr (Or.inr ⟨j, hji, rfl⟩), hjA⟩
  · intro p hp hpB
    obtain ⟨C, hC, hpC⟩ := D.covers p hp (fun h => hpB (Finset.mem_insert_of_mem h))
    by_cases he : C = vertices v
    · subst C
      obtain ⟨E, hE, hpE⟩ := children_cover hv q hpC
      exact ⟨E, Finset.mem_union.mpr (Or.inr hE), hpE⟩
    · exact ⟨C, Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨he, hC⟩)), hpC⟩
  · intro C hC E hE hne p hp hpC hpE
    rcases Finset.mem_union.mp hC with hC | hC <;> rcases Finset.mem_union.mp hE with hE | hE
    · exact D.separate C (hOld C hC) E (hOld E hE) hne p hp hpC hpE
    · exact hmix hC hE hp hpC hpE
    · exact (hmix hE hC hp hpE hpC).symm
    · exact children_separate hX hv q hPrim (hR hqR) hC hE hne hp hpC hpE

private theorem interior_child_of_relation {X : Finset Pt} (hX : GeneralCloud X) {v : Fin 3 → Pt}
    (hv : AffineIndependent ℝ v) (hvertices : vertices v ⊆ X)
    {p q : InteriorWeights} {i : Fin 3} (hp : location v p ∈ X) (hq : location v q ∈ X)
    (hpq : location v p ≠ location v q) (h : relation i p q) :
    ∃ w : InteriorWeights, location (child v q i) w = location v p := by
  apply interior_weights_in_child v
  intro j hji
  have hle := relation_iff_min.mp h
  apply lt_of_le_of_ne (hle j)
  intro he
  have hmax (k : Fin 3) : p.weight j / q.weight j ≤ p.weight k / q.weight k := by
    rw [← he]
    exact hle k
  have hi : location v p ∈ convexHull ℝ (Set.range (child v q i)) :=
    (mem_child_iff hv q i (fun j => (p.pos j).le) p.total).2 hle
  have hj : location v p ∈ convexHull ℝ (Set.range (child v q j)) :=
    (mem_child_iff hv q j (fun j => (p.pos j).le) p.total).2 hmax
  obtain ⟨k, hki, hkj⟩ := third_index i j hji.symm
  have hs := child_intersection_segment hv q hji.symm hki hkj hi hj
  rcases point_on_segment_eq_endpoint hX hq (hvertices (mem_vertices.mpr ⟨k, rfl⟩))
    hp (center_not_vertex hv q k) hs with hc | hc
  · exact hpq hc
  · exact center_not_vertex hv p k hc

end OrderTriangle

namespace OrderTriangle

open SlopeFan

private def NestedOnEdge (i : Fin 3) : (Fin 3 → Pt) → List Pt → Prop
  | _, [] => True
  | v, p :: tail => ∃ q : InteriorWeights, location v q = p ∧ NestedOnEdge i (child v q i) tail

private theorem child_twice {v : Fin 3 → Pt} {p q w : InteriorWeights} {i : Fin 3}
    (h : location (child v q i) w = location v p) :
    child (child v q i) w i = child v p i := by
  funext j
  by_cases he : j = i
  · simp [child, he, h]
  · simp [child, he]

private theorem nested_after_first {X : Finset Pt} (hX : GeneralCloud X)
    {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v) (hvertices : vertices v ⊆ X)
    (i : Fin 3) (tail : List InteriorWeights) (q : InteriorWeights)
    (hnodup : ((q :: tail).map (location v)).Nodup)
    (hXpoints : ∀ p ∈ q :: tail, location v p ∈ X)
    (hchain : (q :: tail).Pairwise (fun a b => relation i b a)) :
    NestedOnEdge i (child v q i) (tail.map (location v)) := by
  induction tail generalizing q with
  | nil => trivial
  | cons p rest ih =>
    have hnodup₀ : location v q ∉ (p :: rest).map (location v) :=
      (List.nodup_cons.mp hnodup).1
    have hpq : location v p ≠ location v q := by
      intro he
      apply hnodup₀
      rw [← he]
      simp
    have h₁ := (List.pairwise_cons.mp hchain).1 p (by simp)
    have h₂ := (List.pairwise_cons.mp hchain).2
    obtain ⟨w, hw⟩ := interior_child_of_relation hX hv hvertices (hXpoints p (by simp))
      (hXpoints q (by simp)) hpq h₁
    change ∃ w : InteriorWeights, location (child v q i) w = location v p ∧
      NestedOnEdge i (child (child v q i) w i) (rest.map (location v))
    refine ⟨w, hw, ?_⟩
    rw [child_twice hw]
    exact ih p (List.nodup_cons.mp hnodup).2 (fun a ha => hXpoints a (List.mem_cons_of_mem _ ha)) h₂

private theorem nested_of_weight_chain {X : Finset Pt} (hX : GeneralCloud X)
    {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v) (hvertices : vertices v ⊆ X)
    (i : Fin 3) (chain : List InteriorWeights)
    (hnodup : (chain.map (location v)).Nodup)
    (hXpoints : ∀ p ∈ chain, location v p ∈ X)
    (hchain : chain.Pairwise (fun a b => relation i b a)) :
    NestedOnEdge i v (chain.map (location v)) := by
  cases chain with
  | nil => trivial
  | cons q tail =>
    exact ⟨q, rfl, nested_after_first hX hv hvertices i tail q hnodup hXpoints hchain⟩

private theorem insert_nested_chain {X R : Finset Pt} {A : Set Pt}
    (hX : GeneralCloud X) (hR : R ⊆ X) (i l r : Fin 3)
    (hlr : l ≠ r) (hli : l ≠ i) (hri : r ≠ i)
    (path : List Pt) {B : Finset Pt} (hB : B ⊆ R)
    (D : CellCover X R B A) {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (hparent : vertices v ∈ D.cells) (hlA : v l ∈ A) (hrA : v r ∈ A)
    (hpath : NestedOnEdge i v path) (hN : path.Nodup)
    (hNew : ∀ p ∈ path, p ∈ R ∧ p ∉ B) :
    ∃ E : CellCover X R (B ∪ path.toFinset) A,
      E.cells.card = D.cells.card + 2 * path.length ∧
      ∀ C ∈ D.cells, C ≠ vertices v → C ∈ E.cells := by
  classical
  induction path generalizing B v with
  | nil =>
    change ∃ E : CellCover X R (B ∪ ∅) A, E.cells.card = D.cells.card + 2 * 0 ∧
      ∀ C ∈ D.cells, C ≠ vertices v → C ∈ E.cells
    rw [Finset.union_empty]
    exact ⟨D, rfl, fun _ hC _ => hC⟩
  | cons p tail ih =>
    obtain ⟨q, rfl, htail⟩ := hpath
    obtain ⟨hpR, hpB⟩ := hNew (location v q) (by simp)
    have hmark : ∀ j, ∃ k, k ≠ j ∧ v k ∈ A := by
      intro j
      by_cases he : l = j
      · exact ⟨r, he ▸ hlr.symm, hrA⟩
      · exact ⟨l, he, hlA⟩
    obtain ⟨D', hD', hcount⟩ := split_cell_cover hX hR hB D hv hparent q hpR hpB hmark
    have hActive : vertices (child v q i) ∈ D'.cells := by
      rw [hD']
      exact Finset.mem_union.mpr (Or.inr (mem_children.mpr ⟨i, rfl⟩))
    have hB' : insert (location v q) B ⊆ R := Finset.insert_subset_iff.mpr ⟨hpR, hB⟩
    have hNew' : ∀ p ∈ tail, p ∈ R ∧ p ∉ insert (location v q) B := by
      intro x hx
      obtain ⟨hxR, hxB⟩ := hNew x (List.mem_cons_of_mem _ hx)
      refine ⟨hxR, ?_⟩
      intro he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact (List.nodup_cons.mp hN).1 hx
      · exact hxB he
    obtain ⟨E, hEcard, hEkeep⟩ :=
      ih hB' D' (child_independent hv q i) hActive
        (by simpa [child, hli] using hlA) (by simpa [child, hri] using hrA)
        htail (List.nodup_cons.mp hN).2 hNew'
    have hBaseEq :
        insert (location v q) B ∪ tail.toFinset = B ∪ ((location v q) :: tail).toFinset := by
      ext x
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
      tauto
    rw [← hBaseEq]
    refine ⟨E, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · intro C hC hCne
      have hC' : C ∈ D'.cells := by
        rw [hD']
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hCne, hC⟩))
      have hne : C ≠ vertices (child v q i) := by
        intro he
        exact hpB (D.vertices C hC (he.symm ▸ mem_child_vertices.mpr (Or.inl rfl)))
      exact hEkeep C hC' hne

end OrderTriangle

namespace OrderTriangle

open SlopeFan

private theorem other_index (i : Fin 3) : ∃ j : Fin 3, j ≠ i := by
  fin_cases i <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩

private theorem positive_weights_of_nonvertex {X : Finset Pt} (hX : GeneralCloud X)
    {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v) (hV : vertices v ⊆ X)
    {p : Pt} (hpX : p ∈ X) (hpV : p ∉ vertices v)
    (hp : p ∈ convexHull ℝ (vertices v : Set Pt)) :
    ∃ w : InteriorWeights, location v w = p := by
  classical
  rw [coe_vertices] at hp
  obtain ⟨w, h₀, h₁, rfl⟩ := weights_of_hull hv.injective hp
  refine ⟨⟨w, ?_, h₁⟩, rfl⟩
  intro i
  by_contra! hi
  have hi₀ : w i = 0 := le_antisymm hi (h₀ i)
  obtain ⟨j, hji⟩ := other_index i
  obtain ⟨k, hkj, hki⟩ := third_index j i hji
  have hzero (l : Fin 3) (hl : l ∉ ({j, k} : Finset (Fin 3))) : w l = 0 := by
    have hlj : l ≠ j := fun he => hl (by simp [he])
    have hlk : l ≠ k := fun he => hl (by simp [he])
    rw [fin3_other_eq hkj.symm hji.symm hki.symm hlj hlk, hi₀]
  have hsum : w j + w k = 1 := by
    rw [← Finset.sum_pair hkj.symm, Finset.sum_subset (Finset.subset_univ _)
      (fun l _ hl => hzero l hl), h₁]
  have hval : evaluate v w = w j • v j + w k • v k := by
    unfold evaluate
    rw [← Finset.sum_subset (s₁ := ({j, k} : Finset (Fin 3))) (Finset.subset_univ _)
      (fun l _ hl => by rw [hzero l hl, zero_smul]), Finset.sum_pair hkj.symm]
  have hs : evaluate v w ∈ segment ℝ (v j) (v k) := by
    rw [segment_eq_image]
    refine ⟨w k, ⟨h₀ k, by linarith [h₀ j]⟩, ?_⟩
    change (1 - w k) • v j + w k • v k = evaluate v w
    rw [show 1 - w k = w j by linarith, hval]
  rcases point_on_segment_eq_endpoint hX (hV (mem_vertices.mpr ⟨j, rfl⟩))
    (hV (mem_vertices.mpr ⟨k, rfl⟩)) hpX (fun he => hkj (hv.injective he).symm) hs with he | he
  · exact hpV (mem_vertices.mpr ⟨j, he.symm⟩)
  · exact hpV (mem_vertices.mpr ⟨k, he.symm⟩)

private theorem location_injective {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v) :
    Function.Injective (location v) := by
  intro p q he
  have hw := evaluate_injective_on_normalized hv p.total q.total he
  cases p
  cases q
  simp_all

private theorem chain_to_descending_list {C : Finset InteriorWeights} {i : Fin 3}
    (hC : IsChain (relation i) (C : Set InteriorWeights)) :
    ∃ l : List InteriorWeights, l.Nodup ∧ (∀ p, p ∈ l ↔ p ∈ C) ∧ l.length = C.card ∧
      l.Pairwise (fun p q => relation i q p) := by
  classical
  let cmp (p q : ↥C) : Bool := decide (relation i q.val p.val)
  let sorted := C.attach.toList.mergeSort cmp
  have hperm : sorted.Perm C.attach.toList := List.mergeSort_perm _ _
  have hN : sorted.Nodup := hperm.nodup_iff.2 C.attach.nodup_toList
  have hP : sorted.Pairwise (fun p q => relation i q.val p.val) := by
    have hp := List.pairwise_mergeSort (le := cmp)
      (fun a b c hab hbc => decide_eq_true (relation_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
      (fun a b => by
        have ht : relation i b.val a.val ∨ relation i a.val b.val := by
          by_cases h : a.val = b.val
          · exact Or.inl (h ▸ relation_refl i a.val)
          · exact (hC a.property b.property h).symm
        simpa [cmp] using ht)
      C.attach.toList
    simpa only [cmp, decide_eq_true_eq] using hp
  let l : List InteriorWeights := sorted.map Subtype.val
  refine ⟨l, hN.map Subtype.val_injective, ?_, ?_, List.pairwise_map.mpr hP⟩
  · intro p
    change p ∈ sorted.map Subtype.val ↔ p ∈ C
    rw [List.mem_map]
    constructor
    · rintro ⟨q, _, rfl⟩
      exact q.property
    · intro hp
      exact ⟨⟨p, hp⟩, hperm.mem_iff.mpr (by simp), rfl⟩
  · exact (List.length_map _).trans (hperm.length_eq.trans (by simp))

private theorem initial_cellCover {X R : Finset Pt} {v : Fin 3 → Pt}
    (hv : AffineIndependent ℝ v)
    (hHull : ∀ p ∈ R, p ∈ convexHull ℝ (vertices v : Set Pt)) :
    ∃ D : CellCover X R (vertices v) (Set.range v), D.cells = {vertices v} := by
  classical
  refine ⟨⟨{vertices v}, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro C hC
    rw [Finset.mem_singleton.mp hC]
  · intro C hC
    rw [Finset.mem_singleton.mp hC]
    exact vertices_card hv
  · intro C hC
    rw [Finset.mem_singleton.mp hC]
    exact ⟨v 0, mem_vertices.mpr ⟨0, rfl⟩, Set.mem_range_self 0⟩
  · intro p hp _
    exact ⟨vertices v, Finset.mem_singleton_self _, hHull p hp⟩
  · intro C hC D hD hne
    rw [Finset.mem_singleton.mp hC, Finset.mem_singleton.mp hD] at hne
    exact False.elim (hne rfl)

private theorem triangle_order_refinement {X R : Finset Pt} (hX : GeneralCloud X) (hR : R ⊆ X)
    {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v) (hV : vertices v ⊆ R)
    (hHull : ∀ p ∈ R, p ∈ convexHull ℝ (vertices v : Set Pt)) :
    ∃ k : ℕ, (R \ vertices v).card ≤ k ^ 2 ∧
      Nonempty (CellRefinement X R (Set.range v) (R.card + k - 2)) := by
  classical
  obtain ⟨D, hD⟩ := initial_cellCover (X := X) hv hHull
  let I := R \ vertices v
  have hI : I.card + 3 = R.card := by
    simpa only [vertices_card hv] using Finset.card_sdiff_add_card_eq_card hV
  have hcount : D.cells.card = 1 := by simp [hD]
  by_cases hn : I.Nonempty
  · let w (x : ↥I) := Classical.choose (positive_weights_of_nonvertex hX hv
      (hV.trans hR) (hR (Finset.mem_sdiff.mp x.property).1) (Finset.mem_sdiff.mp x.property).2
      (hHull x (Finset.mem_sdiff.mp x.property).1))
    have hw (x : ↥I) : location v (w x) = x :=
      Classical.choose_spec (positive_weights_of_nonvertex hX hv (hV.trans hR)
        (hR (Finset.mem_sdiff.mp x.property).1) (Finset.mem_sdiff.mp x.property).2
        (hHull x (Finset.mem_sdiff.mp x.property).1))
    have hw_inj : Function.Injective w := fun x y he =>
      Subtype.ext ((hw x).symm.trans ((congrArg (location v) he).trans (hw y)))
    let S := I.attach.image w
    have hS : S.card = I.card := by
      rw [show S = I.attach.image w from rfl, Finset.card_image_of_injective _ hw_inj]
      simp
    have hS₀ : S.Nonempty := Finset.card_pos.mp (hS.symm ▸ Finset.card_pos.mpr hn)
    obtain ⟨i, C, hCS, hm, hC⟩ := square_root_chain S hS₀
    obtain ⟨chain, hnChain, hpoints, hlen, horder⟩ := chain_to_descending_list hC
    let path := chain.map (location v)
    have hlpath : path.length = C.card := (List.length_map _).trans hlen
    have hN : path.Nodup := hnChain.map (location_injective hv)
    have hM (p : InteriorWeights) (hp : p ∈ chain) : location v p ∈ I := by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hCS ((hpoints p).mp hp))
      simpa only [hw] using x.property
    have hpX (p : InteriorWeights) (hp : p ∈ chain) : location v p ∈ X :=
      hR (Finset.mem_sdiff.mp (hM p hp)).1
    have hNested : NestedOnEdge i v path :=
      nested_of_weight_chain hX hv (hV.trans hR) i chain hN hpX horder
    have hNew (p : Pt) (hp : p ∈ path) : p ∈ R ∧ p ∉ vertices v := by
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hp
      exact Finset.mem_sdiff.mp (hM w' hw')
    obtain ⟨l, hli⟩ := other_index i
    obtain ⟨r, hrl, hri⟩ := third_index l i hli
    obtain ⟨E, hE, _⟩ := insert_nested_chain hX hR i l r hrl.symm hli hri path hV D hv
      (by simp [hD]) (Set.mem_range_self _) (Set.mem_range_self _) hNested hN hNew
    have hBase : vertices v ∪ path.toFinset ⊆ R := by
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact hV h
      · exact (hNew p (List.mem_toFinset.mp h)).1
    have hd : Disjoint (vertices v) path.toFinset := Finset.disjoint_left.mpr fun _ hp h =>
      (hNew _ (List.mem_toFinset.mp h)).2 hp
    have hBcard : (vertices v ∪ path.toFinset).card = 3 + C.card := by
      rw [Finset.card_union_of_disjoint hd, vertices_card hv, List.toFinset_card_of_nodup hN, hlpath]
    have hrem := Finset.card_sdiff_add_card_eq_card hBase
    have hR' : E.cells.card + (R \ (vertices v ∪ path.toFinset)).card = R.card + C.card - 2 := by
      rw [hE, hcount, hlpath]
      omega
    refine ⟨C.card, ?_, ?_⟩
    · exact hS ▸ hm
    · rw [← hR']
      exact cellCover_refinement hX hR hBase E
  · have hI₀ : I.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    refine ⟨0, by simpa [I] using hI₀.le, ?_⟩
    have heq : D.cells.card + I.card = R.card + 0 - 2 := by omega
    rw [← heq]
    exact cellCover_refinement hX hR hV D

end OrderTriangle
