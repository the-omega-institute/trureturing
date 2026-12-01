/- GID: D5/S3/Combinatorics/MeeussenHermite/IdealCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/MeeussenHermite/IdealCount
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Labelled Ferrers ideals split into the downward closure of their higher-degree nodes and an arbitrary set of remaining quadratic nodes. -/

/-
admission_basis: #37598 counting construction, with a separate finite-carrier
  witness for finite_idealCount. These statements justify the actual A-triangle count.
Direct frozen dependencies: none.
proof_shape and escape_witness:
  mem_skeleton: bind-only, filter membership consumed by skeletonFiberEquiv and idealCount_sum.
  mem_quadratics: bind-only, Sym membership consumed by skeletonFiberEquiv and LabelledCount.free_card.
  card_quadratics: bind-only, the Sym cardinality formula consumed by LabelledCount.free_card and RowPolynomial.forced_card_le.
  nodeOrderIso_degree: bind-only, the sum-of-multiplicities projection consumed by coordinateIdealEquiv.
  skeletonFiber_card: content, skeletonFiberEquiv reconstructs the ideal by union with a free quadratic subset.
  degree_bound: content, distinct prefixes of lengths 2 through the given degree inject into the extra ideal.
  finite_idealCount: content, the prefix bound gives an injection into a finite powerset, transported to coordinate ideals.
  mem_skeletons: content, the converse uses the prefix bound to put every node of a valid skeleton into boundedNodes.
  idealCount_sum: content, the coordinate and skeleton-fiber equivalences give the disjoint sigma decomposition.
Utility: none. The statements describe all sizes and dimensions.
-/

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.MeeussenHermite

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- A node is a multiset of labelled axes; its degree is its cardinality.
    All nodes of degree zero and one are implicit in an extra ideal. -/
def IsExtraIdeal (I : Finset (Multiset α)) : Prop :=
  ∀ x ∈ I, 2 ≤ x.card ∧ ∀ y ≤ x, 2 ≤ y.card → y ∈ I

/-- The extra nodes forced by nodes of degree at least three. -/
noncomputable def skeleton (I : Finset (Multiset α)) : Finset (Multiset α) := by
  classical
  exact I.filter fun x => ∃ y ∈ I, 3 ≤ y.card ∧ x ≤ y

/-- A skeleton has no unforced quadratic nodes. -/
def IsSkeleton (K : Finset (Multiset α)) : Prop :=
  IsExtraIdeal K ∧ skeleton K = K

theorem mem_skeleton {I : Finset (Multiset α)} {x : Multiset α} :
    x ∈ skeleton I ↔ x ∈ I ∧ ∃ y ∈ I, 3 ≤ y.card ∧ x ≤ y := by
  classical
  simp [skeleton]

private theorem skeleton_subset (I : Finset (Multiset α)) : skeleton I ⊆ I :=
  fun _ hx => (mem_skeleton.mp hx).1

private theorem skeleton_ideal {I : Finset (Multiset α)} (hI : IsExtraIdeal I) :
    IsExtraIdeal (skeleton I) := by
  intro x hx
  obtain ⟨hxI, y, hyI, hy3, hxy⟩ := mem_skeleton.mp hx
  refine ⟨(hI x hxI).1, fun z hzx hz2 => ?_⟩
  exact mem_skeleton.mpr ⟨(hI x hxI).2 z hzx hz2, y, hyI, hy3, hzx.trans hxy⟩

private theorem skeleton_idem (I : Finset (Multiset α)) :
    skeleton (skeleton I) = skeleton I := by
  apply subset_antisymm (skeleton_subset _)
  intro x hx
  obtain ⟨_, y, hy, h3, hxy⟩ := mem_skeleton.mp hx
  exact mem_skeleton.mpr ⟨hx, y, mem_skeleton.mpr ⟨hy, y, hy, h3, le_rfl⟩, h3, hxy⟩

/-- The finite set of quadratic nodes, including loops. -/
noncomputable def quadratics [Fintype α] : Finset (Multiset α) :=
  (univ : Finset (Sym α 2)).map ⟨@Sym.toMultiset α 2, Sym.coe_injective⟩

theorem mem_quadratics [Fintype α] {x : Multiset α} :
    x ∈ quadratics ↔ x.card = 2 := by
  simp only [quadratics, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun h => ⟨Sym.mk x h, rfl⟩⟩

/-- There are r(r+1)/2 quadratic nodes on r labelled axes. -/
theorem card_quadratics (r : ℕ) :
    (quadratics (α := Fin r)).card = (r + 1).choose 2 := by
  rw [quadratics, card_map, card_univ, Sym.card_sym_eq_choose]
  simp

private theorem forced_free {I : Finset (Multiset α)} (hI : IsExtraIdeal I)
    {x : Multiset α} (hx : x ∈ I \ skeleton I) : x.card = 2 := by
  have hxI := (mem_sdiff.mp hx).1
  have h2 := (hI x hxI).1
  by_contra h
  have h3 : 3 ≤ x.card := by omega
  exact (mem_sdiff.mp hx).2 (mem_skeleton.mpr ⟨hxI, x, hxI, h3, le_rfl⟩)

private theorem union_ideal [Fintype α] {K F : Finset (Multiset α)}
    (hK : IsSkeleton K) (hF : F ⊆ quadratics \ K) :
    IsExtraIdeal (K ∪ F) := by
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact ⟨(hK.1 x hx).1, fun y hy h2 => mem_union_left _ ((hK.1 x hx).2 y hy h2)⟩
  · have hx2 := mem_quadratics.mp (mem_sdiff.mp (hF hx)).1
    refine ⟨by omega, fun y hy h2 => ?_⟩
    have heq := Multiset.eq_of_le_of_card_le hy (by omega)
    exact mem_union_right _ (heq ▸ hx)

private theorem union_skeleton [Fintype α] {K F : Finset (Multiset α)}
    (hK : IsSkeleton K) (hF : F ⊆ quadratics \ K) :
    skeleton (K ∪ F) = K := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨_, y, hy, h3, hxy⟩ := mem_skeleton.mp hx
    have hyK : y ∈ K := by
      rcases mem_union.mp hy with h | h
      · exact h
      · have := mem_quadratics.mp (mem_sdiff.mp (hF h)).1
        omega
    exact (hK.1 y hyK).2 x hxy (skeleton_ideal (union_ideal hK hF) x hx).1
  · intro x hx
    have hx' : x ∈ skeleton K := hK.2.symm ▸ hx
    obtain ⟨_, y, hy, h3, hxy⟩ := mem_skeleton.mp hx'
    exact mem_skeleton.mpr ⟨mem_union_left _ hx, y, mem_union_left _ hy, h3, hxy⟩

/-- Ideals with fixed skeleton and prescribed size correspond to subsets of
    the quadratic nodes not already forced by that skeleton. -/
noncomputable def skeletonFiberEquiv [Fintype α] (m : ℕ)
    (K : Finset (Multiset α)) (hK : IsSkeleton K) (hp : K.card ≤ m) :
    {I : Finset (Multiset α) // IsExtraIdeal I ∧ I.card = m ∧ skeleton I = K} ≃
      ↥((quadratics \ K).powersetCard (m - K.card)) where
  toFun I := ⟨I.val \ K, by
    rw [mem_powersetCard]
    have hsub : K ⊆ I.val := by simpa only [I.property.2.2] using skeleton_subset I.val
    refine ⟨fun x hx => mem_sdiff.mpr ⟨mem_quadratics.mpr ?_, (mem_sdiff.mp hx).2⟩, ?_⟩
    · exact forced_free I.property.1 (by simpa only [I.property.2.2] using hx)
    · rw [card_sdiff_of_subset hsub, I.property.2.1]⟩
  invFun F := ⟨K ∪ F.val, by
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp F.property
    refine ⟨union_ideal hK hsub, ?_, union_skeleton hK hsub⟩
    rw [card_union_of_disjoint (disjoint_left.mpr fun x hx hxf =>
      (mem_sdiff.mp (hsub hxf)).2 hx), hcard]
    omega⟩
  left_inv I := by
    apply Subtype.ext
    have hsub : K ⊆ I.val := by simpa only [I.property.2.2] using skeleton_subset I.val
    change K ∪ (I.val \ K) = I.val
    rw [union_comm, sdiff_union_of_subset hsub]
  right_inv F := by
    apply Subtype.ext
    have hsub := (mem_powersetCard.mp F.property).1
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · tauto
    · intro hx
      exact ⟨Or.inr hx, (mem_sdiff.mp (hsub hx)).2⟩

/-- The exact labelled counting formula for each skeleton fiber. -/
theorem skeletonFiber_card [Fintype α] (m : ℕ)
    (K : Finset (Multiset α)) (hK : IsSkeleton K) (hp : K.card ≤ m) :
    Nat.card {I : Finset (Multiset α) // IsExtraIdeal I ∧ I.card = m ∧ skeleton I = K} =
      ((quadratics \ K).card).choose (m - K.card) := by
  rw [Nat.card_congr (skeletonFiberEquiv m K hK hp), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_powersetCard _ _

/-- All nodes of degree at most one, namely the origin and the labelled unit vectors. -/
noncomputable def base [Fintype α] : Finset (Multiset α) :=
  insert 0 (univ.image fun i : α => ({i} : Multiset α))

private theorem mem_base [Fintype α] {x : Multiset α} : x ∈ base ↔ x.card ≤ 1 := by
  simp only [base, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨i, rfl⟩) <;> simp
  · intro h
    rcases Nat.eq_zero_or_pos x.card with h0 | hp
    · exact Or.inl (Multiset.card_eq_zero.mp h0)
    · obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp (show x.card = 1 by omega)
      exact Or.inr ⟨i, hi.symm⟩

/-- Specifying the extras is equivalent to specifying the full finite lower ideal
    containing the origin and every labelled axis unit. -/
noncomputable def fullIdealEquiv [Fintype α] (m : ℕ) :
    {J : Finset (Multiset α) // IsLowerSet (J : Set (Multiset α)) ∧ base ⊆ J ∧
      (J \ base).card = m} ≃
    {I : Finset (Multiset α) // IsExtraIdeal I ∧ I.card = m} where
  toFun J := ⟨J.val \ base, by
    refine ⟨?_, J.property.2.2⟩
    intro x hx
    obtain ⟨hxJ, hxB⟩ := mem_sdiff.mp hx
    have h2 : 2 ≤ x.card := by
      have hn := mt mem_base.mpr hxB
      omega
    refine ⟨h2, fun y hy hy2 => ?_⟩
    exact mem_sdiff.mpr ⟨J.property.1 hy hxJ, fun h => by have := mem_base.mp h; omega⟩⟩
  invFun I := ⟨base ∪ I.val, by
    refine ⟨?_, subset_union_left, ?_⟩
    · intro x y hy hx
      rcases mem_union.mp hx with hxB | hxI
      · exact mem_union_left _ (mem_base.mpr ((Multiset.card_le_card hy).trans
          (mem_base.mp hxB)))
      · by_cases h2 : 2 ≤ y.card
        · exact mem_union_right _ ((I.property.1 x hxI).2 y hy h2)
        · exact mem_union_left _ (mem_base.mpr (by omega))
    · have h : (base ∪ I.val) \ base = I.val := by
        ext x
        simp only [mem_sdiff, mem_union]
        constructor
        · tauto
        · intro hx
          refine ⟨Or.inr hx, fun h => ?_⟩
          have h1 := mem_base.mp h
          have h2 := (I.property.1 x hx).1
          omega
      rw [h, I.property.2]⟩
  left_inv J := by
    apply Subtype.ext
    change base ∪ (J.val \ base) = J.val
    rw [union_comm, sdiff_union_of_subset J.property.2.1]
  right_inv I := by
    apply Subtype.ext
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · tauto
    · intro hx
      refine ⟨Or.inr hx, fun h => ?_⟩
      have h1 := mem_base.mp h
      have h2 := (I.property.1 x hx).1
      omega

/-- The coordinate vector of a multiset is its multiplicity function.
    The order is the coordinatewise order on the labelled axes. -/
noncomputable def nodeOrderIso [Fintype α] : Multiset α ≃o (α → ℕ) where
  toEquiv := Multiset.toFinsupp.toEquiv.trans Finsupp.equivFunOnFinite
  map_rel_iff' := by
    intro x y
    exact Multiset.le_iff_count.symm

theorem nodeOrderIso_degree [Fintype α] (x : Multiset α) :
    (∑ i, nodeOrderIso x i) = x.card := by
  change (∑ i, x.toFinsupp i) = x.card
  have h := Multiset.toFinsupp_sum_eq x
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h

/-- The literal source model: finite coordinatewise lower ideals on labelled
    axes, containing the degree-zero and degree-one nodes, with m extras. -/
def IsLabelledIdeal (r m : ℕ) (I : Finset (Fin r → ℕ)) : Prop :=
  IsLowerSet (I : Set (Fin r → ℕ)) ∧
    (∀ x : Fin r → ℕ, (∑ i, x i) ≤ 1 → x ∈ I) ∧
    (I.filter fun x => 2 ≤ ∑ i, x i).card = m

private theorem coordinate_fiber (r m : ℕ) (J : Finset (Multiset (Fin r))) :
    (IsLowerSet (J : Set (Multiset (Fin r))) ∧ base ⊆ J ∧ (J \ base).card = m) ↔
      IsLabelledIdeal r m (nodeOrderIso.toEquiv.finsetCongr J) := by
  classical
  let e : Multiset (Fin r) ≃o (Fin r → ℕ) := nodeOrderIso
  change _ ↔ IsLabelledIdeal r m (J.map e.toEquiv.toEmbedding)
  have hmem (S : Finset (Multiset (Fin r))) (x : Multiset (Fin r)) :
      e x ∈ S.map e.toEquiv.toEmbedding ↔ x ∈ S := by
    simp
  have hdegree (x : Multiset (Fin r)) : (∑ i, e x i) = x.card := nodeOrderIso_degree x
  have hfilter : (J.map e.toEquiv.toEmbedding).filter (fun x => 2 ≤ ∑ i, x i) =
      (J \ base).map e.toEquiv.toEmbedding := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [mem_filter, hmem, hdegree, mem_sdiff, mem_base]
    exact and_congr_right (fun _ => by omega)
  unfold IsLabelledIdeal
  rw [hfilter, card_map]
  constructor
  · rintro ⟨hl, hb, hc⟩
    refine ⟨?_, ?_, hc⟩
    · intro a b hab ha
      obtain ⟨x, rfl⟩ := e.surjective a
      obtain ⟨y, rfl⟩ := e.surjective b
      exact (hmem J y).mpr (hl (e.le_iff_le.mp hab) ((hmem J x).mp ha))
    · intro a ha
      obtain ⟨x, rfl⟩ := e.surjective a
      rw [hdegree] at ha
      exact (hmem J x).mpr (hb (mem_base.mpr ha))
  · rintro ⟨hl, hb, hc⟩
    refine ⟨?_, ?_, hc⟩
    · intro x y hy hx
      exact (hmem J y).mp (hl (e.monotone hy) ((hmem J x).mpr hx))
    · intro x hx
      exact (hmem J x).mp (hb (e x) (by rw [hdegree]; exact mem_base.mp hx))

/-- The exact equivalence with the literal coordinatewise source objects. -/
noncomputable def coordinateIdealEquiv (r m : ℕ) :
    {I : Finset (Fin r → ℕ) // IsLabelledIdeal r m I} ≃
      {I : Finset (Multiset (Fin r)) // IsExtraIdeal I ∧ I.card = m} :=
  ((nodeOrderIso (α := Fin r)).toEquiv.finsetCongr.subtypeEquiv
    (coordinate_fiber r m)).symm.trans (fullIdealEquiv m)

/-- The actual number of finite labelled Ferrers diagrams with m nodes beyond the base. -/
noncomputable def idealCount (r m : ℕ) : ℕ :=
  Nat.card {I : Finset (Fin r → ℕ) // IsLabelledIdeal r m I}

/-- Every extra node in an ideal with m extras has degree at most m+1.
    Take prefixes of lengths 2 through the degree of the node. -/
theorem degree_bound {I : Finset (Multiset α)} (hI : IsExtraIdeal I)
    {x : Multiset α} (hx : x ∈ I) : x.card ≤ I.card + 1 := by
  classical
  obtain ⟨l, rfl⟩ := Quotient.exists_rep x
  let f : ℕ → Multiset α := fun i => (l.take (i + 2) : List α)
  have hlen (i : ℕ) (hi : i ∈ range (l.length - 1)) :
      (f i).card = i + 2 := by
    simp only [f, Multiset.coe_card, List.length_take]
    exact min_eq_left (by have := mem_range.mp hi; omega)
  have hsub : (range (l.length - 1)).image f ⊆ I := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    apply (hI _ hx).2
    · exact Multiset.coe_le.mpr (List.take_sublist _ _).subperm
    · rw [hlen i hi]
      omega
  have hc : ((range (l.length - 1)).image f).card = l.length - 1 := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    have := congrArg Multiset.card hij
    rw [hlen i hi, hlen j hj] at this
    omega
  have hh := card_le_card hsub
  rw [hc] at hh
  change l.length ≤ I.card + 1
  omega

/-- Finite box of possible extra nodes. -/
noncomputable def boundedNodes [Fintype α] (m : ℕ) : Finset (Multiset α) :=
  (univ : Finset (Σ k : Fin (m + 2), Sym α k.val)).image fun x => x.2.val

private theorem mem_boundedNodes [Fintype α] (m : ℕ) (x : Multiset α) :
    x ∈ boundedNodes m ↔ x.card ≤ m + 1 := by
  simp only [boundedNodes, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, y⟩, rfl⟩
    have hh := k.isLt
    have hy : y.val.card = k.val := y.property
    change y.val.card ≤ m + 1
    omega
  · intro h
    exact ⟨⟨⟨x.card, by omega⟩, ⟨x, rfl⟩⟩, rfl⟩

/-- There are finitely many actual ideals in every row and dimension. -/
private theorem finite_extraIdeal [Fintype α] (m : ℕ) :
    Finite {I : Finset (Multiset α) // IsExtraIdeal I ∧ I.card = m} := by
  classical
  let f : {I : Finset (Multiset α) // IsExtraIdeal I ∧ I.card = m} →
      ↥((boundedNodes (α := α) m).powerset) := fun I => ⟨I.val, mem_powerset.mpr fun x hx =>
    (mem_boundedNodes m x).mpr (I.property.2 ▸ degree_bound I.property.1 hx)⟩
  exact Finite.of_injective f (fun I J h => Subtype.ext (congrArg (fun J : ↥((boundedNodes (α := α) m).powerset) => J.val) h))

/-- The actual finite count is over a finite type for every row and dimension. -/
theorem finite_idealCount (r m : ℕ) :
    Finite {I : Finset (Fin r → ℕ) // IsLabelledIdeal r m I} := by
  have := finite_extraIdeal (α := Fin r) m
  exact Finite.of_injective (coordinateIdealEquiv r m) (Equiv.injective _)

/-- The finite set of all skeletons with at most m nodes on the given axes. -/
noncomputable def skeletons [Fintype α] (m : ℕ) : Finset (Finset (Multiset α)) := by
  classical
  exact (boundedNodes (α := α) m).powerset.filter fun K => IsSkeleton K ∧ K.card ≤ m

theorem mem_skeletons [Fintype α] (m : ℕ) (K : Finset (Multiset α)) :
    K ∈ skeletons m ↔ IsSkeleton K ∧ K.card ≤ m := by
  classical
  simp only [skeletons, mem_filter, mem_powerset]
  constructor
  · exact And.right
  · intro h
    refine ⟨fun x hx => (mem_boundedNodes m x).mpr ?_, h⟩
    exact (degree_bound h.1.1 hx).trans (by omega)

/-- The exact sum over all labelled skeletons in an actual row of the A triangle. -/
theorem idealCount_sum (r m : ℕ) :
    idealCount r m =
      ∑ K ∈ skeletons (α := Fin r) m, ((quadratics \ K).card).choose (m - K.card) := by
  classical
  let e : {I : Finset (Multiset (Fin r)) // IsExtraIdeal I ∧ I.card = m} ≃
      Σ K : ↥(skeletons (α := Fin r) m),
        {I : Finset (Multiset (Fin r)) // IsExtraIdeal I ∧ I.card = m ∧ skeleton I = K.val} :=
    { toFun := fun I => ⟨⟨skeleton I.val, (mem_skeletons m _).mpr
          ⟨⟨skeleton_ideal I.property.1, skeleton_idem _⟩,
            by simpa only [I.property.2] using card_le_card (skeleton_subset I.val)⟩⟩,
        ⟨I.val, I.property.1, I.property.2, rfl⟩⟩
      invFun := fun S => ⟨S.2.val, S.2.property.1, S.2.property.2.1⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨K, hK⟩, ⟨I, hI, hm, he⟩⟩
        cases he
        rfl }
  have (K : ↥(skeletons (α := Fin r) m)) :
      Finite {I : Finset (Multiset (Fin r)) // IsExtraIdeal I ∧ I.card = m ∧ skeleton I = K.val} :=
    Finite.of_injective
      (skeletonFiberEquiv m K.val ((mem_skeletons m _).mp K.property).1
        ((mem_skeletons m _).mp K.property).2) (Equiv.injective _)
  rw [idealCount, Nat.card_congr (coordinateIdealEquiv r m), Nat.card_congr e, Nat.card_sigma]
  calc
    _ = ∑ K : ↥(skeletons (α := Fin r) m), ((quadratics \ K.val).card).choose (m - K.val.card) := by
      apply Finset.sum_congr rfl
      intro K _
      exact skeletonFiber_card m K.val ((mem_skeletons m _).mp K.property).1
        ((mem_skeletons m _).mp K.property).2
    _ = _ := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach (skeletons (α := Fin r) m)
        (fun K => ((quadratics \ K).card).choose (m - K.card))

end D5.S3.Combinatorics.MeeussenHermite
