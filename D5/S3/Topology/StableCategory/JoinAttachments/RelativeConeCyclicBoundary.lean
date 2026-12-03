/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeCyclicBoundary
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeCyclicBoundary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Least facet pairs give stable two-covers of relative cones on cyclic boundaries. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeDominatedBase

/-! Omega original. Least-pair compression in the retained base of a relative
cone, with the combinatorial boundary of a cyclic four-polytope as an instance. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeCyclicBoundary

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (Fresh cone)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open D5.S3.Topology.RelativeSubdivision.RelativeDerivedRealization (contractibleSpace_relativeCone)
open BarycentricGraphDistance (Face Vertex)
open BarycentricBaseRigidity (Contiguous sd)
open RelativeDerivedContiguity (OutsideFace relativeDerived)
open RelativeConeDominatedBase (ConeCoverAt cover_lower_of_nontrivial_undominated_base)
open RelativeConeFacePartition (UpperBase upperBaseInclusion two_cover_of_upper_base_fence)
open OrdinaryContiguityLift
  (Simplicial includeSubcomplex include_subcomplex_simplicial face_map_fence)
open Relation (EqvGen ReflTransGen)
open private faceMap from D5.S3.Topology.StableCategory.OrdinaryContiguityLift

section OrderedBase

variable {V : Type} [LinearOrder V] {J : PreAbstractSimplicialComplex V}

/-- Keep a vertex exactly when two larger vertices of the same support exist. -/
noncomputable def dropTwoGreatest (S : Finset V) : Finset V := by
  classical
  exact S.filter fun x => ∃ y ∈ S, ∃ z ∈ S, x < y ∧ y < z

private theorem mem_dropTwoGreatest {S : Finset V} {x : V} :
    x ∈ dropTwoGreatest S ↔ x ∈ S ∧ ∃ y ∈ S, ∃ z ∈ S, x < y ∧ y < z := by
  classical
  exact Finset.mem_filter

theorem dropTwoGreatest_subset (S : Finset V) : dropTwoGreatest S ⊆ S :=
  fun _ hx => (mem_dropTwoGreatest.mp hx).1

theorem dropTwoGreatest_mono : Monotone (dropTwoGreatest : Finset V → Finset V) := by
  intro S T h x hx
  obtain ⟨hx, y, hy, z, hz, hxy, hyz⟩ := mem_dropTwoGreatest.mp hx
  exact mem_dropTwoGreatest.mpr ⟨h hx, y, h hy, z, h hz, hxy, hyz⟩

private theorem dropTwoGreatest_nonempty {S : Finset V} (hS : 3 ≤ S.card) :
    (dropTwoGreatest S).Nonempty := by
  let e := S.orderEmbOfFin rfl
  let i : Fin S.card := ⟨0, by omega⟩
  let j : Fin S.card := ⟨1, by omega⟩
  let k : Fin S.card := ⟨2, hS⟩
  exact ⟨e i, mem_dropTwoGreatest.mpr ⟨S.orderEmbOfFin_mem rfl i,
    e j, S.orderEmbOfFin_mem rfl j, e k, S.orderEmbOfFin_mem rfl k,
    e.strictMono (show i < j from Nat.zero_lt_one),
    e.strictMono (show j < k from Nat.one_lt_two)⟩⟩

theorem card_dropTwoGreatest_of_card_three {S : Finset V} (hS : S.card = 3) :
    (dropTwoGreatest S).card = 1 := by
  have noTwo {x y : V} (hx : x ∈ dropTwoGreatest S) (hy : y ∈ dropTwoGreatest S)
      (hxy : x < y) : False := by
    obtain ⟨hyS, z, hz, w, hw, hyz, hzw⟩ := mem_dropTwoGreatest.mp hy
    have h := Finset.three_lt_card.mpr ⟨x, dropTwoGreatest_subset S hx, y, hyS, z, hz, w, hw,
      hxy.ne, (hxy.trans hyz).ne, (hxy.trans (hyz.trans hzw)).ne,
      hyz.ne, (hyz.trans hzw).ne, hzw.ne⟩
    omega
  refine le_antisymm (Finset.card_le_one.mpr ?_)
    (Finset.card_pos.mpr (dropTwoGreatest_nonempty hS.ge))
  intro x hx y hy
  rcases lt_trichotomy x y with h | h | h
  · exact (noTwo hx hy h).elim
  · exact h
  · exact (noTwo hy hx h).elim

private theorem dropTwoGreatest_quad {a b c d : V} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    dropTwoGreatest ({a, b, c, d} : Finset V) = {a, b} := by
  ext x
  simp only [mem_dropTwoGreatest, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, y, hy, z, hz, hxy, hyz⟩
    have hzd : z ≤ d := by
      rcases hz with rfl | rfl | rfl | rfl
      · exact (hab.trans (hbc.trans hcd)).le
      · exact (hbc.trans hcd).le
      · exact hcd.le
      · exact le_rfl
    have hyc : y ≤ c := by
      rcases hy with rfl | rfl | rfl | rfl
      · exact (hab.trans hbc).le
      · exact hbc.le
      · exact le_rfl
      · exact (not_lt_of_ge hzd hyz).elim
    have hxc := hxy.trans_le hyc
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (lt_irrefl _ hxc).elim
    · exact (not_lt_of_ge hcd.le hxc).elim
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, c, by simp, d, by simp, hab.trans hbc, hcd⟩
    · exact ⟨Or.inr (Or.inl rfl), c, by simp, d, by simp, hbc, hcd⟩

theorem card_dropTwoGreatest_of_card_four {S : Finset V} (hS : S.card = 4) :
    (dropTwoGreatest S).card = 2 := by
  let e := S.orderEmbOfFin hS
  have hS' : S = {e 0, e 1, e 2, e 3} := by
    ext x
    constructor
    · intro hx
      have hr : x ∈ Set.range e := (S.range_orderEmbOfFin hS).symm ▸ hx
      obtain ⟨i, rfl⟩ := hr
      fin_cases i <;> simp
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact S.orderEmbOfFin_mem hS _
  rw [hS', dropTwoGreatest_quad (e.strictMono (by decide : (0 : Fin 4) < 1))
    (e.strictMono (by decide : (1 : Fin 4) < 2)) (e.strictMono (by decide : (2 : Fin 4) < 3))]
  exact Finset.card_pair (e.injective.ne (by decide))

/-- The graph whose edges are the least pairs of the rank-four faces. -/
noncomputable def leastPairGraph (J : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ F ∈ J, F.card = 4 ∧ s ⊆ dropTwoGreatest F}
  isRelLowerSet_faces := by
    rintro s ⟨hs, F, hF, hc, hsub⟩
    exact ⟨hs, fun t ht htn => ⟨htn, F, hF, hc, ht.trans hsub⟩⟩

theorem leastPairGraph_le (J : PreAbstractSimplicialComplex V) : leastPairGraph J ≤ J := by
  rintro s ⟨hs, F, hF, _, hsub⟩
  exact (J.isRelLowerSet_faces hF).2 (hsub.trans (dropTwoGreatest_subset F)) hs

noncomputable def leastPairGraphInclusion (J : PreAbstractSimplicialComplex V) :
    Face (leastPairGraph J) →o Face J :=
  ⟨fun s => ⟨s.val, leastPairGraph_le J s.property⟩, fun _ _ h => h⟩

/-- In a pure rank-four base, dropping two vertices sends each high-rank support
to a subface in the least-pair graph. -/
noncomputable def upperBaseToLeastPairGraph
    (pureFour : ∀ s ∈ J, ∃ F ∈ J, F.card = 4 ∧ s ⊆ F) :
    UpperBase J →o Face (leastPairGraph J) where
  toFun s := ⟨dropTwoGreatest s.val.val, by
    obtain ⟨F, hF, hc, hsub⟩ := pureFour _ (upperBaseInclusion J s).property
    exact ⟨dropTwoGreatest_nonempty s.property, F, hF, hc, dropTwoGreatest_mono hsub⟩⟩
  monotone' := fun _ _ h => dropTwoGreatest_mono h

/-- A comparison fence from the inclusion of the least-pair graph to
singleton faces, taken inside the base, gives a stable two-cover. -/
theorem two_cover_of_least_pair_graph_fence [Fintype V] {o : V} (fresh : Fresh o J)
    (pureFour : ∀ s ∈ J, ∃ F ∈ J, F.card = 4 ∧ s ⊆ F)
    (f : Face (leastPairGraph J) →o Face J)
    (fence : EqvGen (· ≤ ·) (leastPairGraphInclusion J) f)
    (single : ∀ s, (f s).val.card = 1) :
    ∃ depth : ℕ, ConeCoverAt o J (depth + 2) 2 := by
  let project := upperBaseToLeastPairGraph pureFour
  have lift {a b : Face (leastPairGraph J) →o Face J} (h : EqvGen (· ≤ ·) a b) :
      EqvGen (· ≤ ·) (a.comp project) (b.comp project) := by
    induction h with
    | rel a b hab => exact .rel _ _ (fun s => hab (project s))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have down : (leastPairGraphInclusion J).comp project ≤ upperBaseInclusion J := fun s =>
    dropTwoGreatest_subset s.val.val
  exact two_cover_of_upper_base_fence fresh (f.comp project)
    (.trans _ _ _ (.symm _ _ (.rel _ _ down)) (lift fence)) (fun s => single (project s))

/-- A simplicial contiguity contraction of the least-pair graph inside the
base also gives a stable two-cover. -/
theorem two_cover_of_least_pair_graph_contiguity [Fintype V] {o : V} (fresh : Fresh o J)
    (pureFour : ∀ s ∈ J, ∃ F ∈ J, F.card = 4 ∧ s ⊆ F) (root : Vertex J)
    (h : ReflTransGen Contiguous (includeSubcomplex (leastPairGraph_le J))
      (fun _ => root)) :
    ∃ depth : ℕ, ConeCoverAt o J (depth + 2) 2 := by
  let _ : DecidableEq V := Classical.decEq V
  let incl := includeSubcomplex (leastPairGraph_le J)
  let constant : Vertex (leastPairGraph J) → Vertex J := fun _ => root
  have hconst (s : Face (leastPairGraph J)) :
      BarycentricBaseRigidity.faceImage constant s.property =
        ({root.val} : Finset V) := by
    unfold BarycentricBaseRigidity.faceImage
    exact Finset.image_const (((leastPairGraph J).isRelLowerSet_faces s.property).1.attach) root.val
  have simplicial : Simplicial constant := fun s hs => by
    rw [hconst ⟨s, hs⟩]
    exact root.property
  let hIncl := include_subcomplex_simplicial (leastPairGraph_le J)
  have hincl : faceMap incl hIncl = leastPairGraphInclusion J := by
    apply OrderHom.ext
    funext s
    apply Subtype.ext
    change s.val.attach.image Subtype.val = s.val
    exact Finset.attach_image_val
  have fence := face_map_fence hIncl simplicial h
  rw [show faceMap (includeSubcomplex (leastPairGraph_le J)) hIncl =
    leastPairGraphInclusion J from hincl] at fence
  exact two_cover_of_least_pair_graph_fence fresh pureFour _ fence
    (fun s => by
      change (BarycentricBaseRigidity.faceImage constant s.property).card = 1
      rw [hconst s, Finset.card_singleton])

/-- A single root suffices if it can be adjoined to every least facet pair. -/
theorem two_cover_of_least_pairs_with_root [Fintype V] {o r : V} (fresh : Fresh o J)
    (pureFour : ∀ s ∈ J, ∃ F ∈ J, F.card = 4 ∧ s ⊆ F)
    (root : ({r} : Finset V) ∈ J)
    (adjoin : ∀ F ∈ J, F.card = 4 → insert r (dropTwoGreatest F) ∈ J) :
    ∃ depth : ℕ, ConeCoverAt o J (depth + 2) 2 := by
  let up : Face (leastPairGraph J) →o Face J :=
    ⟨fun s => ⟨insert r s.val, by
      obtain ⟨_, F, hF, hc, hs⟩ := s.property
      exact (J.isRelLowerSet_faces (adjoin F hF hc)).2
        (Finset.insert_subset_insert r hs) (Finset.insert_nonempty _ _)⟩,
      fun _ _ h => Finset.insert_subset_insert r h⟩
  let endpoint : Face (leastPairGraph J) →o Face J :=
    ⟨fun _ => ⟨{r}, root⟩, fun _ _ _ => le_rfl⟩
  have upFromGraph : leastPairGraphInclusion J ≤ up := fun s => Finset.subset_insert r s.val
  have upFromRoot : endpoint ≤ up := fun s =>
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self r s.val)
  exact two_cover_of_least_pair_graph_fence fresh pureFour endpoint
    (.trans _ _ _ (.rel _ _ upFromGraph) (.symm _ _ (.rel _ _ upFromRoot)))
    (fun _ => Finset.card_singleton _)

end OrderedBase

section CyclicBoundary

/-- The edges of the cycle on the old labels `0, …, n-1`.
The extra label `n` is reserved for the cone apex. -/
def CyclicEdge (n : ℕ) (E : Finset (Fin (n + 1))) : Prop :=
  ∃ a b, a < b ∧ b.val < n ∧
    (b.val = a.val + 1 ∨ a.val = 0 ∧ b.val + 1 = n) ∧ E = {a, b}

/-- The possible tetrahedral facets, as unions of disjoint cycle edges. -/
def CyclicFacet (n : ℕ) (F : Finset (Fin (n + 1))) : Prop :=
  ∃ E H, CyclicEdge n E ∧ CyclicEdge n H ∧ Disjoint E H ∧ F = E ∪ H

/-- Nonempty subsets of the tetrahedra in the combinatorial cyclic boundary. -/
def cyclicBoundary (n : ℕ) : PreAbstractSimplicialComplex (Fin (n + 1)) where
  faces := {s | s.Nonempty ∧ ∃ F, CyclicFacet n F ∧ s ⊆ F}
  isRelLowerSet_faces := by
    rintro s ⟨hs, F, hF, hsub⟩
    exact ⟨hs, fun t ht htn => ⟨htn, F, hF, ht.trans hsub⟩⟩

variable {n : ℕ}

private theorem CyclicFacet.card {F : Finset (Fin (n + 1))} (h : CyclicFacet n F) : F.card = 4 := by
  obtain ⟨_, _, ⟨a, b, hab, _, _, rfl⟩, ⟨c, d, hcd, _, _, rfl⟩, hdisj, rfl⟩ := h
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab.ne, Finset.card_pair hcd.ne]

private theorem CyclicFacet.mem_boundary {F : Finset (Fin (n + 1))} (h : CyclicFacet n F) :
    F ∈ cyclicBoundary n :=
  ⟨Finset.card_pos.mp (by rw [h.card]; decide), F, h, Finset.Subset.rfl⟩

private theorem cyclicBoundary_fresh (n : ℕ) : Fresh (Fin.last n) (cyclicBoundary n) := by
  rintro s ⟨_, F, hF, hsub⟩ ho
  obtain ⟨_, _, ⟨a, b, hab, hb, _, rfl⟩, ⟨c, d, hcd, hd, _, rfl⟩, _, rfl⟩ := hF
  have h := hsub ho
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    Fin.val_last] at h
  rw [Fin.lt_def] at hab hcd
  omega

private theorem ordinaryEdge_adjoin_root (hn : 5 ≤ n) {a b : Fin (n + 1)}
    (hb : b.val < n) (hab : b.val = a.val + 1) (ha : a ≠ 0) :
    insert 0 ({a, b} : Finset (Fin (n + 1))) ∈ cyclicBoundary n := by
  let last : Fin (n + 1) := ⟨n - 1, by omega⟩
  let next : Fin (n + 1) := ⟨1, by omega⟩
  have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext (by simpa using h))
  have he : CyclicEdge n {a, b} := ⟨a, b, by simp [Fin.lt_def, hab], hb, Or.inl hab, rfl⟩
  have complete {v : Fin (n + 1)} (hv : CyclicEdge n {0, v})
      (hva : v ≠ a) (hvb : v ≠ b) :
      insert 0 ({a, b} : Finset (Fin (n + 1))) ∈ cyclicBoundary n := by
    have hb0 : b ≠ 0 := by rw [ne_eq, Fin.ext_iff, Fin.val_zero]; omega
    have hdisj : Disjoint ({0, v} : Finset (Fin (n + 1))) {a, b} := by
      simp [Finset.disjoint_left, Ne.symm ha, Ne.symm hb0, hva, hvb]
    exact ⟨Finset.insert_nonempty _ _, _, ⟨_, _, hv, he, hdisj, rfl⟩,
      Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_left _ (by simp), Finset.subset_union_right⟩⟩
  by_cases h : a.val = 1
  · exact complete (v := last)
      ⟨0, last, by change 0 < n - 1; omega, by change n - 1 < n; omega,
        Or.inr ⟨by simp, by change n - 1 + 1 = n; omega⟩, rfl⟩
      (by rw [ne_eq, Fin.ext_iff]; change n - 1 ≠ a.val; omega)
      (by rw [ne_eq, Fin.ext_iff]; change n - 1 ≠ b.val; omega)
  · exact complete (v := next)
      ⟨0, next, by change 0 < 1; decide, by change 1 < n; omega,
        Or.inl (by simp [next]), rfl⟩
      (by rw [ne_eq, Fin.ext_iff]; exact Ne.symm h)
      (by rw [ne_eq, Fin.ext_iff]; change 1 ≠ b.val; omega)

private theorem CyclicFacet.adjoin_root (hn : 5 ≤ n) {F : Finset (Fin (n + 1))}
    (hF : CyclicFacet n F) : insert 0 (dropTwoGreatest F) ∈ cyclicBoundary n := by
  by_cases hroot : (0 : Fin (n + 1)) ∈ F
  · exact ((cyclicBoundary n).isRelLowerSet_faces hF.mem_boundary).2
      (Finset.insert_subset_iff.mpr ⟨hroot, dropTwoGreatest_subset F⟩)
      (Finset.insert_nonempty _ _)
  obtain ⟨_, _, ⟨a, b, hab, hb, he, rfl⟩, ⟨c, d, hcd, hd, hf, rfl⟩, hdisj, rfl⟩ := hF
  have ha0 : a ≠ 0 := fun h => hroot (by simp [h])
  have hc0 : c ≠ 0 := fun h => hroot (by simp [h])
  have he' : b.val = a.val + 1 := he.resolve_right fun h => ha0 (Fin.ext (by simpa using h.1))
  have hf' : d.val = c.val + 1 := hf.resolve_right fun h => hc0 (Fin.ext (by simpa using h.1))
  have separate {p q r s : Fin (n + 1)} (hpq : p < q) (hrs : r < s)
      (hadj : q.val = p.val + 1) (hp : p ≠ 0) (hq : q.val < n)
      (hdisj : Disjoint ({p, q} : Finset (Fin (n + 1))) {r, s}) (hpr : p ≤ r) :
      insert 0 (dropTwoGreatest ({p, q} ∪ {r, s})) ∈ cyclicBoundary n := by
    have hne (x : Fin (n + 1)) (hx : x ∈ ({p, q} : Finset (Fin (n + 1)))) : x ≠ r :=
      fun h => Finset.disjoint_left.mp hdisj hx (by simp [h])
    have hpr' := hne p (by simp)
    have hqr' := hne q (by simp)
    have hqr : q < r := by
      rw [Fin.le_def] at hpr
      rw [Fin.lt_def]
      rw [ne_eq, Fin.ext_iff] at hpr' hqr'
      omega
    have hquad : ({p, q} ∪ {r, s} : Finset (Fin (n + 1))) = {p, q, r, s} := by
      ext x
      simp [or_left_comm]
    rw [hquad, dropTwoGreatest_quad hpq hqr hrs]
    exact ordinaryEdge_adjoin_root hn hq hadj hp
  rcases le_total a c with h | h
  · exact separate hab hcd he' ha0 hb hdisj h
  · rw [Finset.union_comm]
    exact separate hcd hab hf' hc0 hd hdisj.symm h

private theorem cyclicBoundary_pureFour (n : ℕ) :
    ∀ s ∈ cyclicBoundary n, ∃ F ∈ cyclicBoundary n, F.card = 4 ∧ s ⊆ F := by
  rintro s ⟨_, F, hF, hs⟩
  exact ⟨F, hF.mem_boundary, hF.card, hs⟩

private theorem cyclicBoundary_root (hn : 5 ≤ n) :
    ({0} : Finset (Fin (n + 1))) ∈ cyclicBoundary n := by
  let a : Fin (n + 1) := ⟨2, by omega⟩
  let b : Fin (n + 1) := ⟨3, by omega⟩
  have h := ordinaryEdge_adjoin_root hn (a := a) (b := b)
    (show b.val < n from by change 3 < n; omega) rfl
    (by rw [ne_eq, Fin.ext_iff]; change 2 ≠ 0; decide)
  exact ((cyclicBoundary n).isRelLowerSet_faces h).2 (by simp) (Finset.singleton_nonempty _)

/-- The least pairs of the cyclic tetrahedra can be coned to the first label
inside the original base. -/
theorem cyclicBoundary_adjoin_root (hn : 5 ≤ n) :
    ∀ F ∈ cyclicBoundary n, F.card = 4 →
      insert 0 (dropTwoGreatest F) ∈ cyclicBoundary n := by
  rintro F ⟨_, G, hG, hsub⟩ hc
  have hFG := Finset.eq_of_subset_of_card_le hsub (by rw [hG.card, hc])
  subst G
  exact hG.adjoin_root hn

/-- For every `n ≥ 5`, the first relative derived cone retaining the original
cyclic facet complex has a stable categorical two-cover. -/
theorem cyclicBoundary_two_cover (hn : 5 ≤ n) :
    ∃ depth : ℕ, ConeCoverAt (Fin.last n) (cyclicBoundary n) (depth + 2) 2 :=
  two_cover_of_least_pairs_with_root (cyclicBoundary_fresh n)
    (cyclicBoundary_pureFour n) (cyclicBoundary_root hn) (cyclicBoundary_adjoin_root hn)

/-- Deleting one old label leaves a cyclic interval of length at least four.
Every vertex of the interval is in a tetrahedron made of two edges of the interval. -/
private theorem exists_facet_avoiding (hn : 5 ≤ n) {a w : Fin (n + 1)}
    (ha : a.val < n) (hw : w.val < n) (hne : a ≠ w) :
    ∃ F, CyclicFacet n F ∧ a ∈ F ∧ w ∉ F := by
  rw [ne_eq, Fin.ext_iff] at hne
  let label (i : ℕ) (_ : i < n) : Fin (n + 1) :=
    ⟨if w.val + 1 + i < n then w.val + 1 + i else w.val + 1 + i - n, by split <;> omega⟩
  have old (i : ℕ) (hi : i < n) : (label i hi).val < n := by
    dsimp only [label]
    split <;> omega
  have avoids (i : ℕ) (hi : i < n - 1) : label i (by omega) ≠ w := by
    rw [ne_eq, Fin.ext_iff]
    dsimp only [label]
    split <;> omega
  have distinct (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
      label i hi ≠ label j hj := by
    rw [ne_eq, Fin.ext_iff]
    dsimp only [label]
    split <;> split <;> omega
  have edge (i : ℕ) (hi : i + 1 < n) : CyclicEdge n {label i (by omega), label (i + 1) hi} := by
    let u := label i (by omega)
    let v := label (i + 1) hi
    have step : v.val = u.val + 1 ∨ v.val = 0 ∧ u.val + 1 = n := by
      dsimp only [u, v, label]
      split <;> split <;> omega
    rcases step with h | ⟨hv, hu⟩
    · exact ⟨u, v, by rw [Fin.lt_def, h]; omega, old (i + 1) hi, Or.inl h, rfl⟩
    · exact ⟨v, u, by rw [Fin.lt_def, hv]; omega, old i (by omega),
        Or.inr ⟨hv, hu⟩, Finset.pair_comm u v⟩
  let t := if w.val < a.val then a.val - (w.val + 1) else n + a.val - (w.val + 1)
  have ht : t < n - 1 := by
    dsimp only [t]
    split <;> omega
  have atLabel : label t (by omega) = a := by
    apply Fin.ext
    by_cases h : w.val < a.val
    · dsimp only [label, t]
      simp only [ite_eq_left h]
      split <;> omega
    · dsimp only [label, t]
      simp only [ite_eq_right h]
      split <;> omega
  let k := min t (n - 5)
  have hkt : k ≤ t := min_le_left _ _
  have hk : k + 3 < n - 1 := by
    have h : k ≤ n - 5 := min_le_right _ _
    omega
  have htk : t ≤ k + 3 := by
    dsimp only [k]
    rw [min_def]
    split <;> omega
  let p := label k (by omega)
  let q := label (k + 1) (by omega)
  let r := label (k + 2) (by omega)
  let s := label (k + 3) (by omega)
  let F := ({p, q} : Finset (Fin (n + 1))) ∪ {r, s}
  have edgesDisjoint : Disjoint ({p, q} : Finset (Fin (n + 1))) {r, s} := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;>
      exact distinct _ _ (by omega) (by omega) (by omega) h
  refine ⟨F, ⟨_, _, edge k (by omega), edge (k + 2) (by omega), edgesDisjoint, rfl⟩, ?_, ?_⟩
  · rw [← atLabel]
    have h : t = k ∨ t = k + 1 ∨ t = k + 2 ∨ t = k + 3 := by omega
    rcases h with h | h | h | h <;> simp [F, p, q, r, s, h]
  · intro h
    simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with (h | h) | (h | h) <;> exact avoids _ (by omega) h.symm

/-- The stable category of the first relative derived cone on the original
cyclic facet complex is exactly two. -/
theorem cyclicBoundary_stable_category_two (hn : 5 ≤ n) :
    IsLeast {k : ℕ | ∃ depth, ConeCoverAt (Fin.last n) (cyclicBoundary n) depth k} 2 := by
  let _ : DecidableEq (Fin (n + 1)) := Classical.decEq _
  let J := cyclicBoundary n
  have fresh := cyclicBoundary_fresh n
  have old {F : Finset (Fin (n + 1))} (hF : F ∈ J) {v : Fin (n + 1)} (hv : v ∈ F) :
      v.val < n := by
    have hne : v ≠ Fin.last n := fun h => fresh F hF (h ▸ hv)
    rw [ne_eq, Fin.ext_iff, Fin.val_last] at hne
    have := v.isLt
    omega
  have undominated (a : Vertex J) (w : Fin (n + 1))
      (h : ∀ F ∈ J, a.val ∈ F → insert w F ∈ J) : w = a.val := by
    by_contra hne
    have aOld := old a.property (Finset.mem_singleton_self a.val)
    have wOld := old (h _ a.property (Finset.mem_singleton_self _)) (Finset.mem_insert_self w _)
    obtain ⟨F, hF, ha, hw⟩ := exists_facet_avoiding hn aOld wOld (Ne.symm hne)
    obtain ⟨G, _, hG, hsub⟩ := cyclicBoundary_pureFour n _ (h F hF.mem_boundary ha)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hw, hF.card, hG] at hle
    omega
  have nonisolated (a : Vertex J) :
      ∃ F : Face J, a.val ∈ F.val ∧ ∃ w ∈ F.val, w ≠ a.val := by
    obtain ⟨F, hF, hcard, hsub⟩ := cyclicBoundary_pureFour n _ a.property
    refine ⟨⟨F, hF⟩, hsub (Finset.mem_singleton_self _), ?_⟩
    by_contra! h
    have hs : F ⊆ {a.val} := fun w hw => Finset.mem_singleton.mpr (h w hw)
    have hle := Finset.card_le_card hs
    rw [hcard, Finset.card_singleton] at hle
    omega
  obtain ⟨d, hd⟩ := cyclicBoundary_two_cover hn
  refine ⟨⟨d + 2, hd⟩, ?_⟩
  rintro k ⟨depth, cover⟩
  exact cover_lower_of_nontrivial_undominated_base fresh undominated nonisolated
    ⟨0, cyclicBoundary_root hn⟩ depth k cover

/-- The original-base relative cone has weak category one, witnessed by its
contractible order complex, and stable category two. -/
theorem cyclicBoundary_weak_category_one_and_stable_category_two (hn : 5 ≤ n) :
    let _ : DecidableEq (Fin (n + 1)) := Classical.decEq _
    let J := cyclicBoundary n
    let L := cone (Fin.last n) J
    let _ : Fintype (OutsideFace L J) := Fintype.ofFinite _
    let K := relativeDerived L J
    let _ : Fintype (Face K) := Fintype.ofFinite _
    ContractibleSpace (Space (sd K)) ∧
      IsLeast {k : ℕ | ∃ depth, ConeCoverAt (Fin.last n) J depth k} 2 := by
  intro _ J L _ K _
  let _ : ContractibleSpace (Space K) := contractibleSpace_relativeCone (Fin.last n) J
  exact ⟨(BarycentricRealization.realizationHomeomorph K).contractibleSpace,
    cyclicBoundary_stable_category_two hn⟩

end CyclicBoundary

run_cmd do
  for decl in [``card_dropTwoGreatest_of_card_three, ``card_dropTwoGreatest_of_card_four,
      ``two_cover_of_least_pair_graph_fence, ``two_cover_of_least_pair_graph_contiguity,
      ``two_cover_of_least_pairs_with_root, ``cyclicBoundary_adjoin_root,
      ``cyclicBoundary_two_cover, ``cyclicBoundary_stable_category_two,
      ``cyclicBoundary_weak_category_one_and_stable_category_two] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms for {decl}: {axioms}"

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeCyclicBoundary
