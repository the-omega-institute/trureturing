/- GID: D5/S3/Topology/StableCategory/SubdivisionCarriers/SelectorCarrierNormalForm
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/SubdivisionCarriers/SelectorCarrierNormalForm
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Accelerated selector carriers transfer nullhomotopies at a common subdivision depth. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.SimplicialNullhomotopyApproximation
import D5.S3.Topology.StableCategory.OrderComplexNullhomotopy
import D5.S3.Topology.StableCategory.TerminalCarrierIteration
import D5.S3.Topology.StableCategory.ThreePieceCategoricalCover

/-! Face-member choices are coherent up to contiguity under ordinary subdivision. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.SubdivisionCarriers.SelectorCarrierNormalForm

open BarycentricGraphDistance (Face Vertex)
open BarycentricBaseRigidity (Contiguous faceImage sd retainedVertex)
open BarycentricNeighborhoodIteration (iteratedAmbient)
open TerminalCarrierIteration
  (acceleratedCarrier castCarrierMap castCarrierMap_simplicial chooseSelectorStep
    iteratedCarrierMap selectorIterate selectorIterate_mem)
open OrdinaryContiguityLift (Simplicial lift_chain subdivide comp_chains comp_image
  iterate_comp lift_iterates ofTotal of_total_simplicial iterated_ambient_add)
open OrderComplexNullhomotopy (subdivisionMaximum subdivisionMaximum_spec)
open ThreePieceCategoricalCover (mapAt)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open GeometricGraphTermination (realizedVertexMap)
open SimplicialNullhomotopyApproximation (realized_simplicial_map_contracts)
open Relation (ReflTransGen)
open TerminalCarrierIteration (SelectorStep)
open OrdinarySubdivisionMap (iterate)
open private image from D5.S3.Topology.OrdinarySubdivisionMap
open private faceMap onSubdivision of_comparable from
  D5.S3.Topology.StableCategory.OrdinaryContiguityLift
open private mem_faceImage_iff from D5.S3.Topology.GraphSubdivisionIntervals
open private subdivision_comp from D5.S3.Topology.StableCategory.FourPieceCategoricalCover
open private chain_at map_at_comp map_at_of_total from
  D5.S3.Topology.StableCategory.ThreePieceCategoricalCover
open private subdivide_simplicial flag_has_top identity_simplicial constant_iterate
  transport_postcomposition from D5.S3.Topology.StableCategory.TerminalCarrierIteration

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

/-- A selector from the second subdivision is in the contiguity class
of the subdivision of any selector from the first subdivision. -/
theorem selector_compares_to_subdivision {X : Type} [Finite X]
    (A : PreAbstractSimplicialComplex X)
    (s : Vertex (sd A) → Vertex A) (hs : Simplicial s)
    (smem : ∀ u, (s u).val ∈ u.val.val)
    (t : Vertex (sd (sd A)) → Vertex (sd A))
    (tmem : ∀ u, (t u).val ∈ u.val.val) :
    ReflTransGen Contiguous t (subdivide s hs) := by
  let maximum := subdivisionMaximum A
  let M := onSubdivision maximum
  have smap_le : ∀ u, faceMap s hs u ≤ maximum u := by
    intro u x hx
    obtain ⟨v, hv, rfl⟩ := (mem_faceImage_iff s u.property x).mp hx
    exact ((subdivisionMaximum_spec u).2 v.val hv) (smem v)
  have near : Contiguous t M := by
    intro u hu
    obtain ⟨top, _, htop⟩ := flag_has_top (sd A) hu
    refine ((sd A).isRelLowerSet_faces top.property).2 ?_
      ((hu.1.attach.image _).mono Finset.subset_union_left)
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨v, hv, rfl⟩ := (mem_faceImage_iff t hu x).mp hx
      exact htop v.val hv (tmem v)
    · obtain ⟨v, hv, rfl⟩ := (mem_faceImage_iff M hu x).mp hx
      exact htop v.val hv (subdivisionMaximum_spec v.val).1
  exact (ReflTransGen.single near).trans
    (of_comparable maximum (faceMap s hs) smap_le)

/-- Successively subdivide a selector while keeping both depths indexed
by their common shift. -/
private def shiftedSelector {X : Type} (A : PreAbstractSimplicialComplex X)
    (depth : ℕ) (s : SelectorStep A depth) : (n : ℕ) →
    {f : Vertex (iteratedAmbient A (depth + n + 1)).2 →
      Vertex (iteratedAmbient A (depth + n)).2 // Simplicial f}
  | 0 => ⟨s.map, s.simplicial⟩
  | n + 1 =>
    let f := shiftedSelector A depth s n
    ⟨subdivide f.1 f.2, subdivide_simplicial f.1 f.2⟩

/-- A selector at any later depth compares with the same number of ordinary
subdivisions of an earlier selector. -/
theorem selector_compares_to_iterate {X : Type} [Finite X]
    (A : PreAbstractSimplicialComplex X) (a : ℕ)
    (s : SelectorStep A a) (n : ℕ) (t : SelectorStep A (a + n)) :
    ReflTransGen Contiguous t.map
      (shiftedSelector A a s n).1 := by
  induction n with
  | zero =>
    refine ReflTransGen.single ?_
    intro u hu
    obtain ⟨top, _, htop⟩ := flag_has_top (iteratedAmbient A a).2 hu
    refine ((iteratedAmbient A a).2.isRelLowerSet_faces top.property).2 ?_
      ((hu.1.attach.image _).mono Finset.subset_union_left)
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨v, hv, rfl⟩ := (mem_faceImage_iff t.map hu x).mp hx
      exact htop v.val hv (t.member v)
    · obtain ⟨v, hv, rfl⟩ := (mem_faceImage_iff s.map hu x).mp hx
      exact htop v.val hv (s.member v)
  | succ n ih =>
    let q := TerminalCarrierIteration.chooseSelectorStep A (a + n)
    let f := shiftedSelector A a s n
    have : Finite (iteratedAmbient A (a + n)).1 := by
      induction (a + n) with
      | zero => exact ‹Finite X›
      | succ m ih =>
        change Finite (Face (iteratedAmbient A m).2)
        exact Finite.of_injective Subtype.val Subtype.val_injective
    have : Finite (iteratedAmbient A (a + n + 1)).1 := by
      change Finite (Face (iteratedAmbient A (a + n)).2)
      exact Finite.of_injective Subtype.val Subtype.val_injective
    exact (selector_compares_to_subdivision (iteratedAmbient A (a + n)).2
      q.map q.simplicial q.member t.map t.member).trans (lift_chain q.simplicial f.2 (ih q))

private theorem finite_depth {X : Type} [Finite X]
    (A : PreAbstractSimplicialComplex X) (k : ℕ) : Finite (iteratedAmbient A k).1 := by
  induction k with
  | zero => exact ‹Finite X›
  | succ k ih =>
    let := ih
    change Finite (Face (iteratedAmbient A k).2)
    infer_instance

private abbrev castDepth {X : Type} (A : PreAbstractSimplicialComplex X)
    {a a' c c' : ℕ} (ha : a = a') (hc : c = c')
    (f : Vertex (iteratedAmbient A a).2 → Vertex (iteratedAmbient A c).2) :=
  castCarrierMap (congrArg (iteratedAmbient A) ha) (congrArg (iteratedAmbient A) hc) f

private theorem cast_chain {J J' K K' : Σ V : Type, PreAbstractSimplicialComplex V}
    (hs : J = J') (ht : K = K') {f g : Vertex J.2 → Vertex K.2}
    (h : ReflTransGen Contiguous f g) :
    ReflTransGen Contiguous (castCarrierMap hs ht f) (castCarrierMap hs ht g) := by
  cases hs
  cases ht
  exact h

private theorem subdivide_congr {U V : Type}
    {J : PreAbstractSimplicialComplex U} {K : PreAbstractSimplicialComplex V}
    {f g : Vertex J → Vertex K} (hf : Simplicial f) (hg : Simplicial g) (h : f = g) :
    subdivide f hf = subdivide g hg := by
  cases h
  rfl

private abbrev subdividedAmbient (J : Σ V : Type, PreAbstractSimplicialComplex V) :
    Σ V : Type, PreAbstractSimplicialComplex V :=
  ⟨Face J.2, sd J.2⟩

private theorem subdivide_cast {J J' K K' : Σ V : Type, PreAbstractSimplicialComplex V}
    (hs : J = J') (ht : K = K') (f : Vertex J.2 → Vertex K.2) (hf : Simplicial f) :
    subdivide (castCarrierMap hs ht f) (castCarrierMap_simplicial hs ht f hf) =
      castCarrierMap (congrArg subdividedAmbient hs) (congrArg subdividedAmbient ht)
        (subdivide f hf) := by
  cases hs
  cases ht
  rfl

private theorem shifted_selector_eq {X : Type} (A : PreAbstractSimplicialComplex X)
    (a : ℕ) (s : SelectorStep A a) (r : ℕ) :
    (shiftedSelector A a s r).1 =
      castDepth A (Nat.succ_add a r) rfl
        (iteratedCarrierMap A (a + 1) a s.map s.simplicial r).1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let h := Nat.succ_add a r
    let g := iteratedCarrierMap A (a + 1) a s.map s.simplicial r
    calc
      _ = subdivide (castDepth A h rfl g.1)
          (castCarrierMap_simplicial (congrArg (iteratedAmbient A) h) rfl g.1 g.2) :=
        subdivide_congr (shiftedSelector A a s r).2 _ ih
      _ = _ := subdivide_cast (congrArg (iteratedAmbient A) h) rfl g.1 g.2

private theorem selector_compares_to_lift {X : Type} [Finite X]
    (A : PreAbstractSimplicialComplex X) (a r b : ℕ) (h : a + r = b)
    (s : SelectorStep A a) (t : SelectorStep A b) :
    ReflTransGen Contiguous t.map
      (castDepth A ((Nat.succ_add a r).trans (congrArg Nat.succ h)) h
        (iteratedCarrierMap A (a + 1) a s.map s.simplicial r).1) := by
  subst b
  rw [← shifted_selector_eq]
  exact selector_compares_to_iterate A a s r t

private theorem lift_carrier_chain {X : Type} [Finite X]
    (A : PreAbstractSimplicialComplex X) (a c : ℕ)
    {f g : Vertex (iteratedAmbient A a).2 → Vertex (iteratedAmbient A c).2}
    (hf : Simplicial f) (hg : Simplicial g) (h : ReflTransGen Contiguous f g) (r : ℕ) :
    ReflTransGen Contiguous (iteratedCarrierMap A a c f hf r).1
      (iteratedCarrierMap A a c g hg r).1 := by
  induction r with
  | zero => exact h
  | succ r ih =>
    let := finite_depth A (a + r)
    exact lift_chain (iteratedCarrierMap A a c f hf r).2
      (iteratedCarrierMap A a c g hg r).2 ih

private theorem lift_carrier_cast {X : Type} (A : PreAbstractSimplicialComplex X)
    {a a' c c' : ℕ} (ha : a = a') (hc : c = c')
    (f : Vertex (iteratedAmbient A a).2 → Vertex (iteratedAmbient A c).2)
    (hf : Simplicial f) (r : ℕ) :
    (iteratedCarrierMap A a' c' (castDepth A ha hc f)
      (castCarrierMap_simplicial (congrArg (iteratedAmbient A) ha)
        (congrArg (iteratedAmbient A) hc) f hf) r).1 =
      castDepth A (congrArg (· + r) ha) (congrArg (· + r) hc)
        (iteratedCarrierMap A a c f hf r).1 := by
  cases ha
  cases hc
  rfl

private theorem lift_carrier_comp {X : Type} (A : PreAbstractSimplicialComplex X) (a c d : ℕ)
    (f : Vertex (iteratedAmbient A a).2 → Vertex (iteratedAmbient A c).2)
    (g : Vertex (iteratedAmbient A c).2 → Vertex (iteratedAmbient A d).2)
    (hf : Simplicial f) (hg : Simplicial g) (r : ℕ) :
    (iteratedCarrierMap A a d (g ∘ f) (hg.comp hf) r).1 =
      (iteratedCarrierMap A c d g hg r).1 ∘ (iteratedCarrierMap A a c f hf r).1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let F := iteratedCarrierMap A a c f hf r
    let G := iteratedCarrierMap A c d g hg r
    calc
      _ = subdivide (G.1 ∘ F.1) (G.2.comp F.2) :=
        subdivide_congr (iteratedCarrierMap A a d (g ∘ f) (hg.comp hf) r).2 _ ih
      _ = _ := subdivision_comp F.1 G.1 F.2 G.2

private theorem cast_depth_comp {X : Type} (A : PreAbstractSimplicialComplex X)
    {a a' c c' d d' a'' d'' : ℕ} (ha : a = a') (hc : c = c') (hd : d = d')
    (ha' : a' = a'') (hd' : d' = d'')
    (f : Vertex (iteratedAmbient A a).2 → Vertex (iteratedAmbient A c).2)
    (g : Vertex (iteratedAmbient A c).2 → Vertex (iteratedAmbient A d).2) :
    castDepth A ha' hd' (castDepth A hc hd g ∘ castDepth A ha hc f) =
      castDepth A (ha.trans ha') (hd.trans hd') (g ∘ f) := by
  cases ha
  cases hc
  cases hd
  cases ha'
  cases hd'
  rfl

private theorem accelerated_source_depth (m : ℕ) : m + 3 * m = 4 * m := by
  calc
    m + 3 * m = 1 * m + 3 * m := congrArg (· + 3 * m) (Nat.one_mul m).symm
    _ = 4 * m := (Nat.add_mul 1 3 m).symm

/-- At every round the actual accelerated carrier is in the contiguity
class of the simultaneous subdivision of the composed selector. -/
theorem accelerated_carrier_normal_form {X : Type} [Finite X]
    (A : PreAbstractSimplicialComplex X) (select : ∀ k, SelectorStep A (4 * k + 3))
    (σ : ∀ k, SelectorStep A k) (m : ℕ) :
    ReflTransGen Contiguous (acceleratedCarrier A select m).1
      (castDepth A (accelerated_source_depth m) (Nat.zero_add (3 * m))
        (iteratedCarrierMap A m 0 (selectorIterate A σ m).1 (selectorIterate A σ m).2
          (3 * m)).1) := by
  induction m with
  | zero => exact .refl
  | succ m ih =>
    let old := acceleratedCarrier A select m
    let S := selectorIterate A σ m
    let h := accelerated_source_depth m
    let normal := iteratedCarrierMap A m 0 S.1 S.2 (3 * m)
    let r := 3 * m + 3
    let mid : m + r = 4 * m + 3 := congrArg (· + 3) h
    let src : m + 1 + r = 4 * m + 3 + 1 := (Nat.succ_add m r).trans (congrArg Nat.succ mid)
    let a : 4 * m + 3 + 1 = 4 * (m + 1) := (Nat.mul_succ 4 m).symm
    let c : r = 3 * (m + 1) := (Nat.mul_succ 3 m).symm
    let out := Nat.zero_add r
    let P := iteratedCarrierMap A m 0 S.1 S.2 r
    let Q := iteratedCarrierMap A (m + 1) m (σ m).map (σ m).simplicial r
    let L := iteratedCarrierMap A (4 * m) (3 * m) old.1 old.2 3
    have hP : Simplicial (castDepth A mid out P.1) :=
      castCarrierMap_simplicial (congrArg (iteratedAmbient A) mid)
        (congrArg (iteratedAmbient A) out) P.1 P.2
    have before : ReflTransGen Contiguous L.1 (castDepth A mid out P.1) := by
      have lifted := lift_carrier_chain A (4 * m) (3 * m) old.2
        (castCarrierMap_simplicial (congrArg (iteratedAmbient A) h)
          (congrArg (iteratedAmbient A) (Nat.zero_add (3 * m))) normal.1 normal.2)
        ih 3
      rw [lift_carrier_cast A h (Nat.zero_add (3 * m)) normal.1 normal.2 3] at lifted
      exact lifted
    have step := selector_compares_to_lift A m r (4 * m + 3) mid (σ m) (select m)
    have first := comp_chains (select m).map id (select m).simplicial
      (identity_simplicial _) before
    have second := comp_chains id (castDepth A mid out P.1)
      (identity_simplicial _) hP step
    have combined : ReflTransGen Contiguous (L.1 ∘ (select m).map)
        (castDepth A mid out P.1 ∘ castDepth A src mid Q.1) := first.trans second
    have rounded := cast_chain (congrArg (iteratedAmbient A) a)
      (congrArg (iteratedAmbient A) c) combined
    have hcomp : P.1 ∘ Q.1 =
        (iteratedCarrierMap A (m + 1) 0 (selectorIterate A σ (m + 1)).1
          (selectorIterate A σ (m + 1)).2 r).1 :=
      (lift_carrier_comp A (m + 1) m 0 (σ m).map S.1 (σ m).simplicial S.2 r).symm
    change ReflTransGen Contiguous (acceleratedCarrier A select (m + 1)).1
      (castDepth A a c (castDepth A mid out P.1 ∘ castDepth A src mid Q.1)) at rounded
    rw [cast_depth_comp, hcomp] at rounded
    exact rounded

private theorem lift_carrier_mapAt {X : Type} (A : PreAbstractSimplicialComplex X)
    (a c : ℕ) (f : Vertex (iteratedAmbient A a).2 → Vertex (iteratedAmbient A c).2)
    (hf : Simplicial f) (r : ℕ) :
    (iteratedCarrierMap A a c f hf r).1 =
      castCarrierMap (iterated_ambient_add A a r) (iterated_ambient_add A c r)
        (mapAt f hf r).1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let s := iterated_ambient_add A a r
    let t := iterated_ambient_add A c r
    let F := mapAt f hf r
    calc
      _ = subdivide (castCarrierMap s t F.1) (castCarrierMap_simplicial s t F.1 F.2) :=
        subdivide_congr (iteratedCarrierMap A a c f hf r).2 _ ih
      _ = _ := subdivide_cast s t F.1 F.2

private theorem cast_map_twice
    {J J' J'' K K' K'' : Σ V : Type, PreAbstractSimplicialComplex V}
    (s : J = J') (s' : J' = J'') (t : K = K') (t' : K' = K'')
    (f : Vertex J.2 → Vertex K.2) :
    castCarrierMap s' t' (castCarrierMap s t f) =
      castCarrierMap (s.trans s') (t.trans t') f := by
  cases s
  cases s'
  cases t
  cases t'
  rfl

private theorem normal_form_mapAt {X : Type} [Finite X] (A : PreAbstractSimplicialComplex X)
    (select : ∀ k, SelectorStep A (4 * k + 3)) (σ : ∀ k, SelectorStep A k) (m : ℕ) :
    ReflTransGen Contiguous (acceleratedCarrier A select m).1
      (castCarrierMap ((iterated_ambient_add A m (3 * m)).trans
        (congrArg (iteratedAmbient A) (accelerated_source_depth m))) rfl
        (mapAt (selectorIterate A σ m).1 (selectorIterate A σ m).2 (3 * m)).1) := by
  have h := accelerated_carrier_normal_form A select σ m
  rw [lift_carrier_mapAt A m 0 (selectorIterate A σ m).1 (selectorIterate A σ m).2] at h
  have eq := cast_map_twice (iterated_ambient_add A m (3 * m))
    (congrArg (iteratedAmbient A) (accelerated_source_depth m))
    (iterated_ambient_add A 0 (3 * m)) (congrArg (iteratedAmbient A) (Nat.zero_add (3 * m)))
    (mapAt (selectorIterate A σ m).1 (selectorIterate A σ m).2 (3 * m)).1
  exact Eq.mp (congrArg (ReflTransGen Contiguous (acceleratedCarrier A select m).1) eq) h

/-- A fixed-target contraction of the composed selector gives a terminal
contraction for the actual accelerated carrier. -/
theorem contraction_of_accelerated_carrier {X Y : Type} [Finite X]
    (A : PreAbstractSimplicialComplex X) (K : PreAbstractSimplicialComplex Y)
    (select : ∀ k, SelectorStep A (4 * k + 3)) (σ : ∀ k, SelectorStep A k)
    (m : ℕ) (g : Vertex A → Vertex K) (hg : Simplicial g) (b : Vertex K)
    (contract : ReflTransGen Contiguous (g ∘ (selectorIterate A σ m).1) (fun _ => b)) :
    ReflTransGen Contiguous
      ((mapAt g hg (3 * m)).1 ∘ (acceleratedCarrier A select m).1)
      (fun _ => retainedVertex (3 * m) b) := by
  let S := selectorIterate A σ m
  let J := (iteratedAmbient A m).2
  let r := 3 * m
  let G := mapAt g hg r
  let P := mapAt S.1 S.2 r
  let h := (iterated_ambient_add A m r).trans
    (congrArg (iteratedAmbient A) (accelerated_source_depth m))
  have follows := comp_chains (id : Vertex (iteratedAmbient A (4 * m)).2 → _)
    G.1 (identity_simplicial _) G.2 (normal_form_mapAt A select σ m)
  have hc : ∀ s ∈ J, image s (fun _ => b.val) ∈ K := by
    intro s hs
    have he : image s (fun _ => b.val) = {b.val} :=
      Finset.image_const (J.isRelLowerSet_faces hs).1 _
    rw [he]
    exact b.property
  have hconst : ofTotal (K := J) (fun _ => b.val) hc = fun _ => b := by
    funext v
    exact Subtype.ext rfl
  let := finite_depth A m
  have initial : ReflTransGen Contiguous (g ∘ S.1) (ofTotal (fun _ => b.val) hc) :=
    hconst.symm ▸ contract
  have lifted := chain_at (hg.comp S.2) (of_total_simplicial _ hc) initial r
  rw [map_at_comp S.1 g S.2 hg r, map_at_of_total (fun _ => b.val) hc r,
    constant_iterate b hc r] at lifted
  exact follows.trans (transport_postcomposition h P.1 G.1 _ lifted)

/-- A nullhomotopic realization contracts through the accelerated carrier
at every sufficiently late round, in any finite dimension. -/
theorem eventually_contracts_accelerated_carrier {X Y : Type} [Fintype X] [Fintype Y]
    (A : PreAbstractSimplicialComplex X) (K : PreAbstractSimplicialComplex Y)
    (g : Vertex A → Vertex K) (hg : Simplicial g) (fallback : Vertex K) (q : Space K)
    (H : (realizedVertexMap fallback g hg).Homotopy (ContinuousMap.const (Space A) q)) :
    ∃ (b : Vertex K) (d : ℕ), ∀ m, d ≤ m → ∀ select : ∀ k, SelectorStep A (4 * k + 3),
      ReflTransGen Contiguous ((mapAt g hg (3 * m)).1 ∘ (acceleratedCarrier A select m).1)
        (fun _ => retainedVertex (3 * m) b) := by
  obtain ⟨b, d, fixed⟩ := realized_simplicial_map_contracts fallback g hg q H
  refine ⟨b, d, fun m hm select => ?_⟩
  let σ := chooseSelectorStep A
  exact contraction_of_accelerated_carrier A K select σ m g hg b
    (fixed m hm (selectorIterate A σ m).1 (selectorIterate_mem A σ m))

/-- A fixed-target contraction lifts through any pointwise carrier that is
contiguous to the simultaneous subdivision of its chosen source map. This
comparison form works for parameters of arbitrary dimension. -/
theorem contraction_of_selector_normal_form {X Y : Type} [Finite X]
    (A : PreAbstractSimplicialComplex X) (K : PreAbstractSimplicialComplex Y)
    (m r : ℕ) (g : X → Y) (hg : ∀ s ∈ A, image s g ∈ K)
    (sel : (iteratedAmbient A m).1 → X)
    (hsel : ∀ s ∈ (iteratedAmbient A m).2, image s sel ∈ A)
    (b : Vertex K)
    (contract : ReflTransGen Contiguous
      (ofTotal (g ∘ sel) (comp_image sel hsel g hg)) (fun _ => b))
    (f : Vertex (iteratedAmbient A (m + r)).2 → Vertex (iteratedAmbient A r).2)
    (compare : ReflTransGen Contiguous f
      (castCarrierMap (iterated_ambient_add A m r) rfl
        (ofTotal (iterate sel hsel r).val (iterate sel hsel r).property))) :
    ReflTransGen Contiguous
      (ofTotal (iterate g hg r).val (iterate g hg r).property ∘ f)
      (fun _ => retainedVertex r b) := by
  have finite (k : ℕ) : Finite (iteratedAmbient A k).1 := by
    induction k with
    | zero => exact ‹Finite X›
    | succ k hk =>
      let := hk
      change Finite (Face (iteratedAmbient A k).2)
      infer_instance
  have : Finite (iteratedAmbient A m).1 := finite m
  let post := ofTotal (iterate g hg r).val (iterate g hg r).property
  let lifted := ofTotal (iterate sel hsel r).val (iterate sel hsel r).property
  have follows := comp_chains (id : Vertex (iteratedAmbient A (m + r)).2 → _)
    post (identity_simplicial _) (of_total_simplicial _ _) compare
  have hconst : ∀ s ∈ (iteratedAmbient A m).2, image s (fun _ => b.val) ∈ K := by
    intro s hs
    have he : image s (fun _ => b.val) = {b.val} :=
      Finset.image_const ((iteratedAmbient A m).2.isRelLowerSet_faces hs).1 _
    rw [he]
    exact b.property
  have contraction := lift_iterates (g ∘ sel) (fun _ => b.val)
    (comp_image sel hsel g hg) hconst contract r
  have hstart :
      ofTotal (iterate (g ∘ sel) (comp_image sel hsel g hg) r).val
        (iterate (g ∘ sel) (comp_image sel hsel g hg) r).property = post ∘ lifted := by
    funext v
    apply Subtype.ext
    exact congrFun (iterate_comp sel hsel g hg r) v.val
  rw [hstart, constant_iterate b hconst r] at contraction
  exact follows.trans
    (transport_postcomposition (iterated_ambient_add A m r) lifted post _ contraction)

end

end D5.S3.Topology.StableCategory.SubdivisionCarriers.SelectorCarrierNormalForm
