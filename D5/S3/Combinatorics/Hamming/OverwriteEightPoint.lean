/- GID: D5/S3/Combinatorics/Hamming/OverwriteEightPoint
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/OverwriteEightPoint
   mirror-E: none(waiver:parameterized-three-axis-output-extremum)
   anchors: []
   utility: none
   digest: Count distinct overwrite rectangles by parallel directed edges and bound the eight-point extremum. -/

import D5.S3.Algebra.CoordinateOverwriteCorners
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.InformationTheory.Hamming
import Mathlib.SetTheory.Cardinal.NatCard

/-! Oriented displacement counts in finite subsets of coordinate products. -/

set_option autoImplicit false

open Function Finset
open scoped BigOperators
open D5.S3.Algebra.CoordinateOverwriteCorners

namespace D5.S3.Combinatorics.Hamming.OverwriteEightPoint

variable {ι : Type*} {X : ι → Type*}
noncomputable section
open scoped Classical

/-- Replace the selected coordinates by those of a prescribed word. -/
def replace (s : Finset ι) (x u : (i : ι) → X i) : (i : ι) → X i :=
  fun i => if i ∈ s then x i else u i

/-- Agreement of all coordinates in a prescribed subset. -/
def agrees (s : Finset ι) (d u : (i : ι) → X i) : Prop :=
  ∀ i ∈ s, u i = d i

/-- The source vertices of directed edges with support s; their targets are
obtained by replacing the coordinates of s by those of x. -/
def edges (E : Finset ((i : ι) → X i)) (d x : (i : ι) → X i) (s : Finset ι) :
    Finset ((i : ι) → X i) := by
  classical
  exact E.filter (fun u => agrees s d u ∧ replace s x u ∈ E)

/-- The edge count for a prescribed direction. -/
abbrev k (E : Finset ((i : ι) → X i)) (d x : (i : ι) → X i) (s : Finset ι) : ℕ :=
  (edges E d x s).card

private theorem mem_edges (E : Finset ((i : ι) → X i)) (d x : (i : ι) → X i)
    (s : Finset ι) (u : (i : ι) → X i) :
    u ∈ edges E d x s ↔ u ∈ E ∧ agrees s d u ∧ replace s x u ∈ E := by
  classical
  simp [edges]

private theorem replace_injOn (s : Finset ι) (d x : (i : ι) → X i)
    {U : Set ((i : ι) → X i)} (h : ∀ u ∈ U, agrees s d u) :
    Set.InjOn (replace s x) U := by
  intro u hu v hv he
  funext i
  by_cases hi : i ∈ s
  · exact (h u hu i hi).trans (h v hv i hi).symm
  · have h' := congrFun he i
    simpa [replace, hi] using h'

private theorem replace_back (s : Finset ι) (d x u : (i : ι) → X i)
    (h : agrees s d u) : replace s d (replace s x u) = u := by
  funext i
  by_cases hi : i ∈ s
  · simp [replace, hi, h i hi]
  · simp [replace, hi]

private theorem replace_union (s t : Finset ι) (x u : (i : ι) → X i) :
    replace s x (replace t x u) = replace (s ∪ t) x u := by
  funext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [replace, hs, ht]

private theorem targets_disjoint (E : Finset ((i : ι) → X i))
    (d x : (i : ι) → X i) (s : Finset ι)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, d i ≠ x i) :
    Disjoint (edges E d x s) ((edges E d x s).image (replace s x)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hv
  obtain ⟨i, hi⟩ := hs
  have he := ((mem_edges E d x s _).mp hu).2.1 i hi
  exact ha i hi (by simpa [replace, hi] using he.symm)

private theorem target_card (E : Finset ((i : ι) → X i))
    (d x : (i : ι) → X i) (s : Finset ι) :
    ((edges E d x s).image (replace s x)).card = k E d x s := by
  classical
  apply card_image_of_injOn
  exact replace_injOn s d x (fun u hu => ((mem_edges E d x s u).mp hu).2.1)

private theorem endpoints_subset (E : Finset ((i : ι) → X i))
    (d x : (i : ι) → X i) (s : Finset ι) :
    edges E d x s ∪ (edges E d x s).image (replace s x) ⊆ E := by
  classical
  intro u hu
  rcases mem_union.mp hu with h | h
  · exact ((mem_edges E d x s u).mp h).1
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    exact ((mem_edges E d x s v).mp hv).2.2

/-- The two endpoints of every nonempty active displacement form a matching. -/
theorem edge_matching_bound (E : Finset ((i : ι) → X i))
    (d x : (i : ι) → X i) (s : Finset ι)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, d i ≠ x i) :
    2 * k E d x s ≤ E.card := by
  classical
  have h := card_le_card (endpoints_subset E d x s)
  rw [card_union_of_disjoint (targets_disjoint E d x s hs ha), target_card] at h
  dsimp only [k] at *
  omega

private theorem saturated_endpoints (E : Finset ((i : ι) → X i))
    (d x : (i : ι) → X i) (s : Finset ι)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, d i ≠ x i) (hfull : E.card = 2 * k E d x s) :
    E = edges E d x s ∪ (edges E d x s).image (replace s x) := by
  classical
  apply (eq_of_subset_of_card_le (endpoints_subset E d x s) _).symm
  rw [card_union_of_disjoint (targets_disjoint E d x s hs ha), target_card]
  dsimp only [k] at *
  omega

private theorem saturated_shape (E : Finset ((i : ι) → X i))
    (d x : (i : ι) → X i) (s : Finset ι)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, d i ≠ x i) (hfull : E.card = 2 * k E d x s)
    {u : (i : ι) → X i} (hu : u ∈ E) :
    agrees s d u ∨ agrees s x u := by
  classical
  rw [saturated_endpoints E d x s hs ha hfull, mem_union] at hu
  rcases hu with h | h
  · exact Or.inl ((mem_edges E d x s u).mp h).2.1
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact Or.inr (fun i hi => by simp [replace, hi])

private theorem saturated_partner (E : Finset ((i : ι) → X i))
    (d x : (i : ι) → X i) (s : Finset ι)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, d i ≠ x i) (hfull : E.card = 2 * k E d x s)
    {u : (i : ι) → X i} (hu : u ∈ E) :
    (agrees s d u → replace s x u ∈ E) ∧ (agrees s x u → replace s d u ∈ E) := by
  classical
  rw [saturated_endpoints E d x s hs ha hfull, mem_union] at hu
  obtain ⟨i, hi⟩ := hs
  rcases hu with h | h
  · refine ⟨fun _ => ((mem_edges E d x s u).mp h).2.2, ?_⟩
    intro hx
    have hd := ((mem_edges E d x s u).mp h).2.1 i hi
    exact (ha i hi (hd.symm.trans (hx i hi))).elim
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    have hv' := (mem_edges E d x s v).mp hv
    refine ⟨?_, fun _ => by rw [replace_back s d x v hv'.2.1]; exact hv'.1⟩
    intro hd
    exact (ha i hi (by simpa [replace, hi] using (hd i hi).symm)).elim

/-- A saturated direction excludes directions crossing only part of its support. -/
theorem partial_overlap_empty (E : Finset ((i : ι) → X i))
    (d x : (i : ι) → X i) (s t : Finset ι)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, d i ≠ x i) (hfull : E.card = 2 * k E d x s)
    (hinter : (s ∩ t).Nonempty) (hnot : ¬ s ⊆ t) :
    k E d x t = 0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  have h := (mem_edges E d x t u).mp hu
  obtain ⟨i, hi⟩ := hinter
  have his := (mem_inter.mp hi).1
  have hit := (mem_inter.mp hi).2
  have hj : ∃ j ∈ s, j ∉ t := by
    by_contra hn
    push Not at hn
    exact hnot hn
  obtain ⟨j,hjs,hjt⟩ := hj
  have hlow := saturated_shape E d x s hs ha hfull h.1
  have hhigh := saturated_shape E d x s hs ha hfull h.2.2
  rcases hlow with hl | hl
  · rcases hhigh with hh | hh
    · exact ha i his (by simpa [replace, hit] using (hh i his).symm)
    · have hj' := hh j hjs
      simp [replace, hjt] at hj'
      exact ha j hjs ((hl j hjs).symm.trans hj')
  · exact ha i his ((h.2.1 i hit).symm.trans (hl i his))

private theorem replace_comm (s t : Finset ι) (a b u : (i : ι) → X i) (h : Disjoint s t) :
    replace s a (replace t b u) = replace t b (replace s a u) := by
  funext i
  by_cases hs : i ∈ s
  · have ht : i ∉ t := fun ht => (Finset.disjoint_left.mp h hs ht)
    simp [replace, hs, ht]
  · by_cases ht : i ∈ t <;> simp [replace, hs, ht]

private theorem agree_replace_of_disjoint (s t : Finset ι) (a b u : (i : ι) → X i)
    (h : Disjoint s t) : agrees t b (replace s a u) ↔ agrees t b u := by
  unfold agrees
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have hn : i ∉ s := fun hn => Finset.disjoint_left.mp h hn hi
  simp [replace, hn]

/-- With a saturated direction s and disjoint direction t, the t-edges
come in paired copies, each of which is counted by the s∪t-edges. -/
theorem disjoint_edge_double (E : Finset ((i : ι) → X i))
    (d x : (i : ι) → X i) (s t : Finset ι)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, d i ≠ x i) (hfull : E.card = 2 * k E d x s)
    (hst : Disjoint s t) :
    k E d x t = 2 * k E d x (s ∪ t) := by
  classical
  let diag := edges E d x (s ∪ t)
  have low_mem (u : (i : ι) → X i) : u ∈ diag ↔ u ∈ edges E d x t ∧ agrees s d u := by
    constructor
    · intro hu
      rcases (mem_edges E d x (s ∪ t) u).mp hu with ⟨huE, hun, hedef⟩
      have ht : agrees t d u := fun i hi => hun i (mem_union_right _ hi)
      have hd : agrees s d u := fun i hi => hun i (mem_union_left _ hi)
      have ha' : agrees s x (replace (s ∪ t) x u) :=
        fun i hi => by simp [replace, mem_union_left t hi]
      have hp := (saturated_partner E d x s hs ha hfull hedef).2 ha'
      rw [← replace_union, replace_back s d x _
        ((agree_replace_of_disjoint t s x d u hst.symm).mpr hd)] at hp
      exact ⟨(mem_edges E d x t u).mpr ⟨huE, ht, hp⟩, hd⟩
    · rintro ⟨hu, hd⟩
      rcases (mem_edges E d x t u).mp hu with ⟨huE, ht, hvE⟩
      have hs' := (agree_replace_of_disjoint t s x d u hst.symm).mpr hd
      have hp := (saturated_partner E d x s hs ha hfull hvE).1 hs'
      rw [replace_union] at hp
      exact (mem_edges E d x (s ∪ t) u).mpr
        ⟨huE, fun i hi => (mem_union.mp hi).elim (hd i) (ht i), hp⟩
  have high_fwd {u : (i : ι) → X i} (hu : u ∈ diag) :
      replace s x u ∈ edges E d x t := by
    obtain ⟨hu, hd⟩ := (low_mem u).mp hu
    rcases (mem_edges E d x t u).mp hu with ⟨huE, ht, hvE⟩
    have hu' := (saturated_partner E d x s hs ha hfull huE).1 hd
    have hv' := (saturated_partner E d x s hs ha hfull hvE).1
      ((agree_replace_of_disjoint t s x d u hst.symm).mpr hd)
    rw [replace_comm s t x x u hst] at hv'
    exact (mem_edges E d x t _).mpr
      ⟨hu', (agree_replace_of_disjoint s t x d u hst).mpr ht, hv'⟩
  have high_bwd {u : (i : ι) → X i} (hu : u ∈ edges E d x t) (hx : agrees s x u) :
      u ∈ diag.image (replace s x) := by
    rcases (mem_edges E d x t u).mp hu with ⟨huE, ht, hvE⟩
    have hu' := (saturated_partner E d x s hs ha hfull huE).2 hx
    have hv' := (saturated_partner E d x s hs ha hfull hvE).2
      ((agree_replace_of_disjoint t s x x u hst.symm).mpr hx)
    rw [replace_comm s t d x u hst] at hv'
    have hd : agrees s d (replace s d u) := fun i hi => by simp [replace, hi]
    have hed := (mem_edges E d x t _).mpr
      ⟨hu', (agree_replace_of_disjoint s t d d u hst).mpr ht, hv'⟩
    exact mem_image.mpr ⟨_, (low_mem _).mpr ⟨hed, hd⟩, replace_back s x d u hx⟩
  have split : edges E d x t = diag ∪ diag.image (replace s x) := by
    ext u
    rw [mem_union]
    constructor
    · intro hu
      have huE := ((mem_edges E d x t u).mp hu).1
      rcases saturated_shape E d x s hs ha hfull huE with hd | hx
      · exact Or.inl ((low_mem u).mpr ⟨hu, hd⟩)
      · exact Or.inr (high_bwd hu hx)
    · rintro (hu | hu)
      · exact ((low_mem u).mp hu).1
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
        exact high_fwd hv
  have hdis : Disjoint diag (diag.image (replace s x)) := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu hv
    have hd := ((low_mem u).mp hu).2
    obtain ⟨v,_,rfl⟩ := mem_image.mp hv
    obtain ⟨i,hi⟩ := hs
    exact ha i hi (by simpa [replace, hi] using (hd i hi).symm)
  have hcard : (diag.image (replace s x)).card = diag.card := by
    apply card_image_of_injOn
    exact replace_injOn s d x (fun u hu => ((low_mem u).mp hu).2)
  change (edges E d x t).card = 2 * diag.card
  rw [split, card_union_of_disjoint hdis, hcard]
  omega

/-- The set of coordinates on which the prescribed inputs differ. -/
def active [Fintype ι] (d x : (i : ι) → X i) : Finset ι :=
  univ.filter (fun i => d i ≠ x i)

private theorem mem_active [Fintype ι] (d x : (i : ι) → X i) (i : ι) :
    i ∈ active d x ↔ d i ≠ x i := by simp [active]

private def nonemptySubsets (S : Finset ι) : Finset (Finset ι) := S.powerset.erase ∅

private theorem mem_nonemptySubsets {S t : Finset ι} :
    t ∈ nonemptySubsets S ↔ t.Nonempty ∧ t ⊆ S := by
  simp [nonemptySubsets, nonempty_iff_ne_empty]

private theorem card_nonemptySubsets (S : Finset ι) :
    (nonemptySubsets S).card = 2 ^ S.card - 1 := by
  rw [nonemptySubsets, card_erase_of_mem (mem_powerset.mpr (empty_subset _)), card_powerset]

/-- The nonempty displacement supports. -/
def directions [Fintype ι] (d x : (i : ι) → X i) : Finset (Finset ι) :=
  nonemptySubsets (active d x)

private theorem mem_directions [Fintype ι] (d x : (i : ι) → X i) (s : Finset ι) :
    s ∈ directions d x ↔ s.Nonempty ∧ ∀ i ∈ s, d i ≠ x i := by
  simp [directions, mem_nonemptySubsets, subset_iff, mem_active]

/-- A labeled four-tuple of distinct reachable outputs contained in the given set. -/
def Rectangles (E : Finset ((i : ι) → X i)) (d x : (i : ι) → X i) :=
  {r : Bool × Bool → (i : ι) → X i //
    Injective r ∧ (∀ a, r a ∈ E) ∧ ∃ p q : Overwrite X, r = corner p q d x}

private def parallelCorners (x : (i : ι) → X i) (s : Finset ι)
    (u v : (i : ι) → X i) (a : Bool × Bool) : (i : ι) → X i :=
  let source := if a.1 then v else u
  if a.2 then replace s x source else source

private def edgeOwner (s : Finset ι) (u : (i : ι) → X i) : Overwrite X :=
  fun i => if i ∈ s then none else some (u i)

private theorem edgeOwner_corner (d x u v : (i : ι) → X i) (s : Finset ι)
    (hu : agrees s d u) (hv : agrees s d v) :
    parallelCorners x s u v = corner (edgeOwner s u) (edgeOwner s v) d x := by
  funext ab i
  rcases ab with ⟨a,b⟩
  by_cases hi : i ∈ s
  · cases a <;> cases b <;>
      simp [parallelCorners, corner, D5.S3.Algebra.CoordinateOverwriteCorners.eval, edgeOwner, replace,
        hi, hu i hi, hv i hi]
  · cases a <;> cases b <;>
      simp [parallelCorners, corner, D5.S3.Algebra.CoordinateOverwriteCorners.eval, edgeOwner, replace, hi]

private theorem parallel_injective (d x u v : (i : ι) → X i) (s : Finset ι)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, d i ≠ x i)
    (hu : agrees s d u) (hv : agrees s d v) (hne : u ≠ v) :
    Injective (parallelCorners x s u v) := by
  rw [edgeOwner_corner d x u v s hu hv, injective_corner_iff]
  have hvary : ∃ i, u i ≠ v i := by
    by_contra! hn
    exact hne (funext hn)
  obtain ⟨j,hj⟩ := hvary
  have hjs : j ∉ s := fun h => hj ((hu j h).trans (hv j h).symm)
  obtain ⟨i,hi⟩ := hs
  exact ⟨⟨i, by simp [inputWitness, edgeOwner, hi, ha i hi]⟩,
    ⟨j, by simp [conflict, edgeOwner, hjs, hj]⟩⟩

private theorem parallelCorners_mem (E : Finset ((i : ι) → X i))
    (d x u v : (i : ι) → X i) (s : Finset ι)
    (hu : u ∈ edges E d x s) (hv : v ∈ edges E d x s)
    (a : Bool × Bool) : parallelCorners x s u v a ∈ E := by
  obtain ⟨hu₀,_,hu₁⟩ := (mem_edges E d x s u).mp hu
  obtain ⟨hv₀,_,hv₁⟩ := (mem_edges E d x s v).mp hv
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> simp only [parallelCorners, Bool.false_eq_true, ite_false, ite_true] <;> assumption

private theorem corner_as_parallel (p q : Overwrite X) (d x : (i : ι) → X i)
    (s : Finset ι) (hs : ∀ i, i ∈ s ↔ inputWitness p q d x i) :
    let r := corner p q d x
    agrees s d (r (false,false)) ∧ agrees s d (r (true,false)) ∧
      r = parallelCorners x s (r (false,false)) (r (true,false)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rcases (hs i).mp hi with ⟨hp,hq,_⟩
    simp [corner, D5.S3.Algebra.CoordinateOverwriteCorners.eval, hp, hq]
  · intro i hi
    rcases (hs i).mp hi with ⟨hp,hq,_⟩
    simp [corner, D5.S3.Algebra.CoordinateOverwriteCorners.eval, hp, hq]
  · funext ab i
    rcases ab with ⟨a,b⟩
    by_cases hi : i ∈ s
    · rcases (hs i).mp hi with ⟨hp,hq,_⟩
      cases a <;> cases b <;>
        simp [corner, parallelCorners, D5.S3.Algebra.CoordinateOverwriteCorners.eval, replace, hi, hp, hq]
    · have hnot : ¬ inputWitness p q d x i := fun h => hi ((hs i).mpr h)
      cases hp : p i <;> cases hq : q i
      · have he : d i = x i := by simpa [inputWitness, hp, hq] using hnot
        cases a <;> cases b <;>
          simp [corner, parallelCorners, D5.S3.Algebra.CoordinateOverwriteCorners.eval, replace, hi, hp, hq, he]
      all_goals
        cases a <;> cases b <;>
          simp [corner, parallelCorners, D5.S3.Algebra.CoordinateOverwriteCorners.eval, replace, hi, hp, hq]

/-- Recover a unique direction and two ordered distinct edge sources from every
realizable four-tuple, and conversely realize every pair of edge sources. -/
def rectangleEquiv [Fintype ι] (E : Finset ((i : ι) → X i)) (d x : (i : ι) → X i) :
    (Σ s : directions d x, {ab : edges E d x s.val × edges E d x s.val // ab.1 ≠ ab.2}) ≃
      Rectangles E d x := by
  let encode : (Σ s : directions d x,
       {ab : edges E d x s.val × edges E d x s.val // ab.1 ≠ ab.2}) → Rectangles E d x := fun e =>
    let ⟨s, ⟨⟨u,v⟩, hne⟩⟩ := e
    have hs := (mem_directions d x s.val).mp s.property
    have hu := ((mem_edges E d x s.val u).mp u.property).2.1
    have hv := ((mem_edges E d x s.val v).mp v.property).2.1
    ⟨parallelCorners x s u v, parallel_injective d x u v s hs.1 hs.2 hu hv
       (fun h => hne (Subtype.ext h)), parallelCorners_mem E d x u v s u.property v.property,
       ⟨edgeOwner s u, edgeOwner s v, edgeOwner_corner d x u v s hu hv⟩⟩
  refine Equiv.ofBijective encode ⟨?_, ?_⟩
  · rintro ⟨s, ⟨⟨u,v⟩, h⟩⟩ ⟨t, ⟨⟨u',v'⟩, h'⟩⟩ he
    have hf := congrArg Subtype.val he
    have hun : u.val = u'.val := congrFun hf (false,false)
    have hvn : v.val = v'.val := congrFun hf (true,false)
    have hup : replace s.val x u = replace t.val x u' := congrFun hf (false,true)
    have hst : s = t := by
      apply Subtype.ext
      ext i
      have hs := (mem_directions d x s.val).mp s.property
      have ht := (mem_directions d x t.val).mp t.property
      have hh := congrFun hup i
      constructor
      · intro hi
        by_contra hn
        have hlow := ((mem_edges E d x s.val u).mp u.property).2.1 i hi
        exact hs.2 i hi (by simpa [replace, hi, hn, ← hun, hlow] using hh.symm)
      · intro hi
        by_contra hn
        have hlow := ((mem_edges E d x t.val u').mp u'.property).2.1 i hi
        exact ht.2 i hi (by simpa [replace, hi, hn, hun, hlow] using hh)
    subst t
    have hr : (⟨(u,v), h⟩ : {ab : edges E d x s.val × edges E d x s.val // ab.1 ≠ ab.2}) =
        ⟨(u',v'), h'⟩ := Subtype.ext (Prod.ext (Subtype.ext hun) (Subtype.ext hvn))
    rw [hr]
  · rintro ⟨r, hrinj, hrE, p,q,rfl⟩
    let s : Finset ι := univ.filter (inputWitness p q d x)
    have hmem (i : ι) : i ∈ s ↔ inputWitness p q d x i := by simp [s]
    have hin := (injective_corner_iff p q d x).mp hrinj
    have hs : s ∈ directions d x := by
      refine (mem_directions d x s).mpr ⟨?_, fun i hi => ((hmem i).mp hi).2.2⟩
      obtain ⟨i,hi⟩ := hin.1
      exact ⟨i,(hmem i).mpr hi⟩
    let r := corner p q d x
    obtain ⟨hu,hv,he⟩ := corner_as_parallel p q d x s hmem
    have hu' : r (false,false) ∈ edges E d x s := by
      refine (mem_edges E d x s _).mpr ⟨hrE _,hu,?_⟩
      convert hrE (false,true) using 1
      exact (congrFun he (false,true)).symm
    have hv' : r (true,false) ∈ edges E d x s := by
      refine (mem_edges E d x s _).mpr ⟨hrE _,hv,?_⟩
      convert hrE (true,true) using 1
      exact (congrFun he (true,true)).symm
    have hne : (⟨r (false,false), hu'⟩ : edges E d x s) ≠ ⟨r (true,false), hv'⟩ := by
      intro h
      have he : r (false,false) = r (true,false) := congrArg Subtype.val h
      have ht : (false,false) = (true,false) := hrinj he
      exact Bool.false_ne_true (congrArg Prod.fst ht)
    exact ⟨⟨⟨s,hs⟩,⟨(⟨_,hu'⟩,⟨_,hv'⟩),hne⟩⟩, Subtype.ext he.symm⟩

private theorem card_distinct_pair (α : Type*) [Fintype α] [Fintype {ab : α × α // ab.1 ≠ ab.2}] :
    Fintype.card {ab : α × α // ab.1 ≠ ab.2} =
      Fintype.card α * (Fintype.card α - 1) := by
  rw [Fintype.card_of_subtype ((univ : Finset α).offDiag) (by simp),
    offDiag_card, card_univ, Nat.mul_sub_left_distrib, mul_one]

/-- The exact cardinality of distinct rectangles, without counting multiplicity
from different choices of overwrite operations. -/
theorem card_rectangles [Fintype ι] (E : Finset ((i : ι) → X i)) (d x : (i : ι) → X i) :
    Nat.card (Rectangles E d x) =
      ∑ s ∈ directions d x, k E d x s * (k E d x s - 1) := by
  rw [← Nat.card_congr (rectangleEquiv E d x), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [card_distinct_pair, Fintype.card_coe]
  exact sum_attach (directions d x) (fun s => k E d x s * (k E d x s - 1))

private theorem saturated_sum [Fintype ι] (E : Finset ((i : ι) → X i))
    (d x : (i : ι) → X i) (s : Finset ι) (hs : s.Nonempty)
    (hsa : s ⊆ active d x) (hfull : E.card = 2 * k E d x s) :
    let B := active d x \ s
    let term := fun t => k E d x t * (k E d x t - 1)
    (∑ t ∈ directions d x, term t) =
      term s + ∑ t ∈ nonemptySubsets B, (term t + term (s ∪ t)) := by
  dsimp only
  let B := active d x \ s
  let C := nonemptySubsets B
  let f := fun t : Finset ι => s ∪ t
  let D := insert ∅ C
  let term := fun t => k E d x t * (k E d x t - 1)
  have hsa' : ∀ i ∈ s, d i ≠ x i := fun i hi => (mem_active d x i).mp (hsa hi)
  have memD {t : Finset ι} : t ∈ D ↔ t ⊆ B := by
    change t ∈ insert ∅ C ↔ t ⊆ B
    rw [mem_insert, show t ∈ C ↔ t.Nonempty ∧ t ⊆ B from mem_nonemptySubsets]
    by_cases h : t = ∅ <;> simp [h, nonempty_iff_ne_empty]
  have hdis : Disjoint C (D.image f) := by
    apply Finset.disjoint_left.mpr
    intro t ht he
    obtain ⟨u,_,rfl⟩ := mem_image.mp he
    obtain ⟨i,hi⟩ := hs
    have hsub := ((mem_nonemptySubsets).mp ht).2 (mem_union_left u hi)
    exact (mem_sdiff.mp hsub).2 hi
  have hf_inj : Set.InjOn f (↑D : Set (Finset ι)) := by
    intro u hu v hv h
    have hd (t : Finset ι) (ht : t ∈ D) : Disjoint s t := by
      apply Finset.disjoint_left.mpr
      exact fun i hi hit => (mem_sdiff.mp ((memD.mp ht) hit)).2 hi
    have hn := congrArg (fun t : Finset ι => t \ s) h
    change (s ∪ u) \ s = (s ∪ v) \ s at hn
    rwa [union_sdiff_cancel_left (hd u hu), union_sdiff_cancel_left (hd v hv)] at hn
  have hsub : C ∪ D.image f ⊆ directions d x := by
    intro t ht
    change t ∈ nonemptySubsets (active d x)
    rw [mem_nonemptySubsets]
    rcases mem_union.mp ht with ht | ht
    · have h := mem_nonemptySubsets.mp ht
      exact ⟨h.1, h.2.trans sdiff_subset⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
      exact ⟨hs.mono subset_union_left, union_subset hsa ((memD.mp hu).trans sdiff_subset)⟩
  have hzero (t : Finset ι) (ht : t ∈ directions d x) (hno : t ∉ C ∪ D.image f) :
      term t = 0 := by
    have ht' : t.Nonempty ∧ t ⊆ active d x := mem_nonemptySubsets.mp ht
    have hd : ¬ Disjoint s t := by
      intro h
      exact hno (mem_union_left _ (mem_nonemptySubsets.mpr
        ⟨ht'.1, subset_sdiff.mpr ⟨ht'.2,h.symm⟩⟩))
    have hns : ¬ s ⊆ t := by
      intro h
      exact hno (mem_union_right _ (mem_image.mpr
        ⟨t \ s, memD.mpr (sdiff_subset_sdiff_left s ht'.2), union_sdiff_of_subset h⟩))
    have hne : (s ∩ t).Nonempty := by
      rcases not_disjoint_iff.mp hd with ⟨i,hi,ht⟩
      exact ⟨i, mem_inter.mpr ⟨hi,ht⟩⟩
    have hz := partial_overlap_empty E d x s t hs hsa' hfull hne hns
    simp [term, hz]
  change (∑ t ∈ directions d x, term t) = term s + ∑ t ∈ C, (term t + term (s ∪ t))
  rw [← sum_subset hsub hzero, sum_union hdis, sum_image hf_inj]
  have hC : ∅ ∉ C := by simp [C, nonemptySubsets]
  dsimp only [D]
  rw [sum_insert hC, sum_add_distrib]
  simp only [f, union_empty]
  omega

/-- The sharp three-axis upper bound as a function of the input distance. -/
def eightBound (h : ℕ) : ℕ :=
  if h = 0 then 0 else if h = 1 then 12 else if h = 2 then 26 else 42

private theorem hamming_active [Fintype ι] [∀ i, DecidableEq (X i)]
    (d x : (i : ι) → X i) : hammingDist d x = (active d x).card := by
  simp [hammingDist, active]

private theorem pairScore_le (m : ℕ) (hm : m ≤ 3) : m * (m - 1) ≤ 6 := by
  have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> decide

private theorem doubleScore_le (m : ℕ) (hm : m ≤ 2) :
    (2 * m) * (2 * m - 1) + m * (m - 1) ≤ 14 := by
  have h : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases h with h | h | h <;> rw [h] <;> decide

private theorem doubleScore_le_two (m : ℕ) (hm : m ≤ 1) :
    (2 * m) * (2 * m - 1) + m * (m - 1) ≤ 2 := by
  have h : m = 0 ∨ m = 1 := by omega
  rcases h with h | h <;> rw [h]; decide

private theorem nonemptySubsets_pair {a b : ι} (hab : a ≠ b) :
    nonemptySubsets ({a,b} : Finset ι) = {{a},{b},{a,b}} := by
  have hsub : ({{a},{b},{a,b}} : Finset (Finset ι)) ⊆ nonemptySubsets {a,b} := by
    intro s h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp [mem_nonemptySubsets]
  have ha : ({a} : Finset ι) ≠ {a,b} := fun h =>
    hab.symm (mem_singleton.mp (h ▸ mem_insert_of_mem (mem_singleton_self b)))
  have hb : ({b} : Finset ι) ≠ {a,b} := fun h =>
    hab (mem_singleton.mp (h ▸ mem_insert_self a ({b} : Finset ι)))
  have hne : ({a} : Finset ι) ∉ ({{b},{a,b}} : Finset (Finset ι)) := by simp [hab, ha]
  apply (eq_of_subset_of_card_le hsub _).symm
  rw [card_nonemptySubsets, card_pair hab, card_insert_of_notMem hne, card_pair hb]
  decide

/-- At most eight points contain at most the indicated number of distinct
four-output rectangles when the inputs differ on at most three axes. -/
theorem card_rectangles_le_eight [Fintype ι]
    [∀ i, DecidableEq (X i)] (E : Finset ((i : ι) → X i))
    (d x : (i : ι) → X i) (hactive : hammingDist d x ≤ 3) (hE : E.card ≤ 8) :
    Nat.card (Rectangles E d x) ≤ eightBound (hammingDist d x) := by
  let A := active d x
  let h := A.card
  let term := fun t => k E d x t * (k E d x t - 1)
  have hh : h ≤ 3 := by simpa only [hamming_active] using hactive
  have hb (t : Finset (ι)) (ht : t.Nonempty) (hta : t ⊆ A) : k E d x t ≤ 4 := by
    have he := edge_matching_bound E d x t ht (fun i hi => (mem_active d x i).mp (hta hi))
    omega
  rw [card_rectangles, hamming_active]
  change (∑ t ∈ directions d x, term t) ≤ eightBound h
  by_cases hall : ∀ t ∈ directions d x, k E d x t ≤ 3
  · have ht (t : Finset (ι)) (ht : t ∈ directions d x) : term t ≤ 6 :=
      pairScore_le _ (hall t ht)
    have hs := sum_le_sum ht
    simp only [sum_const, Nat.nsmul_eq_mul] at hs
    change (∑ t ∈ directions d x, term t) ≤ (nonemptySubsets A).card * 6 at hs
    rw [card_nonemptySubsets] at hs
    change (∑ t ∈ directions d x, term t) ≤ (2^h - 1)*6 at hs
    have hc : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases hc with h' | h' | h' | h' <;> rw [h'] at hs ⊢ <;>
      exact hs.trans (by decide)
  · push Not at hall
    obtain ⟨s, hsd, hs4⟩ := hall
    obtain ⟨hs, hsa⟩ := (mem_nonemptySubsets (S := A)).mp hsd
    have hk : k E d x s = 4 := by have := hb s hs hsa; omega
    have hsa' : ∀ i ∈ s, d i ≠ x i := fun i hi => (mem_active d x i).mp (hsa hi)
    have hm := edge_matching_bound E d x s hs hsa'
    have hfull : E.card = 2 * k E d x s := by omega
    let B := A \ s
    have hBs : B.card + s.card = h := card_sdiff_add_card_eq_card hsa
    have hpos : 0 < s.card := card_pos.mpr hs
    have hB : B.card ≤ 2 := by omega
    have hsum := saturated_sum E d x s hs hsa hfull
    dsimp only at hsum
    change (∑ t ∈ directions d x, term t) =
      term s + ∑ t ∈ nonemptySubsets B, (term t + term (s ∪ t)) at hsum
    rw [hsum]
    have hsScore : term s = 12 := by simp [term,hk]
    rw [hsScore]
    have hdouble {t : Finset (ι)} (ht : t ⊆ B) :
        k E d x t = 2 * k E d x (s ∪ t) :=
      disjoint_edge_double E d x s t hs hsa' hfull (subset_sdiff.mp ht).2.symm
    have hterm {t : Finset (ι)} (ht : t ∈ nonemptySubsets B) :
        term t + term (s ∪ t) ≤ 14 := by
      obtain ⟨htn, htb⟩ := mem_nonemptySubsets.mp ht
      have h4 := hb t htn (htb.trans sdiff_subset)
      have hd := hdouble htb
      have hb2 : k E d x (s ∪ t) ≤ 2 := by omega
      simpa only [term, hd] using doubleScore_le _ hb2
    by_cases hc : B.card ≤ 1
    · have htot := sum_le_sum (fun t ht => hterm (t := t) ht)
      simp only [sum_const, Nat.nsmul_eq_mul, card_nonemptySubsets] at htot
      have hc' : B.card = 0 ∨ B.card = 1 := by omega
      rcases hc' with hc' | hc'
      · rw [hc'] at htot
        have hz : (∑ t ∈ nonemptySubsets B, (term t + term (s ∪ t))) = 0 :=
          Nat.eq_zero_of_le_zero (by simpa using htot)
        rw [hz]
        have h' : h = 1 ∨ h = 2 ∨ h = 3 := by omega
        rcases h' with he | he | he <;> rw [he] <;> decide
      · rw [hc'] at htot
        have h' : h = 2 ∨ h = 3 := by omega
        rcases h' with he | he <;> rw [he] <;> simp [eightBound] <;> omega
    · have hb2 : B.card = 2 := by omega
      have hh3 : h = 3 := by omega
      rw [hh3]
      change 12 + ∑ t ∈ nonemptySubsets B, (term t + term (s ∪ t)) ≤ 42
      obtain ⟨a,b,hab,habB⟩ := card_eq_two.mp hb2
      have h1 : ({a} : Finset (ι)) ∈ nonemptySubsets B :=
        mem_nonemptySubsets.mpr ⟨singleton_nonempty _, by simp [habB]⟩
      have h2 : ({b} : Finset (ι)) ∈ nonemptySubsets B :=
        mem_nonemptySubsets.mpr ⟨singleton_nonempty _, by simp [habB]⟩
      have hstart := hterm h1
      have hend := hterm h2
      have h3 : B ∈ nonemptySubsets B :=
        mem_nonemptySubsets.mpr ⟨card_pos.mp (by omega), Subset.rfl⟩
      have htotal := hterm h3
      have hdecomp (g : Finset (ι) → ℕ) :
          (∑ t ∈ nonemptySubsets B, g t) = g {a} + g {b} + g B := by
        rw [habB, nonemptySubsets_pair hab]
        have ha' : ({a} : Finset (ι)) ∉ ({{b},{a,b}} : Finset (Finset (ι))) := by
          simp [hab, show ({a} : Finset (ι)) ≠ {a,b} from
            fun he => hab.symm (mem_singleton.mp (he ▸ (mem_insert_of_mem (mem_singleton_self b))))]
        have hb' : ({b} : Finset (ι)) ≠ {a,b} := fun he =>
          hab (mem_singleton.mp (he ▸ (mem_insert_self a ({b} : Finset (ι)))))
        rw [sum_insert ha', sum_insert (by simpa only [mem_singleton] using hb'), sum_singleton]
        omega
      rw [hdecomp]
      by_cases hr : k E d x B = 4
      · have haB (i : ι) (hi : i ∈ B) : d i ≠ x i :=
          (mem_active d x i).mp (sdiff_subset hi)
        have hfB : E.card = 2 * k E d x B := by omega
        have hsingle (j j' : ι) (hjj : j ≠ j') (hB' : B = {j,j'}) :
            k E d x {j} = 0 := by
          apply partial_overlap_empty E d x B {j} (card_pos.mp (by omega)) haB hfB
          · exact ⟨j, by simp [hB']⟩
          · intro h
            have hmem := h (show j' ∈ B by simp [hB'])
            exact hjj.symm (mem_singleton.mp hmem)
        have hz1 := hsingle a b hab habB
        have hz2 := hsingle b a hab.symm (by simpa only [pair_comm] using habB)
        have hd1 := hdouble (mem_nonemptySubsets.mp h1).2
        have hd2 := hdouble (mem_nonemptySubsets.mp h2).2
        have hzd1 : k E d x (s ∪ {a}) = 0 := by omega
        have hzd2 : k E d x (s ∪ {b}) = 0 := by omega
        have ht1 : term {a} + term (s ∪ {a}) = 0 := by simp only [term, hz1,hzd1, Nat.zero_mul, Nat.add_zero]
        have ht2 : term {b} + term (s ∪ {b}) = 0 := by simp only [term, hz2,hzd2, Nat.zero_mul, Nat.add_zero]
        rw [ht1, ht2]
        omega
      · have h4 := hb B (mem_nonemptySubsets.mp h3).1 sdiff_subset
        have hd := hdouble (t := B) Subset.rfl
        have hsmall : k E d x (s ∪ B) ≤ 1 := by omega
        have hlast : term B + term (s ∪ B) ≤ 2 := by
          simpa only [term, hd] using doubleScore_le_two _ hsmall
        omega

private def box [Fintype ι] (d a : (i : ι) → X i) : Finset ((i : ι) → X i) :=
  Fintype.piFinset (fun i => {d i, a i})

private theorem card_box [Fintype ι] (d a : (i : ι) → X i) (hne : ∀ i, d i ≠ a i) :
    (box d a).card = 2 ^ Fintype.card ι := by
  rw [box, Fintype.card_piFinset]
  simp [hne]

private theorem box_edge_card [Fintype ι] (d a x : (i : ι) → X i) (hne : ∀ i, d i ≠ a i)
    {s : Finset ι} (ha : ∀ i ∈ s, a i = x i) :
    k (box d a) d x s = 2 ^ (Fintype.card ι - s.card) := by
  let U : (i : ι) → Finset (X i) := fun i => if i ∈ s then {d i} else {d i,a i}
  have he : edges (box d a) d x s = Fintype.piFinset U := by
    ext u
    rw [mem_edges, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hu, hlow, _⟩ i
      by_cases hi : i ∈ s
      · simp [U,hi,hlow i hi]
      · have := Fintype.mem_piFinset.mp hu i
        simpa [U,hi] using this
    · intro hu
      have hlow : agrees s d u := fun i hi => by simpa [U,hi] using hu i
      have hsrc : u ∈ box d a := by
        apply Fintype.mem_piFinset.mpr
        intro i
        by_cases hi : i ∈ s
        · simp [hlow i hi]
        · simpa [U,hi] using hu i
      refine ⟨hsrc, hlow, Fintype.mem_piFinset.mpr ?_⟩
      intro i
      by_cases hi : i ∈ s
      · simp [replace, hi, ha i hi]
      · simpa [replace, hi] using Fintype.mem_piFinset.mp hsrc i
  change (edges (box d a) d x s).card = _
  rw [he, Fintype.card_piFinset]
  have hprod : (∏ i, (U i).card) = ∏ i : ι, if i ∈ s then 1 else 2 := by
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · simp [U, hi]
    · simp [U, hi, card_pair (hne i)]
  rw [hprod, Finset.prod_ite]
  simp only [prod_const, one_pow, one_mul]
  congr 1
  have hd := card_sdiff_of_subset (subset_univ (s := s))
  rw [filter_notMem_eq_sdiff]
  simpa only [card_univ] using hd

private theorem box_score (S : Finset ι) (hc : S.card ≤ 3) :
    (∑ t ∈ nonemptySubsets S,
      (2 ^ (3 - t.card)) * (2 ^ (3 - t.card) - 1)) = eightBound S.card := by
  let f : ℕ → ℕ := fun j => (2 ^ (3 - j)) * (2 ^ (3 - j) - 1)
  let g : ℕ → ℕ := fun j => if j = 0 then 0 else f j
  have hsum : (∑ t ∈ nonemptySubsets S, f t.card) =
      ∑ t ∈ S.powerset, g t.card := by
    have hsub : nonemptySubsets S ⊆ S.powerset := erase_subset _ _
    calc
      _ = ∑ t ∈ nonemptySubsets S, g t.card := by
        apply sum_congr rfl
        intro t ht
        have hn := card_ne_zero.mpr (mem_nonemptySubsets.mp ht).1
        simp [g, hn]
      _ = _ := by
        apply sum_subset hsub
        intro t ht hn
        have he : t = ∅ := by
          by_contra h
          exact hn (mem_erase.mpr ⟨h,ht⟩)
        simp [he, g]
  change (∑ t ∈ nonemptySubsets S, f t.card) = eightBound S.card
  rw [hsum, sum_powerset, show (∑ j ∈ range (S.card + 1),
      ∑ t ∈ powersetCard j S, g t.card) =
        ∑ j ∈ range (S.card + 1), S.card.choose j * g j by
          apply sum_congr rfl
          intro j _
          simp only [sum_powersetCard, Nat.nsmul_eq_mul]]
  have h : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases h with he | he | he | he <;> rw [he] <;> decide

/-- Every distance class attains the upper bound if each axis has two values
available. The attaining set can be chosen to have exactly eight points. -/
theorem card_rectangles_eight_attained [Fintype ι]
    [∀ i, DecidableEq (X i)] [∀ i, Nontrivial (X i)] (d x : (i : ι) → X i)
    (hι : Fintype.card ι = 3) :
    ∃ E : Finset ((i : ι) → X i),
      E.card = 8 ∧ Nat.card (Rectangles E d x) = eightBound (hammingDist d x) := by
  let a : (i : ι) → X i := fun i => if d i ≠ x i then x i else
    Classical.choose (exists_ne (d i))
  have hne (i : ι) : d i ≠ a i := by
    by_cases h : d i = x i
    · simpa [a,h] using (Classical.choose_spec (exists_ne (d i))).symm
    · simp [a,h]
  refine ⟨box d a, by simpa [hι] using card_box d a hne, ?_⟩
  rw [card_rectangles, hamming_active]
  have hs : (∑ t ∈ directions d x, k (box d a) d x t * (k (box d a) d x t - 1)) =
      ∑ t ∈ nonemptySubsets (active d x), (2 ^ (3 - t.card)) * (2 ^ (3 - t.card) - 1) := by
    apply sum_congr rfl
    intro t ht
    have hsub := (mem_nonemptySubsets.mp ht).2
    have hax (i : ι) (hi : i ∈ t) : a i = x i := by
      have hn := (mem_active d x i).mp (hsub hi)
      simp [a,hn]
    rw [box_edge_card d a x hne hax]
    simp [hι]
  have hactive : (active d x).card ≤ 3 := le_trans (card_le_card (subset_univ _)) (by simp [hι])
  rw [hs, box_score _ hactive]

end

end D5.S3.Combinatorics.Hamming.OverwriteEightPoint
