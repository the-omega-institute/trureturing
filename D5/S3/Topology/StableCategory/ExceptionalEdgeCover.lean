/- GID: D5/S3/Topology/StableCategory/ExceptionalEdgeCover
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/ExceptionalEdgeCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A two-cover for cone attachments with exceptional cofaces. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.FacetClusterFold

/-! Categorical covers of cone attachments with exceptional cofaces. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.ExceptionalEdgeCover

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical HasCategoricalCover)
open FacetClusterFold (facesIn)
open PartialOrder (NonemptyFiniteChains)
open RelativeCoverNecessity (FixedOrderMaps RelativeOrderFence)
open SubdivisionCategoricalCover (hasCategoricalCover_double_subdivision)
open Relation (EqvGen)

open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover
open private trans_fence from D5.S3.Topology.StableCategory.FacetClusterFold

section Posets

variable {P : Type*} [PartialOrder P]

/-- The points with no marked predecessor. -/
def avoiding (E : Set P) : Set P := {x | ¬ ∃ e ∈ E, e ≤ x}

private def aboveMark (E : Set P) : Set P := {x | ∃ e ∈ E, e ≤ x}

/-- Independent coordinates can change one at a time, with a uniform
direction of comparison at each step. -/
private theorem fence_pi {ι : Type*} [Finite ι] {f g : ι → P}
    (h : ∀ i, EqvGen (· ≤ ·) (f i) (g i)) : EqvGen (· ≤ ·) f g := by
  classical
  let := Fintype.ofFinite ι
  let mix (s : Finset ι) (j : ι) := if j ∈ s then g j else f j
  have reach (s : Finset ι) : EqvGen (· ≤ ·) f (mix s) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : mix ∅ = f := by funext j; simp [mix]
      rw [he]
      exact .refl _
    | @insert i s hi ih =>
      let update (a : P) := Function.update (mix s) i a
      have start : update (f i) = mix s := by
        apply Function.update_eq_self_iff.mpr
        simp [mix, hi]
      have finish : update (g i) = mix (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [update, mix]
        · simp [update, mix, hj]
      have mono : Monotone update := by
        intro a b hab j
        by_cases hj : j = i
        · subst j
          simpa [update] using hab
        · simp [update, Function.update_of_ne hj]
      have path := map_fence update (fun a b hab => .rel _ _ (mono hab)) (h i)
      rw [start, finish] at path
      exact .trans _ _ _ ih path
  have he : mix Finset.univ = g := by funext j; simp [mix]
  rw [← he]
  exact reach Finset.univ

private theorem categorical_aboveMark [Finite P] (E : Set P) (p : P)
    (unique : ∀ {e f x : P}, e ∈ E → f ∈ E → e ≤ x → f ≤ x → e = f)
    (connected : ∀ x : P, EqvGen (· ≤ ·) x p) : Categorical (aboveMark E) := by
  classical
  let B := aboveMark E
  have hasMark (x : B) : ∃ e ∈ E, e ≤ x.val := x.property
  let label (x : B) : E := ⟨(hasMark x).choose, (hasMark x).choose_spec.1⟩
  have below (x : B) : (label x).val ≤ x.val := (hasMark x).choose_spec.2
  have same {x y : B} (hxy : x ≤ y) : label x = label y :=
    Subtype.ext (unique (label x).property (label y).property
      ((below x).trans hxy) (below y))
  let row (v : E → P) : B →o P :=
    ⟨fun x => v (label x), fun _ _ hxy => le_of_eq (congrArg v (same hxy))⟩
  have mono : Monotone row := fun _ _ h x => h (label x)
  have path : EqvGen (· ≤ ·) (row Subtype.val) (OrderHom.const B p) :=
    map_fence row (fun _ _ h => .rel _ _ (mono h))
      (fence_pi (f := fun e : E => e.val) (g := fun _ => p) (fun e => connected e.val))
  have down : row Subtype.val ≤ (OrderEmbedding.subtype B).toOrderHom := below
  exact ⟨p, .trans _ _ _ (.symm _ _ (.rel _ _ down)) path⟩

/-- If the avoiding region is categorical and every point lies above at most
one mark, a connected finite poset has a categorical lower two-cover at depth two. -/
theorem hasCategoricalCover_double_subdivision_of_marks [Finite P] (E : Set P)
    (unique : ∀ {e f x : P}, e ∈ E → f ∈ E → e ≤ x → f ≤ x → e = f)
    (connected : ∀ x y : P, EqvGen (· ≤ ·) x y)
    (hA : Categorical (avoiding E)) :
    HasCategoricalCover (NonemptyFiniteChains (NonemptyFiniteChains P)) 2 := by
  obtain ⟨p, hp⟩ := hA
  refine hasCategoricalCover_double_subdivision (A := avoiding E) (B := aboveMark E)
    ⟨p, hp⟩ (categorical_aboveMark E p unique (fun x => connected x p)) ?_
  intro x
  exact (Classical.em (x ∈ aboveMark E)).elim Or.inr Or.inl

end Posets

section Complexes

variable {V : Type*}

private abbrev Complex (V : Type*) := PreAbstractSimplicialComplex V

/-- A face survives if it contains no marked edge. -/
def Avoids (E : Set (Finset V)) (s : Finset V) : Prop := ∀ e ∈ E, ¬ e ⊆ s

private def trim (E : Set (Finset V)) (K : Complex V) : Complex V where
  faces := {s | s ∈ K ∧ Avoids E s}
  isRelLowerSet_faces := by
    rintro s ⟨hs, ha⟩
    exact ⟨(K.isRelLowerSet_faces hs).1, fun t hts ht =>
      ⟨(K.isRelLowerSet_faces hs).2 hts ht, fun e he het => ha e he (het.trans hts)⟩⟩

private theorem trim_mono (E : Set (Finset V)) {R K : Complex V} (h : R ≤ K) :
    trim E R ≤ trim E K := fun _ hs => ⟨h hs.1, hs.2⟩

private theorem trim_sup (E : Set (Finset V)) (R C : Complex V) :
    trim E (R ⊔ C) = trim E R ⊔ trim E C := by
  apply SetLike.ext
  intro s
  change ((s ∈ R ∨ s ∈ C) ∧ Avoids E s) ↔
    (s ∈ R ∧ Avoids E s) ∨ (s ∈ C ∧ Avoids E s)
  exact ⟨fun ⟨h, ha⟩ => h.elim (fun hR => Or.inl ⟨hR, ha⟩)
      (fun hC => Or.inr ⟨hC, ha⟩),
    fun h => h.elim (fun ⟨hR, ha⟩ => ⟨Or.inl hR, ha⟩) (fun ⟨hC, ha⟩ => ⟨Or.inr hC, ha⟩)⟩

private theorem avoids_insert [DecidableEq V] {E : Set (Finset V)} {s : Finset V} {a : V}
    (hs : Avoids E s) (ha : ∀ e ∈ E, e ⊆ insert a s → a ∉ e) :
    Avoids E (insert a s) := by
  intro e he hes
  apply hs e he
  intro v hv
  exact (Finset.mem_insert.mp (hes hv)).resolve_left
    (fun h => ha e he hes (h ▸ hv))

/-- The whole piece may have an exceptional simplex. Every face outside its
main cone must contain a mark, and the apex must avoid marks in that cone. -/
structure ConePiece [DecidableEq V] (E : Set (Finset V)) (K : PreAbstractSimplicialComplex V) where
  main : PreAbstractSimplicialComplex V
  main_le : main ≤ K
  apex : V
  tip : ({apex} : Finset V) ∈ main
  cone : ∀ s ∈ main, insert apex s ∈ main
  avoids_apex : ∀ e ∈ E, e ∈ main → apex ∉ e
  outside_marked : ∀ s ∈ K, s ∉ main → ∃ e ∈ E, e ⊆ s

private theorem edge_not_subset_singleton {e : Finset V}
    (he : e.card = 2) (v : V) : ¬ e ⊆ ({v} : Finset V) := by
  classical
  intro h
  have hc := Finset.card_le_card h
  simp [he] at hc

private theorem ConePiece.trim_cone [DecidableEq V] {E : Set (Finset V)} {K : Complex V}
    (C : ConePiece E K) (edges : ∀ e ∈ E, e.card = 2) :
    ({C.apex} : Finset V) ∈ trim E K ∧ ∀ s ∈ trim E K, insert C.apex s ∈ trim E K := by
  classical
  refine ⟨⟨C.main_le C.tip, fun e he => edge_not_subset_singleton (edges e he) _⟩, ?_⟩
  rintro s ⟨hs, ha⟩
  have hm : s ∈ C.main := by
    by_contra hn
    obtain ⟨e, he, hes⟩ := C.outside_marked s hs hn
    exact ha e he hes
  have hcone := C.cone s hm
  exact ⟨C.main_le hcone, avoids_insert ha (fun e he hsub =>
    C.avoids_apex e he ((C.main.isRelLowerSet_faces hcone).2 hsub
      (Finset.card_pos.mp (by rw [edges e he]; decide))))⟩

/-- A trimmed cone can be peeled across a conical trace. The four comparisons
keep every face of the retained complex fixed. -/
private theorem peel_cone [DecidableEq V] {A R C : Complex V}
    (hCA : C ≤ A) (gate : Finset V) (a b : V)
    (support : ∀ v : V, ({v} : Finset V) ∈ R → ({v} : Finset V) ∈ C → v ∈ gate)
    (cone : ∀ s ∈ C, insert a s ∈ C)
    (trace : ∀ s ∈ C, insert b (s ∩ gate) ∈ R ∧ insert b (s ∩ gate) ∈ C) :
    RelativeOrderFence (facesIn A (R ⊔ C)) (facesIn A R) := by
  classical
  let D := facesIn A (R ⊔ C)
  let T := facesIn A R
  let cut (s : Finset V) := s ∩ gate
  have cut_mono : Monotone cut := fun _ _ h => Finset.inter_subset_inter h le_rfl
  have cut_le (s : Finset V) : cut s ⊆ s := Finset.inter_subset_left
  have old_below {s t : Finset V} (ht : t ∈ R) (hs : s ∈ C) (hts : t ⊆ s) :
      t ⊆ cut s := by
    intro x hx
    have hxR := (R.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_nonempty x)
    have hxC := (C.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr (hts hx))
      (Finset.singleton_nonempty x)
    exact Finset.mem_inter.mpr ⟨hts hx, support x hxR hxC⟩
  have new_mem (s : D) (hs : s.val.val ∉ R) : s.val.val ∈ C :=
    (show s.val.val ∈ R ∨ s.val.val ∈ C from s.property).resolve_left hs
  let row (F : Finset V → Finset V) (hm : Monotone F) (hc : ∀ s, cut s ⊆ F s)
      (hC : ∀ s ∈ C, F s ∈ C) : FixedOrderMaps D T := by
    let f (s : D) : Face A :=
      if hs : s.val.val ∈ R then s.val else ⟨F s.val.val, hCA (hC _ (new_mem s hs))⟩
    refine ⟨⟨f, ?_⟩, fun s hs => dite_eq_left (show s.val.val ∈ R from hs)⟩
    intro s t hst
    change s.val.val ⊆ t.val.val at hst
    by_cases ht : t.val.val ∈ R
    · have hs : s.val.val ∈ R :=
        (R.isRelLowerSet_faces ht).2 hst (A.isRelLowerSet_faces s.val.property).1
      change f s ≤ f t
      rw [show f s = s.val from dite_eq_left hs, show f t = t.val from dite_eq_left ht]
      exact hst
    · have et : f t = ⟨F t.val.val, hCA (hC _ (new_mem t ht))⟩ := dite_eq_right ht
      by_cases hs : s.val.val ∈ R
      · change f s ≤ f t
        rw [show f s = s.val from dite_eq_left hs, et]
        exact (old_below hs (new_mem t ht) hst).trans (hc t.val.val)
      · have es : f s = ⟨F s.val.val, hCA (hC _ (new_mem s hs))⟩ := dite_eq_right hs
        change f s ≤ f t
        rw [es, et]
        exact hm hst
  have add_mono (x : V) : Monotone (insert x : Finset V → Finset V) :=
    fun _ _ h => Finset.insert_subset_insert x h
  have add_le (x : V) (s : Finset V) : s ⊆ insert x s := by
    intro y hy
    exact Finset.mem_insert_of_mem hy
  let F (s : Finset V) := insert a s
  let G (s : Finset V) := insert a (cut s)
  let H (s : Finset V) := insert b (cut s)
  let I (s : Finset V) := insert a (H s)
  have row_val (F : Finset V → Finset V) (hm : Monotone F)
      (hc : ∀ s, cut s ⊆ F s) (hC : ∀ s ∈ C, F s ∈ C)
      (s : D) (hs : s.val.val ∉ R) :
      ((row F hm hc hC).val s).val = F s.val.val := by
    change (if ht : s.val.val ∈ R then s.val else
      (⟨F s.val.val, hCA (hC _ (new_mem s ht))⟩ : Face A)).val = _
    rw [dite_eq_right hs]
  have cut_le_F (s : Finset V) : cut s ⊆ F s := (cut_le s).trans (add_le a s)
  have cut_le_I (s : Finset V) : cut s ⊆ I s :=
    (add_le b (cut s)).trans (add_le a (H s))
  have G_mem (s : Finset V) (hs : s ∈ C) : G s ∈ C :=
    (C.isRelLowerSet_faces (cone s hs)).2 (add_mono a (cut_le s))
      ⟨a, Finset.mem_insert_self _ _⟩
  have H_mem (s : Finset V) (hs : s ∈ C) : H s ∈ C := (trace s hs).2
  have I_mem (s : Finset V) (hs : s ∈ C) : I s ∈ C := cone _ (H_mem s hs)
  have mono_G : Monotone G := (add_mono a).comp cut_mono
  have mono_H : Monotone H := (add_mono b).comp cut_mono
  have mono_I : Monotone I := (add_mono a).comp mono_H
  let u := row F (add_mono a) cut_le_F cone
  let w := row G mono_G (fun s => add_le a (cut s)) G_mem
  let r := row H mono_H (fun s => add_le b (cut s)) H_mem
  let v := row I mono_I cut_le_I I_mem
  have eu := row_val F (add_mono a) cut_le_F cone
  have ew := row_val G mono_G (fun s => add_le a (cut s)) G_mem
  have er := row_val H mono_H (fun s => add_le b (cut s)) H_mem
  have ev := row_val I mono_I cut_le_I I_mem
  have iu : (FixedOrderMaps.inclusion D T).val ≤ u.val := by
    intro s
    by_cases hs : s.val.val ∈ R
    · change s.val ≤ u.val s
      rw [u.property s hs]
    · change s.val.val ⊆ (u.val s).val
      rw [eu s hs]
      exact add_le a s.val.val
  have wu : w.val ≤ u.val := by
    intro s
    by_cases hs : s.val.val ∈ R
    · change w.val s ≤ u.val s
      rw [w.property s hs, u.property s hs]
    · change (w.val s).val ⊆ (u.val s).val
      rw [ew s hs,
        eu s hs]
      exact add_mono a (cut_le s.val.val)
  have wv : w.val ≤ v.val := by
    intro s
    by_cases hs : s.val.val ∈ R
    · change w.val s ≤ v.val s
      rw [w.property s hs, v.property s hs]
    · change (w.val s).val ⊆ (v.val s).val
      rw [ew s hs,
        ev s hs]
      exact add_mono a (add_le b (cut s.val.val))
  have rv : r.val ≤ v.val := by
    intro s
    by_cases hs : s.val.val ∈ R
    · change r.val s ≤ v.val s
      rw [r.property s hs, v.property s hs]
    · change (r.val s).val ⊆ (v.val s).val
      rw [er s hs,
        ev s hs]
      exact add_le a (H s.val.val)
  refine ⟨r, .trans _ _ _ (.rel _ _ iu)
    (.trans _ _ _ (.symm _ _ (.rel _ _ wu))
      (.trans _ _ _ (.rel _ _ wv) (.symm _ _ (.rel _ _ rv)))), ?_⟩
  intro s
  by_cases hs : s.val.val ∈ R
  · change (r.val s).val ∈ R
    rw [r.property s hs]
    exact hs
  · change (r.val s).val ∈ R
    rw [er s hs]
    exact (trace _ (new_mem s hs)).1

/-- A simplicial attachment is given in root-first order. The two sides share
only vertices of the attaching simplex, and each contains that full simplex. -/
structure SimplexAttachment (R C K : PreAbstractSimplicialComplex V) where
  gate : Finset V
  size : 2 < gate.card
  old_gate : gate ∈ R
  new_gate : gate ∈ C
  support : ∀ v : V, ({v} : Finset V) ∈ R → ({v} : Finset V) ∈ C → v ∈ gate
  union_eq : K = R ⊔ C

private theorem SimplexAttachment.trim_fence [DecidableEq V]
    {R C K A : Complex V} {E : Set (Finset V)} (d : SimplexAttachment R C K)
    (piece : ConePiece E C) (hKA : K ≤ A) (edges : ∀ e ∈ E, e.card = 2)
    (unique : ∀ {e f : Finset V}, e ∈ E → f ∈ E → e ⊆ d.gate → f ⊆ d.gate → e = f) :
    RelativeOrderFence (facesIn A (trim E K)) (facesIn A (trim E R)) := by
  classical
  have cle : C ≤ A := (show C ≤ K by rw [d.union_eq]; exact le_sup_right).trans hKA
  have apex : ∃ b ∈ d.gate, ∀ e ∈ E, e ⊆ d.gate → b ∉ e := by
    by_cases h : ∃ e ∈ E, e ⊆ d.gate
    · obtain ⟨e, he, heg⟩ := h
      obtain ⟨b, hb⟩ := Finset.sdiff_nonempty_of_card_lt_card
        (show e.card < d.gate.card by rw [edges e he]; exact d.size)
      obtain ⟨hbg, hbe⟩ := Finset.mem_sdiff.mp hb
      exact ⟨b, hbg, fun f hf hfg => (unique he hf heg hfg) ▸ hbe⟩
    · obtain ⟨b, hb⟩ := (R.isRelLowerSet_faces d.old_gate).1
      exact ⟨b, hb, fun e he heg => (h ⟨e, he, heg⟩).elim⟩
  obtain ⟨b, hb, hbE⟩ := apex
  rw [d.union_eq, trim_sup]
  have hCA : trim E C ≤ A := fun _ hs => cle hs.1
  refine peel_cone hCA d.gate piece.apex b
    (fun v hvR hvC => d.support v hvR.1 hvC.1) (piece.trim_cone edges).2 ?_
  rintro s ⟨_, hs⟩
  have hsub : insert b (s ∩ d.gate) ⊆ d.gate :=
    Finset.insert_subset_iff.mpr ⟨hb, Finset.inter_subset_right⟩
  have hs' : Avoids E (s ∩ d.gate) := fun e he h =>
    hs e he (h.trans Finset.inter_subset_left)
  have ha := avoids_insert hs' (fun e he h => hbE e he (h.trans hsub))
  have hn : (insert b (s ∩ d.gate)).Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
  exact ⟨⟨(R.isRelLowerSet_faces d.old_gate).2 hsub hn, ha⟩,
    ⟨(C.isRelLowerSet_faces d.new_gate).2 hsub hn, ha⟩⟩

private theorem categorical_from_root [DecidableEq V] {A R K : Complex V} (hRA : R ≤ A)
    {a : V} (tip : ({a} : Finset V) ∈ R) (cone : ∀ s ∈ R, insert a s ∈ R)
    (path : RelativeOrderFence (facesIn A K) (facesIn A R)) :
    Categorical (facesIn A K) := by
  let D := facesIn A K
  obtain ⟨f, hf, land⟩ := path
  let top : D →o Face A :=
    ⟨fun s => ⟨insert a (f.val s).val, hRA (cone _ (land s))⟩,
      fun _ _ h => Finset.insert_subset_insert _ (f.val.monotone h)⟩
  let c : Face A := ⟨{a}, hRA tip⟩
  have up : f.val ≤ top := by
    intro s x hx
    exact Finset.mem_insert_of_mem hx
  have down : OrderHom.const D c ≤ top := fun _ =>
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  have start : EqvGen (· ≤ ·) (OrderEmbedding.subtype D).toOrderHom f.val :=
    map_fence (fun u : FixedOrderMaps D (facesIn A R) => u.val) (fun _ _ h => .rel _ _ h) hf
  exact ⟨c, .trans _ _ _ start (.trans _ _ _ (.rel _ _ up) (.symm _ _ (.rel _ _ down)))⟩

/-- The marks on the raw vertex sets realized as points of the ambient face poset. -/
def markedFaces (A : PreAbstractSimplicialComplex V) (E : Set (Finset V)) : Set (Face A) :=
  {s | s.val ∈ E}

private theorem avoiding_markedFaces_eq (A : Complex V) (E : Set (Finset V))
    (edges : ∀ e ∈ E, e.card = 2) :
    avoiding (markedFaces A E) = facesIn A (trim E A) := by
  ext s
  change (¬ ∃ e : Face A, e.val ∈ E ∧ e ≤ s) ↔ s.val ∈ A ∧ Avoids E s.val
  constructor
  · intro hs
    refine ⟨s.property, ?_⟩
    intro e he hes
    have hn : e.Nonempty := Finset.card_pos.mp (by rw [edges e he]; decide)
    exact hs ⟨⟨e, (A.isRelLowerSet_faces s.property).2 hes hn⟩, he, hes⟩
  · rintro ⟨_, hs⟩ ⟨e, he, hes⟩
    exact hs e.val he hes

/-- A root-first list of simplex attachments represents a finite tree of pieces.
After removing the cofaces of all the marked edges, the remaining region
contracts in the ambient face poset. -/
theorem categorical_avoiding_of_tree [DecidableEq V]
    (E : Set (Finset V)) (K C : ℕ → PreAbstractSimplicialComplex V) (n : ℕ)
    (root : K 0 = C 0) (pieces : ∀ i ≤ n, ConePiece E (C i))
    (attach : ∀ i < n, SimplexAttachment (K i) (C (i + 1)) (K (i + 1)))
    (edges : ∀ e ∈ E, e.card = 2)
    (unique : ∀ s ∈ K n, ∀ {e f : Finset V}, e ∈ E → f ∈ E → e ⊆ s → f ⊆ s → e = f) :
    Categorical (avoiding (markedFaces (K n) E)) := by
  rw [avoiding_markedFaces_eq _ _ edges]
  have step_le (i : ℕ) (hi : i < n) : K i ≤ K (i + 1) := by
    rw [(attach i hi).union_eq]
    exact le_sup_left
  have root_le : ∀ j ≤ n, K 0 ≤ K j := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have hjn : j < n := Nat.lt_of_succ_le hj
      exact (ih hjn.le).trans (step_le j hjn)
  have peel : ∀ j ≤ n, K j ≤ K n →
      RelativeOrderFence (facesIn (K n) (trim E (K j))) (facesIn (K n) (trim E (K 0))) := by
    intro j hj
    induction j with
    | zero =>
      intro _
      exact ⟨FixedOrderMaps.inclusion _ _, .refl _, fun s => s.property⟩
    | succ j ih =>
      intro hjA
      have hjn : j < n := Nat.lt_of_succ_le hj
      let d := attach j hjn
      have hj' : K j ≤ K n := (step_le j hjn).trans hjA
      exact trans_fence (fun _ hs => trim_mono E (root_le j hjn.le) hs)
        (d.trim_fence (pieces (j + 1) hj) hjA edges
          (fun he hf hes hfs => unique d.gate (hj' d.old_gate) he hf hes hfs))
        (ih hjn.le hj')
  have hroot : trim E (K 0) ≤ K n := fun _ h => root_le n le_rfl h.1
  let rootPiece := pieces 0 (Nat.zero_le n)
  have hcone := rootPiece.trim_cone edges
  refine categorical_from_root hroot (a := rootPiece.apex) ?_ ?_ (peel n le_rfl le_rfl)
  · rw [root]
    exact hcone.1
  · rw [root]
    exact hcone.2

/-- The tree-of-cones criterion for a categorical lower two-cover at depth two. -/
theorem hasCategoricalCover_double_subdivision_of_tree [DecidableEq V] [Finite V]
    (E : Set (Finset V)) (K C : ℕ → PreAbstractSimplicialComplex V) (n : ℕ)
    (root : K 0 = C 0) (pieces : ∀ i ≤ n, ConePiece E (C i))
    (attach : ∀ i < n, SimplexAttachment (K i) (C (i + 1)) (K (i + 1)))
    (edges : ∀ e ∈ E, e.card = 2)
    (unique : ∀ s ∈ K n, ∀ {e f : Finset V}, e ∈ E → f ∈ E → e ⊆ s → f ⊆ s → e = f) :
    HasCategoricalCover (NonemptyFiniteChains (NonemptyFiniteChains (Face (K n)))) 2 := by
  let : Finite (Face (K n)) := Finite.of_injective Subtype.val Subtype.val_injective
  let A := avoiding (markedFaces (K n) E)
  have hA : Categorical A := categorical_avoiding_of_tree E K C n root pieces attach edges unique
  obtain ⟨p, hp⟩ := hA
  have path (s : Face (K n)) : EqvGen (· ≤ ·) s p := by
    obtain ⟨x, hx⟩ := ((K n).isRelLowerSet_faces s.property).1
    have hxs : ({x} : Finset V) ⊆ s.val := Finset.singleton_subset_iff.mpr hx
    let v : Face (K n) := ⟨{x}, ((K n).isRelLowerSet_faces s.property).2 hxs
      (Finset.singleton_nonempty x)⟩
    have hv : v ∈ A := by
      rintro ⟨e, he, hev⟩
      exact edge_not_subset_singleton (edges e.val he) x hev
    let y : A := ⟨v, hv⟩
    have tail : EqvGen (· ≤ ·) v p :=
      map_fence (fun f : A →o Face (K n) => f y) (fun _ _ h => .rel _ _ (OrderHom.le_def.mp h y)) hp
    exact .trans _ _ _ (.symm _ _ (.rel _ _ (show v ≤ s from hxs))) tail
  have connected (s t : Face (K n)) : EqvGen (· ≤ ·) s t :=
    .trans _ _ _ (path s) (.symm _ _ (path t))
  refine hasCategoricalCover_double_subdivision_of_marks (markedFaces (K n) E) ?_ connected ⟨p, hp⟩
  intro e f s he hf hes hfs
  exact Subtype.ext (unique s.val s.property he hf hes hfs)

end Complexes

end D5.S3.Topology.StableCategory.ExceptionalEdgeCover
