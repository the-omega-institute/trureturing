/- GID: D5/S3/Topology/StableCategory/CappedConicalTrace
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/CappedConicalTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A categorical face partition extends over capped blocks along conical traces. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.DynamicConeTrace
import D5.S3.Topology.StableCategory.RelativeRedContraction

/-! Relative categorical partitions along conical traces in an old complex. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.CappedConicalTrace

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical)
open DynamicConeTrace (trace extendedBlue)
open FacetClusterFold (facesIn)
open Relation (EqvGen)
open private categorical_of_partitioned_endpoint from
  D5.S3.Topology.StableCategory.RelativeRedContraction

variable {V : Type*} [DecidableEq V] {A R B C : PreAbstractSimplicialComplex V}

/-- Old subfaces of an incoming face lie in its raw trace on the shared support. -/
private theorem old_le_raw {W : Finset V}
    (shared : ∀ v : V, ({v} : Finset V) ∈ R → ({v} : Finset V) ∈ B → v ∈ W)
    {s t : Face A} (hs : s.val ∈ R) (ht : t.val ∈ B) (hst : s ≤ t) :
    s.val ⊆ t.val ∩ W := by
  intro v hv
  have hvR := (R.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v)
  have hvB := (B.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.mpr (hst hv))
    (Finset.singleton_nonempty v)
  exact Finset.mem_inter.mpr ⟨hst hv, shared v hvR hvB⟩

/-- Raise marked red faces to their caps. Caps with blue augmented traces
stay fixed while the other new faces move through their raw and augmented traces. -/
private theorem categorical_red {I : Type*} [Finite I] (hRA : R ≤ A)
    (W : Finset V) (b : V)
    (shared : ∀ v : V, ({v} : Finset V) ∈ R → ({v} : Finset V) ∈ B → v ∈ W)
    (traceOld : ∀ s ∈ B, trace W b s ∈ R)
    (mark cap : I → Face A) (capIn : ∀ i, (cap i).val ∈ B)
    (privateMark : ∀ i, (mark i).val ∉ R) (markBelow : ∀ i, mark i ≤ cap i)
    (bounded : ∀ i {s : Face A}, s.val ∈ B → mark i ≤ s → s ≤ cap i)
    (distinct : ∀ i j, mark i ≤ cap j → i = j)
    (outsideCore : ∀ {s : Face A}, s.val ∈ B → s.val ∉ C → ∃ i, mark i ≤ s)
    (connected : ∀ i p, EqvGen (· ≤ ·) (cap i) p)
    (oldBlue : Set (Face A)) (lower : IsLowerSet oldBlue)
    (oldCat : Categorical (facesIn A R \ oldBlue))
    (singleBlue : ∀ s : Face A, s.val ∈ R → s.val.card = 1 → s ∈ oldBlue) :
    Categorical (facesIn A (R ⊔ B) \ extendedBlue R C W b oldBlue) := by
  classical
  let Blue := extendedBlue R C W b oldBlue
  let Red := facesIn A (R ⊔ B) \ Blue
  let oldRed := facesIn A R \ oldBlue
  have subfaceOld {s t : Face A} (ht : t.val ∈ R) (hst : s ≤ t) : s.val ∈ R :=
    (R.isRelLowerSet_faces ht).2 hst (A.isRelLowerSet_faces s.property).1
  have incoming {s : Face A} (hs : s ∈ Red) (ho : s.val ∉ R) : s.val ∈ B :=
    (show s.val ∈ R ∨ s.val ∈ B from hs.1).resolve_left ho
  let aug (s : Face A) (hs : s.val ∈ B) : Face A :=
    ⟨trace W b s.val, hRA (traceOld _ hs)⟩
  have rawMono : Monotone (fun u : Finset V => u ∩ W) := fun _ _ h =>
    Finset.inter_subset_inter h (Finset.Subset.refl _)
  have augMono : Monotone (trace W b) := fun _ _ h =>
    Finset.insert_subset_insert b (rawMono h)
  let Detached (i : I) : Prop := aug (cap i) (capIn i) ∈ oldBlue
  have detached_below (i : I) (hi : Detached i) {s : Face A} (hs : s ∈ Red)
      (hle : s ≤ cap i) : mark i ≤ s := by
    have ho : s.val ∉ R := by
      intro hOld
      have hAug : s ≤ aug (cap i) (capIn i) :=
        (old_le_raw shared hOld (capIn i) hle).trans (Finset.subset_insert _ _)
      exact hs.2 (Or.inl (lower hAug hi))
    have hsB := incoming hs ho
    by_cases hc : s.val ∈ C
    · have hAug : aug s hsB ≤ aug (cap i) (capIn i) := augMono hle
      exact (hs.2 (Or.inr ⟨hc, ho, aug s hsB, lower hAug hi, rfl⟩)).elim
    · obtain ⟨j, hj⟩ := outsideCore hsB hc
      have he := distinct j i (hj.trans hle)
      exact he ▸ hj

  let owns (s : Red) : Prop := ∃ i, mark i ≤ s.val
  let owner (s : Red) : Option I := if h : owns s then some h.choose else none
  have owns_of {s : Red} {i : I} (hi : mark i ≤ s.val) : owner s = some i := by
    have h : owns s := ⟨i, hi⟩
    have hsB := incoming s.property (fun ho => privateMark i (subfaceOld ho hi))
    rw [show owner s = some h.choose from dite_eq_left h]
    exact congrArg some (distinct _ _ (h.choose_spec.trans (bounded i hsB hi)))
  have mark_of {s : Red} {i : I} (hi : owner s = some i) : mark i ≤ s.val := by
    by_cases h : owns s
    · have he : h.choose = i := Option.some.inj (by simpa only [owner, dite_eq_left h] using hi)
      exact he ▸ h.choose_spec
    · simp [owner, h] at hi
  have le_cap {s : Red} {i : I} (hi : owner s = some i) : s.val ≤ cap i :=
    bounded i (incoming s.property (fun ho => privateMark i (subfaceOld ho (mark_of hi))))
      (mark_of hi)
  let raise : Red →o Face A :=
    ⟨fun s => (owner s).elim s.val cap, by
      intro s t hst
      change s.val ≤ t.val at hst
      cases hs : owner s with
      | none =>
        cases ht : owner t with
        | none => simpa only [hs, ht, Option.elim] using hst
        | some j => simpa only [hs, ht, Option.elim] using hst.trans (le_cap ht)
      | some i =>
        have ht := owns_of ((mark_of hs).trans hst)
        simp only [hs, ht, Option.elim, le_refl]⟩
  have raise_unmarked {s : Red} (hs : owner s = none) : raise s = s.val := by
    simp only [raise, OrderHom.coe_mk, hs, Option.elim]
  have raise_marked {s : Red} {i : I} (hs : owner s = some i) : raise s = cap i := by
    simp only [raise, OrderHom.coe_mk, hs, Option.elim]
  have leRaise (s : Red) : s.val ≤ raise s := by
    cases hs : owner s with
    | none => simpa only [raise_unmarked hs] using (le_rfl : s.val ≤ s.val)
    | some i => simpa only [raise_marked hs] using le_cap hs
  have raiseOld {s : Red} (hs : s.val.val ∈ R) : raise s = s.val := by
    have h : ¬ owns s := by
      rintro ⟨i, hi⟩
      exact privateMark i (subfaceOld hs hi)
    exact raise_unmarked (dite_eq_right h)
  have raised_new {s : Red} (hs : s.val.val ∉ R) : (raise s).val ∈ B ∧ (raise s).val ∉ R := by
    cases ho : owner s with
    | none =>
      rw [raise_unmarked ho]
      exact ⟨incoming s.property hs, hs⟩
    | some i =>
      rw [raise_marked ho]
      exact ⟨capIn i, fun h => privateMark i (subfaceOld h (markBelow i))⟩

  let label (s : Red) := (owner s).filter (fun i => decide (Detached i))
  have labelled {s : Red} {i : I} (h : label s = some i) :
      owner s = some i ∧ Detached i := by
    cases hs : owner s with
    | none => simp [label, hs] at h
    | some j =>
      have h' : j = i ∧ Detached i := by simpa [label, hs] using h
      exact ⟨congrArg some h'.1, h'.2⟩
  have label_of {s : Red} {i : I} (hi : mark i ≤ s.val) (hd : Detached i) :
      label s = some i := by simp [label, owns_of hi, hd]
  have sameLabel ⦃s t : Red⦄ (hst : s ≤ t) : label s = label t := by
    have hv : s.val ≤ t.val := hst
    cases hs : label s with
    | none =>
      cases ht : label t with
      | none => rfl
      | some j =>
        obtain ⟨hj, hd⟩ := labelled ht
        exact hs.symm.trans (label_of (detached_below j hd s.property (hv.trans (le_cap hj))) hd)
    | some i =>
      obtain ⟨hi, hd⟩ := labelled hs
      exact (label_of ((mark_of hi).trans hv) hd).symm

  let active (s : Red) : Prop := label s = none ∧ s.val.val ∉ R
  have aug_red {s : Red} (hs : active s) : aug (raise s) (raised_new hs.2).1 ∈ oldRed := by
    refine ⟨traceOld _ (raised_new hs.2).1, ?_⟩
    intro hb
    cases ho : owner s with
    | none =>
      have hr := raise_unmarked ho
      have hsB := incoming s.property hs.2
      have hsC : s.val.val ∈ C := by
        by_contra hc
        obtain ⟨i, hi⟩ := outsideCore hsB hc
        have he : (none : Option I) = some i := ho.symm.trans (owns_of hi)
        cases he
      exact s.property.2 (Or.inr ⟨hsC, hs.2, _, hb,
        congrArg (fun t : Face A => trace W b t.val) hr⟩)
    | some i =>
      have he : aug (raise s) (raised_new hs.2).1 = aug (cap i) (capIn i) :=
        Subtype.ext (congrArg (fun t : Face A => trace W b t.val) (raise_marked ho))
      have hd : Detached i := by
        unfold Detached
        exact he ▸ hb
      have hf : (none : Option I) = some i := hs.1.symm.trans (label_of (mark_of ho) hd)
      cases hf
  have rawOld {s : Red} (hs : active s) : (raise s).val ∩ W ∈ R := by
    have hne : ((raise s).val ∩ W).Nonempty := by
      by_contra hn
      have he := Finset.not_nonempty_iff_eq_empty.mp hn
      have hc : (aug (raise s) (raised_new hs.2).1).val.card = 1 := by
        change (insert b ((raise s).val ∩ W)).card = 1
        simp [he]
      exact (aug_red hs).2 (singleBlue _ (aug_red hs).1 hc)
    exact (R.isRelLowerSet_faces (aug_red hs).1).2 (Finset.subset_insert _ _) hne

  let row (F : Finset V → Finset V) (mono : Monotone F) (keep : ∀ u, u ∩ W ⊆ F u)
      (mem : ∀ s : Red, active s → F (raise s).val ∈ R) : Red →o Face A := by
    refine ⟨fun s => if hs : active s then ⟨F (raise s).val, hRA (mem s hs)⟩ else raise s, ?_⟩
    intro s t hst
    have hv : s.val ≤ t.val := hst
    have hl := sameLabel hst
    by_cases ht : active t
    · by_cases hs : active s
      · simp only [dite_eq_left hs, dite_eq_left ht]
        exact mono (raise.monotone hst)
      · have ho : s.val.val ∈ R := by
          by_contra h
          exact hs ⟨hl.trans ht.1, h⟩
        simp only [dite_eq_right hs, dite_eq_left ht, raiseOld ho]
        exact (old_le_raw shared ho (raised_new ht.2).1 (hv.trans (leRaise t))).trans (keep _)
    · have hs : ¬ active s := by
        intro h
        refine ht ⟨hl.symm.trans h.1, ?_⟩
        intro ho
        have hle : raise s ≤ t.val := by
          simpa only [raiseOld ho] using raise.monotone hst
        exact (raised_new h.2).2 (subfaceOld ho hle)
      simpa only [dite_eq_right hs, dite_eq_right ht] using raise.monotone hst
  have row_apply (F : Finset V → Finset V) (mono : Monotone F)
      (keep : ∀ u, u ∩ W ⊆ F u) (mem : ∀ s : Red, active s → F (raise s).val ∈ R)
      (s : Red) :
      row F mono keep mem s =
        (if hs : active s then ⟨F (raise s).val, hRA (mem s hs)⟩ else raise s) := by
    change (if hs : active s then ⟨F (raise s).val, hRA (mem s hs)⟩ else raise s) = _
    rfl
  let cut := row (fun u => u ∩ W) rawMono (fun _ => le_rfl) (fun _ hs => rawOld hs)
  let endRow := row (trace W b) augMono (fun _ => Finset.subset_insert _ _)
    (fun _ hs => (aug_red hs).1)
  have endRow_apply (s : Red) :
      endRow s = (if hs : active s then aug (raise s) (raised_new hs.2).1 else raise s) :=
    row_apply (trace W b) augMono (fun _ => Finset.subset_insert _ _)
      (fun _ hs => (aug_red hs).1) s
  have cut_le_raise : cut ≤ raise := by
    apply OrderHom.le_def.mpr
    intro s
    by_cases hs : active s
    · simp only [cut, row_apply, dite_eq_left hs]
      exact Finset.inter_subset_left
    · simp only [cut, row_apply, dite_eq_right hs, le_refl]
  have cut_le_end : cut ≤ endRow := by
    apply OrderHom.le_def.mpr
    intro s
    by_cases hs : active s
    · rw [endRow_apply, dite_eq_left hs]
      simp only [cut, row_apply, dite_eq_left hs]
      exact Finset.subset_insert b _
    · rw [endRow_apply, dite_eq_right hs]
      simp only [cut, row_apply, dite_eq_right hs, le_refl]
  have land (s : Red) : match label s with
      | none => endRow s ∈ oldRed
      | some i => endRow s = cap i := by
    cases hl : label s with
    | none =>
      by_cases ho : s.val.val ∈ R
      · have hs : ¬ active s := fun h => h.2 ho
        rw [endRow_apply, dite_eq_right hs, raiseOld ho]
        exact ⟨ho, fun h => s.property.2 (Or.inl h)⟩
      · have hs : active s := ⟨hl, ho⟩
        rw [endRow_apply, dite_eq_left hs]
        exact aug_red hs
    | some i =>
      have hs : ¬ active s := fun h => Option.some_ne_none i (hl.symm.trans h.1)
      rw [endRow_apply, dite_eq_right hs]
      exact raise_marked (labelled hl).1
  apply categorical_of_partitioned_endpoint (endRow := endRow) _ label sameLabel cap land oldCat
    connected
  exact .trans _ _ _ (.rel _ _ leRaise)
    (.trans _ _ _ (.symm _ _ (.rel _ _ cut_le_raise)) (.rel _ _ cut_le_end))

/-- Extend a categorical partition over a capped block with a conical core.
Every augmented trace is allowed to lie in a different old face. The blue
region keeps exactly the old blue labels and colours new core faces by their
augmented traces. Every new singleton is in the core and has singleton trace. -/
theorem extends_categorical_partition {I : Type*} [Finite I]
    (hRA : R ≤ A) (hBA : B ≤ A) (hCB : C ≤ B) (W : Finset V) (b : V) (hb : b ∈ W)
    (shared : ∀ v : V, ({v} : Finset V) ∈ R → ({v} : Finset V) ∈ B → v ∈ W)
    (cone : ∀ s ∈ C, insert b s ∈ C)
    (traceOld : ∀ s ∈ B, trace W b s ∈ R)
    (singletonCore : ∀ v : V, ({v} : Finset V) ∈ B → ({v} : Finset V) ∈ C)
    (mark cap : I → Face A) (capIn : ∀ i, (cap i).val ∈ B)
    (privateMark : ∀ i, (mark i).val ∉ R) (markBelow : ∀ i, mark i ≤ cap i)
    (bounded : ∀ i {s : Face A}, s.val ∈ B → mark i ≤ s → s ≤ cap i)
    (distinct : ∀ i j, mark i ≤ cap j → i = j)
    (outsideCore : ∀ {s : Face A}, s.val ∈ B → s.val ∉ C → ∃ i, mark i ≤ s)
    (connected : ∀ i p, EqvGen (· ≤ ·) (cap i) p)
    (oldBlue : Set (Face A)) (lower : IsLowerSet oldBlue) (oldIn : oldBlue ⊆ facesIn A R)
    (blueCat : Categorical oldBlue) (redCat : Categorical (facesIn A R \ oldBlue))
    (singleBlue : ∀ s : Face A, s.val ∈ R → s.val.card = 1 → s ∈ oldBlue) :
    let Blue := extendedBlue R C W b oldBlue
    let Red := facesIn A (R ⊔ B) \ Blue
    IsLowerSet Blue ∧ Blue ⊆ facesIn A (R ⊔ B) ∧ Categorical Blue ∧ Categorical Red ∧
      Blue ∩ facesIn A R = oldBlue ∧ Red ∩ facesIn A R = facesIn A R \ oldBlue ∧
      (∀ s : Face A, s.val ∈ R ⊔ B → s.val.card = 1 → s ∈ Blue) := by
  classical
  dsimp only
  let Blue := extendedBlue R C W b oldBlue
  let Red := facesIn A (R ⊔ B) \ Blue
  have dyn := DynamicConeTrace.dynamic_extension (hCB.trans hBA) W b hb
    (fun v hvR hvC => shared v hvR (hCB hvC)) cone oldBlue oldIn lower
  have blueIn : Blue ⊆ facesIn A (R ⊔ B) := by
    rintro s (hs | ⟨hs, _⟩)
    · exact Or.inl (oldIn hs)
    · exact Or.inr (hCB hs)
  have redRestrict : Red ∩ facesIn A R = facesIn A R \ oldBlue := by
    ext s
    constructor
    · rintro ⟨hs, ho⟩
      exact ⟨ho, fun h => hs.2 (Or.inl h)⟩
    · rintro ⟨ho, hn⟩
      refine ⟨⟨Or.inl ho, ?_⟩, ho⟩
      intro h
      exact hn (dyn.2.1 ▸ (show s ∈ Blue ∩ facesIn A R from ⟨h, ho⟩))
  refine ⟨dyn.1, blueIn, dyn.2.2.2.2.1 blueCat,
    categorical_red hRA W b shared traceOld mark cap capIn privateMark markBelow bounded
      distinct outsideCore connected oldBlue lower redCat singleBlue, dyn.2.1, redRestrict, ?_⟩
  intro s hs hcard
  by_cases ho : s.val ∈ R
  · exact Or.inl (singleBlue s ho hcard)
  · have hsB := (show s.val ∈ R ∨ s.val ∈ B from hs).resolve_left ho
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
    have hsC : s.val ∈ C := by
      rw [hv] at hsB ⊢
      exact singletonCore v hsB
    have hvW : v ∉ W := by
      intro h
      have hsub : s.val ⊆ trace W b s.val := by
        rw [hv]
        change ({v} : Finset V) ⊆ insert b ({v} ∩ W)
        exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem
          (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, h⟩))
      exact ho ((R.isRelLowerSet_faces (traceOld _ hsB)).2 hsub
        (A.isRelLowerSet_faces s.property).1)
    let t : Face A := ⟨trace W b s.val, hRA (traceOld _ hsB)⟩
    have ht : t.val.card = 1 := by
      change (insert b (s.val ∩ W)).card = 1
      have he : s.val ∩ W = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hx, hW⟩ := Finset.mem_inter.mp hx
        rw [hv, Finset.mem_singleton] at hx
        exact hvW (hx ▸ hW)
      simp [he]
    exact Or.inr ⟨hsC, ho, t, singleBlue t (traceOld _ hsB) ht, rfl⟩

end D5.S3.Topology.StableCategory.CappedConicalTrace
