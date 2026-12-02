/- GID: D5/S3/Topology/StableCategory/DynamicConeTrace
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/DynamicConeTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dynamic cone traces give relative fences and exact old-contact criteria. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.FacetClusterFold
import D5.S3.Topology.StableCategory.MovingAnchorMixedCone
import D5.S3.Topology.StableCategory.MarkCofaceNerve

/-! Relative folds for the two sides of a dynamically extended face partition. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.DynamicConeTrace

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical)
open FacetClusterFold (facesIn)
open RelativeCoverNecessity (FixedOrderMaps RelativeOrderFence)
open Relation (EqvGen)
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover
open private categorical_of_endpoint from D5.S3.Topology.StableCategory.MovingAnchorMixedCone

section ConeAttachment

variable {V : Type*} {A R C : PreAbstractSimplicialComplex V} [DecidableEq V]

/-- The trace of a child face on the shared support, with the apex inserted. -/
def trace (W : Finset V) (b : V) (s : Finset V) : Finset V :=
  insert b (s ∩ W)

/-- Keep the old blue faces and colour a new face by its trace. -/
def extendedBlue (R C : PreAbstractSimplicialComplex V) (W : Finset V) (b : V)
    (oldBlue : Set (Face A)) : Set (Face A) :=
  oldBlue ∪ {s | s.val ∈ C ∧ s.val ∉ R ∧
    ∃ t ∈ oldBlue, t.val = trace W b s.val}

/-- The child faces outside `R` which are supported on `W` and contain `b`.
For a cone with `b ∈ W`, these are exactly the traces outside `R`.
Each such face is its own trace. -/
def defectiveTraces (A R C : PreAbstractSimplicialComplex V) (W : Finset V) (b : V) :
    Set (Face A) :=
  {s | s.val ∈ C ∧ s.val ∉ R ∧ s.val ⊆ W ∧ b ∈ s.val}

private theorem categorical_of_relative_fence {X : Type*} [PartialOrder X]
    {S E : Set X} (h : RelativeOrderFence S E) (hE : Categorical E) : Categorical S := by
  obtain ⟨last, path, lands⟩ := h
  have ambientPath : EqvGen (· ≤ ·) (OrderEmbedding.subtype S).toOrderHom last.val :=
    map_fence (fun f : FixedOrderMaps S E => f.val) (fun _ _ hab => .rel _ _ hab) path
  exact categorical_of_endpoint ambientPath lands hE

/-- The dynamic blue side is lower and has the prescribed old labels.
Both fences come from the same ambient rows, which fix every old face
and send a new `s` first to `insert b s`, then to its trace. The rows also
fix the defective traces. Since `R` is a subcomplex, a lower set of its faces
is also lower in the ambient face poset. -/
theorem dynamic_extension (hCA : C ≤ A) (W : Finset V) (b : V) (hb : b ∈ W)
    (support : ∀ v : V, ({v} : Finset V) ∈ R → ({v} : Finset V) ∈ C → v ∈ W)
    (cone : ∀ s ∈ C, insert b s ∈ C)
    (oldBlue : Set (Face A)) (blueOld : oldBlue ⊆ facesIn A R)
    (lower : IsLowerSet oldBlue) :
    let Blue := extendedBlue R C W b oldBlue
    let Red := facesIn A (R ⊔ C) \ Blue
    let oldRed := facesIn A R \ oldBlue
    let redCore := oldRed ∪ defectiveTraces A R C W b
    IsLowerSet Blue ∧ Blue ∩ facesIn A R = oldBlue ∧
      RelativeOrderFence Blue oldBlue ∧ RelativeOrderFence Red redCore ∧
      (Categorical oldBlue → Categorical Blue) ∧ (Categorical redCore → Categorical Red) := by
  classical
  dsimp only
  let D := facesIn A (R ⊔ C)
  let Old := facesIn A R
  let Blue := extendedBlue R C W b oldBlue
  let Red := D \ Blue
  let oldRed := Old \ oldBlue
  let H := defectiveTraces A R C W b
  have nonempty (s : Face A) : s.val.Nonempty := (A.isRelLowerSet_faces s.property).1
  have old_below {s t : Face A} (hs : s ∈ Old) (ht : t.val ∈ C) (hst : s ≤ t) :
      s.val ⊆ t.val ∩ W := by
    intro v hv
    have hvR := (R.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)
    have hvC := (C.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.mpr (hst hv))
      (Finset.singleton_nonempty v)
    exact Finset.mem_inter.mpr ⟨hst hv, support v hvR hvC⟩
  have trace_le (s : Finset V) : trace W b s ⊆ insert b s :=
    Finset.insert_subset_insert b Finset.inter_subset_left
  have trace_mem {s : Finset V} (hs : s ∈ C) : trace W b s ∈ C :=
    (C.isRelLowerSet_faces (cone s hs)).2 (trace_le s) ⟨b, Finset.mem_insert_self _ _⟩
  have trace_mono : Monotone (trace W b) := fun _ _ h =>
    Finset.insert_subset_insert b (Finset.inter_subset_inter h le_rfl)
  have blue_lower : IsLowerSet Blue := by
    intro t s hst ht
    rcases ht with ht | ⟨htC, _, q, hq, hqt⟩
    · exact Or.inl (lower hst ht)
    · have hsC := (C.isRelLowerSet_faces htC).2 hst (nonempty s)
      by_cases hs : s ∈ Old
      · have hsq : s ≤ q := by
          change s.val ⊆ q.val
          rw [hqt]
          exact (old_below hs htC hst).trans (Finset.subset_insert _ _)
        exact Or.inl (lower hsq hq)
      · let p : Face A := ⟨trace W b s.val, hCA (trace_mem hsC)⟩
        have hpq : p ≤ q := by
          change trace W b s.val ⊆ q.val
          rw [hqt]
          exact trace_mono hst
        exact Or.inr ⟨hsC, hs, p, lower hpq hq, rfl⟩
  have blue_restrict : Blue ∩ Old = oldBlue := by
    apply Set.ext
    intro s
    constructor
    · rintro ⟨hs, hsR⟩
      rcases hs with hs | ⟨_, hsNew, _⟩
      · exact hs
      · exact (hsNew hsR).elim
    · intro hs
      exact ⟨Or.inl hs, blueOld hs⟩
  have blue_in_union : Blue ⊆ D := by
    intro s hs
    rcases hs with hs | ⟨hsC, _⟩
    · exact Or.inl (blueOld hs)
    · exact Or.inr hsC
  have new_mem (s : D) (hs : s.val ∉ Old) : s.val.val ∈ C :=
    (show s.val.val ∈ R ∨ s.val.val ∈ C from s.property).resolve_left hs

  -- The dependent `if` uses the old face as it stands, or an ambient child face.
  let row (F : Finset V → Finset V) (mono : Monotone F)
      (keep : ∀ s, s ∩ W ⊆ F s) (mem : ∀ s ∈ C, F s ∈ C) : FixedOrderMaps D Old := by
    let f (s : D) : Face A :=
      if hs : s.val ∈ Old then s.val else ⟨F s.val.val, hCA (mem _ (new_mem s hs))⟩
    refine ⟨⟨f, ?_⟩, fun _ hs => dite_eq_left hs⟩
    intro s t hst
    change f s ≤ f t
    by_cases ht : t.val ∈ Old
    · have hs : s.val ∈ Old := (R.isRelLowerSet_faces ht).2 hst (nonempty s.val)
      rw [show f s = s.val from dite_eq_left hs, show f t = t.val from dite_eq_left ht]
      exact hst
    · have et : f t = ⟨F t.val.val, hCA (mem _ (new_mem t ht))⟩ := dite_eq_right ht
      by_cases hs : s.val ∈ Old
      · rw [show f s = s.val from dite_eq_left hs, et]
        exact (old_below hs (new_mem t ht) hst).trans (keep t.val.val)
      · have es : f s = ⟨F s.val.val, hCA (mem _ (new_mem s hs))⟩ := dite_eq_right hs
        rw [es, et]
        exact mono hst
  have row_new (F : Finset V → Finset V) (mono : Monotone F)
      (keep : ∀ s, s ∩ W ⊆ F s) (mem : ∀ s ∈ C, F s ∈ C) (s : D)
      (hs : s.val ∉ Old) : ((row F mono keep mem).val s).val = F s.val.val := by
    change (if ht : s.val ∈ Old then s.val else
      (⟨F s.val.val, hCA (mem _ (new_mem s ht))⟩ : Face A)).val = _
    rw [dite_eq_right hs]
  have insert_mono : Monotone (insert b : Finset V → Finset V) :=
    fun _ _ h => Finset.insert_subset_insert b h
  have insert_keep (s : Finset V) : s ∩ W ⊆ insert b s :=
    Finset.inter_subset_left.trans (Finset.subset_insert _ _)
  have trace_keep (s : Finset V) : s ∩ W ⊆ trace W b s := Finset.subset_insert _ _
  let up := row (insert b) insert_mono insert_keep cone
  let last := row (trace W b) trace_mono trace_keep (fun _ hs => trace_mem hs)
  have up_new := row_new (insert b) insert_mono insert_keep cone
  have last_new := row_new (trace W b) trace_mono trace_keep (fun _ hs => trace_mem hs)
  have inc_le : (FixedOrderMaps.inclusion D Old).val ≤ up.val := by
    apply OrderHom.le_def.mpr
    intro s
    by_cases hs : s.val ∈ Old
    · change s.val ≤ up.val s
      simpa only [up.property s hs] using (le_rfl : s.val ≤ s.val)
    · change s.val.val ⊆ (up.val s).val
      rw [up_new s hs]
      exact Finset.subset_insert _ _
  have last_le : last.val ≤ up.val := by
    apply OrderHom.le_def.mpr
    intro s
    by_cases hs : s.val ∈ Old
    · simpa only [up.property s hs, last.property s hs] using (le_rfl : s.val ≤ s.val)
    · change (last.val s).val ⊆ (up.val s).val
      rw [last_new s hs, up_new s hs]
      exact trace_le _
  have fixed (s : D) (hs : s.val ∈ Old ∪ H) : up.val s = s.val ∧ last.val s = s.val := by
    rcases hs with hs | ⟨_, hsR, hsW, hsb⟩
    · exact ⟨up.property s hs, last.property s hs⟩
    · have hInsert : insert b s.val.val = s.val.val := Finset.insert_eq_of_mem hsb
      have hInter : s.val.val ∩ W = s.val.val := by
        ext v
        exact ⟨fun hv => (Finset.mem_inter.mp hv).1,
          fun hv => Finset.mem_inter.mpr ⟨hv, hsW hv⟩⟩
      have hTrace : trace W b s.val.val = s.val.val := by
        change insert b (s.val.val ∩ W) = s.val.val
        rw [hInter, hInsert]
      exact ⟨Subtype.ext ((up_new s hsR).trans hInsert),
        Subtype.ext ((last_new s hsR).trans hTrace)⟩
  have restrict_rows {S E : Set (Face A)} (hS : S ⊆ D) (hE : E ⊆ Old ∪ H)
      (land : ∀ s : D, s.val ∈ S → last.val s ∈ E) : RelativeOrderFence S E := by
    let inc : S →o D := ⟨fun s => ⟨s.val, hS s.property⟩, fun _ _ h => h⟩
    let up' : FixedOrderMaps S E :=
      ⟨up.val.comp inc, fun s hs => (fixed (inc s) (hE hs)).1⟩
    let last' : FixedOrderMaps S E :=
      ⟨last.val.comp inc, fun s hs => (fixed (inc s) (hE hs)).2⟩
    have hUp : (FixedOrderMaps.inclusion S E).val ≤ up'.val :=
      OrderHom.le_def.mpr (fun s => OrderHom.le_def.mp inc_le (inc s))
    have hDown : last'.val ≤ up'.val :=
      OrderHom.le_def.mpr (fun s => OrderHom.le_def.mp last_le (inc s))
    exact ⟨last', .trans _ _ _ (.rel _ _ hUp) (.symm _ _ (.rel _ _ hDown)),
      fun s => land (inc s) s.property⟩

  have blue_fence : RelativeOrderFence Blue oldBlue := by
    refine restrict_rows blue_in_union (fun _ hs => Or.inl (blueOld hs)) ?_
    intro s hs
    rcases hs with hs | ⟨_, hsR, t, ht, he⟩
    · rwa [last.property s (blueOld hs)]
    · have same : last.val s = t := Subtype.ext ((last_new s hsR).trans he.symm)
      rwa [same]
  have red_fence : RelativeOrderFence Red (oldRed ∪ H) := by
    refine restrict_rows (fun _ hs => hs.1) (fun _ hs => hs.elim
      (fun h => Or.inl h.1) Or.inr) ?_
    intro s hs
    by_cases hsR : s.val ∈ Old
    · rw [last.property s hsR]
      exact Or.inl ⟨hsR, fun h => hs.2 (Or.inl h)⟩
    · have hsC := new_mem s hsR
      have he := last_new s hsR
      have hNotBlue : last.val s ∉ oldBlue :=
        fun h => hs.2 (Or.inr ⟨hsC, hsR, last.val s, h, he⟩)
      by_cases htR : last.val s ∈ Old
      · exact Or.inl ⟨htR, hNotBlue⟩
      · apply Or.inr
        have htNew : trace W b s.val.val ∉ R := by
          rw [← he]
          exact htR
        change (last.val s).val ∈ C ∧ (last.val s).val ∉ R ∧
          (last.val s).val ⊆ W ∧ b ∈ (last.val s).val
        rw [he]
        exact ⟨trace_mem hsC, htNew,
          Finset.insert_subset_iff.mpr ⟨hb, Finset.inter_subset_right⟩,
          Finset.mem_insert_self _ _⟩
  exact ⟨blue_lower, blue_restrict, blue_fence, red_fence,
    categorical_of_relative_fence blue_fence, categorical_of_relative_fence red_fence⟩

/-- A largest defect admits a fence relative to old red exactly when the
old red contacts have a common upper bound in old red. The nonempty contact
ensures that intersecting the upper bound with `d` gives an old red face. -/
theorem relative_red_iff {oldBlue H : Set (Face A)} (lower : IsLowerSet oldBlue)
    {d : Face A} (greatest : IsGreatest H d)
    (contact : ∃ t ∈ facesIn A R \ oldBlue, t ≤ d)
    (no_defect_below_old : ∀ {t h : Face A}, t ∈ facesIn A R \ oldBlue → h ∈ H → ¬ h ≤ t) :
    RelativeOrderFence ((facesIn A R \ oldBlue) ∪ H) (facesIn A R \ oldBlue) ↔
      ∃ c ∈ facesIn A R \ oldBlue, ∀ t ∈ facesIn A R \ oldBlue, t ≤ d → t ≤ c := by
  classical
  let oldRed := facesIn A R \ oldBlue
  let D := oldRed ∪ H
  constructor
  · rintro ⟨last, _, lands⟩
    let top : D := ⟨d, Or.inr greatest.1⟩
    refine ⟨last.val top, lands top, ?_⟩
    intro t ht htd
    let s : D := ⟨t, Or.inl ht⟩
    have hle := last.val.monotone (show s ≤ top from htd)
    rw [last.property s ht] at hle
    exact hle
  · rintro ⟨c, hc, bound⟩
    obtain ⟨t₀, ht₀, ht₀d⟩ := contact
    have contacts (t : Face A) (ht : t ∈ oldRed) (htd : t ≤ d) : t.val ⊆ c.val ∩ d.val :=
      Finset.subset_inter (bound t ht htd) htd
    have hNonempty : (c.val ∩ d.val).Nonempty :=
      ((A.isRelLowerSet_faces t₀.property).1).mono (contacts t₀ ht₀ ht₀d)
    let meet : Face A := ⟨c.val ∩ d.val,
      (A.isRelLowerSet_faces c.property).2 Finset.inter_subset_left hNonempty⟩
    have meet_red : meet ∈ oldRed :=
      ⟨(R.isRelLowerSet_faces hc.1).2 Finset.inter_subset_left hNonempty,
        fun h => ht₀.2 (lower (contacts t₀ ht₀ ht₀d) h)⟩
    have meet_le : meet ≤ d := Finset.inter_subset_right
    have defect_le {s : D} (hs : s.val ∉ oldRed) : s.val ≤ d :=
      greatest.2 (s.property.resolve_left hs)
    let update (p : Face A) (s : D) : Face A := if s.val ∈ oldRed then s.val else p
    let row (p : Face A) (p_bound : ∀ t ∈ oldRed, t ≤ d → t ≤ p) : FixedOrderMaps D oldRed := by
      refine ⟨⟨update p, ?_⟩, fun _ hs => if_pos hs⟩
      intro s t hst
      change update p s ≤ update p t
      by_cases ht : t.val ∈ oldRed
      · have hs : s.val ∈ oldRed := s.property.resolve_right
          (fun h => no_defect_below_old ht h hst)
        simpa only [update, if_pos hs, if_pos ht] using (show s.val ≤ t.val from hst)
      · by_cases hs : s.val ∈ oldRed
        · have hsd : s.val ≤ d := (show s.val ≤ t.val from hst).trans (defect_le ht)
          simpa only [update, if_pos hs, if_neg ht] using p_bound s.val hs hsd
        · simpa only [update, if_neg hs, if_neg ht] using (le_rfl : p ≤ p)
    let up := row d (fun _ _ h => h)
    let last := row meet (fun t ht htd => contacts t ht htd)
    have inc_le : (FixedOrderMaps.inclusion D oldRed).val ≤ up.val := by
      apply OrderHom.le_def.mpr
      intro s
      change s.val ≤ update d s
      by_cases hs : s.val ∈ oldRed
      · simpa only [update, if_pos hs] using (le_rfl : s.val ≤ s.val)
      · simpa only [update, if_neg hs] using defect_le hs
    have last_le : last.val ≤ up.val := by
      apply OrderHom.le_def.mpr
      intro s
      change update meet s ≤ update d s
      by_cases hs : s.val ∈ oldRed
      · simpa only [update, if_pos hs] using (le_rfl : s.val ≤ s.val)
      · simpa only [update, if_neg hs] using meet_le
    refine ⟨last, .trans _ _ _ (.rel _ _ inc_le) (.symm _ _ (.rel _ _ last_le)), ?_⟩
    intro s
    change update meet s ∈ oldRed
    by_cases hs : s.val ∈ oldRed
    · simpa only [update, if_pos hs] using hs
    · simpa only [update, if_neg hs] using meet_red

end ConeAttachment

section ContactUnions

variable {V : Type*} {A R : PreAbstractSimplicialComplex V}

/-- If each new trace has an old contact, the only obstruction to a
fixed-old fence is the absence of an old face spanning its contacts.
When such faces exist, taking unions gives a single decreasing row. -/
theorem relative_fence_iff_old_cofaces_of_contacts [DecidableEq V] [Finite (Face A)]
    (U H : Set (Face A))
    (old : ∀ u ∈ U, u.val ∈ R)
    (upper : ∀ {u v : Face A}, u ∈ U → u ≤ v → v.val ∈ R → v ∈ U)
    (contacts : ∀ d ∈ H, ∃ u ∈ U, u ≤ d) :
    RelativeOrderFence (U ∪ H) U ↔
      ∀ d ∈ H, ∃ t : Face A, t.val ∈ R ∧ ∀ u ∈ U, u ≤ d → u ≤ t := by
  classical
  constructor
  · rintro ⟨endpoint, _, lands⟩ d hd
    let source : (U ∪ H : Set (Face A)) := ⟨d, Or.inr hd⟩
    refine ⟨endpoint.val source, old _ (lands source), ?_⟩
    intro u hu hud
    let contact : (U ∪ H : Set (Face A)) := ⟨u, Or.inl hu⟩
    exact (endpoint.property contact hu).symm.le.trans
      (endpoint.val.monotone (show contact ≤ source from hud))
  · intro hasCofaces
    let := Fintype.ofFinite (Face A)
    let below (d : Face A) := (Finset.univ : Finset (Face A)).filter (fun u => u ∈ U ∧ u ≤ d)
    have mem_below (d u : Face A) : u ∈ below d ↔ u ∈ U ∧ u ≤ d := by simp [below]
    let trace (d : Face A) : Finset V := (below d).biUnion Subtype.val
    have trace_le (d : Face A) : trace d ⊆ d.val := by
      apply Finset.biUnion_subset.mpr
      intro u hu
      exact ((mem_below d u).mp hu).2
    have le_trace {d u : Face A} (hu : u ∈ U) (hud : u ≤ d) : u.val ⊆ trace d :=
      Finset.subset_biUnion_of_mem Subtype.val ((mem_below d u).mpr ⟨hu, hud⟩)
    have trace_old {u : Face A} (hu : u ∈ U) : trace u = u.val :=
      Finset.Subset.antisymm (trace_le u) (le_trace hu le_rfl)
    have contact (d : (U ∪ H : Set (Face A))) : ∃ u ∈ U, u ≤ d.val :=
      d.property.elim (fun hd => ⟨d.val, hd, le_rfl⟩) (contacts d.val)
    have trace_ne (d : (U ∪ H : Set (Face A))) : (trace d.val).Nonempty := by
      obtain ⟨u, hu, hud⟩ := contact d
      exact (A.isRelLowerSet_faces u.property).1.mono (le_trace hu hud)
    let row : (U ∪ H : Set (Face A)) →o Face A :=
      ⟨fun d => ⟨trace d.val, (A.isRelLowerSet_faces d.val.property).2 (trace_le d.val) (trace_ne d)⟩,
        fun d e h => Finset.biUnion_subset_biUnion_of_subset_left Subtype.val
          (fun u hu => (mem_below e.val u).mpr ⟨((mem_below d.val u).mp hu).1,
            ((mem_below d.val u).mp hu).2.trans (show d.val ≤ e.val from h)⟩)⟩
    have fixes (d : (U ∪ H : Set (Face A))) (hd : d.val ∈ U) : row d = d.val :=
      Subtype.ext (trace_old hd)
    let fixed : FixedOrderMaps (U ∪ H) U := ⟨row, fixes⟩
    have down : fixed.val ≤ (FixedOrderMaps.inclusion (U ∪ H) U).val :=
      fun d => trace_le d.val
    refine ⟨fixed, .symm _ _ (.rel _ _ down), ?_⟩
    intro d
    rcases d.property with hd | hd
    · exact (fixes d hd).symm ▸ hd
    · obtain ⟨t, ht, covers⟩ := hasCofaces d.val hd
      have traceIn : trace d.val ∈ R := (R.isRelLowerSet_faces ht).2
        (Finset.biUnion_subset.mpr (fun u hu =>
          covers u ((mem_below _ _).mp hu).1 ((mem_below _ _).mp hu).2))
        (trace_ne d)
      obtain ⟨u, hu, hud⟩ := contact d
      exact upper hu (show u ≤ row d from le_trace hu hud) traceIn

end ContactUnions

section MinimalContacts

open MarkCofaceNerve (aboveMarks unionMarks)
open private marksBelow mem_marksBelow unionMarks_comp_marksBelow_le unionMarksToAbove
  from D5.S3.Topology.StableCategory.MarkCofaceNerve

variable {V : Type*} [DecidableEq V] {A R : PreAbstractSimplicialComplex V}

/-- A defective trace can contain old red faces from several gates.
It is enough that the old marks below the trace share one old coface.
Taking just the union of these marks gives a decreasing row into the
old red region, which is allowed to move during this contraction. -/
theorem categorical_of_old_mark_contacts (E : Finset (Face A)) (H : Set (Face A))
    (oldCat : Categorical {s : Face A | s.val ∈ R ∧ s ∈ aboveMarks E})
    (contact : ∀ s ∈ H, s ∈ aboveMarks E)
    (coface : ∀ s ∈ H, ∃ t : Face A, t.val ∈ R ∧ ∀ e ∈ E, e ≤ s → e ≤ t) :
    Categorical ({s : Face A | s.val ∈ R ∧ s ∈ aboveMarks E} ∪ H) := by
  let U : Set (Face A) := {s | s.val ∈ R ∧ s ∈ aboveMarks E}
  let D := U ∪ H
  have hasMark (s : D) : s.val ∈ aboveMarks E :=
    s.property.elim (fun hs => hs.2) (contact s.val)
  let into : D →o aboveMarks E := ⟨fun s => ⟨s.val, hasMark s⟩, fun _ _ h => h⟩
  let label := (marksBelow A E).comp into
  let row := (unionMarks A E).comp label
  have leInc : row ≤ (OrderEmbedding.subtype D).toOrderHom := by
    intro s
    exact OrderHom.le_def.mp (unionMarks_comp_marksBelow_le A E) (into s)
  have lands (s : D) : row s ∈ U := by
    have hmarked : row s ∈ aboveMarks E := (unionMarksToAbove A E (label s)).property
    refine ⟨?_, hmarked⟩
    have hne : (row s).val.Nonempty := (A.isRelLowerSet_faces (row s).property).1
    rcases s.property with old | defect
    · exact (R.isRelLowerSet_faces old.1).2 (OrderHom.le_def.mp leInc s) hne
    · obtain ⟨t, ht, htC⟩ := coface s.val defect
      have rowLe : row s ≤ t := by
        apply Finset.biUnion_subset.mpr
        intro e he
        have eBelow := (mem_marksBelow (into s) e).mp he
        exact htC e eBelow.1 eBelow.2
      exact (R.isRelLowerSet_faces ht).2 rowLe hne
  exact categorical_of_endpoint (.symm _ _ (.rel _ _ leInc)) lands oldCat

end MinimalContacts

end D5.S3.Topology.StableCategory.DynamicConeTrace
