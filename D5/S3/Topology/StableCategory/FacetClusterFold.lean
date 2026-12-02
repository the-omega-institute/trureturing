/- GID: D5/S3/Topology/StableCategory/FacetClusterFold
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/FacetClusterFold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Separating facet supports and overlapping link cycles give relative strong folds. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.BarycentricGraphDistance
import D5.S3.Topology.SubdivisionCategoricalCover
import D5.S3.Topology.StableCategory.RelativeCoverNecessity
import Lean.Elab.Tactic.Omega

/-!
# Relative folds across separating facets

Connected facet supports confine the old vertices of a leaf cluster to its
separating facet. A common vertex of the cluster then gives a simultaneous
fold fixing every retained face. The common vertex can come from an ordered
cover by fewer than `d` codimension-two link cycles.
-/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.FacetClusterFold

open D5.S3.Topology.BarycentricGraphDistance (Face)
open D5.S3.Topology.ConnectedCategoryGraft (Categorical HasCategoricalCover)
open RelativeCoverNecessity (FixedOrderMaps RelativeOrderFence)
open Relation (EqvGen ReflTransGen)

open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover

variable {V : Type*}

private theorem intersection_size [DecidableEq V] (links : ℕ → Finset V) (m : ℕ)
    (previous : ∀ i, 0 < i → i ≤ m →
      ∃ j < i, ((links j) \ (links i)).card ≤ 1) :
    ∃ shared : Finset V, (links 0).card ≤ shared.card + m ∧
      ∀ i ≤ m, shared ⊆ links i := by
  induction m with
  | zero =>
    refine ⟨links 0, by simp, ?_⟩
    intro i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    exact Finset.Subset.refl _
  | succ m ih =>
    obtain ⟨shared, count, common⟩ := ih (fun i hi him =>
      previous i hi (Nat.le_trans him (Nat.le_succ m)))
    obtain ⟨j, hj, loss⟩ := previous (m + 1) (by omega) (by omega)
    have loss' : (shared \ links (m + 1)).card ≤ 1 :=
      (Finset.card_le_card
        (Finset.sdiff_subset_sdiff_left (links (m + 1)) (common j (by omega)))).trans loss
    have total := Finset.card_inter_add_card_sdiff shared (links (m + 1))
    refine ⟨shared ∩ links (m + 1), by omega, ?_⟩
    intro i hi
    by_cases same : i = m + 1
    · subst i
      exact Finset.inter_subset_right
    · exact Finset.inter_subset_left.trans (common i (by omega))

/-- If at most `d - 1` link cycles cover the facets of a block and admit an
ordering by shared ridges, all its facets contain a common vertex. Here
`m + 1` is the number of link cycles and each link face has `d - 1` vertices.
The ridges in the overlap hypothesis encode the dual edges. -/
theorem common_vertex_of_link_cycle_order {d m : ℕ}
    (links : ℕ → Finset V) (facets : Set (Finset V))
    (small : m + 1 < d)
    (linkSize : ∀ i ≤ m, (links i).card = d - 1)
    (overlap : ∀ i, 0 < i → i ≤ m → ∃ j < i, ∃ ridge : Finset V,
      ridge.card = d ∧ links i ⊆ ridge ∧ links j ⊆ ridge)
    (cover : ∀ facet ∈ facets, ∃ i ≤ m, links i ⊆ facet) :
    ∃ vertex : V, ∀ facet ∈ facets, vertex ∈ facet := by
  classical
  have previous : ∀ i, 0 < i → i ≤ m →
      ∃ j < i, ((links j) \ (links i)).card ≤ 1 := by
    intro i hi him
    obtain ⟨j, hji, ridge, hridge, hiRidge, hjRidge⟩ := overlap i hi him
    have total := Finset.card_sdiff_add_card_eq_card hiRidge
    have bound := Finset.card_le_card
      (Finset.sdiff_subset_sdiff_left (u := links i) hjRidge)
    have size := linkSize i him
    exact ⟨j, hji, by omega⟩
  obtain ⟨shared, count, common⟩ := intersection_size links m previous
  have size := linkSize 0 (Nat.zero_le m)
  obtain ⟨vertex, hv⟩ := Finset.card_pos.mp (show 0 < shared.card by omega)
  refine ⟨vertex, ?_⟩
  intro facet hFacet
  obtain ⟨i, hi, hiFacet⟩ := cover facet hFacet
  exact hiFacet (common i hi hv)

/-- Faces of a subcomplex viewed inside the ambient face poset. -/
def facesIn (A L : PreAbstractSimplicialComplex V) : Set (Face A) :=
  {s | s.val ∈ L}

/-- An attachment spanning one new cluster. The trace condition only checks
which vertices of its generators are already present in the retained complex. -/
structure LeafAttachment (R K : PreAbstractSimplicialComplex V) where
  old_le : R ≤ K
  gate : Finset V
  gate_mem : gate ∈ R
  apex : V
  apex_mem : apex ∈ gate
  cluster : Set (Finset V)
  cover : ∀ s ∈ K, s ∈ R ∨ ∃ t ∈ cluster, s ⊆ t
  facet_mem : ∀ t ∈ cluster, t ∈ K
  common : ∀ t ∈ cluster, apex ∈ t
  trace : ∀ t ∈ cluster, ∀ x ∈ t, ({x} : Finset V) ∈ R → x ∈ gate

/-- A path inside a vertex support crossing a cut meets the separating facet.
Take the left side to be the new facet indices, with the gate on the right. -/
theorem vertex_mem_separator {I : Type*} (adj : I → I → Prop)
    (facet : I → Finset V) (left : I → Prop) (gate : I)
    (cut : ∀ {a b}, adj a b → left a → ¬ left b → a = gate ∨ b = gate)
    {x : V} {i j : I} (hi : left i) (hj : ¬ left j)
    (path : ReflTransGen (fun a b => adj a b ∧ x ∈ facet a ∧ x ∈ facet b) i j) :
    x ∈ facet gate := by
  classical
  by_contra hx
  have stay : ∀ {k : I},
      ReflTransGen (fun a b => adj a b ∧ x ∈ facet a ∧ x ∈ facet b) i k → left k := by
    intro k walk
    induction walk with
    | refl => exact hi
    | tail _ edge ih =>
      by_contra hout
      rcases cut edge.1 ih hout with h | h
      · exact hx (h ▸ edge.2.1)
      · exact hx (h ▸ edge.2.2)
  exact hj (stay path)

/-- The vertex fold and its union with the identity give a two-step fence
relative to all retained faces. -/
theorem LeafAttachment.relative_fence {R K A : PreAbstractSimplicialComplex V}
    (h : LeafAttachment R K) (hKA : K ≤ A) :
    RelativeOrderFence (facesIn A K) (facesIn A R) := by
  classical
  let fold : V → V := fun x => if ({x} : Finset V) ∈ R then x else h.apex
  have image_old (s : Finset V) (hs : s ∈ R) : s.image fold = s := by
    have same : ∀ x ∈ s, fold x = x := by
      intro x hx
      have hxR : ({x} : Finset V) ∈ R := (R.isRelLowerSet_faces hs).2
        (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
      simp only [fold, ite_eq_left hxR]
    simpa only [Finset.image_id] using
      (Finset.image_congr (f := fold) (g := id) (fun x hx => same x hx))
  have image_gate {s t : Finset V} (ht : t ∈ h.cluster) (hst : s ⊆ t) :
      s.image fold ⊆ h.gate := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    by_cases hxR : ({x} : Finset V) ∈ R
    · simpa only [fold, ite_eq_left hxR] using h.trace t ht x (hst hx) hxR
    · simpa only [fold, ite_eq_right hxR] using h.apex_mem
  have land (s : Finset V) (hs : s ∈ K) : s.image fold ∈ R := by
    rcases h.cover s hs with hsR | ⟨t, ht, hst⟩
    · rwa [image_old s hsR]
    · exact (R.isRelLowerSet_faces h.gate_mem).2 (image_gate ht hst)
        (Finset.image_nonempty.mpr (K.isRelLowerSet_faces hs).1)
  have union_mem (s : Finset V) (hs : s ∈ K) : s ∪ s.image fold ∈ K := by
    rcases h.cover s hs with hsR | ⟨t, ht, hst⟩
    · simpa only [image_old s hsR, Finset.union_idempotent] using hs
    have himage : s.image fold ⊆ t := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      by_cases hxR : ({x} : Finset V) ∈ R
      · simpa only [fold, ite_eq_left hxR] using hst hx
      · simpa only [fold, ite_eq_right hxR] using h.common t ht
    exact (K.isRelLowerSet_faces (h.facet_mem t ht)).2 (Finset.union_subset hst himage)
      ((K.isRelLowerSet_faces hs).1.mono Finset.subset_union_left)
  let r : FixedOrderMaps (facesIn A K) (facesIn A R) :=
    ⟨{ toFun := fun s => ⟨s.val.val.image fold, hKA (h.old_le (land _ s.property))⟩
       monotone' := fun _ _ hab => Finset.image_subset_image hab },
     fun s hs => Subtype.ext (image_old s.val.val hs)⟩
  let u : FixedOrderMaps (facesIn A K) (facesIn A R) :=
    ⟨{ toFun := fun s => ⟨s.val.val ∪ s.val.val.image fold, hKA (union_mem _ s.property)⟩
       monotone' := fun _ _ hab => Finset.union_subset_union hab (Finset.image_subset_image hab) },
     fun s hs => Subtype.ext (by
       change s.val.val ∪ s.val.val.image fold = s.val.val
       rw [image_old s.val.val hs, Finset.union_idempotent])⟩
  have hup : (FixedOrderMaps.inclusion (facesIn A K) (facesIn A R)).val ≤ u.val :=
    fun _ => Finset.subset_union_left
  have hdown : r.val ≤ u.val := fun _ => Finset.subset_union_right
  exact ⟨r, .trans _ _ _ (.rel _ _ hup) (.symm _ _ (.rel _ _ hdown)),
    fun s => land _ s.property⟩

/-- Fold a cluster with few ordered link cycles across its separating facet.
The support paths derive the vertex trace condition from the dual cut. -/
theorem relative_fence_of_link_cycles {I : Type*} {R K A : PreAbstractSimplicialComplex V}
    (hRK : R ≤ K) (hKA : K ≤ A) (facet : I → Finset V) (adj : I → I → Prop)
    (isNew : I → Prop) (separator : I) (retained : facet separator ∈ R)
    (cut : ∀ {a b}, adj a b → isNew a → ¬ isNew b → a = separator ∨ b = separator)
    (face_mem : ∀ i, isNew i → facet i ∈ K)
    (face_cover : ∀ s ∈ K, s ∈ R ∨ ∃ i, isNew i ∧ s ⊆ facet i)
    (supports : ∀ i, isNew i → ∀ x ∈ facet i, ({x} : Finset V) ∈ R →
      ∃ j, ¬ isNew j ∧
        ReflTransGen (fun a b => adj a b ∧ x ∈ facet a ∧ x ∈ facet b) i j)
    {d m : ℕ} (links : ℕ → Finset V) (small : m + 1 < d)
    (linkSize : ∀ i ≤ m, (links i).card = d - 1)
    (overlap : ∀ i, 0 < i → i ≤ m → ∃ j < i, ∃ ridge : Finset V,
      ridge.card = d ∧ links i ⊆ ridge ∧ links j ⊆ ridge)
    (cycle_cover : ∀ i, isNew i ∨ i = separator → ∃ j ≤ m, links j ⊆ facet i) :
    RelativeOrderFence (facesIn A K) (facesIn A R) := by
  let cluster : Set (Finset V) := {t | ∃ i, (isNew i ∨ i = separator) ∧ facet i = t}
  have cluster_cover : ∀ t ∈ cluster, ∃ j ≤ m, links j ⊆ t := by
    rintro _ ⟨i, hi, rfl⟩
    exact cycle_cover i hi
  obtain ⟨apex, common⟩ := common_vertex_of_link_cycle_order
    links cluster small linkSize overlap cluster_cover
  have apex_mem : apex ∈ facet separator :=
    common _ ⟨separator, Or.inr rfl, rfl⟩
  have attachment : LeafAttachment R K := {
    old_le := hRK
    gate := facet separator
    gate_mem := retained
    apex := apex
    apex_mem := apex_mem
    cluster := cluster
    cover := by
      intro s hs
      rcases face_cover s hs with old | ⟨i, hi, hsi⟩
      · exact Or.inl old
      · exact Or.inr ⟨facet i, ⟨i, Or.inl hi, rfl⟩, hsi⟩
    facet_mem := by
      rintro _ ⟨i, hi | rfl, rfl⟩
      · exact face_mem i hi
      · exact hRK retained
    common := common
    trace := by
      rintro _ ⟨i, hi | rfl, rfl⟩ x hx hxR
      · obtain ⟨j, hj, path⟩ := supports i hi x hx hxR
        exact vertex_mem_separator adj facet isNew separator cut hi hj path
      · exact hx }
  exact attachment.relative_fence hKA

private theorem trans_fence {X : Type*} [PartialOrder X] {A B E : Set X}
    (hEB : E ⊆ B) (hAB : RelativeOrderFence A B) (hBE : RelativeOrderFence B E) :
    RelativeOrderFence A E := by
  obtain ⟨f, hfirst, hf⟩ := hAB
  obtain ⟨g, hsecond, hg⟩ := hBE
  let land : A →o B := ⟨fun s => ⟨f.val s, hf s⟩, fun _ _ hab => f.val.monotone hab⟩
  let restrictFixed (a : FixedOrderMaps A B) : FixedOrderMaps A E :=
    ⟨a.val, fun s hs => a.property s (hEB hs)⟩
  let precompose (a : FixedOrderMaps B E) : FixedOrderMaps A E :=
    ⟨a.val.comp land, fun s hs => by
      have he : (land s).val = s.val := f.property s (hEB hs)
      have hm : (land s).val ∈ E := by simpa only [he] using hs
      exact (a.property (land s) hm).trans he⟩
  have hstart : restrictFixed (FixedOrderMaps.inclusion A B) =
      FixedOrderMaps.inclusion A E := Subtype.ext rfl
  have hjoin : precompose (FixedOrderMaps.inclusion B E) = restrictFixed f :=
    Subtype.ext (OrderHom.ext _ _ (funext fun _ => rfl))
  have first : EqvGen (fun a b : FixedOrderMaps A E => a.val ≤ b.val)
      (restrictFixed (FixedOrderMaps.inclusion A B)) (restrictFixed f) :=
    map_fence restrictFixed (fun _ _ h => .rel _ _ h) hfirst
  have second : EqvGen (fun a b : FixedOrderMaps A E => a.val ≤ b.val)
      (precompose (FixedOrderMaps.inclusion B E)) (precompose g) :=
    map_fence precompose (fun a b h => .rel _ _ (fun s =>
      OrderHom.le_def.mp (show a.val ≤ b.val from h) (land s))) hsecond
  rw [hstart] at first
  rw [hjoin] at second
  exact ⟨precompose g, .trans _ _ _ first second, fun s => hg (land s)⟩

private theorem root_le (K : ℕ → PreAbstractSimplicialComplex V) (n : ℕ)
    (step : ∀ i, i < n → LeafAttachment (K i) (K (i + 1))) : K 0 ≤ K n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (ih (fun i hi => step i (Nat.lt_trans hi (Nat.lt_succ_self n)))).trans
      (step n (Nat.lt_succ_self n)).old_le

/-- Peel the finite sequence in reverse, fixing every face of the root at each row. -/
theorem relative_fence_of_attachments (K : ℕ → PreAbstractSimplicialComplex V) (n : ℕ)
    (step : ∀ i, i < n → LeafAttachment (K i) (K (i + 1)))
    {A : PreAbstractSimplicialComplex V} (hKA : K n ≤ A) :
    RelativeOrderFence (facesIn A (K n)) (facesIn A (K 0)) := by
  induction n with
  | zero => exact ⟨FixedOrderMaps.inclusion _ _, .refl _, fun s => s.property⟩
  | succ n ih =>
    let h := step n (Nat.lt_succ_self n)
    have prev (i : ℕ) (hi : i < n) : LeafAttachment (K i) (K (i + 1)) :=
      step i (Nat.lt_trans hi (Nat.lt_succ_self n))
    exact trans_fence (fun _ hs => root_le K n prev hs) (h.relative_fence hKA)
      (ih prev (h.old_le.trans hKA))

/-- A cover of the root by two cones pulls back through all attached
clusters to categorical lower sets at the given triangulation. -/
theorem categorical_two_cover_of_root_cones [DecidableEq V]
    (K : ℕ → PreAbstractSimplicialComplex V) (n : ℕ)
    (step : ∀ i, i < n → LeafAttachment (K i) (K (i + 1)))
    (colour : Fin 2 → PreAbstractSimplicialComplex V) (apex : Fin 2 → V)
    (inRoot : ∀ i, colour i ≤ K 0)
    (cover : ∀ s ∈ K 0, ∃ i, s ∈ colour i)
    (singleton : ∀ i, ({apex i} : Finset V) ∈ colour i)
    (cone : ∀ i, ∀ s ∈ colour i, insert (apex i) s ∈ colour i) :
    HasCategoricalCover (Face (K n)) 2 := by
  let ambient := K n
  let all : Set (Face ambient) := facesIn ambient ambient
  let asAll : Face ambient →o all := ⟨fun s => ⟨s, s.property⟩, fun _ _ h => h⟩
  have rootInAmbient : ∀ i, colour i ≤ ambient :=
    fun i => (inRoot i).trans (root_le K n step)
  obtain ⟨retract, retractFence, lands⟩ := relative_fence_of_attachments K n step (A := K n) le_rfl
  let W (i : Fin 2) : Set (Face ambient) := {s | (retract.val (asAll s)).val ∈ colour i}
  refine ⟨W, ?_, fun s => cover _ (lands (asAll s))⟩
  intro i
  refine ⟨?_, ?_⟩
  · intro y x hxy hy
    exact ((colour i).isRelLowerSet_faces hy).2
      (retract.val.monotone (asAll.monotone hxy))
      ((K n).isRelLowerSet_faces (retract.val (asAll x)).property).1
  · let inc : W i →o all := asAll.comp (OrderEmbedding.subtype (W i)).toOrderHom
    let r : W i →o Face ambient := retract.val.comp inc
    have path : EqvGen (· ≤ ·) (OrderEmbedding.subtype (W i)).toOrderHom r :=
      map_fence (fun g : FixedOrderMaps all (facesIn ambient (K 0)) => g.val.comp inc)
        (fun a b h => .rel _ _ (fun x =>
          OrderHom.le_def.mp (show a.val ≤ b.val from h) (inc x))) retractFence
    let raised : W i →o Face ambient :=
      ⟨fun x => ⟨insert (apex i) (r x).val, rootInAmbient i (cone i _ x.property)⟩,
        fun _ _ h => Finset.insert_subset_insert _ (r.monotone h)⟩
    let tip : Face ambient := ⟨{apex i}, rootInAmbient i (singleton i)⟩
    have raise : r ≤ raised := fun _ => fun _ hx => Finset.mem_insert_of_mem hx
    have tip_le : OrderHom.const (W i) tip ≤ raised := fun _ =>
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    exact ⟨tip, .trans _ _ _ path (.trans _ _ _ (.rel _ _ raise) (.symm _ _ (.rel _ _ tip_le)))⟩

end D5.S3.Topology.StableCategory.FacetClusterFold
