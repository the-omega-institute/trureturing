/- GID: D5/S3/Topology/StableCategory/DetachedApexMixedCone
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/DetachedApexMixedCone
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Separating apex flags gives a two-cover with exact old intersections. -/

import D5.S3.Topology.StableCategory.MovingAnchorMixedCone

/-!
# Exact covers with detached apex flags

Omega original. A categorical union with the actual horn on one side
lets the apex flags contract separately on the other side.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Topology.StableCategory.TrimmedAnchorMixedCone

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical)
open PartialOrder (NonemptyFiniteChains)
open Relation (EqvGen)
open RelativeCoverNecessity (FixedOrderMaps singletonChain)

open private categorical_of_meeting map_fence from D5.S3.Topology.SubdivisionCategoricalCover
open private comparablePair liftedRegion liftedRegion_lower from
  D5.S3.Topology.StableCategory.RelativeMaximaDoubleSubdivision
open private allowedChains trim_flags pointPiece_fence pointPiece_inter_old from
  D5.S3.Topology.StableCategory.TrimmedAnchorMixedCone
open private allowed_cover_exact categorical_of_endpoint retainedPiece_categorical from
  D5.S3.Topology.StableCategory.MovingAnchorMixedCone

local notation "S" => NonemptyFiniteChains

variable {P : Type*} [PartialOrder P]

namespace DetachedApex

/-- Restrict the point regions on the old part to apply the exact point-cover
lemma. The flags themselves use the original point regions. -/
private theorem allowed_cover_of_subset [Finite P] {I : Type*} {Q : Set P}
    {E W : I → Set P} (lower : ∀ i, IsLowerSet (E i))
    (oldCover : ∀ x ∈ Q, ∃ i, x ∈ E i) (pointCover : ∀ x, ∃ i, x ∈ W i)
    (hEQ : ∀ i, E i ⊆ Q) (hEW : ∀ i, E i ⊆ W i) :
    let U := fun i => liftedRegion (allowedChains Q (E i) (W i))
    (∀ s, ∃ i, s ∈ U i) ∧ (∀ i, U i ∩ flagRegion Q = flagRegion (E i)) := by
  classical
  let W' (i : I) : Set P := {x | x ∈ W i ∧ (x ∈ Q → x ∈ E i)}
  have exactOld (i : I) : W' i ∩ Q = E i := by
    ext x
    exact ⟨fun hx => hx.1.2 hx.2, fun hx => ⟨⟨hEW i hx, fun _ => hx⟩, hEQ i hx⟩⟩
  have cover' (x : P) : ∃ i, x ∈ W' i := by
    by_cases hx : x ∈ Q
    · obtain ⟨i, hi⟩ := oldCover x hx
      exact ⟨i, hEW i hi, fun _ => hi⟩
    · obtain ⟨i, hi⟩ := pointCover x
      exact ⟨i, hi, fun h => (hx h).elim⟩
  obtain ⟨cover, _⟩ := allowed_cover_exact lower oldCover cover' exactOld
  refine ⟨?_, ?_⟩
  · intro s
    obtain ⟨i, hi⟩ := cover s
    refine ⟨i, fun a ha => ?_⟩
    obtain ⟨⟨x, hx, hxW⟩, mask⟩ := hi a ha
    exact ⟨⟨x, hx, hxW.1⟩, mask⟩
  · intro i
    ext s
    constructor
    · rintro ⟨hs, hQ⟩ a ha
      exact (hs a ha).2 (hQ a ha)
    · intro hs
      refine ⟨?_, fun a ha x hx => hEQ i (hs a ha x hx)⟩
      intro a ha
      obtain ⟨x, hx⟩ := a.nonempty
      exact ⟨⟨x, hx, hEW i (hs a ha x hx)⟩, fun _ => hs a ha⟩

private theorem allowed_flags_categorical [Finite P] {Q E W : Set P}
    (hW : Categorical W) : Categorical (liftedRegion (allowedChains Q E W)) := by
  classical
  let := Fintype.ofFinite P
  let : Finite (S P) :=
    Finite.of_injective (fun s : S P => s.finset) (fun _ _ h => NonemptyFiniteChains.ext h)
  have hChains : Categorical (liftedRegion W) := by
    apply categorical_of_meeting hW
    intro s
    obtain ⟨x, hx⟩ := s.val.nonempty
    exact ⟨x, hx, s.property x hx⟩
  have hFlags : Categorical (flagRegion W) := by
    apply categorical_of_meeting hChains
    intro s
    obtain ⟨a, ha⟩ := s.val.nonempty
    exact ⟨a, ha, s.property a ha⟩
  obtain ⟨cut, fence, lands⟩ := trim_flags Q E W
  let U := liftedRegion (allowedChains Q E W)
  have path : EqvGen (· ≤ ·) (OrderEmbedding.subtype U).toOrderHom cut.val :=
    map_fence (fun f : FixedOrderMaps U (flagRegion W) => f.val)
      (fun _ _ h => .rel _ _ h) fence
  exact categorical_of_endpoint path lands hFlags

private theorem singleton_categorical (t : P) : Categorical ({t} : Set P) := by
  have h : (OrderEmbedding.subtype ({t} : Set P)).toOrderHom = OrderHom.const ({t} : Set P) t := by
    apply OrderHom.ext
    funext x
    exact Set.mem_singleton_iff.mp x.property
  rw [Categorical, h]
  exact ⟨t, .refl _⟩

/-- A comparable pair connects its two singleton chains in the subdivision. -/
theorem chains_connected (connected : ∀ x y : P, EqvGen (· ≤ ·) x y) :
    ∀ a b : S P, EqvGen (· ≤ ·) a b := by
  classical
  have step (x y : P) (hxy : x ≤ y) :
      EqvGen (· ≤ ·) (singletonChain x) (singletonChain y) := by
    let p := comparablePair x y hxy
    have hx : singletonChain x ≤ p :=
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    have hy : singletonChain y ≤ p :=
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact .trans _ _ _ (.rel _ _ hx) (.symm _ _ (.rel _ _ hy))
  intro a b
  obtain ⟨x, hx⟩ := a.nonempty
  obtain ⟨y, hy⟩ := b.nonempty
  have hxa : singletonChain x ≤ a := Finset.singleton_subset_iff.mpr hx
  have hyb : singletonChain y ≤ b := Finset.singleton_subset_iff.mpr hy
  exact .trans _ _ _ (.symm _ _ (.rel _ _ hxa))
    (.trans _ _ _ (map_fence singletonChain step (connected x y)) (.rel _ _ hyb))

/-- Disjoint lower regions admit independent fences in a common ambient poset. -/
private theorem categorical_union_of_disjoint_lower {A B : Set P}
    (lowerA : IsLowerSet A) (lowerB : IsLowerSet B) (disjoint : Disjoint A B)
    (connected : ∀ x y : P, EqvGen (· ≤ ·) x y)
    (catA : Categorical A) (catB : Categorical B) : Categorical (A ∪ B) := by
  classical
  let right (s : (A ∪ B : Set P)) (hs : s.val ∉ A) : B :=
    ⟨s.val, (show s.val ∈ A ∨ s.val ∈ B from s.property).resolve_left hs⟩
  let glue (f : A →o P) (g : B →o P) : (A ∪ B : Set P) →o P :=
    { toFun := fun s => if hs : s.val ∈ A then f ⟨s.val, hs⟩ else g (right s hs)
      monotone' := by
        intro s u h
        have hsu : s.val ≤ u.val := h
        by_cases hu : u.val ∈ A
        · have hs := lowerA hsu hu
          simp only [dite_eq_left hs, dite_eq_left hu]
          exact f.monotone (show (⟨s.val, hs⟩ : A) ≤ ⟨u.val, hu⟩ from hsu)
        · have hsB : s.val ∈ B := lowerB hsu (right u hu).property
          have hs : s.val ∉ A := fun hsA => Set.disjoint_left.mp disjoint hsA hsB
          simp only [dite_eq_right hs, dite_eq_right hu]
          exact g.monotone (show right s hs ≤ right u hu from hsu) }
  have glue_at (f : A →o P) (g : B →o P) (s : (A ∪ B : Set P)) :
      glue f g s = (if hs : s.val ∈ A then f ⟨s.val, hs⟩ else g (right s hs)) := rfl
  have glue_le {f f' : A →o P} {g g' : B →o P} (hf : f ≤ f') (hg : g ≤ g') :
      glue f g ≤ glue f' g' := by
    intro s
    by_cases hs : s.val ∈ A
    · simpa only [glue_at, dite_eq_left hs] using OrderHom.le_def.mp hf ⟨s.val, hs⟩
    · simpa only [glue_at, dite_eq_right hs] using OrderHom.le_def.mp hg (right s hs)
  let incA : A →o P := (OrderEmbedding.subtype A).toOrderHom
  let incB : B →o P := (OrderEmbedding.subtype B).toOrderHom
  have start : glue incA incB = (OrderEmbedding.subtype (A ∪ B : Set P)).toOrderHom := by
    apply OrderHom.ext
    funext s
    by_cases hs : s.val ∈ A
    · simp only [glue_at, dite_eq_left hs] <;> rfl
    · simp only [glue_at, dite_eq_right hs] <;> rfl
  obtain ⟨a, ha⟩ := catA
  obtain ⟨b, hb⟩ := catB
  have walk : EqvGen (· ≤ ·) (OrderHom.const B b) (OrderHom.const B a) :=
    map_fence (OrderHom.const B) (fun _ _ h => .rel _ _ (fun _ => h)) (connected b a)
  have first : EqvGen (· ≤ ·) (glue incA incB) (glue (OrderHom.const A a) incB) :=
    map_fence (fun f => glue f incB) (fun _ _ h => .rel _ _ (glue_le h le_rfl)) ha
  have second : EqvGen (· ≤ ·) (glue (OrderHom.const A a) incB)
      (glue (OrderHom.const A a) (OrderHom.const B a)) :=
    map_fence (glue (OrderHom.const A a)) (fun _ _ h => .rel _ _ (glue_le le_rfl h))
      (.trans _ _ _ hb walk)
  have finish : glue (OrderHom.const A a) (OrderHom.const B a) =
      OrderHom.const (A ∪ B : Set P) a := by
    apply OrderHom.ext
    funext s
    by_cases hs : s.val ∈ A
    · simp only [glue_at, dite_eq_left hs] <;> rfl
    · simp only [glue_at, dite_eq_right hs] <;> rfl
  refine ⟨a, ?_⟩
  rw [← start, ← finish]
  exact .trans _ _ _ first second

/-- Add a singleton colour at a minimal point, then merge its flags into the
second colour. Both traces are exact after two ordinary subdivisions. -/
theorem exact_two_cover [Finite P] (connected : ∀ x y : P, EqvGen (· ≤ ·) x y)
    {Q : Set P} (E W : Bool → Set P) (t : P) (ht : IsMin t)
    (hEQ : ∀ i, E i ⊆ Q) (hEW : ∀ i, E i ⊆ W i)
    (lower : ∀ i, IsLowerSet (E i)) (oldCover : ∀ x ∈ Q, ∃ i, x ∈ E i)
    (pointCover : ∀ x, x ∈ W false ∨ x ∈ W true ∨ x = t)
    (avoid : ∀ x ∈ W true, ¬ t ≤ x) (pointCat : ∀ i, Categorical (W i)) :
    ∃ U : Bool → Set (S (S P)), (∀ s, ∃ i, s ∈ U i) ∧
      ∀ i, IsLowerSet (U i) ∧ Categorical (U i) ∧
        U i ∩ flagRegion Q = flagRegion (E i) := by
  let trace : Option Bool → Set P
    | some i => E i
    | none => ∅
  let points : Option Bool → Set P
    | some i => W i
    | none => {t}
  let L (i : Option Bool) := allowedChains Q (trace i) (points i)
  let A (i : Option Bool) := liftedRegion (L i)
  have hTraceLower (i : Option Bool) : IsLowerSet (trace i) := by
    cases i with
    | none => exact isLowerSet_empty
    | some i => exact lower i
  have hTraceOld (i : Option Bool) : trace i ⊆ Q := by
    cases i with
    | none => exact Set.empty_subset _
    | some i => exact hEQ i
  have hTracePoints (i : Option Bool) : trace i ⊆ points i := by
    cases i with
    | none => exact Set.empty_subset _
    | some i => exact hEW i
  have oldCover' (x : P) (hx : x ∈ Q) : ∃ i, x ∈ trace i := by
    obtain ⟨i, hi⟩ := oldCover x hx
    exact ⟨some i, hi⟩
  have pointCover' (x : P) : ∃ i, x ∈ points i := by
    rcases pointCover x with hx | hx | htip
    · exact ⟨some false, hx⟩
    · exact ⟨some true, hx⟩
    · exact ⟨none, Set.mem_singleton_iff.mpr htip⟩
  obtain ⟨cover, old⟩ :=
    allowed_cover_of_subset hTraceLower oldCover' pointCover' hTraceOld hTracePoints
  have lowerA (i : Option Bool) : IsLowerSet (A i) := liftedRegion_lower _
  have catA (i : Option Bool) : Categorical (A i) := by
    apply allowed_flags_categorical
    cases i with
    | none => exact singleton_categorical t
    | some i => exact pointCat i
  have tip_support {s : S P} (hs : s ∈ L none) : t ∈ s.finset ∧ s ∈ liftedRegion (Set.Ici t) := by
    obtain ⟨x, hx, hxTip⟩ := hs.1
    have htMem : t ∈ s.finset := (Set.mem_singleton_iff.mp hxTip) ▸ hx
    refine ⟨htMem, fun y hy => ?_⟩
    exact (s.comparable ⟨t, htMem⟩ ⟨y, hy⟩).elim id (fun h => ht h)
  have disjoint : Disjoint (A (some true)) (A none) := by
    apply Set.disjoint_left.mpr
    intro s hs htip
    obtain ⟨a, ha⟩ := s.nonempty
    obtain ⟨x, hx, hxW⟩ := (hs a ha).1
    exact avoid x hxW ((tip_support (htip a ha)).2 x hx)
  let U : Bool → Set (S (S P))
    | false => A (some false)
    | true => A (some true) ∪ A none
  refine ⟨U, ?_, ?_⟩
  · intro s
    obtain ⟨i, hi⟩ := cover s
    cases i with
    | none => exact ⟨true, Or.inr hi⟩
    | some i =>
      cases i with
      | false => exact ⟨false, hi⟩
      | true => exact ⟨true, Or.inl hi⟩
  · intro i
    cases i with
    | false => exact ⟨lowerA (some false), catA (some false), old (some false)⟩
    | true =>
      refine ⟨(lowerA (some true)).union (lowerA none),
        categorical_union_of_disjoint_lower (lowerA (some true)) (lowerA none) disjoint
          (chains_connected (chains_connected connected)) (catA (some true)) (catA none), ?_⟩
      change (A (some true) ∪ A none) ∩ flagRegion Q = flagRegion (E true)
      rw [Set.union_inter_distrib_right, old (some true), old none]
      have emptyFlags : flagRegion (trace none) = (∅ : Set (S (S P))) := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro s hs
        obtain ⟨a, ha⟩ := s.nonempty
        obtain ⟨x, hx⟩ := a.nonempty
        exact hs a ha x hx
      rw [emptyFlags, Set.union_empty]

end DetachedApex

namespace Attachment

variable {V : Type*} [DecidableEq V]

/-- Absorb the non-tip exterior faces on the first side. The apex singleton
contributes detached flags to the second side. -/
theorem detached_apex_exact_two_cover [Finite P] (d : Attachment P V)
    (apexMem : ({d.apex} : Finset V) ∈ d.cone)
    (connected : ∀ x y : P, EqvGen (· ≤ ·) x y)
    (E : Bool → Set P) (hE : ∀ i, E i ⊆ d.old) (lower : ∀ i, IsLowerSet (E i))
    (oldCover : ∀ x ∈ d.old, ∃ i, x ∈ E i)
    (firstCat : Categorical (E false ∪ d.interface)) (secondCat : Categorical (E true)) :
    ∃ U : Bool → Set (S (S P)), (∀ s, ∃ i, s ∈ U i) ∧
      ∀ i, IsLowerSet (U i) ∧ Categorical (U i) ∧
        U i ∩ flagRegion d.old = flagRegion (E i) := by
  classical
  let G := E false ∪ d.interface
  have interfaceOld : d.interface ⊆ d.old := by
    intro x hx
    let b := d.interfaceIso.symm ⟨x, hx⟩
    have hb : (d.interfaceIso b).val = x :=
      congrArg Subtype.val (d.interfaceIso.apply_symm_apply ⟨x, hx⟩)
    rw [← hb, d.interface_eq b.val b.property]
    exact d.retractLand _
  have hG : G ⊆ d.old := by
    rintro x (hx | hx)
    · exact hE false hx
    · exact interfaceOld hx
  let apexFace : Face d.cone := ⟨{d.apex}, apexMem⟩
  let t : P := (d.faceIso apexFace).val
  have tOutside : t ∉ d.retained := fun ht =>
    (d.base_iff apexFace).mp ht (Finset.mem_singleton_self _)
  have tMin : IsMin t := by
    intro x hx
    let xC : d.coneRegion := ⟨x, d.coneLower hx (d.faceIso apexFace).property⟩
    let b := d.faceIso.symm xC
    have hb : (d.faceIso b).val = x := congrArg Subtype.val (d.faceIso.apply_symm_apply xC)
    have hba : b ≤ apexFace := d.faceIso.le_iff_le.mp (show
      (d.faceIso b).val ≤ t by simpa only [hb] using hx)
    obtain ⟨v, hv⟩ := (d.cone.isRelLowerSet_faces b.property).1
    have hvA : v = d.apex := Finset.mem_singleton.mp (hba hv)
    have hab : apexFace ≤ b := Finset.singleton_subset_iff.mpr (hvA ▸ hv)
    exact (show t ≤ (d.faceIso b).val from d.faceIso.monotone hab).trans hb.le
  let D : Set (Face d.cone) := {s | d.apex ∈ s.val ∧ (s.val.erase d.apex).Nonempty}
  let W : Bool → Set P
    | false => d.pointPiece G D
    | true => d.retainedPiece (E true)
  let erase : Finset V →o Finset V :=
    ⟨fun s => s.erase d.apex, fun _ _ h => Finset.erase_subset_erase _ h⟩
  have eraseFace (s : Face d.cone) (hs : s ∈ D) : erase s.val ∈ d.cone :=
    (d.cone.isRelLowerSet_faces s.property).2 (Finset.erase_subset _ _) hs.2
  have eraseTrace (s : Face d.cone) (hs : s ∈ D) : d.trace G (erase s.val) := by
    refine ⟨eraseFace s hs, Finset.notMem_erase _ _, Or.inr ?_⟩
    exact (d.interfaceIso _).property
  have keepBase (b : Face d.cone) (hb : d.trace G b.val)
      (s : Face d.cone) (_ : s ∈ D) (hbs : b ≤ s) : b.val ≤ erase s.val := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨fun h => hb.choose_spec.choose (h ▸ hv), hbs hv⟩
  have tracesIn (i : Bool) : E i ⊆ W i := by
    cases i with
    | false =>
      intro x hx
      have h : x ∈ G := Or.inl hx
      rw [← pointPiece_inter_old d hG (D := D) (fun _ hs => hs.1)] at h
      exact h.1
    | true =>
      intro x hx
      have hxQ := hE true hx
      have hxA := d.oldSubset hxQ
      exact ⟨hxA, (d.retract.property ⟨x, hxA⟩ hxQ).symm ▸ hx⟩
  have pointsCover (x : P) : x ∈ W false ∨ x ∈ W true ∨ x = t := by
    by_cases hx : x ∈ d.retained
    · obtain ⟨i, hi⟩ := oldCover _ (d.retractLand ⟨x, hx⟩)
      cases i with
      | false => exact Or.inl (Or.inl ⟨hx, Or.inl hi⟩)
      | true => exact Or.inr (Or.inl ⟨hx, hi⟩)
    · let xC : d.coneRegion := ⟨x, (d.cover x).resolve_left hx⟩
      let s := d.faceIso.symm xC
      have he : (d.faceIso s).val = x := congrArg Subtype.val (d.faceIso.apply_symm_apply xC)
      have hap : d.apex ∈ s.val := by
        by_contra h
        exact hx (he ▸ (d.base_iff s).mpr h)
      by_cases hn : (s.val.erase d.apex).Nonempty
      · exact Or.inl (Or.inr ⟨s, ⟨hap, hn⟩, he⟩)
      · have hs : s.val = ({d.apex} : Finset V) := by
          calc
            s.val = insert d.apex (s.val.erase d.apex) := (Finset.insert_erase hap).symm
            _ = {d.apex} := by rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.insert_empty]
        have hsTip : s = apexFace := Subtype.ext hs
        exact Or.inr (Or.inr (he.symm.trans (congrArg (fun b => (d.faceIso b).val) hsTip)))
  have avoid (x : P) (hx : x ∈ W true) : ¬ t ≤ x :=
    fun h => tOutside (d.retainedLower h hx.choose)
  have pointCat (i : Bool) : Categorical (W i) := by
    cases i with
    | false =>
      obtain ⟨last, fence, lands⟩ := pointPiece_fence d hG (D := D) (fun _ hs => hs.1)
        erase erase eraseFace eraseTrace (fun _ _ => le_rfl)
        (Or.inl (fun _ _ => Finset.erase_subset _ _)) keepBase
      have path : EqvGen (· ≤ ·) (OrderEmbedding.subtype (W false)).toOrderHom last.val :=
        map_fence (fun f : FixedOrderMaps (W false) G => f.val)
          (fun _ _ h => .rel _ _ h) fence
      exact categorical_of_endpoint path lands firstCat
    | true => exact retainedPiece_categorical d secondCat
  exact DetachedApex.exact_two_cover connected E W t tMin hE tracesIn
    lower oldCover pointsCover avoid pointCat

end Attachment

end D5.S3.Topology.StableCategory.TrimmedAnchorMixedCone

namespace D5.S3.Topology.StableCategory.InheritedDepthConeAttachment.ConeDecomposition

open ConnectedCategoryGraft (Categorical)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open PartialOrder (NonemptyFiniteChains)
open Relation (EqvGen)
open RelativeCoverNecessity (singletonChain)
open TrimmedAnchorMixedCone (flagRegion)
open TrimmedAnchorMixedCone.DetachedApex (chains_connected)

open private finiteAtDepth finiteChains from
  D5.S3.Topology.StableCategory.InheritedDepthConeAttachment

local notation "S" => NonemptyFiniteChains

variable {X : Type} [PartialOrder X]

private theorem connected_at_depth (connected : ∀ x y : X, EqvGen (· ≤ ·) x y) (n : ℕ) :
    let P := finiteSpaceSubdivision X n
    letI : PartialOrder P.1 := P.2
    ∀ x y : P.1, EqvGen (· ≤ ·) x y := by
  induction n with
  | zero => exact connected
  | succ n ih =>
    let P := finiteSpaceSubdivision X n
    let : PartialOrder P.1 := P.2
    change ∀ x y : S P.1, EqvGen (· ≤ ·) x y
    exact chains_connected ih

/-- At positive depth the ordinary cone chart carries both prescribed old
traces through two further subdivisions under the categorical union hypothesis. -/
theorem detached_apex_exact_two_cover_of_adjoined_maximum [Finite X] {Q₀ : Set X}
    (t : X) (hQ : IsLowerSet Q₀) (ht : t ∉ Q₀) (hcover : ∀ x : X, x ∈ Q₀ ∨ x = t)
    (connected : ∀ x y : X, EqvGen (· ≤ ·) x y) (n : ℕ) :
    let P := finiteSpaceSubdivision X n
    letI : PartialOrder P.1 := P.2
    ∀ [DecidableEq P.1],
    let a := ((ofAdjoinedMaximum t hQ ht hcover).iterate n).attachment
    ∀ (E : Bool → Set (S P.1)),
      (∀ i, E i ⊆ a.old) → (∀ i, IsLowerSet (E i)) →
      (∀ x ∈ a.old, ∃ i, x ∈ E i) →
      Categorical (E false ∪ a.interface) → Categorical (E true) →
      ∃ U : Bool → Set (S (S (S P.1))), (∀ s, ∃ i, s ∈ U i) ∧
        ∀ i, IsLowerSet (U i) ∧ Categorical (U i) ∧
          U i ∩ flagRegion a.old = flagRegion (E i) := by
  dsimp only
  intro dec E hE lower cover firstCat secondCat
  let P := finiteSpaceSubdivision X n
  let : PartialOrder P.1 := P.2
  let : Finite P.1 := finiteAtDepth n
  let : Finite (S P.1) := finiteChains
  let d := (ofAdjoinedMaximum t hQ ht hcover).iterate n
  have apexMem : ({d.attachment.apex} : Finset P.1) ∈ d.attachment.cone :=
    ⟨⟨singletonChain d.apex, d.apex_mem⟩, rfl⟩
  exact d.attachment.detached_apex_exact_two_cover apexMem
    (chains_connected (connected_at_depth connected n)) E hE lower cover firstCat secondCat

end D5.S3.Topology.StableCategory.InheritedDepthConeAttachment.ConeDecomposition
