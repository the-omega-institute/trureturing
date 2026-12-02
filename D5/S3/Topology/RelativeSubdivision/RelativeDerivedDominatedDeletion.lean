/- GID: D5/S3/Topology/RelativeSubdivision/RelativeDerivedDominatedDeletion
   generality: G
   mirror-B: D5/B/S3/Topology/RelativeSubdivision/RelativeDerivedDominatedDeletion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relative subdivision lifts dominated deletions and tracks old carriers. -/

import D5.S3.Topology.RelativeDerivedContiguity
import D5.S3.Topology.StableCategory.SupportedVertexFold
import Mathlib.Data.Finset.Max

/-! A source fold outside the base lifts to dominated deletions in the ambient
relative derived complex. The middle pass can fold a label onto an old vertex
even for a nonfull base. -/

set_option autoImplicit false

namespace D5.S3.Topology.RelativeSubdivision.RelativeDerivedDominatedDeletion

open RelativeDerivedContiguity (OutsideFace mixedSimplex relativeDerived)
open StableCategory.SupportedVertexFold (Delete)
open Relation (ReflTransGen)

variable {V : Type*} [DecidableEq V]
variable {L A : PreAbstractSimplicialComplex V}

/-- The actual old vertices of the retained complex. -/
noncomputable def retainedVertices [Finite V]
    (A : PreAbstractSimplicialComplex V) : Finset V := by
  classical
  letI := Fintype.ofFinite V
  exact Finset.univ.filter fun v => ({v} : Finset V) ∈ A

@[simp] theorem mem_retainedVertices [Finite V] {v : V} :
    v ∈ retainedVertices A ↔ ({v} : Finset V) ∈ A := by
  classical
  simp [retainedVertices]

private noncomputable def carrierLabels [Finite V] (L A : PreAbstractSimplicialComplex V)
    (S : Finset V) : Finset (OutsideFace L A) := by
  classical
  letI := Fintype.ofFinite (OutsideFace L A)
  exact Finset.univ.filter fun p : OutsideFace L A => p.val ⊆ S

@[simp] private theorem mem_carrierLabels [Finite V] {S : Finset V} {p : OutsideFace L A} :
    p ∈ carrierLabels L A S ↔ p.val ⊆ S := by
  classical
  simp [carrierLabels]

/-- The support consisting of every actual old vertex and the exterior labels
whose carriers lie in the source support. -/
noncomputable def carrierSupport [Finite V] (L A : PreAbstractSimplicialComplex V)
    (S : Finset V) : Finset (V ⊕ OutsideFace L A) :=
  (retainedVertices A).disjSum (carrierLabels L A S)

@[simp] theorem inl_mem_carrierSupport [Finite V] {S : Finset V} {v : V} :
    Sum.inl v ∈ carrierSupport L A S ↔ ({v} : Finset V) ∈ A := by
  simp [carrierSupport]

@[simp] theorem inr_mem_carrierSupport [Finite V] {S : Finset V} {p : OutsideFace L A} :
    Sum.inr p ∈ carrierSupport L A S ↔ p.val ⊆ S := by
  simp [carrierSupport]

private noncomputable def keepLabels (E : Finset (OutsideFace L A))
    (drop : OutsideFace L A → Prop) : Finset (OutsideFace L A) := by
  classical
  exact E.filter fun p => ¬ drop p

@[simp] private theorem mem_keepLabels {E : Finset (OutsideFace L A)}
    {drop : OutsideFace L A → Prop} {p : OutsideFace L A} :
    p ∈ keepLabels E drop ↔ p ∈ E ∧ ¬ drop p := by
  classical
  simp [keepLabels]

/-- Exclude selected exterior labels from a support while preserving its
entire left summand. -/
noncomputable def excludeExterior (U : Finset (V ⊕ OutsideFace L A))
    (drop : OutsideFace L A → Prop) : Finset (V ⊕ OutsideFace L A) :=
  U.toLeft.disjSum (keepLabels U.toRight drop)

@[simp] theorem toLeft_excludeExterior (U : Finset (V ⊕ OutsideFace L A))
    (drop : OutsideFace L A → Prop) : (excludeExterior U drop).toLeft = U.toLeft := by
  simp [excludeExterior]

@[simp] theorem inr_mem_excludeExterior {U : Finset (V ⊕ OutsideFace L A)}
    {drop : OutsideFace L A → Prop} {p : OutsideFace L A} :
    Sum.inr p ∈ excludeExterior U drop ↔ Sum.inr p ∈ U ∧ ¬ drop p := by
  simp [excludeExterior]

/-- Removing an original vertex from the source support excludes precisely
the exterior labels with carriers containing it. -/
theorem excludeExterior_carrierSupport [Finite V] (S : Finset V) (x : V) :
    excludeExterior (carrierSupport L A S) (fun p => x ∈ p.val) =
      carrierSupport L A (S.erase x) := by
  ext (v | p)
  · simp [excludeExterior]
  · simp [Finset.subset_erase]

private theorem disjSum_erase_label (R : Finset V) (E : Finset (OutsideFace L A))
    (p : OutsideFace L A) :
    R.disjSum (E.erase p) = (R.disjSum E).erase (Sum.inr p) := by
  ext (v | q)
  · simp
  · simp

/-- Repeatedly choose a label of minimum rank among the remaining labels to
delete. All labels that pass the filter stay available throughout the pass. -/
private theorem delete_by_rank_rel {β : Type*} [LinearOrder β]
    (rel : Finset (V ⊕ OutsideFace L A) → Finset (V ⊕ OutsideFace L A) → Prop)
    (R : Finset V) (start : Finset (OutsideFace L A))
    (drop : OutsideFace L A → Prop) (rank : OutsideFace L A → β)
    (step : ∀ E ⊆ start, keepLabels start drop ⊆ E →
      ∀ p ∈ E, drop p → (∀ q ∈ E, drop q → rank p ≤ rank q) →
        rel (R.disjSum E) (R.disjSum (E.erase p))) :
    ReflTransGen (rel) (R.disjSum start)
      (R.disjSum (keepLabels start drop)) := by
  classical
  have go (E : Finset (OutsideFace L A)) :
      E ⊆ start → keepLabels start drop ⊆ E →
        ReflTransGen (rel) (R.disjSum E)
          (R.disjSum (keepLabels start drop)) := by
    refine Finset.strongInductionOn E ?_
    intro E ih hsub hkeep
    by_cases hex : (E.filter drop).Nonempty
    · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (E.filter drop) rank hex
      obtain ⟨hpE, hdrop⟩ := Finset.mem_filter.mp hp
      refine ReflTransGen.head (step E hsub hkeep p hpE hdrop
        (fun q hq hqdrop => hmin q (Finset.mem_filter.mpr ⟨hq, hqdrop⟩))) ?_
      refine ih (E.erase p) (Finset.erase_ssubset hpE)
        ((Finset.erase_subset _ _).trans hsub) ?_
      intro q hq
      have hqkeep := (mem_keepLabels.mp hq).2
      exact Finset.mem_erase.mpr ⟨fun e => hqkeep (e.symm ▸ hdrop), hkeep hq⟩
    · have heq : E = keepLabels start drop := by
        apply Finset.Subset.antisymm _ hkeep
        intro p hp
        apply mem_keepLabels.mpr
        exact ⟨hsub hp, fun hd => hex ⟨p, Finset.mem_filter.mpr ⟨hp, hd⟩⟩⟩
      rw [heq] <;> exact .refl
  exact go start (Finset.Subset.refl _) (fun _ h => (mem_keepLabels.mp h).1)

private theorem delete_by_rank {β : Type*} [LinearOrder β]
    (R : Finset V) (start : Finset (OutsideFace L A))
    (drop : OutsideFace L A → Prop) (rank : OutsideFace L A → β)
    (step : ∀ E ⊆ start, keepLabels start drop ⊆ E →
      ∀ p ∈ E, drop p → (∀ q ∈ E, drop q → rank p ≤ rank q) →
        Delete (relativeDerived L A) (R.disjSum E) (R.disjSum (E.erase p))) :
    ReflTransGen (Delete (relativeDerived L A)) (R.disjSum start)
      (R.disjSum (keepLabels start drop)) :=
  delete_by_rank_rel (Delete (relativeDerived L A)) R start drop rank step

private theorem old_part_avoids {F : Finset (V ⊕ OutsideFace L A)} {x : V}
    (hx : ({x} : Finset V) ∉ A) (hF : F ∈ relativeDerived L A) : x ∉ F.toLeft := by
  intro hxF
  exact hx ((A.isRelLowerSet_faces (hF.2.1 ⟨x, hxF⟩)).2
    (Finset.singleton_subset_iff.mpr hxF) (Finset.singleton_nonempty x))

private theorem carrier_card_lt {p q : OutsideFace L A} (h : p ≤ q) (hne : p ≠ q) :
    p.val.card < q.val.card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, fun e => hne (Subtype.ext e)⟩)

private theorem insert_label_face {F : Finset (V ⊕ OutsideFace L A)}
    {q : OutsideFace L A} (hF : F ∈ relativeDerived L A) (hold : F.toLeft ⊆ q.val)
    (hflag : ∀ r ∈ F.toRight, q ≤ r ∨ r ≤ q) :
    insert (Sum.inr q) F ∈ relativeDerived L A := by
  change (insert (Sum.inr q) F).Nonempty ∧
    mixedSimplex A Subtype.val (insert (Sum.inr q) F).toLeft
      ((insert (Sum.inr q) F).toRight : Set (OutsideFace L A))
  rw [Finset.toLeft_insert_inr, Finset.toRight_insert_inr, Finset.coe_insert]
  refine ⟨⟨Sum.inr q, Finset.mem_insert_self _ _⟩, hF.2.1,
    hF.2.2.1.insert (fun r hr _ => hflag r hr), ?_⟩
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl | hr
  · exact hold
  · exact hF.2.2.2 r hr

private theorem insert_old_face {F : Finset (V ⊕ OutsideFace L A)} {y : V}
    (hF : F ∈ relativeDerived L A) (hold : insert y F.toLeft ∈ A)
    (hy : ∀ r ∈ F.toRight, y ∈ r.val) :
    insert (Sum.inl y) F ∈ relativeDerived L A := by
  change (insert (Sum.inl y) F).Nonempty ∧
    mixedSimplex A Subtype.val (insert (Sum.inl y) F).toLeft
      ((insert (Sum.inl y) F).toRight : Set (OutsideFace L A))
  rw [Finset.toLeft_insert_inl, Finset.toRight_insert_inl]
  exact ⟨⟨Sum.inl y, Finset.mem_insert_self _ _⟩, fun _ => hold, hF.2.2.1,
    fun r hr => Finset.insert_subset (hy r hr) (hF.2.2.2 r hr)⟩

/-- A dominated deletion with a prescribed weak decrease of the vertex weight. -/
def CarrierDelete {X : Type*} [DecidableEq X] (K : PreAbstractSimplicialComplex X)
    (weight : X → Finset V) (S T : Finset X) : Prop :=
  ∃ x y : X, x ∈ S ∧ y ∈ S ∧ y ≠ x ∧ T = S.erase x ∧
    weight y ⊆ weight x ∧
    ∀ F ∈ K, F ⊆ S → x ∈ F → insert y F ∈ K

/-- The old vertex map of one dominated deletion. -/
def oldFold (x y : V) (v : V) : V := if v = x then y else v

private theorem oldFold_self (x y : V) : oldFold x y x = y := by simp [oldFold]

private theorem oldFold_ne {x y : V} (hyx : y ≠ x) : oldFold x y y = y := by
  simp [oldFold, hyx]

/-- Weights that track the intended old carrier image through a lifted fold. -/
def foldWeight (x y : V) : V ⊕ OutsideFace L A → Finset V :=
  Sum.elim (fun v => {v}) (fun p => p.val.image (oldFold x y))

/-- A dominated deletion on the active source support lifts to three passes
of dominated deletions in the ambient relative derived complex. The first pass
adjoins the dominator to a carrier. The second folds onto an old vertex exactly
when the erased carrier belongs to the retained complex. The third folds onto
the exterior label of the erased carrier. -/
theorem relativeDerived_carrier_deletions [Finite V] {S : Finset V} {x y : V}
    (hxA : ({x} : Finset V) ∉ A) (hyS : y ∈ S) (hyx : y ≠ x)
    (enlarge : ∀ p ∈ L, p ⊆ S → x ∈ p → insert y p ∈ L) :
    ReflTransGen (CarrierDelete (relativeDerived L A) (foldWeight x y)) (carrierSupport L A S)
      (carrierSupport L A (S.erase x)) := by
  classical
  let R := retainedVertices A
  let E₀ := carrierLabels L A S
  let drop₁ (p : OutsideFace L A) := x ∈ p.val ∧ y ∉ p.val
  let drop₂ (p : OutsideFace L A) := x ∈ p.val ∧ p.val.erase x ∈ A
  let drop₃ (p : OutsideFace L A) := x ∈ p.val
  let E₁ := keepLabels E₀ drop₁
  let E₂ := keepLabels E₁ drop₂
  let E₃ := keepLabels E₂ drop₃
  have h₁ : ReflTransGen (CarrierDelete (relativeDerived L A) (foldWeight x y)) (R.disjSum E₀) (R.disjSum E₁) := by
    apply delete_by_rank_rel (β := ℕᵒᵈ) (CarrierDelete _ (foldWeight x y)) R E₀ drop₁ (fun p => OrderDual.toDual p.val.card)
    intro E hE hkeep p hp hpdrop hmax
    have hpS : p.val ⊆ S := mem_carrierLabels.mp (hE hp)
    have hxlarge : x ∈ insert y p.val := Finset.mem_insert_of_mem hpdrop.1
    let q : OutsideFace L A := ⟨insert y p.val, enlarge _ p.property.1 hpS hpdrop.1,
      fun h => hxA ((A.isRelLowerSet_faces h).2
        (Finset.singleton_subset_iff.mpr hxlarge) (Finset.singleton_nonempty x))⟩
    have hyq : y ∈ q.val := Finset.mem_insert_self _ _
    have hq : q ∈ E := hkeep (mem_keepLabels.mpr
      ⟨mem_carrierLabels.mpr (Finset.insert_subset hyS hpS), fun hd => hd.2 hyq⟩)
    have hqp : q ≠ p := by
      intro h
      exact hpdrop.2 (by simpa only [h] using hyq)
    refine ⟨Sum.inr p, Sum.inr q, Finset.inr_mem_disjSum.mpr hp,
      Finset.inr_mem_disjSum.mpr hq, fun h => hqp (Sum.inr.inj h),
      disjSum_erase_label R E p, ?_, ?_⟩
    · change (insert y p.val).image (oldFold x y) ⊆ p.val.image (oldFold x y)
      rw [Finset.image_insert, oldFold_ne hyx]
      have h := Finset.mem_image_of_mem (oldFold x y) hpdrop.1
      rw [oldFold_self] at h
      exact Finset.insert_subset h Finset.Subset.rfl
    · intro F hF hFE hpF
      have hpflag : p ∈ F.toRight := Finset.mem_toRight.mpr hpF
      apply insert_label_face hF ((hF.2.2.2 p hpflag).trans (Finset.subset_insert _ _))
      intro r hr
      by_cases hrp : r = p
      · subst r
        exact Or.inr (Finset.subset_insert _ _)
      rcases hF.2.2.1 hpflag hr (Ne.symm hrp) with hpr | hrp'
      · have hrE := (Finset.subset_disjSum.mp hFE).2 hr
        have hyr : y ∈ r.val := by
          by_contra hn
          have hrank : r.val.card ≤ p.val.card := hmax r hrE ⟨hpr hpdrop.1, hn⟩
          exact (not_le_of_gt (carrier_card_lt hpr (Ne.symm hrp))) hrank
        exact Or.inl (Finset.insert_subset hyr hpr)
      · exact Or.inr (hrp'.trans (show p ≤ q from Finset.subset_insert _ _))
  have y_of_first {p : OutsideFace L A} (hp : p ∈ E₁) (hxp : x ∈ p.val) :
      y ∈ p.val := by
    by_contra hn
    exact (mem_keepLabels.mp hp).2 ⟨hxp, hn⟩
  have h₂ : ReflTransGen (CarrierDelete (relativeDerived L A) (foldWeight x y)) (R.disjSum E₁) (R.disjSum E₂) := by
    apply delete_by_rank_rel (CarrierDelete _ (foldWeight x y)) R E₁ drop₂ (fun p => p.val.card)
    intro E hE _ p hp hpdrop hmin
    have hyp : y ∈ p.val := y_of_first (hE hp) hpdrop.1
    have hyerase : y ∈ p.val.erase x := Finset.mem_erase.mpr ⟨hyx, hyp⟩
    have hyA : ({y} : Finset V) ∈ A := (A.isRelLowerSet_faces hpdrop.2).2
      (Finset.singleton_subset_iff.mpr hyerase) (Finset.singleton_nonempty y)
    refine ⟨Sum.inr p, Sum.inl y, Finset.inr_mem_disjSum.mpr hp,
      Finset.inl_mem_disjSum.mpr (mem_retainedVertices.mpr hyA), by simp,
      disjSum_erase_label R E p, ?_, ?_⟩
    · change ({y} : Finset V) ⊆ p.val.image (oldFold x y)
      have h := Finset.mem_image_of_mem (oldFold x y) hyp
      rw [oldFold_ne hyx] at h
      exact Finset.singleton_subset_iff.mpr h
    · intro F hF hFE hpF
      have hpflag : p ∈ F.toRight := Finset.mem_toRight.mpr hpF
      have hold : F.toLeft ⊆ p.val.erase x :=
        Finset.subset_erase.mpr ⟨hF.2.2.2 p hpflag, old_part_avoids hxA hF⟩
      apply insert_old_face hF ((A.isRelLowerSet_faces hpdrop.2).2
        (Finset.insert_subset hyerase hold) ⟨y, Finset.mem_insert_self _ _⟩)
      intro r hr
      by_cases hrp : r = p
      · subst r
        exact hyp
      rcases hF.2.2.1 hpflag hr (Ne.symm hrp) with hpr | hrp'
      · exact hpr hyp
      · have hrE := (Finset.subset_disjSum.mp hFE).2 hr
        have hxr : x ∈ r.val := by
          by_contra hn
          exact r.property.2 ((A.isRelLowerSet_faces hpdrop.2).2
            (Finset.subset_erase.mpr ⟨hrp', hn⟩) (L.isRelLowerSet_faces r.property.1).1)
        have hyr := y_of_first (hE hrE) hxr
        have hrA : r.val.erase x ∈ A := (A.isRelLowerSet_faces hpdrop.2).2
          (Finset.erase_subset_erase x hrp') ⟨y, Finset.mem_erase.mpr ⟨hyx, hyr⟩⟩
        exact ((not_le_of_gt (carrier_card_lt hrp' hrp)) (hmin r hrE ⟨hxr, hrA⟩)).elim
  have h₃ : ReflTransGen (CarrierDelete (relativeDerived L A) (foldWeight x y)) (R.disjSum E₂) (R.disjSum E₃) := by
    apply delete_by_rank_rel (CarrierDelete _ (foldWeight x y)) R E₂ drop₃ (fun p => p.val.card)
    intro E hE hkeep p hp hxp hmin
    obtain ⟨hp₁, hp₂⟩ := mem_keepLabels.mp (hE hp)
    have hpS : p.val ⊆ S := mem_carrierLabels.mp (mem_keepLabels.mp hp₁).1
    have hyp : y ∈ p.val := y_of_first hp₁ hxp
    let q : OutsideFace L A := ⟨p.val.erase x,
      (L.isRelLowerSet_faces p.property.1).2 (Finset.erase_subset _ _)
        ⟨y, Finset.mem_erase.mpr ⟨hyx, hyp⟩⟩,
      fun h => hp₂ ⟨hxp, h⟩⟩
    have hxq : x ∉ q.val := Finset.notMem_erase _ _
    have hq₀ : q ∈ E₀ := mem_carrierLabels.mpr ((Finset.erase_subset _ _).trans hpS)
    have hq₁ : q ∈ E₁ := mem_keepLabels.mpr ⟨hq₀, fun h => hxq h.1⟩
    have hq₂ : q ∈ E₂ := mem_keepLabels.mpr ⟨hq₁, fun h => hxq h.1⟩
    have hq : q ∈ E := hkeep (mem_keepLabels.mpr ⟨hq₂, hxq⟩)
    have hqp : q ≠ p := by
      intro h
      exact hxq (by simpa only [h] using hxp)
    have hqp' : q ≤ p := Finset.erase_subset _ _
    refine ⟨Sum.inr p, Sum.inr q, Finset.inr_mem_disjSum.mpr hp,
      Finset.inr_mem_disjSum.mpr hq, fun h => hqp (Sum.inr.inj h),
      disjSum_erase_label R E p, ?_, ?_⟩
    · change (p.val.erase x).image (oldFold x y) ⊆ p.val.image (oldFold x y)
      exact Finset.image_subset_image (Finset.erase_subset _ _)
    · intro F hF hFE hpF
      have hpflag : p ∈ F.toRight := Finset.mem_toRight.mpr hpF
      apply insert_label_face hF
        (Finset.subset_erase.mpr ⟨hF.2.2.2 p hpflag, old_part_avoids hxA hF⟩)
      intro r hr
      by_cases hrp : r = p
      · subst r
        exact Or.inl hqp'
      rcases hF.2.2.1 hpflag hr (Ne.symm hrp) with hpr | hrp'
      · exact Or.inl (hqp'.trans hpr)
      · have hrE := (Finset.subset_disjSum.mp hFE).2 hr
        have hxr : x ∉ r.val := fun hx =>
          (not_le_of_gt (carrier_card_lt hrp' hrp)) (hmin r hrE hx)
        exact Or.inr (Finset.subset_erase.mpr ⟨hrp', hxr⟩)
  have hend : E₃ = carrierLabels L A (S.erase x) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp₂, hxp⟩ := mem_keepLabels.mp hp
      exact mem_carrierLabels.mpr (Finset.subset_erase.mpr
        ⟨mem_carrierLabels.mp (mem_keepLabels.mp (mem_keepLabels.mp hp₂).1).1, hxp⟩)
    · intro hp
      obtain ⟨hpS, hxp⟩ := Finset.subset_erase.mp (mem_carrierLabels.mp hp)
      have hp₀ : p ∈ E₀ := mem_carrierLabels.mpr hpS
      have hp₁ : p ∈ E₁ := mem_keepLabels.mpr ⟨hp₀, fun h => hxp h.1⟩
      have hp₂ : p ∈ E₂ := mem_keepLabels.mpr ⟨hp₁, fun h => hxp h.1⟩
      exact mem_keepLabels.mpr ⟨hp₂, hxp⟩
  have path := h₁.trans (h₂.trans h₃)
  rw [hend] at path
  exact path

/-- A dominated deletion lifts through relative derived subdivision. -/
theorem relativeDerived_deletions [Finite V] {S : Finset V} {x y : V}
    (hxA : ({x} : Finset V) ∉ A) (hyS : y ∈ S) (hyx : y ≠ x)
    (enlarge : ∀ p ∈ L, p ⊆ S → x ∈ p → insert y p ∈ L) :
    ReflTransGen (Delete (relativeDerived L A)) (carrierSupport L A S)
      (carrierSupport L A (S.erase x)) := by
  have sub : CarrierDelete (relativeDerived L A) (foldWeight x y) ≤ Delete (relativeDerived L A) := by
    rintro _ _ ⟨u, v, hu, hv, hne, hT, _, hdom⟩
    exact ⟨u, v, hu, hv, hne, hT, hdom⟩
  exact ReflTransGen.mono sub _ _ (relativeDerived_carrier_deletions hxA hyS hyx enlarge)

/-- The lift takes a supported source deletion whenever the target support
contains the vertices of the retained complex. -/
theorem relativeDerived_deletions_of_delete [Finite V] {S T : Finset V}
    (h : Delete L S T) (hbase : retainedVertices A ⊆ T) :
    ReflTransGen (Delete (relativeDerived L A)) (carrierSupport L A S)
      (carrierSupport L A T) := by
  obtain ⟨x, y, _, hyS, hyx, rfl, enlarge⟩ := h
  have hxA : ({x} : Finset V) ∉ A :=
    fun hA => Finset.notMem_erase x S (hbase (mem_retainedVertices.mpr hA))
  exact relativeDerived_deletions hxA hyS hyx enlarge

/-- Weighted dominated deletions give a vertex contiguity whose endpoint
stays in the final support and decreases the weight of each original vertex. -/
theorem carrierFold_endpoint {X : Type*} [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {weight : X → Finset V} {S T : Finset X}
    (h : ReflTransGen (CarrierDelete K weight) S T) :
    ∃ f : X → X,
      ReflTransGen (fun a b : X → X =>
        ∀ F ∈ K, F ⊆ S → F.image a ∪ F.image b ∈ K) id f ∧
      (∀ x ∈ S, f x ∈ T ∧ weight (f x) ⊆ weight x) ∧
      ∀ F ∈ K, F ⊆ S → F.image f ∈ K := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨id, .refl, fun _ h => ⟨h, Finset.Subset.rfl⟩, fun _ h _ => by
      rw [Finset.image_id]
      exact h⟩
  | @head S Snext step tail ih =>
    obtain ⟨x, y, hx, hy, hyx, rfl, hw, hdom⟩ := step
    let replace (v : X) := if v = x then y else v
    have land (v : X) (hv : v ∈ S) :
        replace v ∈ S.erase x ∧ weight (replace v) ⊆ weight v := by
      by_cases h : v = x
      · subst v
        simpa only [replace, ite_eq_left rfl] using
          (show y ∈ S.erase x ∧ weight y ⊆ weight x from ⟨Finset.mem_erase.mpr ⟨hyx, hy⟩, hw⟩)
      · exact ⟨by simpa [replace, h] using Finset.mem_erase.mpr ⟨h, hv⟩, by simp [replace, h]⟩
    have first (F : Finset X) (hF : F ∈ K) (hS : F ⊆ S) :
        F.image id ∪ F.image replace ∈ K := by
      rw [Finset.image_id]
      by_cases hxF : x ∈ F
      · apply (K.isRelLowerSet_faces (hdom F hF hS hxF)).2
        · apply Finset.union_subset (Finset.subset_insert _ _)
          intro v hv
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
          by_cases he : w = x
          · simpa only [replace, ite_eq_left he] using Finset.mem_insert_self y F
          · simpa only [replace, ite_eq_right he] using Finset.mem_insert_of_mem hw
        · exact (K.isRelLowerSet_faces hF).1.mono Finset.subset_union_left
      · have fixed : F.image replace = F := by
          calc
            F.image replace = F.image id := by
              apply Finset.image_congr
              intro v hv
              simp [replace, show v ≠ x from fun he => hxF (he ▸ hv)]
            _ = F := Finset.image_id
        rw [fixed, Finset.union_self]
        exact hF
    have faces (F : Finset X) (hF : F ∈ K) (hS : F ⊆ S) :
        F.image replace ∈ K ∧ F.image replace ⊆ S.erase x := by
      refine ⟨(K.isRelLowerSet_faces (first F hF hS)).2 Finset.subset_union_right
          ((K.isRelLowerSet_faces hF).1.image _), ?_⟩
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact (land w (hS hw)).1
    obtain ⟨f, path, endpoint, last⟩ := ih
    have lifted : ReflTransGen (fun a b : X → X =>
        ∀ F ∈ K, F ⊆ S → F.image a ∪ F.image b ∈ K) replace (f ∘ replace) := by
      have eq : id ∘ replace = replace := rfl
      rw [← eq]
      refine ReflTransGen.lift (fun g => g ∘ replace) (fun a b step F hF hS => ?_) _ _ path
      rw [← Finset.image_image, ← Finset.image_image]
      exact step _ (faces F hF hS).1 (faces F hF hS).2
    refine ⟨f ∘ replace, (ReflTransGen.single first).trans lifted, ?_, ?_⟩
    · intro v hv
      have step := land v hv
      have result := endpoint (replace v) step.1
      exact ⟨result.1, result.2.trans step.2⟩
    · intro F hF hS
      rw [← Finset.image_image]
      exact last _ (faces F hF hS).1 (faces F hF hS).2

/-- The actual old singleton or the exterior carrier, before a fold. -/
def oldCarrier : V ⊕ OutsideFace L A → Finset V := Sum.elim (fun v => {v}) Subtype.val

private theorem originalFold_face {S : Finset V} {x y : V}
    (hyS : y ∈ S) (hyx : y ≠ x)
    (enlarge : ∀ p ∈ L, p ⊆ S → x ∈ p → insert y p ∈ L)
    {s : Finset V} (hs : s ∈ L) (hS : s ⊆ S) :
    s.image (oldFold x y) ∈ L ∧ s.image (oldFold x y) ⊆ S.erase x := by
  have land : s.image (oldFold x y) ⊆ S.erase x := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    by_cases he : w = x
    · simpa only [oldFold, ite_eq_left he] using Finset.mem_erase.mpr ⟨hyx, hyS⟩
    · simpa only [oldFold, ite_eq_right he] using Finset.mem_erase.mpr ⟨he, hS hw⟩
  refine ⟨?_, land⟩
  by_cases hx : x ∈ s
  · refine (L.isRelLowerSet_faces (enlarge s hs hS hx)).2 ?_
      ((L.isRelLowerSet_faces hs).1.image _)
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    by_cases he : w = x
    · simpa only [oldFold, ite_eq_left he] using Finset.mem_insert_self y s
    · simpa only [oldFold, ite_eq_right he] using Finset.mem_insert_of_mem hw
  · have fixed : s.image (oldFold x y) = s.image id := by
      apply Finset.image_congr
      intro v hv
      simp [oldFold, show v ≠ x from fun he => hx (he ▸ hv)]
    rw [fixed, Finset.image_id]
    exact hs

private theorem foldWeight_eq [Finite V] {x y : V}
    (hx : ({x} : Finset V) ∉ A) {T : Finset V}
    {v : V ⊕ OutsideFace L A} (hv : v ∈ carrierSupport L A T) :
    foldWeight x y v = (oldCarrier v).image (oldFold x y) := by
  cases v with
  | inl z =>
    change ({z} : Finset V) = ({z} : Finset V).image (oldFold x y)
    have hne : z ≠ x := fun he => hx (he ▸ inl_mem_carrierSupport.mp hv)
    rw [Finset.image_singleton, oldFold, ite_eq_right hne]
  | inr p => rfl

/-- The lifted sequence can be chosen to select inside the final old
carrier image. Each row is taken in the original relative complex. -/
theorem relativeDerived_carrier_endpoint [Finite V] {S T : Finset V}
    (path : ReflTransGen (Delete L) S T) (base : retainedVertices A ⊆ T) :
    ∃ (r : V → V) (g : (V ⊕ OutsideFace L A) → V ⊕ OutsideFace L A),
      (∀ p ∈ L, p ⊆ S → p.image r ∈ L ∧ p.image r ⊆ T) ∧
      ReflTransGen (fun u v : (V ⊕ OutsideFace L A) → V ⊕ OutsideFace L A =>
        ∀ F ∈ relativeDerived L A, F ⊆ carrierSupport L A S →
          F.image u ∪ F.image v ∈ relativeDerived L A) id g ∧
      ∀ v ∈ carrierSupport L A S, g v ∈ carrierSupport L A T ∧
        oldCarrier (g v) ⊆ (oldCarrier v).image r := by
  induction path using ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨id, id, ?_, .refl, ?_⟩
    · intro p hp hS
      rw [Finset.image_id]
      exact ⟨hp, hS⟩
    · intro v hv
      rw [Finset.image_id]
      exact ⟨hv, Finset.Subset.rfl⟩
  | @head S Snext step rest ih =>
    obtain ⟨x, y, _, hy, hyx, rfl, hdom⟩ := step
    have sub : T ⊆ S.erase x := by
      clear ih base
      induction rest with
      | refl => exact Finset.Subset.rfl
      | tail _ next last =>
        obtain ⟨z, _, _, _, _, rfl, _⟩ := next
        exact (Finset.erase_subset _ _).trans last
    have hxA : ({x} : Finset V) ∉ A := by
      intro hx
      have h := sub (base (mem_retainedVertices.mpr hx))
      exact Finset.notMem_erase _ _ h
    obtain ⟨f, start, endpoint, maps⟩ :=
      carrierFold_endpoint (relativeDerived_carrier_deletions hxA hy hyx hdom)
    obtain ⟨r, g, rfaces, tail, final⟩ := ih
    have images (F : Finset (V ⊕ OutsideFace L A)) (hS : F ⊆ carrierSupport L A S) :
        F.image f ⊆ carrierSupport L A (S.erase x) := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact (endpoint w (hS hw)).1
    have lifted : ReflTransGen (fun u v : (V ⊕ OutsideFace L A) → V ⊕ OutsideFace L A =>
        ∀ F ∈ relativeDerived L A, F ⊆ carrierSupport L A S →
          F.image u ∪ F.image v ∈ relativeDerived L A) f (g ∘ f) := by
      have eq : id ∘ f = f := rfl
      rw [← eq]
      refine ReflTransGen.lift (fun h => h ∘ f) (fun _ _ step F hF hS => ?_) _ _ tail
      rw [← Finset.image_image, ← Finset.image_image]
      exact step _ (maps F hF hS) (images F hS)
    refine ⟨r ∘ oldFold x y, g ∘ f, ?_, start.trans lifted, ?_⟩
    · intro p hp hS
      rw [← Finset.image_image]
      have h := originalFold_face hy hyx hdom hp hS
      exact rfaces _ h.1 h.2
    · intro v hv
      have h := endpoint v hv
      have res := final (f v) h.1
      have folds := h.2
      rw [foldWeight_eq hxA h.1, foldWeight_eq hxA hv] at folds
      have outside : x ∉ oldCarrier (f v) := by
        generalize hf : f v = z at h
        cases z with
        | inl z =>
          intro hx
          have he : x = z := Finset.mem_singleton.mp hx
          exact hxA (he.symm ▸ inl_mem_carrierSupport.mp h.1)
        | inr p =>
          intro hx
          exact Finset.notMem_erase _ _ ((inr_mem_carrierSupport.mp h.1) hx)
      have fixed : (oldCarrier (f v)).image (oldFold x y) = oldCarrier (f v) := by
        calc
          _ = (oldCarrier (f v)).image id := by
            apply Finset.image_congr
            intro z hz
            simp [oldFold, show z ≠ x from fun he => outside (he ▸ hz)]
          _ = _ := Finset.image_id
      rw [fixed] at folds
      rw [← Finset.image_image]
      exact ⟨res.1, res.2.trans (Finset.image_subset_image folds)⟩

/-- When the old collapse reaches the retained complex, every exterior label
lands at an actual old vertex in the final image of its original carrier. -/
theorem relativeDerived_final_selector [Finite V] {S T : Finset V}
    (path : ReflTransGen (Delete L) S T) (base : retainedVertices A ⊆ T)
    (retained : ∀ p ∈ L, p ⊆ T → p ∈ A) :
    ∃ (r : V → V) (g : (V ⊕ OutsideFace L A) → V ⊕ OutsideFace L A),
      (∀ p ∈ L, p ⊆ S → p.image r ∈ A) ∧
      ReflTransGen (fun u v : (V ⊕ OutsideFace L A) → V ⊕ OutsideFace L A =>
        ∀ F ∈ relativeDerived L A, F ⊆ carrierSupport L A S →
          F.image u ∪ F.image v ∈ relativeDerived L A) id g ∧
      ∀ (p : OutsideFace L A), p.val ⊆ S →
        ∃ v ∈ p.val.image r, g (.inr p) = .inl v := by
  obtain ⟨r, g, oldFace, chain, endpoint⟩ := relativeDerived_carrier_endpoint path base
  refine ⟨r, g, ?_, chain, ?_⟩
  · intro p hp hs
    exact retained _ (oldFace p hp hs).1 (oldFace p hp hs).2
  · intro p hp
    have h := endpoint (.inr p) (inr_mem_carrierSupport.mpr hp)
    cases he : g (.inr p) with
    | inl v =>
      refine ⟨v, ?_, rfl⟩
      rw [he] at h
      exact h.2 (Finset.mem_singleton_self v)
    | inr q =>
      rw [he] at h
      exact (q.property.2 (retained _ q.property.1 (inr_mem_carrierSupport.mp h.1))).elim

end D5.S3.Topology.RelativeSubdivision.RelativeDerivedDominatedDeletion
