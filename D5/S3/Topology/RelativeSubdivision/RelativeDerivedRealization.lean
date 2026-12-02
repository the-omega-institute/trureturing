/- GID: D5/S3/Topology/RelativeSubdivision/RelativeDerivedRealization
   generality: G
   mirror-B: D5/B/S3/Topology/RelativeSubdivision/RelativeDerivedRealization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relative derived subdivision preserves realization and its retained base. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.FiniteRelativeSimplicialCollapse
import D5.S3.Topology.BarycentricRealization
import D5.S3.Topology.RelativeDerivedContiguity

/-! The ordinary barycentric realization factors through the actual mixed
faces of the relative derived subdivision. -/

namespace D5.S3.Topology.RelativeSubdivision.RelativeDerivedRealization

open D5.S3.Geometry
open FiniteConeCollapse (realization)
open FiniteRelativeSimplicialCollapse (base_le_cone conePoint coneContraction)
open FiniteSimplicialJoin (Space realizationCompactSpace)
open BarycentricGraphDistance (Face)
open BarycentricBaseRigidity (sd)
open BarycentricNeighborhoodIteration (subdivision)
open BarycentricRealization (barycentricCoords barycentricCoords_mem_subcomplex_iff)
open RelativeDerivedContiguity (OutsideFace relativeDerived retainedBase)
open scoped BigOperators ContinuousMap

open private faceBarycenter positiveSupport mem_positiveSupport zero_off_support
  support_nonempty mem_realization_iff_support coordinate_data barycentricCoords_nonneg
  sum_barycentricCoords support_barycentricCoords chain_has_top support_barycentricCoords_of_top
  subdivided_support exists_chain_weights from D5.S3.Topology.BarycentricRealization
open private mem_retainedBase_iff_of_mem from D5.S3.Topology.RelativeDerivedContiguity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {K A : PreAbstractSimplicialComplex V}

local instance faceFintype (K : PreAbstractSimplicialComplex V) : Fintype (Face K) :=
  Fintype.ofFinite _

local instance outsideFintype (K A : PreAbstractSimplicialComplex V) :
    Fintype (OutsideFace K A) := Fintype.ofFinite _

private abbrev Labels (K A : PreAbstractSimplicialComplex V) := V ⊕ OutsideFace K A

private def forgetOutside (c : OutsideFace K A) : Face K :=
  ⟨c.val, c.property.1⟩

private theorem forgetOutside_injective : Function.Injective (forgetOutside (K := K) (A := A)) :=
  fun _ _ h => Subtype.ext (congrArg (fun f : Face K => f.val) h)

private def oldWeights (A : PreAbstractSimplicialComplex V) (w : Face K → ℝ) : Face K → ℝ := by
  classical
  exact fun f => if f.val ∈ A then w f else 0

private def outsideWeights (x : Labels K A → ℝ) : Face K → ℝ := by
  classical
  exact fun f => if h : f.val ∉ A then x (.inr ⟨f.val, f.property, h⟩) else 0

private theorem sum_outsideWeights (x : Labels K A → ℝ) :
    (∑ f, outsideWeights x f) = ∑ c : OutsideFace K A, x (.inr c) := by
  classical
  let s := (Finset.univ : Finset (Face K)).filter fun f => f.val ∉ A
  calc
    (∑ f, outsideWeights x f) = ∑ f ∈ s, outsideWeights x f := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro f hf hnot
      have h : ¬ f.val ∉ A := fun hn => hnot (Finset.mem_filter.mpr ⟨hf, hn⟩)
      simp only [outsideWeights, dite_eq_right h]
    _ = ∑ c : OutsideFace K A, x (.inr c) := by
      symm
      refine Finset.sum_bij (fun c _ => forgetOutside c) ?_ ?_ ?_ ?_
      · intro c _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property.2⟩
      · intro c _ d _ h
        exact forgetOutside_injective h
      · intro f hf
        exact ⟨⟨f.val, f.property, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, rfl⟩
      · intro c _
        simp only [outsideWeights, forgetOutside, dite_eq_left c.property.2]

/-- Split the weights of base faces among their old vertices and keep each
exterior weight at the vertex labeled by its face. -/
def splitCoords (A : PreAbstractSimplicialComplex V) (w : Face K → ℝ) : Labels K A → ℝ :=
  Sum.elim (barycentricCoords (oldWeights A w)) (fun c => w (forgetOutside c))

/-- The original coordinates are the old coordinates plus the contributions
from the barycenters of the exterior faces. -/
def originalCoords (x : Labels K A → ℝ) (v : V) : ℝ :=
  x (.inl v) + barycentricCoords (outsideWeights x) v

private theorem splitWeights_add (w : Face K → ℝ) (f : Face K) :
    oldWeights A w f + outsideWeights (splitCoords A w) f = w f := by
  classical
  by_cases hf : f.val ∈ A
  · simp [oldWeights, outsideWeights, hf]
  · simp [oldWeights, outsideWeights, splitCoords, forgetOutside, hf]

theorem originalCoords_splitCoords (A : PreAbstractSimplicialComplex V) (w : Face K → ℝ) :
    originalCoords (splitCoords A w) = barycentricCoords w := by
  funext v
  change barycentricCoords (oldWeights A w) v +
    barycentricCoords (outsideWeights (splitCoords A w)) v = barycentricCoords w v
  unfold barycentricCoords
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  rw [← add_mul, splitWeights_add]

private theorem support_toLeft (x : Labels K A → ℝ) :
    (positiveSupport x).toLeft = positiveSupport (fun v => x (.inl v)) := by
  ext v
  simp only [Finset.mem_toLeft, mem_positiveSupport]

private theorem mem_splitSupport_toRight (w : Face K → ℝ) (c : OutsideFace K A) :
    c ∈ (positiveSupport (splitCoords A w)).toRight ↔ forgetOutside c ∈ positiveSupport w := by
  simp only [Finset.mem_toRight, mem_positiveSupport, splitCoords, Sum.elim_inr]

private theorem splitCoords_mem (w : Space (sd K)) :
    splitCoords A w.val ∈ realization (relativeDerived K A) := by
  classical
  obtain ⟨hw, hsum⟩ := coordinate_data w
  have hflag := subdivided_support w
  let u := oldWeights A w.val
  have hu (f : Face K) : 0 ≤ u f := by
    by_cases hf : f.val ∈ A <;> simp [u, oldWeights, hf, hw]
  have hold (f : Face K) (hf : f ∈ positiveSupport u) :
      f.val ∈ A ∧ f ∈ positiveSupport w.val := by
    rw [mem_positiveSupport] at hf
    by_cases hb : f.val ∈ A
    · exact ⟨hb, mem_positiveSupport.mpr (by simpa [u, oldWeights, hb] using hf)⟩
    · simp [u, oldWeights, hb] at hf
  have hleft : (positiveSupport (splitCoords A w.val)).toLeft =
      positiveSupport (barycentricCoords u) := support_toLeft _
  have hright := mem_splitSupport_toRight (A := A) w.val
  have hnonneg (a : Labels K A) : 0 ≤ splitCoords A w.val a := by
    cases a with
    | inl v => exact barycentricCoords_nonneg hu v
    | inr c => exact hw (forgetOutside c)
  have hmass : (∑ a, splitCoords A w.val a) = 1 := by
    rw [Fintype.sum_sum_type]
    change (∑ v, barycentricCoords u v) +
      ∑ c : OutsideFace K A, splitCoords A w.val (.inr c) = 1
    rw [sum_barycentricCoords u, ← sum_outsideWeights (splitCoords A w.val),
      ← Finset.sum_add_distrib]
    simpa only [u, splitWeights_add] using hsum
  apply (mem_realization_iff_support (relativeDerived K A) hnonneg hmass).mpr
  refine ⟨support_nonempty hnonneg hmass, ?_, ?_, ?_⟩
  · rw [hleft]
    intro hne
    have hun : (positiveSupport u).Nonempty := by
      by_contra hempty
      rw [support_barycentricCoords hu, Finset.not_nonempty_iff_eq_empty.mp hempty,
        Finset.biUnion_empty] at hne
      exact Finset.not_nonempty_empty hne
    have hchain : IsChain (· < ·) (positiveSupport u : Set (Face K)) :=
      hflag.2.1.mono (fun f hf => (hold f hf).2)
    obtain ⟨top, htop, hle⟩ := chain_has_top hun hchain
    rw [support_barycentricCoords_of_top hu htop hle]
    exact (hold top htop).1
  · intro c hc d hd hcd
    exact (hflag.2.1 ((hright c).mp hc) ((hright d).mp hd)
      (fun he => hcd (forgetOutside_injective he))).imp (fun h => h.le) (fun h => h.le)
  · intro c hc
    rw [hleft, support_barycentricCoords hu]
    intro v hv
    obtain ⟨f, hf, hvf⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hfa, hfw⟩ := hold f hf
    have hne : f ≠ forgetOutside c := by
      intro he
      exact c.property.2 (show (forgetOutside c).val ∈ A from he ▸ hfa)
    rcases hflag.2.1 hfw ((hright c).mp hc) hne with hlt | hlt
    · exact hlt.le hvf
    · exact (c.property.2 ((A.isRelLowerSet_faces hfa).2 hlt.le
        (K.isRelLowerSet_faces c.property.1).1)).elim

/-- The affine splitting map on the ordinary subdivision. -/
def toRelative (K A : PreAbstractSimplicialComplex V) :
    C(Space (sd K), Space (relativeDerived K A)) where
  toFun w := ⟨splitCoords A w.val, splitCoords_mem w⟩
  continuous_toFun := by
    classical
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    cases a with
    | inl v =>
      change Continuous (fun w : Space (sd K) =>
        ∑ f : Face K, oldWeights A w.val f * faceBarycenter f.val v)
      apply continuous_finsetSum
      intro f _
      by_cases hf : f.val ∈ A
      · simp only [oldWeights, ite_eq_left hf]
        exact Continuous.mul ((continuous_apply f).comp continuous_subtype_val)
          continuous_const
      · simp only [oldWeights, ite_eq_right hf, zero_mul]
        exact continuous_const
    | inr c =>
      exact (continuous_apply (forgetOutside c)).comp continuous_subtype_val

private theorem toRelative_injective (K A : PreAbstractSimplicialComplex V) :
    Function.Injective (toRelative K A) := by
  intro w z h
  apply BarycentricRealization.toOriginal_injective K
  apply Subtype.ext
  change barycentricCoords w.val = barycentricCoords z.val
  have heq := congrArg (fun x : Space (relativeDerived K A) => originalCoords x.val) h
  change originalCoords (splitCoords A w.val) = originalCoords (splitCoords A z.val) at heq
  simpa only [originalCoords_splitCoords] using heq

private theorem toRelative_surjective (hAK : A ≤ K) :
    Function.Surjective (toRelative K A) := by
  classical
  intro x
  obtain ⟨hx, hsum⟩ := coordinate_data x
  let s := positiveSupport x.val
  have hs : s ∈ relativeDerived K A :=
    (mem_realization_iff_support (relativeDerived K A) hx hsum).mp x.property
  let y : V → ℝ := fun v => x.val (.inl v)
  have hy : positiveSupport y = s.toLeft := (support_toLeft x.val).symm
  have hcarrier : ∃ T : Face K, s.toLeft ⊆ T.val := by
    by_cases hne : s.toLeft.Nonempty
    · exact ⟨⟨s.toLeft, hAK (hs.2.1 hne)⟩, Finset.Subset.rfl⟩
    · obtain ⟨a, ha⟩ := (relativeDerived K A).isRelLowerSet_faces hs |>.1
      cases a with
      | inl v => exact (hne ⟨v, Finset.mem_toLeft.mpr ha⟩).elim
      | inr c => exact ⟨forgetOutside c, hs.2.2.2 c (Finset.mem_toRight.mpr ha)⟩
  obtain ⟨T, hT⟩ := hcarrier
  obtain ⟨u, hu, huchain, husub, huy⟩ :=
    exists_chain_weights T s.toLeft y hy (fun v => hx (.inl v)) hT
  have huBase (f : Face K) (hf : f ∈ positiveSupport u) : f.val ∈ A := by
    have hne := (K.isRelLowerSet_faces f.property).1
    exact (A.isRelLowerSet_faces (hs.2.1 (hne.mono (husub f hf)))).2 (husub f hf) hne
  have huZero (f : Face K) (hf : f.val ∉ A) : u f = 0 :=
    zero_off_support hu (fun h => hf (huBase f h))
  let w : Face K → ℝ := fun f => u f + outsideWeights x.val f
  have hw (f : Face K) : 0 ≤ w f := by
    by_cases hf : f.val ∈ A
    · simpa [w, outsideWeights, hf] using hu f
    · simpa [w, outsideWeights, hf, huZero f hf] using hx (.inr ⟨f.val, f.property, hf⟩)
  have hwu : oldWeights A w = u := by
    funext f
    by_cases hf : f.val ∈ A <;> simp [w, oldWeights, outsideWeights, hf, huZero]
  have hwright (c : OutsideFace K A) : w (forgetOutside c) = x.val (.inr c) := by
    have hnot : (forgetOutside c).val ∉ A := c.property.2
    simp only [w, huZero _ hnot, outsideWeights, dite_eq_left hnot, zero_add] <;> rfl
  have hwsum : (∑ f, w f) = 1 := by
    change (∑ f : Face K, (u f + outsideWeights x.val f)) = 1
    rw [Finset.sum_add_distrib, ← sum_barycentricCoords u, huy, sum_outsideWeights x.val]
    simpa only [Fintype.sum_sum_type, y] using hsum
  have hc : IsChain (· < ·) (s.toRight : Set (OutsideFace K A)) := hs.2.2.1.lt_of_le
  have hchain : IsChain (· < ·) ((positiveSupport u : Set (Face K)) ∪
      forgetOutside '' (s.toRight : Set (OutsideFace K A))) := by
    have hout := IsChain.image_of_map_rel (· < ·) (· < ·)
      (forgetOutside (K := K) (A := A)) (fun _ _ h => h) hc
    refine isChain_union.mpr ⟨huchain, hout, ?_⟩
    rintro f hf g ⟨c, hc', rfl⟩ hne
    exact Or.inl (lt_of_le_of_ne ((husub f hf).trans (hs.2.2.2 c hc')) hne)
  have hwchain : IsChain (· < ·) (positiveSupport w : Set (Face K)) := by
    refine IsChain.mono ?_ hchain
    intro f hf
    have hpos := mem_positiveSupport.mp hf
    by_cases ha : f.val ∈ A
    · exact Or.inl (mem_positiveSupport.mpr (by simpa [w, outsideWeights, ha] using hpos))
    · let c : OutsideFace K A := ⟨f.val, f.property, ha⟩
      have hpos' : 0 < x.val (.inr c) := by
        rw [← hwright c]
        exact hpos
      exact Or.inr ⟨c, Finset.mem_toRight.mpr (mem_positiveSupport.mpr hpos'), rfl⟩
  have hface : positiveSupport w ∈ sd K :=
    ⟨support_nonempty hw hwsum, hwchain, fun f _ => f.property⟩
  let z : Space (sd K) := ⟨w, (mem_realization_iff_support (sd K) hw hwsum).mpr hface⟩
  refine ⟨z, Subtype.ext ?_⟩
  funext a
  change splitCoords A w a = x.val a
  cases a with
  | inl v =>
    change barycentricCoords (oldWeights A w) v = y v
    rw [hwu, huy]
  | inr c => exact hwright c

/-- Ordinary and relative subdivision give homeomorphic realizations. -/
def sdToRelativeHomeomorph (hAK : A ≤ K) : Space (sd K) ≃ₜ Space (relativeDerived K A) := by
  letI : CompactSpace (Space (sd K)) := realizationCompactSpace (sd K)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (toRelative K A) ⟨toRelative_injective K A, toRelative_surjective hAK⟩)
    (toRelative K A).continuous

@[simp] theorem sdToRelativeHomeomorph_apply (hAK : A ≤ K) (w : Space (sd K)) :
    sdToRelativeHomeomorph hAK w = toRelative K A w := rfl

/-- The relative derived subdivision realizes the original finite complex. -/
def realizationHomeomorph (hAK : A ≤ K) : Space (relativeDerived K A) ≃ₜ Space K :=
  (sdToRelativeHomeomorph hAK).symm.trans (BarycentricRealization.realizationHomeomorph K)

theorem realizationHomeomorph_apply (hAK : A ≤ K) (x : Space (relativeDerived K A)) :
    (realizationHomeomorph hAK x).val = originalCoords x.val := by
  obtain ⟨w, rfl⟩ := (sdToRelativeHomeomorph hAK).surjective x
  change (BarycentricRealization.realizationHomeomorph K
      ((sdToRelativeHomeomorph hAK).symm (sdToRelativeHomeomorph hAK w))).val = _
  rw [(sdToRelativeHomeomorph hAK).symm_apply_apply,
    BarycentricRealization.realizationHomeomorph_apply, sdToRelativeHomeomorph_apply]
  exact (originalCoords_splitCoords A w.val).symm

/-- The homeomorphism identifies the retained base with the original base
as subspaces of the ambient realizations. -/
theorem realizationHomeomorph_mem_base_iff (hAK : A ≤ K)
    (x : Space (relativeDerived K A)) :
    (realizationHomeomorph hAK x).val ∈ realization A ↔ x.val ∈ realization (retainedBase K A) := by
  classical
  obtain ⟨w, rfl⟩ := toRelative_surjective hAK x
  have hcoords : (realizationHomeomorph hAK (toRelative K A w)).val = barycentricCoords w.val :=
    (realizationHomeomorph_apply hAK _).trans (originalCoords_splitCoords A w.val)
  have hflag := subdivided_support w
  obtain ⟨hw, hsum⟩ := coordinate_data w
  obtain ⟨hx, hxsum⟩ := coordinate_data (toRelative K A w)
  have hs := (mem_realization_iff_support (relativeDerived K A) hx hxsum).mp
    (toRelative K A w).property
  rw [hcoords, barycentricCoords_mem_subcomplex_iff w,
    mem_realization_iff_support (subdivision K A) hw hsum,
    mem_realization_iff_support (retainedBase K A) hx hxsum, mem_retainedBase_iff_of_mem hs]
  refine ⟨fun h => Finset.eq_empty_iff_forall_notMem.mpr ?_,
    fun h => ⟨hflag.1, hflag.2.1, ?_⟩⟩
  · intro c hc
    exact c.property.2 (h.2.2 (forgetOutside c) ((mem_splitSupport_toRight w.val c).mp hc))
  · intro f hf
    by_contra hnot
    let c : OutsideFace K A := ⟨f.val, f.property, hnot⟩
    have hc : c ∈ (positiveSupport (toRelative K A w).val).toRight :=
      (mem_splitSupport_toRight w.val c).mpr hf
    exact (Finset.eq_empty_iff_forall_notMem.mp h c) hc

/-- Geometric contractibility transports through one relative subdivision. -/
theorem contractibleSpace_iff (hAK : A ≤ K) :
    ContractibleSpace (Space (relativeDerived K A)) ↔ ContractibleSpace (Space K) :=
  (realizationHomeomorph hAK).contractibleSpace_iff

/-- The relative subdivision of the actual cone along its base is contractible. -/
theorem contractibleSpace_relativeCone (v : V) (A : PreAbstractSimplicialComplex V) :
    ContractibleSpace (Space (relativeDerived (FiniteRelativeSimplicialCollapse.cone v A) A)) := by
  exact (contractibleSpace_iff (base_le_cone v A)).mpr
    ((contractible_iff_id_nullhomotopic _).mpr
      ⟨conePoint v A, ⟨(coneContraction v A).toHomotopy⟩⟩)

end

end D5.S3.Topology.RelativeSubdivision.RelativeDerivedRealization
