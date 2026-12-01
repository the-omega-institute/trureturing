/- GID: D5/S3/Topology/TopologicalGroups/WeakBeatPoints
   generality: G
   mirror-B: D5/B/S3/Topology/TopologicalGroups/WeakBeatPoints
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Classify weak beat points of T0 Alexandroff paratopological groups. -/

import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Weak beat points of Alexandroff paratopological groups

Borsich–Chocano, arXiv:2604.26730v3, §4.1, ask for the noncompact groups
with a weak beat point. A weak beat point has a contractible punctured
minimal open or minimal closed neighborhood, with the subspace topology.
The classification applies to every T₀ Alexandroff paratopological group.
-/

open Set Topology
open scoped unitInterval

namespace D5.S3.Topology.TopologicalGroups.WeakBeatPoints

section TopologyOrder

variable {G : Type*} [TopologicalSpace G]

/-- The paper's convention puts the smaller point in the minimal open
neighborhood of the larger point. -/
private abbrev neighborhoodOrder (G : Type*) [TopologicalSpace G] [T0Space G] : PartialOrder G :=
  @OrderDual.instPartialOrder G (specializationOrder G)

private theorem neighborhoodOrder_isLowerSet [T0Space G] [AlexandrovDiscrete G] :
    let := neighborhoodOrder G
    Topology.IsLowerSet G := by
  let := neighborhoodOrder G
  constructor
  ext s
  change IsOpen s ↔ IsLowerSet s
  rw [isOpen_iff_forall_specializes]
  exact ⟨fun h _ _ hxy hy => h _ _ hxy hy, fun h _ _ hxy hy => h hxy hy⟩

variable [Group G]

private theorem neighborhoodOrder_mulMono [T0Space G] [ContinuousMul G] :
    let := neighborhoodOrder G
    MulLeftMono G ∧ MulRightMono G := by
  let := neighborhoodOrder G
  exact ⟨⟨fun a _ _ h => Specializes.map h (continuous_const_mul a)⟩,
    ⟨fun a _ _ h => Specializes.map h (continuous_mul_const a)⟩⟩

end TopologyOrder

section Homotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- On the ordinary real unit interval, use f for t < 1 and g at t = 1.
For every open set, the g-preimage is contained in the f-preimage. -/
private theorem homotopic_of_pointwise_specializes (f g : C(X, Y))
    (h : ∀ x, f x ⤳ g x) : f.Homotopic g := by
  classical
  let s : Set (I × X) := Prod.fst ⁻¹' ({1} : Set I)ᶜ
  have hs : IsOpen s := isClosed_singleton.isOpen_compl.preimage continuous_fst
  have h01 : (0 : I) ≠ 1 := fun heq => zero_ne_one (congrArg Subtype.val heq)
  refine ⟨{
    toFun := s.piecewise (fun p => f p.2) (fun p => g p.2)
    continuous_toFun := hs.continuous_piecewise_of_specializes
      (f.continuous.comp continuous_snd) (g.continuous.comp continuous_snd) (fun p => h p.2)
    map_zero_left := fun x => by simp [s, h01]
    map_one_left := fun x => by simp [s] }⟩

end Homotopy

section Neighborhoods

variable {G : Type*} [TopologicalSpace G]

/-- Deleting the point from its smallest open neighborhood gives a contractible subspace. -/
def DownWeakBeatPoint (g : G) : Prop :=
  ContractibleSpace ↥(nhdsKer ({g} : Set G) \ {g})

/-- Deleting the point from its smallest closed neighborhood gives a contractible subspace. -/
def UpWeakBeatPoint (g : G) : Prop :=
  ContractibleSpace ↥(closure ({g} : Set G) \ {g})

/-- At least one punctured minimal neighborhood is contractible. -/
def WeakBeatPoint (g : G) : Prop :=
  DownWeakBeatPoint g ∨ UpWeakBeatPoint g

variable [PartialOrder G] [Topology.IsLowerSet G]

private theorem punctured_minimalOpen_eq_Iio (g : G) : nhdsKer ({g} : Set G) \ {g} = Iio g := by
  rw [Topology.IsLowerSet.nhdsKer_singleton]
  ext x
  simp [lt_iff_le_and_ne]

private theorem punctured_minimalClosed_eq_Ioi (g : G) : closure ({g} : Set G) \ {g} = Ioi g := by
  rw [Topology.IsLowerSet.closure_singleton]
  ext x
  simp [lt_iff_le_and_ne]

section Group

variable [Group G] [MulLeftMono G]

private theorem exists_one_lt_of_nondiscrete (h : ¬ DiscreteTopology G) : ∃ a : G, 1 < a := by
  classical
  by_contra hn
  apply h
  apply discreteTopology_iff_isOpen_singleton.2
  intro y
  have heq : Iic y = ({y} : Set G) := by
    ext x
    change x ≤ y ↔ x = y
    refine ⟨fun hxy => ?_, fun hxy => hxy.le⟩
    by_contra hne
    exact hn ⟨x⁻¹ * y, lt_inv_mul_iff_lt.2 (lt_of_le_of_ne hxy hne)⟩
  rw [← heq]
  exact Topology.IsLowerSet.isOpen_iff_isLowerSet.2 (isLowerSet_Iic y)

variable [SeparatelyContinuousMul G]

/-- Left translation carries the strict negative cone onto the punctured minimal open set. -/
private def negativeConeHomeomorph (g : G) :
    Iio (1 : G) ≃ₜ ↥(nhdsKer ({g} : Set G) \ {g}) :=
  (Homeomorph.mulLeft g).subtype fun x => by
    rw [punctured_minimalOpen_eq_Iio]
    change x < 1 ↔ g * x < g
    simpa only [mul_one] using (mul_lt_mul_iff_left g (b := x) (c := 1)).symm

/-- Left translation carries the strict positive cone onto the punctured minimal closed set. -/
private def positiveConeHomeomorph (g : G) :
    Ioi (1 : G) ≃ₜ ↥(closure ({g} : Set G) \ {g}) :=
  (Homeomorph.mulLeft g).subtype fun x => by
    rw [punctured_minimalClosed_eq_Ioi]
    change 1 < x ↔ g < g * x
    simpa only [mul_one] using (mul_lt_mul_iff_left g (b := 1) (c := x)).symm

variable [MulRightMono G]

private theorem positiveCone_contractible {a : G} (ha : 1 < a) :
    ContractibleSpace (Ioi (1 : G)) := by
  let P := Ioi (1 : G)
  have h₁ (x : P) : (x : G) ≤ x * a := le_mul_of_one_le_right' ha.le
  have h₂ (x : P) : a ≤ x * a := le_mul_of_one_le_left' x.property.le
  let r : C(P, P) :=
    ⟨fun x => ⟨x * a, ha.trans_le (h₂ x)⟩,
      (continuous_subtype_val.mul_const a).subtype_mk _⟩
  let p : P := ⟨a, ha⟩
  have hid : (ContinuousMap.id P).Homotopic r :=
    homotopic_of_pointwise_specializes _ _ fun x =>
      (subtype_specializes_iff _ _).2 (Topology.IsLowerSet.specializes_iff_le.2 (h₁ x))
  have hc : (ContinuousMap.const P p).Homotopic r :=
    homotopic_of_pointwise_specializes _ _ fun x =>
      (subtype_specializes_iff _ _).2 (Topology.IsLowerSet.specializes_iff_le.2 (h₂ x))
  exact (contractible_iff_id_nullhomotopic P).2 ⟨p, hid.trans hc.symm⟩

private theorem negativeCone_contractible {b : G} (hb : b < 1) :
    ContractibleSpace (Iio (1 : G)) := by
  let N := Iio (1 : G)
  have h₁ (x : N) : (x : G) * b ≤ x := mul_le_of_le_one_right' hb.le
  have h₂ (x : N) : (x : G) * b ≤ b := mul_le_of_le_one_left' x.property.le
  let r : C(N, N) :=
    ⟨fun x => ⟨x * b, (h₂ x).trans_lt hb⟩,
      (continuous_subtype_val.mul_const b).subtype_mk _⟩
  let p : N := ⟨b, hb⟩
  have hid : r.Homotopic (ContinuousMap.id N) :=
    homotopic_of_pointwise_specializes _ _ fun x =>
      (subtype_specializes_iff _ _).2 (Topology.IsLowerSet.specializes_iff_le.2 (h₁ x))
  have hc : r.Homotopic (ContinuousMap.const N p) :=
    homotopic_of_pointwise_specializes _ _ fun x =>
      (subtype_specializes_iff _ _).2 (Topology.IsLowerSet.specializes_iff_le.2 (h₂ x))
  exact (contractible_iff_id_nullhomotopic N).2 ⟨p, hid.symm.trans hc⟩

end Group

end Neighborhoods

section Classification

variable {G : Type*} [TopologicalSpace G]

private theorem not_weakBeatPoint_of_discrete (h : DiscreteTopology G) (g : G) :
    ¬ WeakBeatPoint g := by
  let := h
  have hOpen : nhdsKer ({g} : Set G) \ {g} = ∅ := by
    rw [(isOpen_discrete ({g} : Set G)).nhdsKer_eq, Set.sdiff_self]
  have hClosed : closure ({g} : Set G) \ {g} = ∅ := by
    rw [(isClosed_discrete ({g} : Set G)).closure_eq, Set.sdiff_self]
  intro hw
  have hEmpty : ¬ ContractibleSpace (↑(∅ : Set G)) := by
    intro hc
    obtain ⟨p, _⟩ := (contractible_iff_id_nullhomotopic _).1 hc
    exact p.property
  rcases hw with hd | hu
  · exact hEmpty ((Homeomorph.setCongr hOpen).contractibleSpace_iff.1 hd)
  · exact hEmpty ((Homeomorph.setCongr hClosed).contractibleSpace_iff.1 hu)

variable [Group G] [T0Space G] [AlexandrovDiscrete G] [ContinuousMul G]

private theorem punctured_neighborhoods_contractible (h : ¬ DiscreteTopology G) (g : G) :
    DownWeakBeatPoint g ∧ UpWeakBeatPoint g := by
  let := neighborhoodOrder G
  let := neighborhoodOrder_isLowerSet (G := G)
  obtain ⟨hLeft, hRight⟩ := neighborhoodOrder_mulMono (G := G)
  let := hLeft
  let := hRight
  obtain ⟨a, ha⟩ := exists_one_lt_of_nondiscrete h
  have hb : a⁻¹ < 1 := Right.inv_lt_one_iff.2 ha
  exact ⟨(negativeConeHomeomorph g).contractibleSpace_iff.1 (negativeCone_contractible hb),
    (positiveConeHomeomorph g).contractibleSpace_iff.1 (positiveCone_contractible ha)⟩

/-- A weak beat point exists exactly in the nondiscrete case. In that case
both punctured minimal neighborhoods of each point are contractible. -/
theorem weakBeatPoint_classification :
    ((∃ g : G, WeakBeatPoint g) ↔ ¬ DiscreteTopology G) ∧
      (¬ DiscreteTopology G → ∀ g : G,
        ContractibleSpace ↥(nhdsKer ({g} : Set G) \ {g}) ∧
        UpWeakBeatPoint g) :=
  ⟨⟨fun hex hd => hex.elim (fun g hg => not_weakBeatPoint_of_discrete hd g hg),
    fun hd => ⟨1, Or.inl (punctured_neighborhoods_contractible hd 1).1⟩⟩,
    punctured_neighborhoods_contractible⟩

end Classification

end D5.S3.Topology.TopologicalGroups.WeakBeatPoints
