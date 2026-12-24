/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/Classification
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint.result; instance=D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/Classification.repGraph_eq
   digest: Classification of five-point segment disjointness graphs by three representatives. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint.SegmentDisjointness
import D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint.RepresentativeEdges
import D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.GeometricSegmentIso
import D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityWalkBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace VisibilityGeometry.FiveOrderTypes

open VisibilitySourceBridge
open CompleteMobileFivePoint (edgesC)
open private orientation_cast disjoint_iff_of_certificates endpoints_ordered endpoints_complete
  endpoints_injective toReal_injective not_collinear_of_orientation_ne_zero from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityGeometry
open private closedSegment_injective range_closedSegment
  from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilitySourceBridge
open private expectedGraph_eq_certificateGraph
  from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityWalkBridge

def repEdges : Representative → List (Vertex × Vertex) :=
  ![edgesA, edgesB, edgesC]

private theorem rep_nonzeroQ : ∀ r : Representative, ∀ i j k : PointIndex,
    i ≠ j → i ≠ k → j ≠ k → orientation (repQ r i) (repQ r j) (repQ r k) ≠ 0 := by
  intro r i
  fin_cases r <;> fin_cases i <;> decide +kernel

private theorem rep_nonzero (r : Representative) : NonzeroOrientations (repPoint r) := by
  intro i j k hij hik hjk
  rw [repPoint, repPoint, repPoint, orientation_cast]
  exact fun h => rep_nonzeroQ r i j k hij hik hjk (Rat.cast_eq_zero.mp h)

private theorem repQ_injective : ∀ r : Representative, Function.Injective (repQ r) := by
  decide +kernel

private theorem rep_generalPosition (r : Representative) : GeneralPosition (repPoint r) := by
  have hinj : Function.Injective (repPoint r) := fun _ _ h =>
    repQ_injective r (toReal_injective h)
  exact ⟨hinj, fun i j k hij hik hjk =>
    not_collinear_of_orientation_ne_zero _ _ _ (rep_nonzeroQ r i j k hij hik hjk)
      (hinj.ne hij)⟩

private theorem repTable_real (r : Representative) : repTable r = realTable (repPoint r) := by
  funext t
  unfold repTable realTable
  obtain ⟨a,b,c⟩ := triples t
  simp only [repPoint, orientation_cast]
  cases h : sign ((orientation (repQ r a) (repQ r b) (repQ r c) : ℚ) : ℝ)
  · rw [decide_eq_false_iff_not]
    intro hpos
    have hh := sign_pos.mpr (Rat.cast_pos.mpr hpos)
    rw [h] at hh
    contradiction
  · exact decide_eq_true (Rat.cast_pos.mp (sign_pos.mp h))

private theorem flip_involutive_comm (a b x : Bool) :
    flip a (flip b x) = flip b (flip a x) := by
  cases a <;> cases b <;> cases x <;> rfl

private theorem chi_flip (t : Table) (rev : Bool) (i j k : PointIndex)
    (h : lookup i j k ≠ none) :
    chi (fun s => flip rev (t s)) i j k = flip rev (chi t i j k) := by
  unfold chi
  cases he : lookup i j k with
  | none => exact (h he).elim
  | some v => exact flip_involutive_comm _ _ _

private theorem rep_certificates : ∀ r : Representative, ∀ i j : Vertex,
    let a := repQ r (endpoints i).1
    let b := repQ r (endpoints i).2
    let c := repQ r (endpoints j).1
    let d := repQ r (endpoints j).2
    let adj := (i,j) ∈ repEdges r ∨ (j,i) ∈ repEdges r
    (adj → Separated a b c d) ∧ (¬ adj → Contact a b c d) := by
  intro r i
  fin_cases r <;> fin_cases i <;> decide +kernel

theorem repGraph_eq (r : Representative) :
    segmentGraph (repPoint r) = certificateGraph (repEdges r) := by
  rw [← expectedGraph_eq_certificateGraph]
  ext i j
  have h := disjoint_iff_of_certificates _ _ _ _ _
    (rep_certificates r i j).1 (rep_certificates r i j).2
  change Disjoint (closedSegment (repPoint r) i) (closedSegment (repPoint r) j) ↔
    i ≠ j ∧ ((i,j) ∈ repEdges r ∨ (j,i) ∈ repEdges r)
  constructor
  · intro hd
    exact ⟨(show (segmentGraph (repPoint r)).Adj i j from hd).ne, h.mp hd⟩
  · exact fun hd => h.mpr hd.2

private theorem sign_agreement {p : PointIndex → RPoint} (hp : NonzeroOrientations p)
    {r : Representative} {k : Fin 120} {rev : Bool}
    (hm : Matches (realTable p) r k rev) :
    ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      sign (orientation (p i) (p j) (p l)) =
        flip rev (sign (orientation (repPoint r (relabel k i))
          (repPoint r (relabel k j)) (repPoint r (relabel k l)))) := by
  let q := repPoint r ∘ relabel k
  have hq : NonzeroOrientations q := fun i j l hij hil hjl =>
    rep_nonzero r _ _ _ (fun h => hij (relabel_injective k h))
      (fun h => hil (relabel_injective k h)) (fun h => hjl (relabel_injective k h))
  have ht : realTable p = fun t => flip rev (realTable q t) := by
    funext t
    rw [hm t]
    have hd := triples_distinct t
    cases ht : triples t with
    | mk a bc =>
      obtain ⟨b, c⟩ := bc
      simp only [ht] at hd
      simp only [acted, realTable, ht, repTable_real]
      rw [chi_realTable (rep_nonzero r)
        (fun h => hd.1 (relabel_injective k h))
        (fun h => hd.2.1 (relabel_injective k h))
        (fun h => hd.2.2 (relabel_injective k h))]
      rfl
  intro i j l hij hil hjl
  rw [← chi_realTable hp hij hil hjl, ht,
    chi_flip _ _ _ _ _ (lookup_total i j l hij hil hjl), chi_realTable hq hij hil hjl]
  rfl

/-- The segment labels obtained by applying a point permutation, with each
endpoint pair put back in increasing order. -/
noncomputable def segmentLabelPerm (σ : Equiv.Perm PointIndex) : Equiv.Perm Vertex := by
  classical
  let pair (i : Vertex) := (min (σ (endpoints i).1) (σ (endpoints i).2),
    max (σ (endpoints i).1) (σ (endpoints i).2))
  let f (i : Vertex) := Classical.choose (endpoints_complete _ _
    (min_lt_max.mpr (σ.injective.ne (endpoints_ordered i).ne) :
      (pair i).1 < (pair i).2))
  have hf (i : Vertex) : endpoints (f i) = pair i := Classical.choose_spec
    (endpoints_complete _ _ (min_lt_max.mpr (σ.injective.ne (endpoints_ordered i).ne) :
      (pair i).1 < (pair i).2))
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, rfl⟩)
  intro i j he
  apply endpoints_injective
  have h : pair i = pair j := (hf i).symm.trans ((congrArg endpoints he).trans (hf j))
  have hi := endpoints_ordered i
  have hj := endpoints_ordered j
  dsimp [pair] at h
  rcases le_total (σ (endpoints i).1) (σ (endpoints i).2) with hi' | hi' <;>
    rcases le_total (σ (endpoints j).1) (σ (endpoints j).2) with hj' | hj'
  all_goals
    simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, hi', hj'] at h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have h₁ := σ.injective h₁
    have h₂ := σ.injective h₂
    first
    | exact Prod.ext h₁ h₂
    | exact Prod.ext h₂ h₁
    | exact (hi.not_gt (by rwa [← h₁, ← h₂] at hj)).elim

private theorem segmentLabelPerm_endpoints (σ : Equiv.Perm PointIndex) (i : Vertex) :
    endpoints (segmentLabelPerm σ i) =
      (min (σ (endpoints i).1) (σ (endpoints i).2),
       max (σ (endpoints i).1) (σ (endpoints i).2)) := by
  change endpoints (Classical.choose (endpoints_complete _ _
    (min_lt_max.mpr (σ.injective.ne (endpoints_ordered i).ne)))) = _
  exact Classical.choose_spec (endpoints_complete _ _ (min_lt_max.mpr (σ.injective.ne (endpoints_ordered i).ne)))

private theorem closedSegment_relabel (q : PointIndex → RPoint) (σ : Equiv.Perm PointIndex)
    (i : Vertex) : closedSegment q (segmentLabelPerm σ i) = closedSegment (q ∘ σ) i := by
  unfold closedSegment
  rw [segmentLabelPerm_endpoints]
  rcases le_total (σ (endpoints i).1) (σ (endpoints i).2) with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simpa [min_eq_right h, max_eq_left h] using
      segment_symm ℝ (q (σ (endpoints i).2)) (q (σ (endpoints i).1))

/-- The classification retains the order-type witness and identifies its
induced segment permutation with the underlying map of the graph isomorphism. -/
private theorem classifySegmentGraph (p : PointIndex → RPoint) (hp : GeneralPosition p) :
    ∃ (r : Representative) (σ : Equiv.Perm PointIndex) (rev : Bool)
      (e : segmentGraph p ≃g certificateGraph (repEdges r)),
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        sign (orientation (p i) (p j) (p k)) =
          flip rev (sign (orientation (repPoint r (σ i))
            (repPoint r (σ j)) (repPoint r (σ k))))) ∧
      ∀ i, e i = segmentLabelPerm σ i := by
  have hn := nonzero_of_generalPosition hp
  obtain ⟨r, k, rev, hm⟩ := classifyTable (realTable p) (necessary_realTable hn)
  have hinj := relabel_injective k
  let σ : Equiv.Perm PointIndex := Equiv.ofBijective (relabel k)
    ((Fintype.bijective_iff_injective_and_card (relabel k)).mpr ⟨hinj, rfl⟩)
  have hs := sign_agreement hn hm
  have hq : NonzeroOrientations (repPoint r ∘ σ) := fun i j l hij hil hjl =>
    nonzero_of_generalPosition (rep_generalPosition r) _ _ _ (σ.injective.ne hij) (σ.injective.ne hil) (σ.injective.ne hjl)
  let e : segmentGraph p ≃g certificateGraph (repEdges r) :=
    { toEquiv := segmentLabelPerm σ
      map_rel_iff' := by
        intro i j
        rw [← repGraph_eq]
        change Disjoint (closedSegment (repPoint r) (segmentLabelPerm σ i))
          (closedSegment (repPoint r) (segmentLabelPerm σ j)) ↔ _
        rw [closedSegment_relabel, closedSegment_relabel]
        exact (disjoint_of_sign_agreement hn hq rev hs
          (endpoints_ordered i).ne (endpoints_ordered j).ne).symm }
  exact ⟨r, σ, rev, e, hs, fun _ => rfl⟩

/-- The corresponding classification on the actual closed segments.
The image of each indexed segment has the two relabeled endpoints. -/
theorem classifyGeometricSegmentGraph (p : PointIndex → RPoint) (hp : GeneralPosition p) :
    ∃ (r : Representative) (σ : Equiv.Perm PointIndex)
      (e : geometricSegmentGraph p ≃g certificateGraph (repEdges r)),
      ∀ i : Vertex, ∀ (hi : closedSegment p i ∈ geometricSegments p),
        e ⟨closedSegment p i, hi⟩ = segmentLabelPerm σ i := by
  obtain ⟨r, σ, _, e, _, he⟩ := classifySegmentGraph p hp
  let g := geometricSegmentIso p (closedSegment_injective p hp.2) (range_closedSegment p hp.1)
  refine ⟨r, σ, g.symm.trans e, ?_⟩
  intro i hi
  have hg : g i = ⟨closedSegment p i, hi⟩ := rfl
  rw [← hg]
  change e (g.symm (g i)) = _
  rw [RelIso.symm_apply_apply, he]

end VisibilityGeometry.FiveOrderTypes
