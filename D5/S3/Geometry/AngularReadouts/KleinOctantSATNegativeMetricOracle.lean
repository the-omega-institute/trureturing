/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATNegativeMetricOracle
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATNegativeMetricOracle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rational permanent and matching counts reduce to exact readings of face-compatible negative-weight metric chains. The fixed negative-sample sign vectors alone already lose information on a single pinned edge. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeMetricChain

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeMetricOracle
set_option autoImplicit false

open TwoSquareTransfer GridIncidence GridPortPartition KleinOctantSATMetricLabelFan
open KleinOctantSATNegativeEdgeInterpolation KleinOctantSATNegativeMetricChain
open SignedPermanentInterpolation InterpolationBinaryWeights KleinOctantSATCouplingPrecision
open KleinOctantSATRawPortPrecision KleinOctantSATRootOracle KleinOctantSATSignCounting KleinOctantSATDyadicSign
open scoped Classical
variable {q : ℕ}

abbrev Order (q : ℕ) := Fin (countEdges q) ≃ EdgeId q
def query (order : Order q) (w : EdgeId q → ℚ) (H : ℚ) (j : Fin (countEdges q+1)) :=
  build order (fun e => shift H (node j) (w e))

theorem valid_query (order : Order q) (w : EdgeId q → ℚ) (H : ℚ) (j : Fin (countEdges q+1)) :
    seams order (query order w H j) := matched order _

noncomputable def recover (order : Order q) (oracle : Input q → ℚ) (w : EdgeId q → ℚ) (H : ℚ) :=
  ∑ j : Fin (countEdges q+1), (InterpolationBinaryWeights.weight j:ℚ) *
    (oracle (query order w H j)/multiplier (query order w H j))

theorem exact_recovery (order : Order q) (w : EdgeId q → ℚ) (H : ℚ) (pos : 0<H) (bound : ∀ e,w e<H)
    (oracle : Input q → ℚ) (accurate : ∀ j, oracle (query order w H j)=raw order (query order w H j)) :
    recover order oracle w H=partitionAt w := by
  rw [interpolate w H,recover]
  refine Finset.sum_congr rfl fun j _ => ?_
  have neg e := negative pos (bound e) j
  have nz := (multiplier_pos order _ neg).ne'
  rw [accurate,query,raw_exact order _ neg,mul_div_cancel_left₀ _ nz]

noncomputable def offset (w : EdgeId q → ℚ) : ℚ := 1+∑ e, |w e|

theorem offset_bounds (w : EdgeId q → ℚ) : 0<offset w ∧ ∀ e, w e<offset w := by
  have nn : 0≤∑ e, |w e| := Finset.sum_nonneg fun e _ => abs_nonneg _
  refine ⟨by unfold offset; linarith,fun e => ?_⟩
  have single := Finset.single_le_sum (f:=fun t => |w t|) (fun t _ => abs_nonneg _) (Finset.mem_univ e)
  unfold offset
  linarith [le_abs_self (w e)]

noncomputable def readMatrix (order : Order q) (oracle : Input q → ℚ) (X : Cell q → ℚ) :=
  recover order oracle (parameter X) (offset (parameter X))

theorem permanent (order : Order q) (A : Matrix (Fin q) (Fin q) ℚ) :
    readMatrix order (raw order) (fun c => A c.1 c.2)=A.permanent := by
  unfold readMatrix
  rw [exact_recovery order _ _ (offset_bounds _).1 (offset_bounds _).2 _ (fun _ => rfl)]
  exact (KleinOctantSATRawPortPrecision.exact _).trans (GridEdgePermanent.partition_eq_permanent A)

theorem matching_count (order : Order q) (E : KleinOctantSATOneEdgeCancellation.Mask q) :
    (count (measured (fun x s => readMatrix order (raw order) (data x s))) E).1=
      (KleinOctantSATOneEdgeCancellation.matchings E).card := by
  have eq (x : Query q) (s : ℚ) : readMatrix order (raw order) (data x s)=
      evaluate (fun e => coupling (parameter (data x s) e)) :=
    exact_recovery order _ _ (offset_bounds _).1 (offset_bounds _).2 _ (fun _ => rfl)
  simp_rw [eq]
  apply count_from_ports
  intro p e
  simp only [sub_self,abs_zero]
  unfold radius
  positivity

theorem signs_lose_source (D : ℕ) (i : Address) :
    (∀ j : Fin (D+1), decide (coupling (shift 2 (node j) 1) i i<0)=
      decide (coupling (shift 2 (node j) (-1)) i i<0)) ∧
    decide (coupling 1 i i<0)≠decide (coupling (-1) i i<0) := by
  simp only [KleinOctantSATPivotCoordinates.diagonal]
  refine ⟨fun j => ?_,by decide⟩
  have a := negative (by norm_num : (0:ℚ)<2) (by norm_num : (1:ℚ)<2) j
  have b := negative (by norm_num : (0:ℚ)<2) (by norm_num : (-1:ℚ)<2) j
  simp only [a,b,decide_true]



end D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeMetricOracle
