/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATNegativeMetricChain
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATNegativeMetricChain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A face-matched chain carries arbitrary strictly negative active weights from its own six-length metrics. Adding two neutral pendant factors per consecutive pair preserves the exact partition up to a known positive rational multiplier. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeEdgeInterpolation

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeMetricChain
set_option autoImplicit false

open TwoSquareTransfer GridIncidence GridPortPartition KleinOctantSATMetricLabelFan
open KleinOctantSATTetrahedronMetric KleinOctantSATTetrahedronRational KleinOctantSATMetricEdgeRigidity
open KleinOctantSATMetricAngleRigidity KleinOctantSATMetricNeutralBridge KleinOctantSATMetricRigidGluing
open KleinOctantSATNegativeEdgeInterpolation KleinOctantSATRawPortPrecision
open scoped Classical
variable {q : ℕ}

abbrev Gap (q : ℕ) := Fin (countEdges q-1)
abbrev Extra (q : ℕ) := Gap q × Bool
def lo (j : Gap q) : Fin (countEdges q) := ⟨j.val,by have := j.isLt; omega⟩
def hi (j : Gap q) : Fin (countEdges q) := ⟨j.val+1,by have := j.isLt; omega⟩

structure Input (q : ℕ) where
  active : EdgeId q → Lengths ℚ
  extra : Extra q → Lengths ℚ

def build (order : Fin (countEdges q) ≃ EdgeId q) (w : EdgeId q → ℚ) : Input q where
  active e := scale (-w e)
  extra s :=
    let a := -w (order (lo s.1))
    let b := -w (order (hi s.1))
    rect a b (if s.2 then b else a)

def seams (order : Fin (countEdges q) ≃ EdgeId q) (P : Input q) :=
  ∀ j : Gap q, agrees (faceJoin 2) (P.active (order (lo j))) (P.extra (j,false)) ∧
    agrees (faceJoin 3) (P.extra (j,false)) (P.extra (j,true)) ∧
    agrees (faceJoin 1) (P.extra (j,true)) (P.active (order (hi j)))

theorem matched (order : Fin (countEdges q) ≃ EdgeId q) (w : EdgeId q → ℚ) : seams order (build order w) :=
  fun j => bridge (-w (order (lo j))) (-w (order (hi j)))

theorem label_ok (order : Fin (countEdges q) ≃ EdgeId q) (w : EdgeId q → ℚ) (e : EdgeId q) :
    KleinOctantSATMetricLabelFan.left ((build order w).active e)=w e := by simp [build,KleinOctantSATMetricLabelFan.left,scale]; ring

/-- Each auxiliary cell contributes one genuine grid factor. Its private endpoint
has 64 possible addresses. Its other endpoint already occurs in the active grid. -/
noncomputable def raw (order : Fin (countEdges q) ≃ EdgeId q) (P : Input q) :=
  ∑ h : Active q → Address, (∏ e, cleared (KleinOctantSATMetricLabelFan.left (P.active e)) (P.active e)
      (addressAt h (recordEnds e).1) (addressAt h (recordEnds e).2)) *
    ∑ b : Extra q → Address, ∏ s, cleared 1 (P.extra s)
      (addressAt h (recordEnds (order (lo s.1))).1) (b s)

noncomputable def multiplier (P : Input q) : ℚ :=
  (∏ e, gain (P.active e))*(64^(Fintype.card (Extra q))*∏ s, gain (P.extra s))

private theorem extra_sum (order : Fin (countEdges q) ≃ EdgeId q) (P : Input q) (h : Active q → Address) :
    (∑ b : Extra q → Address, ∏ s, cleared 1 (P.extra s) (addressAt h (recordEnds (order (lo s.1))).1) (b s))=
    64^(Fintype.card (Extra q))*∏ s, gain (P.extra s) := by
  simp only [unit_edge,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

private theorem scale_nonzero {a : ℚ} (pos : 0<a) (i : Address) : G (scale a) i i≠0 := by
  have shape : scale a=rect a a a := by simp [scale,rect,two_mul]
  have product := rect_gain pos pos pos
  rw [←shape] at product
  intro zero
  have vanished : (∏ j, G (scale a) j j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) zero
  simp [gain,vanished] at product

theorem raw_exact (order : Fin (countEdges q) ≃ EdgeId q) (w : EdgeId q → ℚ) (neg : ∀ e, w e<0) :
    raw order (build order w)=multiplier (build order w)*partitionAt w := by
  let P := build order w
  have localOk (e : EdgeId q) : w e=1 ∨ (KleinOctantSATMetricBisectors.probes (P.active e) ∧ ∀ i, G (P.active e) i i≠0) :=
    Or.inr ⟨scale_probes _ (neg_pos.mpr (neg e)).ne',scale_nonzero (neg_pos.mpr (neg e))⟩
  have net := transfer P.active w localOk
  simp only [raw,extra_sum,label_ok,←Finset.sum_mul]
  change network P.active w * _=_
  rw [net]
  unfold multiplier partitionAt
  ring

theorem multiplier_pos (order : Fin (countEdges q) ≃ EdgeId q) (w : EdgeId q → ℚ) (neg : ∀ e,w e<0) :
    0 < multiplier (build order w) := by
  apply mul_pos
  · apply Finset.prod_pos
    intro e _
    change 0<gain (scale (-w e))
    rw [show scale (-w e)=rect (-w e) (-w e) (-w e) by simp [scale,rect,two_mul]]
    exact rect_gain (neg_pos.mpr (neg e)) (neg_pos.mpr (neg e)) (neg_pos.mpr (neg e))
  · apply mul_pos (pow_pos (by norm_num) _)
    apply Finset.prod_pos
    intro s _
    exact rect_gain (neg_pos.mpr (neg _)) (neg_pos.mpr (neg _)) (by split <;> exact neg_pos.mpr (neg _))


end D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeMetricChain
