/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMetricRigidPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMetricRigidPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On any face-connected network supplying all matrix data cells from exactly angle-preserving tetrahedra, the permanent readout reduces to q! times a single label to the qth power. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricRigidGluing

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricRigidPermanent
set_option autoImplicit false

open GridIncidence GridPortPartition KleinOctantSATTetrahedronMetric KleinOctantSATMetricLabelFan
open KleinOctantSATMetricBisectors KleinOctantSATMetricRigidGluing KleinOctantSATMetricFanReadout

variable {V E : Type*} {q : ℕ}

def touches (joins : E → Join V) (x y : V) :=
  ∃ e, ((joins e).src=x ∧ (joins e).dst=y) ∨ ((joins e).src=y ∧ (joins e).dst=x)

theorem same_label {joins : E → Join V} {z : V → ℚ} (ok : feasible joins z) {x y : V}
    (path : Relation.ReflTransGen (touches joins) x y) : z x=z y := by
  have h := ((admissible joins z).mp ok).2
  induction path with
  | refl => rfl
  | tail _ edge ih =>
    obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := edge
    · exact ih.trans (h e).1
    · exact ih.trans (h e).1.symm

theorem constant_readout (L : Fin (q*q) → Lengths ℚ) (z : ℚ) (h : ∀ i, left (L i)=z) :
    readout L=q.factorial*z^q := by
  rw [contract]
  have cells : dataCells L=fun _ => z := funext fun _ => h _
  rw [cells]
  have perm := GridEdgePermanent.partition_eq_permanent (Matrix.of fun _ _ : Fin q => z)
  change partition (fun _ => z)=_
  simpa [Matrix.permanent,Fintype.card_perm,nsmul_eq_mul] using perm

theorem connected_readout (joins : E → Join (Fin (q*q))) (root : Fin (q*q))
    (connected : ∀ v, Relation.ReflTransGen (touches joins) root v) (L : Fin (q*q) → Lengths ℚ)
    (localOk : ∀ v, 0<L v 0 ∧ probes (L v)) (seams : ∀ e, agrees (joins e) (L (joins e).src) (L (joins e).dst)) :
    readout L=q.factorial*(left (L root))^q := by
  have ok : feasible joins (fun v => left (L v)) :=
    ⟨L,fun v => ⟨(localOk v).1,(localOk v).2,rfl⟩,seams⟩
  exact constant_readout L _ fun i => (same_label ok (connected i)).symm


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricRigidPermanent
