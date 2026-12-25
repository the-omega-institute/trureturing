/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/NonlinearCoverLocality
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/NonlinearCoverLocality
   mirror-E: none(waiver:nonlinear-locality-for-contracting-maps)
   anchors: []
   utility: none
   digest: Nonlinear fixed-point observation locality under an abstract predecessor family. -/

import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Positivity

open Function
namespace D5.S3.Geometry.Hyperideal.PhysicalCap.NonlinearCoverLocality
variable {X E Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The predecessor implication suffices; no choice of a graph-distance
    model or positivity at depth zero is needed. -/
theorem propagation (f g : X → X) (obs : X → E → Y)
 (R : E → E → Prop) (S : Set E)
 (A : Nat → E → Prop)
 (hA : ∀ k i, A (k+1) i → i∉S ∧ ∀ j, R i j → A k j)
 (hlocal : ∀ u v i, i ∉ S → (∀ j, R i j → obs u j = obs v j) →
     obs (f u) i = obs (g v) i)
 (y : X) (hy : IsFixedPt g y) (n : Nat) (i : E) (hi : A n i) :
 obs ((f^[n]) y) i = obs y i := by
 induction n generalizing i with
 | zero => rfl
 | succ n ih =>
   have h := hA n i hi
   rw [Function.iterate_succ_apply']
   calc
     _ = obs (g y) i := hlocal _ _ _ h.1 (fun j hj => ih j (h.2 j hj))
     _ = _ := congrArg (fun z => obs z i) hy.eq

theorem nonlinear_locality (f g : X → X) (q : NNReal) (hf : ContractingWith q f)
 (obs : X → E → Y) (hobs : ∀ u v i, dist (obs u i) (obs v i) ≤ dist u v)
 (R : E → E → Prop) (S : Set E)
 (A : Nat → E → Prop)
 (hA : ∀ k i, A (k+1) i → i∉S ∧ ∀ j, R i j → A k j)
 (hlocal : ∀ u v i, i ∉ S → (∀ j, R i j → obs u j = obs v j) →
     obs (f u) i = obs (g v) i)
 (B : ℝ) (hfg : ∀ z, dist (f z) (g z) ≤ B)
 (x y : X) (hx : IsFixedPt f x) (hy : IsFixedPt g y)
 (n : Nat) (i : E) (hi : A n i) :
 dist (obs x i) (obs y i) ≤ (q:ℝ)^n * (B/(1-q)) := by
 have hp := propagation f g obs R S A hA hlocal y hy n i hi
 have hb := hf.dist_fixedPoint_fixedPoint_of_dist_le' g hx hy hfg
 have hstep := (hf.toLipschitzWith.iterate n).dist_le_mul x y
 rw [(hx.iterate n).eq, NNReal.coe_pow] at hstep
 calc
   _ = dist (obs x i) (obs ((f^[n]) y) i) := by rw [hp]
   _ ≤ dist x ((f^[n]) y) := hobs _ _ _
   _ ≤ (q:ℝ)^n * dist x y := hstep
   _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

#print axioms propagation
#print axioms nonlinear_locality
end D5.S3.Geometry.Hyperideal.PhysicalCap.NonlinearCoverLocality
