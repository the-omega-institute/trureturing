/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSubarcTransport
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSubarcTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalized arclength transports add across subdivisions and recover the specified chart face phases exactly in the circle group. The shortest signed lift reverses on every terminal label. The order-two residue forbids an orientation-free odd lift on the whole mesh. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantAffineControls

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSubarcTransport
open KleinOctantFivePorts KleinOctantAffineControls KleinOctantFaceCochain KleinOctantExactOne TriangularPortCollar
set_option autoImplicit false

/-- Signed quarter turns in the reference direction. The half turn is
    lifted positively in that direction; its reverse retraces the same edge. -/
def liftTurns (k : Q) : ℤ := if k.val=3 then -1 else k.val

theorem reduction (k : Q) : (liftTurns k : Q)=k := by revert k; decide +kernel
theorem odd_except_half (k : Q) : liftTurns (-k)= -liftTurns k ↔ k≠2 := by revert k; decide +kernel

theorem no_odd_section (f : Q → ℤ) (sectionEq : ∀ k, (f k : Q)=k) : ¬∀ k, f (-k)= -f k := by
  intro odd
  have h := odd 2
  rw [show -(2:Q)=2 by decide] at h
  have zero : f 2=0 := by omega
  have bad := sectionEq 2
  rw [zero] at bad
  revert bad
  decide +kernel

/-- The endpoints s,t are measured in units of the edge length, so that
    the complete spherical quarter arc runs from 0 to 1. Values are turns. -/
noncomputable def segment (k : Q) (s t : ℝ) : UnitAddCircle :=
  ((liftTurns k:ℝ)*(t-s)/4 : ℝ)

theorem continuous_segment (k : Q) : Continuous (fun p : ℝ × ℝ => segment k p.1 p.2) := by
  unfold segment
  fun_prop

theorem subdivide (k : Q) (r s t : ℝ) : segment k r s+segment k s t=segment k r t := by
  rw [segment,segment,segment,←AddCircle.coe_add]
  congr 1
  ring

theorem retrace (k : Q) (s t : ℝ) : segment k t s= -segment k s t := by
  rw [segment,segment,←AddCircle.coe_neg]
  congr 1
  ring

theorem full (k : Q) : segment k 0 1=ZMod.toAddCircle k := by
  rw [← reduction k,ZMod.toAddCircle_intCast,reduction]
  simp [segment]

theorem reverse_label {k : Q} (h : k≠2) (s t : ℝ) : segment (-k) s t=segment k t s := by
  rw [segment,segment,(odd_except_half k).mpr h,Int.cast_neg]
  congr 1
  ring

theorem terminal_safe {n : Bool} {b : Word} {z : Chart} (h : fits n b z) (p : Port) (i : Fin 3) :
    lid z p i≠2 := by
  rw [lid_read h]
  cases n <;> cases b p <;> fin_cases i <;> decide

/-- Vertex reversal exchanges ab with bc, and preserves the ac slot, in
    all three cases reversing the directed edge. -/
def oppositeSlot : Fin 3 → Fin 3 := ![1,0,2]

theorem seam_subarc {b : Word} {l r : Chart} (hr : fits true b r) (i j : Port)
    (seamEq : lid l i=reverse (lid r j)) (k : Fin 3) (s t : ℝ) :
    segment (lid l i k) s t=segment (lid r j (oppositeSlot k)) t s := by
  have h : lid l i k= -(lid r j (oppositeSlot k)) := by
    have eq := congrFun seamEq k
    fin_cases k <;> exact eq
  rw [h]
  exact reverse_label (terminal_safe hr j _) s t

noncomputable def phases (e : Cochain) : Edges UnitAddCircle where
  horizontal x y := ZMod.toAddCircle (e.horizontal x y)
  vertical x y := ZMod.toAddCircle (e.vertical x y)
  diagonal x y := ZMod.toAddCircle (e.diagonal x y)

theorem circulation (e : Cochain) (x y : Bool) :
    (measure (phases e)).lower x y=ZMod.toAddCircle ((measure e).lower x y) ∧
    (measure (phases e)).upper x y=ZMod.toAddCircle ((measure e).upper x y) := by
  cases y <;> simp [phases,KleinOctantFaceCochain.measure]

theorem driven (u : Controls) (x y : Bool) :
    (measure (phases (drive u))).lower x y=ZMod.toAddCircle ((profile u).lower x y) ∧
    (measure (phases (drive u))).upper x y=ZMod.toAddCircle ((profile u).upper x y) := by
  simpa only [(realizes u).1] using circulation (drive u) x y

end D5.S3.Geometry.AngularReadouts.KleinOctantSubarcTransport
