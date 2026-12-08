/- GID: D5/S3/Geometry/AngularReadouts/VisibleGraphReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/VisibleGraphReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On arbitrary explicit edge lists one count of distinct unfiltered unit-weight visible records recovers the full three-coloring count using modular arithmetic and exact integer division. -/
import D5.S3.Geometry.AngularReadouts.VisibleGraphWalk

namespace D5.S3.Geometry.AngularReadouts.VisibleGraphReduction
open VisibleGraphWalk VisibleColorConnector VisibleWalkThreeColor VisibleGateResidue
open RawGateColorCount RawThreeColorPalette DiagonalSlotWiring
set_option autoImplicit false
variable {n : ℕ}

def repeats (n : ℕ) := 2*(2+4*n)+1
abbrev steps (es : Edges n) := repeats n * period es
def windows (es : Edges n) := ties (timeline (pos es) (tour es) (repeats n))
  (firstVisit (tour es) (onto es) (show 0<repeats n by unfold repeats; omega))
def checks (es : Edges n) := SlotVisibleFrame.compile (steps es) (windows es)
noncomputable def records (es : Edges n) := (UnrestrictedSlotWindows.histories (3*steps es) (checks es)).card

theorem resources (es : Edges n) :
    3*steps es=3*(2*(2+4*n)+1)*(12*(1+n+es.length)) ∧
    (checks es).length=3*steps es+1 := by
  constructor
  · simp only [steps,period,size,repeats,Nat.mul_assoc]
  · rw [checks,SlotVisibleFrame.window_count,windows,tie_count]; unfold steps; omega

private theorem vertex_count : Fintype.card (VisibleColorConnector.Vertex n)=2+4*n := by
  simp [VisibleColorConnector.Vertex,Nat.mul_comm]

private theorem lift_count (es : Edges n) :
    Nat.card (Ternary (pos es) (tour es))=2^(n+1)*Nat.card (Three es) := by
  let e : Ternary (pos es) (tour es) ≃ Assignments es :=
    Equiv.subtypeEquivProp (funext (fun c => propext (ternary_iff es c)))
  exact (Nat.card_congr e).trans (VisibleColorConnector.count es)

theorem scaled (es : Edges n) : decode (3*steps es) (repeats n) (records es)=
    3^(1+4*n)*(2^(n+1)*Nat.card (Three es)) := by
  classical
  have large : Nat.card (VisibleGateResidue.Rooted (pos es) (tour es))<8^repeats n := by
    have h := Fintype.card_subtype_le (fun c : VisibleColorConnector.Vertex n → Fin 9 =>
      c (visit (pos es) (tour es) 0)=1 ∧ Good (pos es) (tour es) c)
    have small : Nat.card (VisibleGateResidue.Rooted (pos es) (tour es)) ≤ 9^(2+4*n) := by
      simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,vertex_count] using h
    have pow := Nat.pow_le_pow_left (show 9≤8^2 by decide) (2+4*n)
    have posPow : 0<8^(2*(2+4*n)) := by positivity
    rw [← pow_mul] at pow
    unfold repeats
    rw [pow_succ]
    omega
  have h := VisibleGateResidue.residue (pos es) (tour es) _ (first_rep (pos es) (tour es) (onto es)
    (show 0<repeats n by unfold repeats; omega))
  change records es ≡ 343^(steps es)*_ [MOD 8^repeats n] at h
  rw [show (343:ℕ)^steps es=7^(3*steps es) by rw [pow_mul 7 3 (steps es)]; rfl] at h
  rw [decode_eq h large,fiber (pos es) (tour es) (reciprocal es),vertex_count,lift_count,
    show 2+4*n-1=1+4*n by omega,Nat.mul_comm]

theorem reduction (es : Edges n) :
    decode (3*steps es) (repeats n) (records es)/(3^(1+4*n)*2^(n+1))=Nat.card (Three es) := by
  rw [scaled,← Nat.mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]

end D5.S3.Geometry.AngularReadouts.VisibleGraphReduction
