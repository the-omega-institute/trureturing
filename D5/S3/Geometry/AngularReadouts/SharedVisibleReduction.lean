/- GID: D5/S3/Geometry/AngularReadouts/SharedVisibleReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SharedVisibleReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Canceling both odd factors in the shared connector leaves twice the original coloring count as the least residue. -/
import D5.S3.Geometry.AngularReadouts.SharedColorConnector
import Mathlib.Data.Nat.Log

namespace D5.S3.Geometry.AngularReadouts.SharedVisibleReduction
open VisibleGraphWalk SharedColorConnector VisibleWalkThreeColor VisibleGateResidue RawGateColorCount
open RawThreeColorPalette DiagonalSlotWiring
set_option autoImplicit false
variable {n : ℕ}

def repeats (n : ℕ) := Nat.log 8 (2*3^n)+1

theorem repeats_bound (n : ℕ) : 8^(repeats n-1) ≤ 2*3^n ∧ 2*3^n < 8^repeats n := by
  unfold repeats
  exact ⟨Nat.pow_log_le_self _ (by positivity),Nat.lt_pow_succ_log_self (by decide) _⟩

abbrev steps (es : Edges n) := repeats n * period es
def windows (es : Edges n) := ties (timeline (pos es) (walk es) (repeats n))
  (firstVisit (walk es) (covers es) (show 0<repeats n by unfold repeats; omega))
def checks (es : Edges n) := SlotVisibleFrame.compile (steps es) (windows es)
noncomputable def records (es : Edges n) := (UnrestrictedSlotWindows.histories (3*steps es) (checks es)).card

theorem resources (es : Edges n) :
    3*steps es = 36*repeats n*(1+n+es.length) ∧ (checks es).length=3*steps es+1 := by
  constructor
  · rw [steps,period,size]; ring
  · rw [checks,SlotVisibleFrame.window_count,windows,tie_count]; unfold steps; omega

theorem rooted_count (es : Edges n) : Nat.card (Rooted (pos es) (walk es)) =
    (2*Nat.card (Three es))*3^(1+3*n) := by
  have sites : Fintype.card (Sites n)=2+3*n := by simp [Sites,Nat.mul_comm]
  rw [fiber (pos es) (walk es) (SharedColorConnector.reciprocal es),SharedColorConnector.count,sites,
    show 2+3*n-1=1+3*n by omega]

def multiplier (es : Edges n) := 7^(3*steps es)*3^(1+3*n)

theorem congruence (es : Edges n) : records es ≡ multiplier es*(2*Nat.card (Three es)) [MOD 8^repeats n] := by
  have h := VisibleGateResidue.residue (pos es) (walk es) _ (first_rep (pos es) (walk es) (covers es)
    (show 0<repeats n by unfold repeats; omega))
  change records es ≡ 343^(steps es)*_ [MOD 8^repeats n] at h
  rw [rooted_count,show (343:ℕ)^steps es=7^(3*steps es) by rw [pow_mul 7 3 (steps es)]; rfl] at h
  simpa only [multiplier,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

theorem scaled (es : Edges n) : unscale (multiplier es) (8^repeats n) (records es)=2*Nat.card (Three es) := by
  classical
  refine unscale_eq ?_ (congruence es) ?_
  · apply Nat.Coprime.pow_right
    exact Nat.Coprime.mul_left ((by decide : Nat.Coprime 7 8).pow_left _)
      ((by decide : Nat.Coprime 3 8).pow_left _)
  · have small : Nat.card (Three es) ≤ 3^n := by
      simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] using
        (Fintype.card_subtype_le (fun c : Fin n → Fin 3 => Valid es c))
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 small) (repeats_bound n).2

theorem reduction (es : Edges n) :
    unscale (multiplier es) (8^repeats n) (records es) / 2 = Nat.card (Three es) := by
  rw [scaled,Nat.mul_div_cancel_left _ (by decide)]

end D5.S3.Geometry.AngularReadouts.SharedVisibleReduction
