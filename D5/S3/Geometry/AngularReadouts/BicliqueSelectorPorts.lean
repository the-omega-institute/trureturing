/- GID: D5/S3/Geometry/AngularReadouts/BicliqueSelectorPorts
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliqueSelectorPorts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six physical ports exclude any specified Boolean and ternary pair with one extension on every allowed pair. A separate two-Boolean port counts graph independent sets without cancellation. -/
import D5.S3.Geometry.AngularReadouts.BicliquePairPorts
import D5.S3.Geometry.AngularReadouts.BicliqueIncidenceWeights

namespace D5.S3.Geometry.AngularReadouts.BicliqueSelectorPorts
open BicliquePairPorts GapStarEdges BicliqueSupportWindows MvPolynomial
set_option autoImplicit false
variable {m n : ℕ} {R : Type} [CommSemiring R]

private def stepName (d : Fin 5) : FreeSlotPolynomial.Name := ⟨(0,⟨d.val,by omega⟩),by decide +revert⟩
private def named (a b : Fin 5) : Names := (some (stepName a),some (stepName b))
private def pair (a b c d : Fin 5) (y z : Z) : Port :=
  ⟨named a b,named c d,fun x => decide (x=y ∨ x=z)⟩

def bit (a : Bool) : Z := if a then 2 else 0
def position (p : Fin 3) : Z := ⟨p.val,by omega⟩

def exclude : Bool → Fin 3 → Port
  | false,0 => pair 1 3 2 4 4 6
  | false,1 => pair 2 3 1 2 1 7
  | false,2 => pair 0 4 1 4 4 6
  | true,0 => pair 0 4 1 4 5 7
  | true,1 => pair 2 3 1 2 1 4
  | true,2 => pair 1 3 2 4 5 7

theorem table : ∀ b t a s, (exclude b t).count (bit a) (position s) = if a=b ∧ s=t then 0 else 1 := by decide

def conflict : Port := pair 1 1 2 2 0 7

theorem conflict_table : ∀ a b, conflict.count (bit a) (bit b) = if a && b then 0 else 1 := by decide

def weight (w : R) (x : Z) : R := if x=0 then 1 else if x=2 then w else 0

theorem weight_expand (r : R) (x : Z) : weight r x = ∑ b : Bool, if x=bit b then (if b then r else 1) else 0 := by
  rw [Fintype.sum_bool]
  by_cases h : x=0 <;> simp [weight,bit,h]

def conflicts (es : Fin n → Fin m × Fin m) (distinct : ∀ j, (es j).1≠(es j).2) (j : Fin n) : Column m :=
  ⟨conflict,(es j).1,(es j).2,distinct j⟩

open scoped Classical in
theorem independent [Algebra ℚ R] (es : Fin n → Fin m × Fin m) (distinct : ∀ j, (es j).1≠(es j).2)
    (w : Fin m → R) :
    let cs := conflicts es distinct
    aeval (assignment cs (fun i => weight (w i))) (StarResiduePolynomial.polynomial (windows (labels cs))) =
      ∑ a : {a : Fin m → Bool // BicliqueIncidenceWeights.Independent es a}, ∏ i, if a.val i then w i else 1 := by
  dsimp only
  rw [evaluate]
  simp only [weight_expand]
  rw [BicliqueSupportSum.expand bit (fun i b => if b then w i else 1)]
  let W (a : Fin m → Bool) := ∏ i, if a i then w i else 1
  trans ∑ a, if BicliqueIncidenceWeights.Independent es a then W a else 0
  · apply Finset.sum_congr rfl
    intro a _
    simp only [Function.comp_apply,conflicts,conflict_table,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    by_cases h : BicliqueIncidenceWeights.Independent es a
    · simp [W,h,h _]
    · obtain ⟨j,hj⟩ := not_forall.mp h
      have both := Classical.not_not.mp hj
      rw [ite_eq_right h,Finset.prod_eq_zero (Finset.mem_univ j) (by simp [both.1,both.2]),mul_zero]
  · rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun _ => by simp) W

end D5.S3.Geometry.AngularReadouts.BicliqueSelectorPorts
