/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATEuclideanQuotients
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATEuclideanQuotients
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the finite Euclidean quotient sequence of a nonnegative rational. Bound its length by twice the binary denominator length and bound the product of digit sizes. -/
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATEuclideanQuotients
set_option autoImplicit false

def digits (a b : ℕ) : List ℕ :=
  if _hb : b=0 then [] else a/b :: digits b (a%b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _hb)

private theorem twice_mod (b r : ℕ) (hr : 0<r) (hb : r<b) : 2*(b%r)<b := by
  have small := Nat.mod_lt b hr
  have quotient : 1≤b/r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have decomp := Nat.mod_add_div b r
  nlinarith [Nat.mul_le_mul_left r quotient]

private theorem steps (h a b : ℕ) (hb : b<2^h) : (digits a b).length≤2*h := by
  induction h generalizing a b with
  | zero =>
    have : b=0 := by simpa using hb
    simp [digits,this]
  | succ h ih =>
    by_cases z : b=0
    · simp [digits,z]
    let r := a%b
    have h₁ : digits a b=a/b :: digits b r := by rw [digits,dite_eq_right z]
    rw [h₁,List.length_cons]
    by_cases zr : r=0
    · simp [zr,digits]; omega
    have h₂ : digits b r=b/r :: digits r (b%r) := by rw [digits,dite_eq_right zr]
    rw [h₂,List.length_cons]
    have shrink := twice_mod b r (Nat.pos_of_ne_zero zr) (Nat.mod_lt _ (Nat.pos_of_ne_zero z))
    rw [pow_succ] at hb
    have := ih r (b%r) (by omega)
    omega

theorem length_bound (a b : ℕ) : (digits a b).length≤2*b.size :=
  steps _ a b (Nat.lt_size_self b)

/-- This product bounds the unreduced continuants built from prefixes of the expansion. -/
def weight (ds : List ℕ) : ℕ := (ds.map (·+1)).prod

theorem weight_pos (ds : List ℕ) : 0<weight ds := by
  induction ds with
  | nil => decide
  | cons a l ih => exact Nat.mul_pos (Nat.succ_pos a) ih

theorem product_bound (a b : ℕ) :
    weight (digits a b)≤2^(digits a b).length*(a+b+1) := by
  by_cases z : b=0
  · simp [z,digits,weight]
  rw [digits,dite_eq_right z]
  let r := a%b
  let q := a/b
  have id : r+b*q=a := Nat.mod_add_div a b
  have hr : r<b := Nat.mod_lt _ (Nat.pos_of_ne_zero z)
  change (q+1)*weight (digits b r)≤2^((digits b r).length+1)*(a+b+1)
  have recur := product_bound b r
  have step : (q+1)*(b+r+1)≤2*(a+b+1) := by
    have hh := Nat.mul_le_mul_left (q+1) (show b+r+1≤2*b by omega)
    nlinarith
  calc
    _ ≤ (q+1)*(2^(digits b r).length*(b+r+1)) := Nat.mul_le_mul_left _ recur
    _ = 2^(digits b r).length*((q+1)*(b+r+1)) := by ring
    _ ≤ 2^(digits b r).length*(2*(a+b+1)) := Nat.mul_le_mul_left _ step
    _ = _ := by rw [pow_succ]; ring
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero z)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATEuclideanQuotients
