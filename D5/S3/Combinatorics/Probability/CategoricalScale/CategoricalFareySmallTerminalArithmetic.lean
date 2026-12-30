/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallTerminalArithmetic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareySmallTerminalArithmetic
   mirror-E: none(waiver:small-farey-terminal-height-certificate)
   anchors: []
   utility: none
   digest: Exact finite normalized height arithmetic under actual small nonprimitive vertex caps. -/
import D5.S3.Combinatorics.Probability.CategoricalFareySmallScale
set_option autoImplicit false
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareySmallTerminalArithmetic
open D5.S3.Combinatorics.Probability.CategoricalFareySmallScale

/-- Finite exact normalized height inputs. The second variable is bounded
dependently by cap/h, so only actual admissible product-bounded pairs
are checked, rather than a large Cartesian square. -/
private def SmallHeightCheck (B j : ℕ) : Prop :=
  let Z := smallDenCap B j
  ∀ h : Fin (Z+1),0<h.val→
    ∀ W : Fin (Z/h.val+1),0<W.val→
    (h.val=1→W.val*W.val/2-W.val≤smallThreshold B) ∧
    (h.val=2→(j+1:ℤ)*(h.val:ℤ)*(W.val:ℤ)/2+2*((W.val:ℤ)-1)*((W.val:ℤ)-2)-1≤(smallThreshold B:ℤ)) ∧
    (3≤h.val→(j+1:ℤ)*(h.val:ℤ)*(W.val:ℤ)+(h.val:ℤ)*((((W.val:ℤ)-1)*((W.val:ℤ)-2))-1)≤(smallThreshold B:ℤ))

local instance (B j : ℕ) : Decidable (SmallHeightCheck B j) := by
  unfold SmallHeightCheck
  infer_instance

private def SmallBoundedCheck (B : ℕ) : Prop :=
  ∀ j : Fin 6,2≤j.val→2^j.val≤B→SmallHeightCheck B j.val

local instance (B : ℕ) : Decidable (SmallBoundedCheck B) := by
  unfold SmallBoundedCheck
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check8 : SmallBoundedCheck 8 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check9 : SmallBoundedCheck 9 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check10 : SmallBoundedCheck 10 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check11 : SmallBoundedCheck 11 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check12 : SmallBoundedCheck 12 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check13 : SmallBoundedCheck 13 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check14 : SmallBoundedCheck 14 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check15 : SmallBoundedCheck 15 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check16 : SmallBoundedCheck 16 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check17 : SmallBoundedCheck 17 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check18 : SmallBoundedCheck 18 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check19 : SmallBoundedCheck 19 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check20 : SmallBoundedCheck 20 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check21 : SmallBoundedCheck 21 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check22 : SmallBoundedCheck 22 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check23 : SmallBoundedCheck 23 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check24 : SmallBoundedCheck 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check25 : SmallBoundedCheck 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check26 : SmallBoundedCheck 26 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check27 : SmallBoundedCheck 27 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check28 : SmallBoundedCheck 28 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check29 : SmallBoundedCheck 29 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check30 : SmallBoundedCheck 30 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check31 : SmallBoundedCheck 31 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check32 : SmallBoundedCheck 32 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check33 : SmallBoundedCheck 33 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check34 : SmallBoundedCheck 34 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check35 : SmallBoundedCheck 35 := by decide

set_option maxHeartbeats 1000000 in
private theorem bounded_check (B : ℕ) (hB : 8≤B) (hB' : B≤35) : SmallBoundedCheck B := by
  interval_cases B <;> first
    | exact check8
    | exact check9
    | exact check10
    | exact check11
    | exact check12
    | exact check13
    | exact check14
    | exact check15
    | exact check16
    | exact check17
    | exact check18
    | exact check19
    | exact check20
    | exact check21
    | exact check22
    | exact check23
    | exact check24
    | exact check25
    | exact check26
    | exact check27
    | exact check28
    | exact check29
    | exact check30
    | exact check31
    | exact check32
    | exact check33
    | exact check34
    | exact check35

/-- Exact finite terminal arithmetic under the actual nonprimitive
vertex envelope for determinant caps eight through thirty-five.
All allowed normalized heights are checked, including the special
dimension-two cap-eight and the shared-content half caps. -/
theorem small_terminal_arithmetic (B j h W m : ℕ) (hB : 8≤B) (hB' : B≤35)
    (hj : 2≤j) (hdim : 2^j≤B) (hh : 0<h) (hW : 0<W)
    (hcap : h*W≤smallDenCap B j) (hm : smallThreshold B≤m) :
    (h=1→W*W/2-W≤m) ∧
    (h=2→(j+1:ℤ)*(h:ℤ)*(W:ℤ)/2+2*((W:ℤ)-1)*((W:ℤ)-2)-1≤(m:ℤ)) ∧
    (3≤h→(j+1:ℤ)*(h:ℤ)*(W:ℤ)+(h:ℤ)*((((W:ℤ)-1)*((W:ℤ)-2))-1)≤(m:ℤ)) := by
  have hj5 : j≤5 := by
    by_contra! H
    have HP := Nat.pow_le_pow_right (by omega : 0<2) (show 6≤j by omega)
    norm_num at HP
    omega
  have hhZ : h≤smallDenCap B j := by
    have H := Nat.mul_le_mul_left h (show 1≤W by omega)
    simpa using H.trans hcap
  have hWZ : W≤smallDenCap B j/h := (Nat.le_div_iff_mul_le hh).mpr (by simpa [mul_comm] using hcap)
  have H : SmallHeightCheck B j := (bounded_check B hB hB') ⟨j,by omega⟩ hj hdim
  unfold SmallHeightCheck at H
  have H' := H ⟨h,by change h<smallDenCap B j+1; omega⟩ hh
    ⟨W,by change W<smallDenCap B j/h+1; omega⟩ hW
  have hmZ : (smallThreshold B:ℤ)≤m := by exact_mod_cast hm
  exact ⟨fun h1=>(H'.1 h1).trans hm,fun h2=>(H'.2.1 h2).trans hmZ,fun h3=>(H'.2.2 h3).trans hmZ⟩

#print axioms small_terminal_arithmetic
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareySmallTerminalArithmetic
