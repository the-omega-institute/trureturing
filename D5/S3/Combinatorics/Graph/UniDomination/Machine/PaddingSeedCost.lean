/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingSeedCost
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Seed Cost for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingSeedStart
import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingSeedTest

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace GraphDomination45946.MachinePadding

open Complexity StackProgram

def paddingSeedCost (d m : Nat) :=
  let b := paddingPrimeBound d m
  prepareFieldScanBound d m + selectFieldSizeBound b + installCrossingFrameTime (2*b) b

private theorem paddingPrimeBound_polynomial (d : Nat) : PolynomialBound (paddingPrimeBound d) := by
  have h : PolynomialBound (fun m => 16+d*(16*m+3)) :=
    (PolynomialBound.constant 16).add <|
      (PolynomialBound.constant d).mul <|
        ((PolynomialBound.constant 16).mul PolynomialBound.identity).add (PolynomialBound.constant 3)
  apply PolynomialBound.weaken h
  intro m
  have hs := sourceCutoffNat_le m
  have hmul := Nat.mul_le_mul_left d (show sourceCutoffNat m+2 ≤ 16*m+3 by omega)
  unfold paddingPrimeBound
  omega

private theorem prepareFieldScanBound_polynomial (d : Nat) : PolynomialBound (prepareFieldScanBound d) := by
  have hlinear : PolynomialBound (fun m => 16*m+3) :=
    ((PolynomialBound.constant 16).mul PolynomialBound.identity).add (PolynomialBound.constant 3)
  exact
    (((((StackPower.polynomialBound_time d 1).comp hlinear).add
      ((PolynomialBound.constant 6).mul hlinear)).add
      ((PolynomialBound.constant 13).mul (paddingPrimeBound_polynomial d))).add
      ((PolynomialBound.constant 16).mul PolynomialBound.identity)).add
      (PolynomialBound.constant 135)

private theorem installCrossingFrameBound_polynomial (d : Nat) :
    PolynomialBound (fun m => installCrossingFrameTime (2*paddingPrimeBound d m) (paddingPrimeBound d m)) := by
  have hb := paddingPrimeBound_polynomial d
  have hq := (PolynomialBound.constant 2).mul hb
  exact
    ((((((StackPower.polynomialBound_time 1 2).comp hq).add
      ((StackPower.polynomialBound_time 8 1).comp hq)).add
      ((PolynomialBound.constant 2).mul (hq.pow 2))).add
      ((PolynomialBound.constant 30).mul hq)).add hb).add (PolynomialBound.constant 30)

theorem paddingSeedCost_polynomial (d : Nat) : PolynomialBound (paddingSeedCost d) :=
  ((prepareFieldScanBound_polynomial d).add
    (selectFieldSizeBound_polynomial.comp (paddingPrimeBound_polynomial d))).add
    (installCrossingFrameBound_polynomial d)

private theorem crossingPowerTime_mono (c e : Nat) {m n : Nat} (h : m ≤ n) :
    StackPower.time c e m ≤ StackPower.time c e n := by
  induction e with
  | zero => rfl
  | succ e ih =>
    exact Nat.add_le_add_right (Nat.add_le_add ih
      (Nat.mul_le_mul (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h e)) (by omega))) 8

theorem installCrossingFrameTime_mono {q q' f f' : Nat} (hq : q ≤ q') (hf : f ≤ f') :
    installCrossingFrameTime q f ≤ installCrossingFrameTime q' f' := by
  unfold installCrossingFrameTime
  have h₁ := crossingPowerTime_mono 1 2 hq
  have h₂ := crossingPowerTime_mono 8 1 hq
  have hp := Nat.pow_le_pow_left hq 2
  omega

end GraphDomination45946.MachinePadding
