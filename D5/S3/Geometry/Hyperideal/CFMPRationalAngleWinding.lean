/- GID: D5/S3/Geometry/Hyperideal/CFMPRationalAngleWinding
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/CFMPRationalAngleWinding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Geometry/Hyperideal/CFMPRationalAngleWinding.literal_mixed_surrogate_prefix_angles; instance=D5/S3/Geometry/Hyperideal/CFMPRationalAngleWinding.literalMixedPasses; result=D5/S3/Geometry/Hyperideal/CFMPRationalAngleWinding.literal_mixed_surrogate_prefix_angles
   digest: Exact bounded-prefix winding certificates on the 160-tetrahedron CFMP splice. -/

import D5.S3.Geometry.Hyperideal.RationalAngleWinding
import D5.S3.Geometry.Hyperideal.CFMPConnectedMixedCapObstruction

/-!
# Exact rational angle words in the CFMP splice

The mixed lower test consumes the real owner rows and their first twelve
sectors. The upper words require the stated continuous cosine hypotheses.
-/
namespace CFMPAngleWind
open Real

theorem exact_shared_large :
    ([3783,5423,5423,6691,6691,6691].map (angle 10000)).sum < 2 * π := by
  apply (exact_cutoff (by decide) (by simp)).2
  decide

theorem exact_shared_small :
    ([3343,3343,3343,3343,3343,3343,3343,3343,2683,2683].map (angle 10000)).sum < 2 * π := by
  apply (exact_cutoff (by decide) (by simp)).2
  decide


private theorem upperShiftExact (p n g e : ℤ) (_hp : 0 < p)
    (hn : 0 < n) (hg : 0 < g)
    (hm : 0 < 1000*((10000:ℤ)^2-p^2)+e*((10000:ℤ)^2+p^2))
    (ht : g*(1000*((10000:ℤ)^2-p^2)+e*((10000:ℤ)^2+p^2))^2 <
      n^2*(1000*((10000:ℤ)^2+p^2))^2) :
    cos (angle 10000 p) + (e : ℝ) / 1000 < (n : ℝ) / √(g : ℝ) := by
  rw [cos_angle_exact (by decide)]
  norm_num
  rw [← show (10000 : ℝ)^2 = 100000000 by norm_num]
  let v : ℝ := 10000^2-(p : ℝ)^2
  let r : ℝ := 10000^2+(p : ℝ)^2
  have hr : 0 < r := by dsimp [r]; positivity
  have he : v/r + (e : ℝ)/1000 = (1000*v + (e : ℝ)*r)/(1000*r) := by
    field_simp
  change v/r + (e : ℝ)/1000 < (n : ℝ)/√(g : ℝ)
  rw [he]
  apply cosine_upper_test (by exact_mod_cast hn) (by exact_mod_cast hg) _ (by positivity)
  · dsimp [v,r]
    exact_mod_cast ht
  · dsimp [v,r]
    exact_mod_cast hm

theorem largeSectorExactChecks :
    cos (angle 10000 3783) < (34670000 : ℝ) / √2139062500000000 ∧
    cos (angle 10000 5423) < (18920000 : ℝ) / √1202500000000000 ∧
    cos (angle 10000 6691) < (9920000 : ℝ) / √676000000000000 := by
  constructor
  · simpa using (upperShiftExact 3783 34670000 2139062500000000 0
      (by decide) (by decide) (by decide) (by decide) (by decide))
  constructor
  · simpa using (upperShiftExact 5423 18920000 1202500000000000 0
      (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa using (upperShiftExact 6691 9920000 676000000000000 0
      (by decide) (by decide) (by decide) (by decide) (by decide))

theorem smallSectorExactChecks :
    cos (angle 10000 3343) + (1 : ℝ)/1000 < 4 / √25 ∧
    cos (angle 10000 2683) + (1 : ℝ)/1000 < 25 / √832 := by
  constructor
  · simpa using (upperShiftExact 3343 4 25 1
      (by decide) (by decide) (by decide) (by decide) (by decide))
  · simpa using (upperShiftExact 2683 25 832 1
      (by decide) (by decide) (by decide) (by decide) (by decide))

theorem sum_atMostAngleWord {D : ℤ} (hD : 0 < D) {angles : List ℝ} {ps : List ℤ}
    (h : List.Forall₂ (fun θ p => 0 < p ∧ θ ≤ π ∧ cos (angle D p) ≤ cos θ) angles ps) :
    angles.sum ≤ (ps.map (angle D)).sum := by
  induction h with
  | nil => simp
  | @cons θ p ts ps hp _ ih =>
    simp only [List.map_cons, List.sum_cons]
    apply add_le_add _ ih
    by_contra! ht
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (angle_range hD hp.1).1.le hp.2.1 ht
    exact (not_lt_of_ge hp.2.2) hc

theorem actual_large_cutoff {angles : List ℝ}
    (h : List.Forall₂ (fun θ p => 0 < p ∧ θ ≤ π ∧ cos (angle 10000 p) ≤ cos θ)
      angles [3783,5423,5423,6691,6691,6691]) : angles.sum < 2 * π :=
  (sum_atMostAngleWord (by decide) h).trans_lt exact_shared_large

theorem actual_small_cutoff {angles : List ℝ}
    (h : List.Forall₂ (fun θ p => 0 < p ∧ θ ≤ π ∧ cos (angle 10000 p) ≤ cos θ)
      angles [3343,3343,3343,3343,3343,3343,3343,3343,2683,2683]) : angles.sum < 2 * π :=
  (sum_atMostAngleWord (by decide) h).trans_lt exact_shared_small

end CFMPAngleWind

namespace CFMPAngleWind
noncomputable section
open Real
open CFMPMixedSplice

def rationalDirections : List (List Nat × ℤ) := [([29,29,29,29,29],3271), ([29,29,29,29,34],3136), ([29,29,29,29,60],2592), ([29,29,29,34,29],3136), ([29,29,29,60,29],2592), ([29,29,29,60,34],2570), ([29,29,29,60,60],2409), ([29,29,34,29,29],3136), ([29,29,60,29,29],2592), ([29,29,60,29,34],2509), ([29,29,60,29,60],2156), ([29,60,29,29,29],2592), ([29,60,29,29,60],1016), ([29,60,29,60,29],2156), ([29,60,29,60,60],1016), ([29,60,60,29,29],2409), ([29,60,60,29,60],1016), ([34,29,29,29,29],4080), ([34,29,60,29,29],3242), ([60,29,29,29,29],6896), ([60,29,29,29,60],5529), ([60,29,29,60,29],5529), ([60,29,34,29,29],6616), ([60,29,60,29,29],5529), ([60,60,29,29,29],5529), ([60,60,29,29,60],3535)]

def lowerCorner (x a b c d p : ℤ) : Bool :=
  let n := 20*(a*c+b*d)+x*(a*d+b*c)-20*(x*x-400)
  let g := ga x a b * ga x c d
  let v := 10000^2-p^2
  let r := 10000^2+p^2
  decide (0 < p ∧ 0 < v ∧ 0 < g ∧ (n ≤ 0 ∨ n*n*r*r < v*v*g))

def validateRational (w : List Nat × ℤ) : Bool :=
  let (cs,p) := w
  match cs.map Int.ofNat with
  | [x,a,b,c,d] =>
      (choices a).all fun i => (choices b).all fun j =>
      (choices c).all fun k => (choices d).all fun l => lowerCorner x i j k l p
  | _ => false

theorem rational_pattern_checks :
    rationalDirections.length = 26 ∧ rationalDirections.all validateRational = true := by decide

def directionLookup (w : List Nat) : ℤ :=
  ((rationalDirections.find? fun a => a.1 == w).map Prod.snd).getD 0

def ownerWord (a b : Nat) (row : List Nat) : List ℤ :=
  ((row.flatMap fun t => [t,faceMove b t]).take 12).map fun t => directionLookup (capWord 3 a b t)

def ownerPasses (word : List ℤ) : Bool :=
  let ds := word.map (direction 10000)
  let c := countG (1,0) ds
  (word.all fun p => decide (0 < p)) && decide
    (2 ≤ c ∧ (2 < c ∨ 0 < (finishG (1,0) ds).2))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 50000 in
theorem literalMixedPasses :
    orbitRows.length = 25 ∧
    (orbitRows.all fun (a,b,row) => ownerPasses (ownerWord a b row)) = true := by decide

theorem verified_word_above {word : List ℤ} (h : ownerPasses word = true) :
    2 * π < (word.map (angle 10000)).sum := by
  have hp := Bool.and_eq_true_iff.mp h
  have hv := of_decide_eq_true hp.2
  apply above_two_of_count (by decide) _ hv.1 hv.2
  intro v hv
  exact of_decide_eq_true (List.all_eq_true.mp hp.1 v hv)

theorem literal_mixed_surrogate_prefix_angles (a b : Nat) (row : List Nat)
    (hm : (a,b,row) ∈ orbitRows) :
    2 * π < ((ownerWord a b row).map (angle 10000)).sum := by
  apply verified_word_above
  exact (List.all_eq_true.mp literalMixedPasses.2) (a,b,row) hm


end
end CFMPAngleWind
