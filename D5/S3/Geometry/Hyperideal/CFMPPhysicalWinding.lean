/- GID: D5/S3/Geometry/Hyperideal/CFMPPhysicalWinding
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/CFMPPhysicalWinding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Geometry/Hyperideal/CFMPPhysicalWinding.literal_physical_prefix_angles; instance=D5/S3/Geometry/Hyperideal/CFMPPhysicalWinding.literalPhysicalPasses; result=D5/S3/Geometry/Hyperideal/CFMPPhysicalWinding.literal_physical_prefix_angles
   digest: Exact strict full-turn lower bound with true face-row words of the original 160-tet carrier. -/

import D5.S3.Geometry.Hyperideal.CFMPRationalAngleWinding
import D5.S3.Geometry.Hyperideal.CFMPPhysicalCorner
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace CFMPPhysicalWind
noncomputable section
open Real CFMPMixedSplice CFMPAngleWind

def physicalDirections : List (List Nat × ℤ) := [([29,29,29,29,29],3271), ([29,29,29,29,34],3136), ([29,29,29,29,60],2592), ([29,29,29,34,29],3136), ([29,29,29,60,29],2592), ([29,29,29,60,34],2570), ([29,29,29,60,60],2409), ([29,29,34,29,29],3136), ([29,29,60,29,29],2592), ([29,29,60,29,34],2509), ([29,29,60,29,60],2156), ([29,60,29,29,29],2592), ([29,60,29,29,60],1016), ([29,60,29,60,29],2156), ([29,60,29,60,60],1016), ([29,60,60,29,29],2409), ([29,60,60,29,60],1016), ([34,29,29,29,29],4080), ([34,29,29,60,29],3242), ([60,29,29,29,29],6896), ([60,29,29,29,60],5529), ([60,29,29,60,29],5529), ([60,29,29,34,29],6616), ([60,29,60,29,29],5529), ([60,60,29,29,29],5529), ([60,60,29,29,60],3535)]

/-- A true face-row grouping uses the lengths in opposite faces through the
target edge. The frozen tuple groups by physical endpoint instead. -/
def trueFaceOrder : List Nat → List Nat
  | [x,a,b,d,e] => [x,a,d,b,e]
  | xs => xs

theorem physical_winding_corner_checks :
    physicalDirections.length = 26 ∧ physicalDirections.all validateRational = true := by decide

def physicalLookup (w : List Nat) : ℤ :=
   ((physicalDirections.find? fun a => a.1 == w).map Prod.snd).getD 0

def physicalOwnerWord (a b : Nat) (row : List Nat) : List ℤ :=
   ((row.flatMap fun t => [t,faceMove b t]).take 12).map
      fun t => physicalLookup (trueFaceOrder (capWord 3 a b t))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 50000 in
theorem literalPhysicalPasses :
    orbitRows.length = 25 ∧
    (orbitRows.all fun (a,b,row) => ownerPasses (physicalOwnerWord a b row)) = true := by decide

/-- All the original owner rows pass a strict full turn in the actual face order.
This certificate is the finite winding supplier; geometric full-box transfer
and the co-volume gluing are not asserted by this declaration. -/
theorem literal_physical_prefix_angles (a b : Nat) (row : List Nat)
    (hm : (a,b,row) ∈ orbitRows) :
    2 * π < ((physicalOwnerWord a b row).map (angle 10000)).sum := by
  apply verified_word_above
  exact (List.all_eq_true.mp literalPhysicalPasses.2) (a,b,row) hm

#print axioms physical_winding_corner_checks
#print axioms literalPhysicalPasses
#print axioms literal_physical_prefix_angles
end
end CFMPPhysicalWind

open Real CFMPAngleWind CFMPMixedSplice CFMPPhysicalCorner CFMPPhysicalWind
namespace CFMPPhysicalLinked

noncomputable def raw (n : ℤ) : ℝ := (n : ℝ) / 20

private theorem intCorner_pass (x a b d e p : ℤ)
    (h : lowerCorner x a b d e p = true) :
    0 < p ∧ 0 ≤ cos (angle 10000 p) ∧
    (cos (angle 10000 p))^2 ≤ 1 ∧
    pass (cos (angle 10000 p)) (raw x) 1 (raw a) (raw b) (raw d) (raw e) := by
  let n := 20*(a*d+b*e)+x*(a*e+b*d)-20*(x*x-400)
  let g := ga x a b * ga x d e
  let v : ℤ := 10000^2-p^2
  let r : ℤ := 10000^2+p^2
  have hs : 0 < p ∧ 0 < v ∧ 0 < g ∧ (n ≤ 0 ∨ n*n*r*r < v*v*g) :=
    of_decide_eq_true h
  have hv : (0:ℝ) < (v : ℝ) := by exact_mod_cast hs.2.1
  have hr : (0:ℝ) < (r : ℝ) := by push_cast [r]; positivity
  have hcos : cos (angle 10000 p) = (v : ℝ) / (r : ℝ) := by
    rw [cos_angle_exact (D := 10000) (by decide)]
    norm_num [v,r]
  have hc : 0 ≤ cos (angle 10000 p) := hcos.symm ▸ (div_pos hv hr).le
  refine ⟨hs.1, hc, ?_, ?_⟩
  · nlinarith only [cos_le_one (angle 10000 p), hc,
      mul_nonneg (sub_nonneg.mpr (cos_le_one (angle 10000 p))) (show 0 ≤ 1 + cos (angle 10000 p) by linarith)]
  have hP : linP (raw x) 1 (raw a) (raw b) (raw d) (raw e) = (n : ℝ) / 8000 := by
    unfold linP raw n
    push_cast
    ring
  have hQ : linkQ (raw x) (raw a) (raw b) * linkQ (raw x) (raw d) (raw e) = (g : ℝ) / 64000000 := by
    unfold linkQ raw g ga
    push_cast
    ring
  unfold pass gap
  rw [hP,hQ,hcos]
  rcases hs.2.2.2 with ht | ht
  · left
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ht) (by norm_num)
  · right
    have hz : (n:ℝ)*(n:ℝ)*(r:ℝ)*(r:ℝ) < (v:ℝ)*(v:ℝ)*(g:ℝ) := by exact_mod_cast ht
    apply sub_nonneg.mpr
    have hd : 0 < (r:ℝ)^2 * 64000000 := by positivity
    rw [div_pow, div_pow]
    -- Cancel the common positive square of 20³.
    rw [div_mul_div_comm]
    norm_num
    apply (div_le_div_iff₀ (by norm_num) hd).mpr
    nlinarith only [hz]

private def pick (n : ℤ) (i : Bool) : ℤ := if i then n else 20

private theorem pick_mem (n : ℤ) (i : Bool) : pick n i ∈ choices n := by
  cases i <;> simp [pick,choices]

private theorem raw_pick (n : ℤ) (i : Bool) : raw (pick n i) = edgeEnd (raw n) i := by
  cases i <;> norm_num [pick,raw,edgeEnd]

/-- The public 26-by-16 exact table is consumed by the continuous physical box bound. -/
theorem physical_sector_angle_lower (x A B D E : ℕ) (p : ℤ)
    (hmem : ([x,A,B,D,E], p) ∈ physicalDirections)
    (o a b d e : ℝ) (hx : 1 ≤ raw x) (ho : 1 ≤ o)
    (ha : 1 ≤ a ∧ a ≤ raw A) (hb : 1 ≤ b ∧ b ≤ raw B)
    (hd : 1 ≤ d ∧ d ≤ raw D) (he : 1 ≤ e ∧ e ≤ raw E) :
    angle 10000 p ≤ arccos (linP (raw x) o a b d e /
       sqrt (linkQ (raw x) a b * linkQ (raw x) d e)) := by
  have hh := List.all_eq_true.mp physical_winding_corner_checks.2 _ hmem
  change ((choices A).all fun i => (choices B).all fun j =>
    (choices D).all fun k => (choices E).all fun l => lowerCorner x i j k l p) = true at hh
  have H (i j k l : Bool) :=
    intCorner_pass x (pick A i) (pick B j) (pick D k) (pick E l) p
      (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
        (List.all_eq_true.mp hh _ (pick_mem A i)) _ (pick_mem B j)) _
        (pick_mem D k)) _ (pick_mem E l))
  have base := H false false false false
  have H' (i j k l : Bool) : pass (cos (angle 10000 p)) (raw x) 1
      (edgeEnd (raw A) i) (edgeEnd (raw B) j) (edgeEnd (raw D) k) (edgeEnd (raw E) l) := by
    simpa only [raw_pick] using (H i j k l).2.2.2
  have hcos := physical_corner_box_bound (cos (angle 10000 p)) (raw x) o a b d e
    (raw A) (raw B) (raw D) (raw E) base.2.1 base.2.2.1 hx ho ha hb hd he H'
  have hAngle := angle_range (D := 10000) (by decide) base.1
  simpa only [arccos_cos hAngle.1.le hAngle.2.le] using Real.arccos_le_arccos hcos

#print axioms physical_sector_angle_lower
end CFMPPhysicalLinked
