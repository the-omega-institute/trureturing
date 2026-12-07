/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An exact positive distance from the degeneration face for every solution of the original mixed-cap carrier's cone angle equations. -/

import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualFaceOrder
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPSharpLowerFace
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Tauto

/-!
# The positive lower margin for the actual 160-tetrahedron carrier

The mixed-cap data has 25 shared coordinates and 960 face sectors.
Each existing full-turn solution stays a strict dyadic distance from one
in raw cosh coordinates. The guard is computed from the exact owner
degree. This result neither asserts existence of a common root nor
realizes the native metric gluing.
-/

namespace CFMPPositiveMargin
open CFMPPhysicalCorner CFMPSharpLowerFace

theorem floor_antitone (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    (2-3*(y-1))/(y+1) ≤ (2-3*(x-1))/(x+1) := by
  have hx' : 0 < x+1 := by linarith
  have hy' : 0 < y+1 := by linarith
  apply (div_le_div_iff₀ hy' hx').2
  nlinarith only [hxy]

theorem sector_angle_lt (x o a b d e : ℝ) (k : ℕ)
    (hK : 3 ≤ (2:ℝ)^(k+1)) (hx : 1 ≤ x) (hxy : x ≤ 1+4/((2:ℝ)^(k+1))^2)
    (ho : o ≤ 3) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) :
    Real.arccos (linP x o a b d e / Real.sqrt (linkQ x a b * linkQ x d e)) <
      Real.pi/2^k := by
  apply arccos_dyadic_lower_face _ k hK
  let n : ℝ := 2^(k+1)
  let y : ℝ := 1+4/n^2
  have hn : 3 ≤ n := hK
  have hN : 0 < n^2 := sq_pos_of_pos (by linarith)
  have hU : 4/n^2 ≤ (2:ℝ)/3 := (div_le_iff₀ hN).2 (by nlinarith [sq_nonneg (n-3)])
  have hxy' : x ≤ y := hxy
  have hn₀ : 0 ≤ 2-(x-1)*(3:ℝ) := by dsimp [y] at hxy'; linarith
  have hA := floor_antitone x y hx hxy'
  have hB := sharpLower x o a b d e 3 hx (by norm_num) ho hn₀ ha hb hd he
  have hA' : (2-3*(4/n^2))/(2+4/n^2) ≤ (2-3*(x-1))/(x+1) := by
    convert hA using 2 <;> dsimp [y] <;> ring
  have hB' := hB
  rw [mul_comm (x-1) 3] at hB'
  exact hA'.trans hB'

theorem strict_margin_of_sum {ι : Type} (x : ℝ) (k : ℕ) (sectors : List ι)
    (hK : 3 ≤ (2:ℝ)^(k+1)) (hcap : sectors.length ≤ 2^(k+1))
    (o a b d e : ι → ℝ)
    (hx : 1 ≤ x) (h : ∀ i ∈ sectors, o i ≤ 3 ∧ 1 ≤ a i ∧ 1 ≤ b i ∧ 1 ≤ d i ∧ 1 ≤ e i)
    (hs : 2 * Real.pi ≤ (sectors.map (fun i =>
      Real.arccos (linP x (o i) (a i) (b i) (d i) (e i) /
      Real.sqrt (linkQ x (a i) (b i) * linkQ x (d i) (e i))))).sum) :
    1+4/((2:ℝ)^(k+1))^2 < x := by
  by_contra! hle
  apply (not_lt_of_ge hs)
  apply sum_dyadic_angle_lt_full_turn k _ (by simpa using hcap)
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  obtain ⟨ho, ha, hb, hd, he⟩ := h i hi
  exact sector_angle_lt x _ _ _ _ _ k hK hx hle ho ha hb hd he

end CFMPPositiveMargin

open Real CFMPMixedSplice CFMPPhysicalLinked CFMPPhysicalCorner
open scoped BigOperators
namespace CFMPPositiveCore
noncomputable section

abbrev Keys := Nat × Nat × Nat
abbrev Idx := Fin orbitRows.length
def r (i : Idx) : Nat × Nat × List Nat := orbitRows.get i
def k (R : Nat × Nat × List Nat) : Keys := key R.1 R.2.1 R.2.2.head!
def sectors (R : Nat × Nat × List Nat) : List Nat :=
  R.2.2.flatMap fun t => [t, faceMove R.2.1 t]
def capKey (K : Keys) : Nat := capAt 3 K.1 K.2.1 K.2.2
def capR (R : Nat × Nat × List Nat) : ℝ := CFMPPhysicalLinked.raw (capKey (k R))
def finiteCheck (R : Nat × Nat × List Nat) : Bool :=
  pairs.contains (R.1,R.2.1) &&
  (sectors R).all (fun t => t < 160 && key R.1 R.2.1 t == k R &&
    capAt 3 R.1 R.2.1 t == capKey (k R))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 18000000 in
theorem rowChecks : orbitRows.all finiteCheck = true := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 18000000 in
theorem keysNodup : (orbitRows.map k).Nodup := by decide

def allSectors (a b : Nat) : List Nat :=
  ((orbitRows.filter fun R => R.1 == a && R.2.1 == b).map sectors).flatten

def keyCheck (a b : Nat) : Bool :=
  let ts := allSectors a b
  (List.range 160).all fun t => ts.contains t

set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
theorem kc01 : keyCheck 0 1 = true := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
theorem kc02 : keyCheck 0 2 = true := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
theorem kc03 : keyCheck 0 3 = true := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
theorem kc12 : keyCheck 1 2 = true := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
theorem kc13 : keyCheck 1 3 = true := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
theorem kc23 : keyCheck 2 3 = true := by decide


set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem keyCheck_pairs (a b : Nat) (h : (a,b) ∈ pairs) : keyCheck a b = true := by
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h <;>
    obtain ⟨rfl,rfl⟩ := h
  · exact kc01
  · exact kc02
  · exact kc03
  · exact kc12
  · exact kc13
  · exact kc23

end
end CFMPPositiveCore

open Real CFMPMixedSplice CFMPPhysicalLinked CFMPPhysicalCorner CFMPPositiveCore
open CFMPActualFaceOrder
namespace CFMPFixedCarrier
noncomputable section
open scoped BigOperators

private theorem kinj : Function.Injective (fun i : Idx => k (r i)) := by
  intro i j hij
  apply Fin.ext
  have hi : i.val < (orbitRows.map k).length := by simpa using i.isLt
  have hj : j.val < (orbitRows.map k).length := by simpa using j.isLt
  apply (keysNodup.getElem_inj_iff (hi := hi) (hj := hj)).mp
  simpa [r, List.get_eq_getElem] using hij

private theorem indexPair (i : Idx) : ((r i).1, (r i).2.1) ∈ pairs := by
  have h := List.all_eq_true.mp rowChecks (r i) (List.get_mem _ _)
  exact List.contains_iff_mem.mp ((Bool.and_eq_true_iff.mp h).1)

private theorem rowLocal (i : Idx) (t : Nat) (ht : t ∈ sectors (r i)) :
    t < 160 ∧ key (r i).1 (r i).2.1 t = k (r i) ∧
      capAt 3 (r i).1 (r i).2.1 t = capKey (k (r i)) := by
  have h := List.all_eq_true.mp rowChecks (r i) (List.get_mem _ _)
  have g := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 t ht
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at g
  tauto

private theorem keyLocal (a b t : Nat) (hp : (a,b) ∈ pairs) (ht : t < 160) :
    (∃ i : Idx, k (r i) = key a b t) ∧ capAt 3 a b t = capKey (key a b t) := by
  have H := List.all_eq_true.mp (keyCheck_pairs a b hp) t (List.mem_range.mpr ht)
  have hmem := List.contains_iff_mem.mp H
  obtain ⟨ts,hTs,hts⟩ := List.mem_flatten.mp hmem
  obtain ⟨R,hR,hr⟩ := List.mem_map.mp hTs
  obtain ⟨hR',hpair⟩ := List.mem_filter.mp hR
  have hp' : R.1 = a ∧ R.2.1 = b :=
    ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp hpair).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp hpair).2⟩
  obtain ⟨i,hi⟩ := List.get_of_mem hR'
  have hi' : r i = R := hi
  have hLoc := rowLocal i t (by rw [hi',hr]; exact hts)
  rw [hi',hp'.1,hp'.2] at hLoc
  exact ⟨⟨i,hi' ▸ hLoc.2.1.symm⟩,hLoc.2.2.trans (congrArg capKey hLoc.2.1.symm)⟩

private theorem cap_range (a b t : Nat) :
    1 < raw (capAt 3 a b t) ∧ raw (capAt 3 a b t) ≤ 3 := by
  unfold capAt
  split_ifs <;> norm_num [raw]

def Len (x : Idx → ℝ) (K : Keys) : ℝ := by
  classical
  exact if h : ∃ i : Idx, k (r i) = K then x (Classical.choose h) else 1

private theorem len_coeff (x : Idx → ℝ) (i : Idx) : Len x (k (r i)) = x i := by
  unfold Len
  rw [dite_eq_left ⟨i,rfl⟩]
  exact congrArg x (kinj (Classical.choose_spec (show ∃ j : Idx, k (r j) = k (r i) from ⟨i,rfl⟩)))

private theorem capR_range (i : Idx) : 1 < capR (r i) ∧ capR (r i) ≤ 3 :=
  cap_range _ _ _

private theorem len_bounds (x : Idx → ℝ) (h : ∀ i, 1 ≤ x i ∧ x i ≤ capR (r i))
    (a b t : Nat) (ht : t < 160) :
    1 ≤ Len x (key a b t) ∧ Len x (key a b t) ≤ raw (capAt 3 a b t) := by
  by_cases H : ∃ i : Idx, k (r i) = key a b t
  · obtain ⟨i,hi⟩ := H
    have he : ((r i).1,(r i).2.1) = (a,b) := congrArg (fun K : Keys => (K.1,K.2.1)) hi
    have hc := (keyLocal a b t (he ▸ indexPair i) ht).2
    rw [← hi, len_coeff, hc, ← hi]
    exact h i
  · have he : Len x (key a b t) = 1 := by unfold Len; rw [dite_eq_right H]
    simpa [he] using (cap_range a b t).1.le

def Total (x : Idx → ℝ) (i : Idx) : ℝ :=
  ((sectors (r i)).map (trueOwnerAngle (Len x) (r i).1 (r i).2.1)).sum


theorem actual_owner_margin (x : Idx → ℝ) (i : Idx) (j : Nat)
    (hx : ∀ i, 1 ≤ x i ∧ x i ≤ capR (r i))
    (hJ : 3 ≤ (2 : ℝ)^(j+1))
    (hdeg : (sectors (r i)).length ≤ 2^(j+1))
    (hfull : 2 * π ≤ Total x i) :
    1+4/((2:ℝ)^(j+1))^2 < x i := by
  by_contra! hlow
  apply (not_lt_of_ge hfull)
  unfold Total
  apply CFMPSharpLowerFace.sum_dyadic_angle_lt_full_turn j _ (by simpa using hdeg)
  intro z hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  obtain ⟨ht₁,ht₂,-⟩ := rowLocal i t ht
  let a := (r i).1
  let b := (r i).2.1
  let R (a b : Nat) := Len x (key a b t)
  let S (a b : Nat) := let (c,d) := compPair a b; R c d
  have hR (a b : Nat) : 1 ≤ R a b ∧ R a b ≤ 3 :=
    ⟨(len_bounds x hx a b t ht₁).1,
      (len_bounds x hx a b t ht₁).2.trans (cap_range a b t).2⟩
  have hS (a b : Nat) : 1 ≤ S a b := by
    rcases hc : compPair a b with ⟨c,d⟩
    simpa [S,hc] using (hR c d).1
  have hu : R a b = x i := by dsimp [R,a,b]; rw [ht₂,len_coeff]
  rcases hh : compPair a b with ⟨c,d⟩
  change trueOwnerAngle (Len x) a b t < π / 2^j
  unfold trueOwnerAngle
  rw [hh]
  change arccos (linP (R a b) (R c d) (S c a) (S c b) (S d a) (S d b) /
      sqrt (linkQ (R a b) (S c a) (S c b) * linkQ (R a b) (S d a) (S d b))) < π / 2^j
  rw [hu]
  exact CFMPPositiveMargin.sector_angle_lt _ _ _ _ _ _ j hJ (hx i).1 hlow
    (hR c d).2 (hS _ _) (hS _ _) (hS _ _) (hS _ _)


/-- Exact per-owner exponent; the finite check verifies that it is the smallest
dyadic guard for the corresponding literal sector row. -/
def ownerExponent (R : Nat × Nat × List Nat) : Nat :=
  Nat.log2 ((sectors R).length - 1)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 3000000 in
private theorem dyadicInventory : orbitRows.all (fun R => decide
    (3 ≤ 2^(ownerExponent R+1) ∧ (sectors R).length ≤ 2^(ownerExponent R+1) ∧
      2^(ownerExponent R) < (sectors R).length)) = true := by
  decide

theorem actual_owner_least_guard_margin (x : Idx → ℝ) (i : Idx)
    (hx : ∀ i, 1 ≤ x i ∧ x i ≤ capR (r i)) (hfull : 2*π ≤ Total x i) :
    let j := ownerExponent (r i)
    2^j < (sectors (r i)).length ∧ (sectors (r i)).length ≤ 2^(j+1) ∧
      1+4/((2:ℝ)^(j+1))^2 < x i := by
  have hd : 3 ≤ 2^(ownerExponent (r i)+1) ∧
      (sectors (r i)).length ≤ 2^(ownerExponent (r i)+1) ∧
      2^(ownerExponent (r i)) < (sectors (r i)).length := of_decide_eq_true
    (List.all_eq_true.mp dyadicInventory (r i) (List.get_mem _ _))
  have hJ : (3:ℝ) ≤ 2^(ownerExponent (r i)+1) := by exact_mod_cast hd.1
  exact ⟨hd.2.2, hd.2.1, actual_owner_margin x i _ hx hJ hd.2.1 hfull⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 3000000 in
private theorem degBound : orbitRows.all (fun R => decide ((sectors R).length ≤ 154)) = true := by
  decide

theorem actual_all_owners_margin (x : Idx → ℝ)
    (hx : ∀ i, 1 ≤ x i ∧ x i ≤ capR (r i))
    (hfull : ∀ i, Total x i = 2*π) (i : Idx) : 1+1/16384 < x i := by
  have hb : (sectors (r i)).length ≤ 154 := of_decide_eq_true
    (List.all_eq_true.mp degBound (r i) (List.get_mem _ _))
  have hm := actual_owner_margin x i 7 hx (by norm_num) (hb.trans (by decide)) (hfull i).ge
  norm_num at hm ⊢
  exact hm

theorem actual_degree_six_margin (x : Idx → ℝ) (i : Idx)
    (hx : ∀ i, 1 ≤ x i ∧ x i ≤ capR (r i)) (hd : (sectors (r i)).length = 6)
    (hfull : Total x i = 2*π) : 17/16 < x i := by
  have hm := actual_owner_margin x i 2 hx (by norm_num) (by rw [hd]; decide) hfull.ge
  norm_num at hm ⊢
  exact hm

#print axioms actual_owner_margin
#print axioms actual_owner_least_guard_margin
#print axioms actual_all_owners_margin
#print axioms actual_degree_six_margin

end
end CFMPFixedCarrier
