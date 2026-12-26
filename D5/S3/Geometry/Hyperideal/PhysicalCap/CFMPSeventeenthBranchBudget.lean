/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeventeenthBranchBudget
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeventeenthBranchBudget
   mirror-E: none(waiver:literal-genuine-owner-branch-budget)
   anchors: []
   utility: none
   digest: Exact seventeenth-power finite owner-star budget for genuine collar branch Jacobians. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPGenuineFullTurnCollar
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualLowerMargin
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPSeventeenthBranchBudget
open CFMPGenuineFullTurnCollar
noncomputable section

/-- Convert the protected actual face-sector count to the owner
row length. Both degree bounds are consumed from their original owners. -/
private theorem sector_length (i j : ℕ) (r : List ℕ) :
    (CFMPPositiveCore.sectors (i,j,r)).length=2*r.length := by
  change (r.flatMap (fun t=>[t,CFMPMixedSplice.faceMove j t])).length=2*r.length
  induction r with
  | nil => simp
  | cons a r ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
    omega

private theorem degree_bound (i j : ℕ) (r : List ℕ)
    (hm : (i,j,r)∈CFMPMixedSplice.orbitRows) : 6≤2*r.length ∧ 2*r.length≤154 := by
  have hu : (CFMPPositiveCore.sectors (i,j,r)).length≤154 :=
    of_decide_eq_true (List.all_eq_true.mp CFMPFixedCarrier.degBound (i,j,r) hm)
  rw [sector_length] at hu
  exact ⟨of_decide_eq_true (List.all_eq_true.mp CFMPMixedSplice.literalAllOwnersDegreeAtLeastSix _ hm),hu⟩

/-- The literal wide/narrow selected packet has four/three fresh z
slots respectively, excluding the selected parent coordinate. -/
theorem actual_packet_variable_counts (x z : ℝ) (hz : z≠28) :
    ((Finset.univ : Finset (Fin 6)).filter (fun i=>i≠0 ∧ widePacket x z i=z)).card=4 ∧
    ((Finset.univ : Finset (Fin 6)).filter (fun i=>i≠2 ∧ narrowPacket x z i=z)).card=3 := by
  classical
  have hw : (Finset.univ : Finset (Fin 6)).filter (fun i=>i≠0 ∧ widePacket x z i=z)=
      ({2,3,4,5}:Finset (Fin 6)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    fin_cases i <;> norm_num [widePacket,hz,Ne.symm hz]
  have hn : (Finset.univ : Finset (Fin 6)).filter (fun i=>i≠2 ∧ narrowPacket x z i=z)=
      ({3,4,5}:Finset (Fin 6)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    fin_cases i <;> norm_num [narrowPacket,hz,Ne.symm hz]
  rw [hw,hn]
  decide

private def rawSlope : ℝ := 37/54
private def narrowSlope (d : ℕ) : ℝ := 33/(10*((d:ℝ)-2))
private def wideSlope : ℝ := 11/20

private theorem rawSlope_nonneg : 0≤rawSlope := by norm_num [rawSlope]
private theorem rawSlope_pow_nonneg : 0≤rawSlope^17 := pow_nonneg rawSlope_nonneg _
private theorem narrowSlope_nonneg (d : ℕ) (hd : 6≤d) : 0≤narrowSlope d := by
  have hdR : (6:ℝ)≤d := by exact_mod_cast hd
  unfold narrowSlope
  positivity [show 0≤(d:ℝ)-2 by linarith]

private theorem narrow_error_rewrite (d : ℕ) (hd : 6≤d) :
    5*((d:ℝ)-2)*(narrowSlope d)^17 =
      (5:ℝ)*(33/10)^17/((d:ℝ)-2)^16 := by
  have hdR : (6:ℝ)≤d := by exact_mod_cast hd
  have h : (d:ℝ)-2≠0 := by linarith
  unfold narrowSlope
  field_simp [h]

private theorem wide_incoming_budget (d : ℕ) (hd : 6≤d) (hD : d≤154) :
    (3*((d:ℝ)-2)+4)*rawSlope^17+
      5*((d:ℝ)-2)*narrowSlope d^17<9/10 := by
  have hdR : (6:ℝ)≤d := by exact_mod_cast hd
  have hDR : (d:ℝ)≤154 := by exact_mod_cast hD
  rw [narrow_error_rewrite d hd]
  have hnum : 0≤(5:ℝ)*(33/10)^17 := by positivity
  by_cases hsmall : d≤10
  · have hs : (d:ℝ)≤10 := by exact_mod_cast hsmall
    have h1 : (3*((d:ℝ)-2)+4)*rawSlope^17≤28*rawSlope^17 :=
      mul_le_mul_of_nonneg_right (by linarith) rawSlope_pow_nonneg
    have h2 : (5:ℝ)*(33/10)^17/((d:ℝ)-2)^16≤
        (5:ℝ)*(33/10)^17/4^16 := by
      apply div_le_div_of_nonneg_left hnum (by norm_num)
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 16
    have h3 : (28:ℝ)*rawSlope^17+(5:ℝ)*(33/10)^17/4^16<9/10 := by
      norm_num [rawSlope]
    linarith only [h1,h2,h3]
  · have hs : (11:ℝ)≤d := by exact_mod_cast (by omega : 11≤d)
    have h1 : (3*((d:ℝ)-2)+4)*rawSlope^17≤460*rawSlope^17 :=
      mul_le_mul_of_nonneg_right (by linarith) rawSlope_pow_nonneg
    have h2 : (5:ℝ)*(33/10)^17/((d:ℝ)-2)^16≤
        (5:ℝ)*(33/10)^17/9^16 := by
      apply div_le_div_of_nonneg_left hnum (by norm_num)
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 16
    have h3 : (460:ℝ)*rawSlope^17+(5:ℝ)*(33/10)^17/9^16<9/10 := by
      norm_num [rawSlope]
    linarith only [h1,h2,h3]

private theorem narrow_incoming_budget (d : ℕ) (hD : d≤154) :
    (3*((d:ℝ)-3)+8)*rawSlope^17+10*wideSlope^17<9/10 := by
  have hDR : (d:ℝ)≤154 := by exact_mod_cast hD
  have h1 : (3*((d:ℝ)-3)+8)*rawSlope^17≤461*rawSlope^17 :=
    mul_le_mul_of_nonneg_right (by linarith) rawSlope_pow_nonneg
  have h2 : (461:ℝ)*rawSlope^17+10*wideSlope^17<9/10 := by norm_num [rawSlope,wideSlope]
  linarith only [h1,h2]

private theorem indicator_sum {β : Type*} [Fintype β] [DecidableEq β]
    (A : Finset β) (b : ℝ) :
    (∑ i,if i∈A then b else 0)=(A.card:ℝ)*b := by
  classical
  rw [←Finset.sum_filter]
  have he : Finset.univ.filter (fun i=>i∈A)=A := by ext i; simp
  rw [he,Finset.sum_const,nsmul_eq_mul]

private theorem indicator_power {β : Type*} [DecidableEq β]
    (A : Finset β) (b : ℝ) (i : β) :
    (if i∈A then b else 0)^17=if i∈A then b^17 else 0 := by
  by_cases h : i∈A <;> simp [h]

/-- Actual role-wise branch budget. Each of the d−1 fresh cells
has five fresh child owner slots. W indexes the assigned wide
cells from the inherited wide/narrow error balance, and Z t is the
set of its varying z children (four or three, as in the selected
physical packet). L is any nonnegative branch Jacobian envelope
bounded by the maximum of the raw and selected-error slopes.
The conclusion is a strict finite seventeenth-power sum bound,
rather than a uniform one-branch bound times maximum degree. -/
theorem actual_owner_seventeenth_branch_budget
    (i j : ℕ) (r : List ℕ) (hm : (i,j,r)∈CFMPMixedSplice.orbitRows)
    (parentWide : Bool) (W : Finset (Fin (2*r.length-1)))
    (hW : W.card=if parentWide then 1 else 2)
    (Z : Fin (2*r.length-1)→Finset (Fin 5))
    (x z : Fin (2*r.length-1)→ℝ) (hz : ∀ t,z t≠28)
    (hZshape : ∀ t,(Z t).card=if t∈W then
      ((Finset.univ : Finset (Fin 6)).filter
        (fun q=>q≠0 ∧ widePacket (x t) (z t) q=z t)).card
      else ((Finset.univ : Finset (Fin 6)).filter
        (fun q=>q≠2 ∧ narrowPacket (x t) (z t) q=z t)).card)
    (L : Fin (2*r.length-1)→Fin 5→ℝ)
    (hL : ∀ t q,0≤L t q)
    (hbound : ∀ t q,L t q≤max
      (if q∈Z t then (37/54:ℝ) else 0)
      (if parentWide then
        (if t∈W then 0 else 33/(10*((2*r.length:ℕ):ℝ)-20))
       else (if t∈W then 11/20 else 0))) :
    (∑ t,∑ q,(L t q)^17)<9/10 := by
  classical
  let d:=2*r.length
  let n:=d-1
  have hd := degree_bound i j r hm
  have hdR : (6:ℝ)≤d := by exact_mod_cast hd.1
  have hn : (n:ℝ)=(d:ℝ)-1 := by
    dsimp [n]
    rw [Nat.cast_sub (show 1≤d by omega),Nat.cast_one]
  have hZ (t : Fin n) : (Z t).card=if t∈W then 4 else 3 := by
    rw [hZshape t,(actual_packet_variable_counts (x t) (z t) (hz t)).1,
      (actual_packet_variable_counts (x t) (z t) (hz t)).2]
  let raw (t : Fin n) (q : Fin 5) : ℝ := if q∈Z t then rawSlope else 0
  let err (t : Fin n) : ℝ :=
    if parentWide then (if t∈W then 0 else narrowSlope d)
    else (if t∈W then wideSlope else 0)
  have hraw (t : Fin n) (q : Fin 5) : 0≤raw t q := by
    unfold raw
    split
    · exact rawSlope_nonneg
    · exact le_rfl
  have herr (t : Fin n) : 0≤err t := by
    unfold err
    split <;> split <;> first | exact le_rfl | exact narrowSlope_nonneg d hd.1 | norm_num [wideSlope]
  have hB (t : Fin n) (q : Fin 5) : L t q≤max (raw t q) (err t) := by
    have he : (10*((d:ℝ)-2))=10*(d:ℝ)-20 := by ring
    have hh := hbound t q
    change L t q ≤ max (if q∈Z t then (37/54:ℝ) else 0)
      (if parentWide then (if t∈W then 0 else 33/(10*(d:ℝ)-20))
       else (if t∈W then 11/20 else 0)) at hh
    rw [←he] at hh
    exact hh
  have hpoint (t : Fin n) (q : Fin 5) : (L t q)^17≤(raw t q)^17+(err t)^17 := by
    have hh := pow_le_pow_left₀ (hL t q) (hB t q) 17
    apply hh.trans
    by_cases h : raw t q≤err t
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg (hraw t q) _)
    · rw [max_eq_left (le_of_lt (lt_of_not_ge h))]
      exact le_add_of_nonneg_right (pow_nonneg (herr t) _)
  have hsum :
      (∑ t,∑ q,(L t q)^17) ≤ (∑ t : Fin n,∑ q : Fin 5,(raw t q)^17)+
        (∑ t : Fin n,∑ _q : Fin 5,(err t)^17) := by
    calc
      _ ≤ ∑ t : Fin n,∑ q : Fin 5,((raw t q)^17+(err t)^17) := by
        apply Finset.sum_le_sum
        intro t _
        exact Finset.sum_le_sum (fun q _=>hpoint t q)
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  have hrawSum :
      (∑ t : Fin n,∑ q : Fin 5,(raw t q)^17)=
        (3*(n:ℝ)+(W.card:ℝ))*rawSlope^17 := by
    have h (t : Fin n) : (∑ q : Fin 5,(raw t q)^17)=
        (3+(if t∈W then (1:ℝ) else 0))*rawSlope^17 := by
      change (∑ q : Fin 5,(if q∈Z t then rawSlope else 0)^17)=_
      simp_rw [indicator_power]
      rw [indicator_sum,hZ]
      by_cases ht : t∈W
      · rw [if_pos ht,if_pos ht]
        norm_num
      · rw [if_neg ht,if_neg ht]
        norm_num
    simp_rw [h,add_mul,Finset.sum_add_distrib,←Finset.sum_mul,indicator_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have herrSum :
      (∑ t : Fin n,∑ _q : Fin 5,(err t)^17)=
        if parentWide then 5*((n:ℝ)-W.card)*narrowSlope d^17
        else 5*(W.card:ℝ)*wideSlope^17 := by
    have h (t : Fin n) : (∑ _q : Fin 5,(err t)^17)=5*(err t)^17 := by
      simp [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simp_rw [h,←Finset.mul_sum]
    cases hp : parentWide
    · have he (t : Fin n) : (err t)^17=if t∈W then wideSlope^17 else 0 := by
        by_cases ht : t∈W <;> simp [err,hp,ht]
      simp only [Bool.false_eq_true,ite_false]
      simp_rw [he,indicator_sum]
      ring
    · have he (t : Fin n) : (err t)^17=narrowSlope d^17-
          (if t∈W then narrowSlope d^17 else 0) := by
        by_cases ht : t∈W <;> simp [err,hp,ht]
      simp only [ite_true]
      simp_rw [he,Finset.sum_sub_distrib,indicator_sum,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
  rw [hrawSum,herrSum] at hsum
  cases hp : parentWide
  · have hW' : W.card=2 := by simpa [hp] using hW
    have hb := narrow_incoming_budget d hd.2
    simp only [hp,Bool.false_eq_true,ite_false,hW',hn,Nat.cast_ofNat] at hsum
    nlinarith only [hsum,hb]
  · have hW' : W.card=1 := by simpa [hp] using hW
    have hb := wide_incoming_budget d hd.1 hd.2
    simp only [hp,ite_true,hW',hn,Nat.cast_one] at hsum
    nlinarith only [hsum,hb]

#print axioms actual_packet_variable_counts
#print axioms actual_owner_seventeenth_branch_budget
end
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPSeventeenthBranchBudget
