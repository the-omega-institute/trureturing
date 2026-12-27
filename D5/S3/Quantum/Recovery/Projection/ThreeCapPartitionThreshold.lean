/- GID: D5/S3/Quantum/Recovery/Projection/ThreeCapPartitionThreshold
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/ThreeCapPartitionThreshold
   mirror-E: none(waiver:literal-three-cap-recovery-threshold)
   anchors: []
   utility: none
   digest: Exact scalar minimax threshold for literal two-dimensional-reference three-cap partition incidence. -/
import D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold
open IncidenceRecoveryCone D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot
noncomputable section
set_option autoImplicit false

theorem rankOne_columns (h q : Fin 3 → ℝ)
    (hroot : (∑ i,q i/h i)=1) (j : Fin 3) :
    (∑ i,q i*rankOneM h i j)=h j := by
  have e (i : Fin 3) : q i*rankOneM h i j=h j*(q i/h i) := by unfold rankOneM; ring
  simp_rw [e,←Finset.mul_sum,hroot,mul_one]

theorem pairSplit_columns (h q : Fin 3 → ℝ) (s : ℝ)
    (hroot : (∑ i,q i/h i)=1)
    (hs : s=q 0/h 0+q 1/h 1) (hs0 : 0<s) (hs1 : s<1) (j : Fin 3) :
    (∑ i,q i*pairSplitM h s i j)=h j := by
  have hs2 : q 2/h 2=1-s := by
    rw [Fin.sum_univ_three] at hroot
    linarith
  have hp (i j : Fin 3) : q i*(rankOneM h i j/s)=h j/s*(q i/h i) := by unfold rankOneM; ring
  have hp' (i j : Fin 3) : q i*(rankOneM h i j/(1-s))=h j/(1-s)*(q i/h i) := by unfold rankOneM; ring
  fin_cases j
  · simp [Fin.sum_univ_three,pairSplitM,hp]
    rw [←mul_add,←hs]
    field_simp [hs0.ne']
  · simp [Fin.sum_univ_three,pairSplitM,hp]
    rw [←mul_add,←hs]
    field_simp [hs0.ne']
  · simp [pairSplitM,hp',hs2,(sub_pos.mpr hs1).ne']

theorem mixed_columns (h q : Fin 3 → ℝ) (s a : ℝ)
    (hroot : (∑ i,q i/h i)=1)
    (hs : s=q 0/h 0+q 1/h 1) (hs0 : 0<s) (hs1 : s<1) (j : Fin 3) :
    (∑ i,q i*mixedM h s a i j)=h j := by
  have he : (∑ i,q i*mixedM h s a i j)=
      (1-a)*(∑ i,q i*rankOneM h i j)+a*(∑ i,q i*pairSplitM h s i j) := by
    simp [Fin.sum_univ_three,mixedM]
    ring
  rw [he,rankOne_columns h q hroot j,pairSplit_columns h q s hroot hs hs0 hs1 j]
  ring

def k2H (t : ℝ) (i : Fin 3) : ℝ :=
  if i=0 then t+1/14 else if i=1 then (29*t-14)/14 else (22*t-7)/14

def k2Q (i : Fin 3) : ℝ := if i=2 then 3/7 else 2/7

def k2Cap (t : ℝ) (i : Fin 3) : ℝ :=
  if i=0 then 1 else if i=1 then 15*t-14 else 8*t-7

def k2S (t : ℝ) : ℝ := k2Q 0/k2H t 0+k2Q 1/k2H t 1

def k2B (t : ℝ) (i j : Fin 3) : ℝ :=
  mixedM (k2H t) (k2S t) (1/100) i j-t

theorem k2_h_bounds (t : ℝ) (hl : (95416/100000:ℝ)≤t)
    (hu : t≤95417/100000) (i : Fin 3) :
    0<k2H (95416/100000) i ∧
    k2H (95416/100000) i≤k2H t i ∧
    k2H t i≤k2H (95417/100000) i := by
  fin_cases i <;> norm_num [k2H] <;> constructor <;> linarith only [hl,hu]

theorem k2_s_bounds (t : ℝ) (hl : (95416/100000:ℝ)≤t)
    (hu : t≤95417/100000)
    (hroot : (∑ i,k2Q i/k2H t i)=1) :
    0<k2S t ∧ k2S t<1 ∧ k2S t≤973225000/1703874393 := by
  have hh (i : Fin 3) : 0<k2H t i :=
    (k2_h_bounds t hl hu i).1.trans_le (k2_h_bounds t hl hu i).2.1
  have hp (i : Fin 3) : 0<k2Q i := by fin_cases i <;> norm_num [k2Q]
  have hs0 : 0<k2S t := add_pos (div_pos (hp 0) (hh 0)) (div_pos (hp 1) (hh 1))
  have hlast : 0<k2Q 2/k2H t 2 := div_pos (hp 2) (hh 2)
  rw [Fin.sum_univ_three] at hroot
  have hs1 : k2S t<1 := by unfold k2S; linarith
  have h0 := div_le_div_of_nonneg_left (hp 0).le
    (k2_h_bounds t hl hu 0).1 (k2_h_bounds t hl hu 0).2.1
  have h1 := div_le_div_of_nonneg_left (hp 1).le
    (k2_h_bounds t hl hu 1).1 (k2_h_bounds t hl hu 1).2.1
  have hsmax : k2S t≤973225000/1703874393 := by
    unfold k2S
    have hsum := add_le_add h0 h1
    norm_num [k2Q,k2H] at hsum ⊢
    linarith only [hsum]
  exact ⟨hs0,hs1,hsmax⟩

theorem k2_floor (t : ℝ) (hl : (95416/100000:ℝ)≤t)
    (hu : t≤95417/100000)
    (hroot : (∑ i,k2Q i/k2H t i)=1) (i j : Fin 3) :
    t≤mixedM (k2H t) (k2S t) (1/100) i j := by
  have hh (i : Fin 3) : 0<k2H t i :=
    (k2_h_bounds t hl hu i).1.trans_le (k2_h_bounds t hl hu i).2.1
  have hs := k2_s_bounds t hl hu hroot
  have hrat (i j : Fin 3) : k2H (95416/100000) j/k2H (95417/100000) i≤
      rankOneM (k2H t) i j := by
    unfold rankOneM
    exact div_le_div₀ (hh j).le
      (k2_h_bounds t hl hu j).2.1 (hh i) (k2_h_bounds t hl hu i).2.2
  have hc := div_le_div_of_nonneg_left (show 0≤(1/100:ℝ) by norm_num) hs.1 hs.2.2
  have hc' : (99/100:ℝ)+1/100/(973225000/1703874393)≤99/100+1/100/k2S t := add_le_add_right hc _
  have hcross (i j : Fin 3) :
      (99/100:ℝ)*(k2H (95416/100000) j/k2H (95417/100000) i)≤
      (99/100:ℝ)*rankOneM (k2H t) i j :=
    mul_le_mul_of_nonneg_left (hrat i j) (by norm_num)
  have hsame (i j : Fin 3) :
      ((99/100:ℝ)+1/100/(973225000/1703874393))*
        (k2H (95416/100000) j/k2H (95417/100000) i)≤
      (99/100+1/100/k2S t)*rankOneM (k2H t) i j := by
    apply mul_le_mul hc' (hrat i j)
    · have hhi : 0<k2H (95417/100000) i :=
        (hh i).trans_le (k2_h_bounds t hl hu i).2.2
      exact div_nonneg (k2_h_bounds t hl hu j).1.le hhi.le
    · positivity [hs.1]
  have h22 : (1:ℝ)≤99/100+1/100/(1-k2S t) := by
    have hcc := div_le_div_of_nonneg_left (show 0≤(1/100:ℝ) by norm_num)
      (sub_pos.mpr hs.2.1) (show 1-k2S t≤1 by linarith only [hs.1])
    norm_num at hcc
    linarith
  fin_cases i <;> fin_cases j
  · change t≤mixedM (k2H t) (k2S t) (1/100) 0 0
    have he : mixedM (k2H t) (k2S t) (1/100) 0 0 =
        (99/100+1/100/k2S t)*rankOneM (k2H t) 0 0 := by
      norm_num [mixedM,pairSplitM]; ring
    rw [he]
    have hb := hsame 0 0
    norm_num [k2H] at hb
    linarith only [hu,hb]
  · change t≤mixedM (k2H t) (k2S t) (1/100) 0 1
    have he : mixedM (k2H t) (k2S t) (1/100) 0 1 =
        (99/100+1/100/k2S t)*rankOneM (k2H t) 0 1 := by
      norm_num [mixedM,pairSplitM]; ring
    rw [he]
    have hb := hsame 0 1
    norm_num [k2H] at hb
    linarith only [hu,hb]
  · norm_num [mixedM,pairSplitM]
    have hb := hcross 0 2
    norm_num [k2H] at hb
    linarith only [hu,hb]
  · change t≤mixedM (k2H t) (k2S t) (1/100) 1 0
    have he : mixedM (k2H t) (k2S t) (1/100) 1 0 =
        (99/100+1/100/k2S t)*rankOneM (k2H t) 1 0 := by
      norm_num [mixedM,pairSplitM]; ring
    rw [he]
    have hb := hsame 1 0
    norm_num [k2H] at hb
    linarith only [hu,hb]
  · change t≤mixedM (k2H t) (k2S t) (1/100) 1 1
    have he : mixedM (k2H t) (k2S t) (1/100) 1 1 =
        (99/100+1/100/k2S t)*rankOneM (k2H t) 1 1 := by
      norm_num [mixedM,pairSplitM]; ring
    rw [he]
    have hb := hsame 1 1
    norm_num [k2H] at hb
    linarith only [hu,hb]
  · norm_num [mixedM,pairSplitM]
    have hb := hcross 1 2
    norm_num [k2H] at hb
    linarith only [hu,hb]
  · norm_num [mixedM,pairSplitM]
    have hb := hcross 2 0
    norm_num [k2H] at hb
    linarith only [hu,hb]
  · norm_num [mixedM,pairSplitM]
    have hb := hcross 2 1
    norm_num [k2H] at hb
    linarith only [hu,hb]
  · norm_num [mixedM,pairSplitM,rankOneM,(hh 2).ne']
    simp only [div_eq_mul_inv] at h22
    linarith only [h22,hu]

def k2Weight (i : Fin 3) : ℝ := if i=2 then 6 else 4

theorem k2_q_sum : (∑ i,k2Q i)=1 := by norm_num [k2Q,Fin.sum_univ_three]

theorem k2_weight_eq (i : Fin 3) : k2Weight i=14*k2Q i := by
  fin_cases i <;> norm_num [k2Weight,k2Q]

theorem k2_h_cap (t : ℝ) (i : Fin 3) : k2H t i=t+k2Cap t i/14 := by
  fin_cases i <;> norm_num [k2H,k2Cap] <;> ring

theorem k2_attains (t : ℝ) (hl : (95416/100000:ℝ)≤t)
    (hu : t≤95417/100000)
    (hroot : (∑ i,k2Q i/k2H t i)=1) :
    (∀ i j,0≤k2B t i j) ∧
    (∀ j,(∑ i,k2Weight i*k2B t i j)=k2Cap t j) ∧
    (∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability t (k2B t) p q) := by
  have hh (i : Fin 3) : 0<k2H t i :=
    (k2_h_bounds t hl hu i).1.trans_le (k2_h_bounds t hl hu i).2.1
  have hs := k2_s_bounds t hl hu hroot
  refine ⟨fun i j=>sub_nonneg.mpr (k2_floor t hl hu hroot i j),?_,?_⟩
  · intro j
    have hcol := mixed_columns (k2H t) k2Q (k2S t) (1/100) hroot rfl hs.1 hs.2.1 j
    have he : (∑ i,k2Weight i*k2B t i j)=
        14*((∑ i,k2Q i*mixedM (k2H t) (k2S t) (1/100) i j)-t*(∑ i,k2Q i)) := by
      simp_rw [k2_weight_eq,k2B,Fin.sum_univ_three]
      ring
    rw [he,hcol,k2_q_sum,k2_h_cap]
    ring
  · exact (quartic_all_iff_probability t (k2B t)).1 (fun x y =>
      mixed_partition_gate (k2H t) x y hh (k2S t) (1/100) t hs.1 hs.2.1
        (by norm_num) (by norm_num))

theorem k2_lower (t : ℝ)
    (hroot : (∑ i,k2Q i/k2H t i)=1) (u : ℝ) (hu : (14/15:ℝ)≤u)
    (B : Fin 3 → Fin 3 → ℝ)
    (hcap : ∀ j,(∑ i,k2Weight i*B i j)≤k2Cap u j)
    (H : ∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability u B p q) :
    t≤u := by
  have hq (i : Fin 3) : 0<k2Q i := by fin_cases i <;> norm_num [k2Q]
  have hh (i : Fin 3) : 0<k2H u i := by
    fin_cases i <;> norm_num [k2H] <;> linarith only [hu]
  have hc (j : Fin 3) : (∑ i,k2Q i*(u+B i j))≤k2H u j := by
    have he : (∑ i,k2Q i*(u+B i j))=
        u*(∑ i,k2Q i)+(∑ i,k2Weight i*B i j)/14 := by
      simp_rw [k2_weight_eq,Fin.sum_univ_three]
      ring
    rw [he,k2_q_sum,k2_h_cap]
    linarith only [hcap j]
  have hdual := finite_root_lower u B k2Q (k2H u) (fun i=>(hq i).le) hh hc H
  by_contra! hbad
  have hstrict (i : Fin 3) : k2H u i<k2H t i := by
    fin_cases i <;> norm_num [k2H] <;> linarith only [hbad]
  have hterm (i : Fin 3) : k2Q i/k2H t i<k2Q i/k2H u i :=
    div_lt_div_of_pos_left (hq i) (hh i) (hstrict i)
  rw [Fin.sum_univ_three] at hroot hdual
  linarith only [hroot,hdual,hterm 0,hterm 1,hterm 2]

theorem k2_reciprocal_failure (t : ℝ) (hl : (95416/100000:ℝ)≤t)
    (hu : t≤95417/100000) :
    rankOneM (k2H t) 0 1<t := by
  have hh : 0<k2H t 0 :=
    (k2_h_bounds t hl hu 0).1.trans_le (k2_h_bounds t hl hu 0).2.1
  have hj : 0<k2H (95417/100000) 1 :=
    ((k2_h_bounds t hl hu 1).1.trans_le (k2_h_bounds t hl hu 1).2.1).trans_le
      (k2_h_bounds t hl hu 1).2.2
  have hr : rankOneM (k2H t) 0 1≤
      k2H (95417/100000) 1/k2H (95416/100000) 0 := by
    unfold rankOneM
    exact div_le_div₀ hj.le (k2_h_bounds t hl hu 1).2.2
      (k2_h_bounds t hl hu 0).1 (k2_h_bounds t hl hu 0).2.1
  norm_num [k2H] at hr
  linarith only [hr,hl]

def k2F (t : ℝ) : ℝ :=
  4/(14*t+1)+4/(29*t-14)+6/(22*t-7)

theorem k2F_eq (t : ℝ) (ht : (14/15:ℝ)≤t) : k2F t=∑ i,k2Q i/k2H t i := by
  have hd1 : 14*t+1≠0 := by linarith
  have hd2 : 29*t-14≠0 := by linarith
  have hd3 : 22*t-7≠0 := by linarith
  have hh : t+1/14≠0 := by linarith
  norm_num [k2F,k2Q,k2H,Fin.sum_univ_three]
  field_simp [hd1,hd2,hd3,hh]
  ring

theorem k2_root_exists :
    ∃ t : ℝ,(95416/100000:ℝ)≤t ∧ t≤95417/100000 ∧ (∑ i,k2Q i/k2H t i)=1 := by
  let I := Set.Icc (95416/100000:ℝ) (95417/100000:ℝ)
  have h1 : ContinuousOn (fun t : ℝ=> 4/(14*t+1)) I := by
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    have hxl : (95416/100000:ℝ)≤x := hx.1
    linarith
  have h2 : ContinuousOn (fun t : ℝ=> 4/(29*t-14)) I := by
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    have hxl : (95416/100000:ℝ)≤x := hx.1
    linarith
  have h3 : ContinuousOn (fun t : ℝ=> 6/(22*t-7)) I := by
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    have hxl : (95416/100000:ℝ)≤x := hx.1
    linarith
  have hf : ContinuousOn k2F I := (h1.add h2).add h3
  have hbr : (1:ℝ) ∈ Set.Icc (k2F (95417/100000)) (k2F (95416/100000)) := by
    norm_num [Set.mem_Icc,k2F]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num : (95416/100000:ℝ)≤95417/100000) hf hbr
  refine ⟨t,ht.1,ht.2,?_⟩
  have ht' : (14/15:ℝ)≤t := by linarith only [ht.1]
  rwa [k2F_eq t ht'] at he

theorem k2_lower_all_nonnegative (t : ℝ) (hroot : (∑ i,k2Q i/k2H t i)=1)
    (u : ℝ) (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j,0≤B i j)
    (hcap : ∀ j,(∑ i,k2Weight i*B i j)≤k2Cap u j)
    (H : ∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability u B p q) :
    t≤u := by
  have hw (i : Fin 3) : 0≤k2Weight i := by
    fin_cases i <;> norm_num [k2Weight]
  have hnon : 0≤∑ i,k2Weight i*B i 1 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hB i 1))
  have hc := hnon.trans (hcap 1)
  norm_num [k2Cap] at hc
  have hu : (14/15:ℝ)≤u := by linarith only [hc]
  exact k2_lower t hroot u hu B hcap H

theorem k2_exact_threshold :
    ∃ t : ℝ,(95416/100000:ℝ)≤t ∧ t≤95417/100000 ∧
      (∑ i,k2Q i/k2H t i)=1 ∧
      (∀ i j,0≤k2B t i j) ∧
      (∀ j,(∑ i,k2Weight i*k2B t i j)=k2Cap t j) ∧
      (∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability t (k2B t) p q) ∧
      rankOneM (k2H t) 0 1<t ∧
      (∀ u : ℝ,∀ B : Fin 3 → Fin 3 → ℝ, (∀ i j,0≤B i j) →
        (∀ j,(∑ i,k2Weight i*B i j)≤k2Cap u j) →
        (∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability u B p q) → t≤u) := by
  obtain ⟨t,hl,hu,hroot⟩ := k2_root_exists
  obtain ⟨hB,hcap,hgate⟩ := k2_attains t hl hu hroot
  exact ⟨t,hl,hu,hroot,hB,hcap,hgate,k2_reciprocal_failure t hl hu,
    k2_lower_all_nonnegative t hroot⟩


end
end D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold

#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.rankOne_columns
#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.pairSplit_columns
#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.mixed_columns
#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.k2_h_bounds
#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.k2_s_bounds
#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.k2_floor
#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.k2_q_sum
#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.k2_weight_eq
#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.k2_h_cap
#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.k2_attains
#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.k2_lower
#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.k2_reciprocal_failure
#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.k2F_eq
#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.k2_root_exists
#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.k2_exact_threshold

#print axioms D5.S3.Quantum.Recovery.Projection.ThreeCapPartitionThreshold.k2_lower_all_nonnegative
