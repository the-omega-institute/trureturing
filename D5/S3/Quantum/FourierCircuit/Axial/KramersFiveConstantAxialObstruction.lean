/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersFiveConstantAxialObstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersFiveConstantAxialObstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Strict low-pair chirp obstruction, full-star signed pattern rigidity, and exact five-edge reciprocal contradiction. -/
import D5.S3.Quantum.FourierCircuit.Axial.KramersConstantAxialReciprocalObstruction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Quantum.FourierCircuit.Axial.KramersFiveConstantAxialObstruction
open KramersConstantAxialReciprocalObstruction

private theorem low_pair_impossible (t u e : ℝ)
    (ht : 0<t) (hu : 0<u) (ht' : t^2<1/3) (hu' : u^2<1/3)
    (he : e^2=1) (hg : chirpGate t u e=0) : False := by
  let z := t*u
  let q := t^2+u^2
  have hz : 0<z := mul_pos ht hu
  have hz2 : z^2<1/9 := by
    dsimp [z]
    rw [mul_pow]
    have h := mul_lt_mul ht' hu'.le (sq_pos_of_ne_zero hu.ne') (by norm_num : (0:ℝ)≤1/3)
    nlinarith only [h]
  have hz' : z<1/3 := by
    by_contra! h
    nlinarith only [hz2,mul_nonneg (sub_nonneg.mpr h) (show 0≤z+1/3 by linarith only [hz])]
  have hq : q≤1/3+3*z^2 := by
    dsimp [q,z]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hu'.le)]
  have hp : 0<9*z^2-e*9*z+3 := by
    nlinarith only [sq_nonneg (3*z-e*(3/2)),he]
  have hgate : 9*z^2*(q-2)+3*q-2+e*9*z*(1-q+z^2)=0 := by
    dsimp [z,q]
    unfold chirpGate at hg
    linear_combination hg
  have hfact : 9*z^2*((1/3+3*z^2)-2)+3*(1/3+3*z^2)-2+
      e*9*z*(1-(1/3+3*z^2)+z^2)=(3*z-e)^2*(3*z^2-1) := by
    linear_combination (1-3*z^2)*he
  have hle : 0≤(3*z-e)^2*(3*z^2-1) := by
    rw [←hfact]
    nlinarith only [hgate,mul_nonneg hp.le (sub_nonneg.mpr hq)]
  have hne : 3*z-e≠0 := by
    intro hn
    have h3 : e=3*z := by linarith only [hn]
    rw [h3] at he
    nlinarith only [hz2,he]
  have hneg : (3*z-e)^2*(3*z^2-1)<0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hne) (by nlinarith only [hz2])
  exact (not_lt_of_ge hle) hneg

private theorem opposite_gate_impossible (t u e : ℝ)
    (ht : 0<t) (hu : 0<u) (ht' : t^2<1) (hu' : u^2<1)
    (he : e^2=1) (h1 : chirpGate t u e=0) (h2 : chirpGate t u (-e)=0) : False := by
  have hp : 0<18*t*u*(1-t^2)*(1-u^2) :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) ht) hu) (sub_pos.mpr ht')) (sub_pos.mpr hu')
  have hzero : e*(18*t*u*(1-t^2)*(1-u^2))=0 := by
    unfold chirpGate at h1 h2
    linear_combination h1-h2
  have hn := (mul_eq_zero.mp hzero).resolve_right hp.ne'
  rw [hn] at he
  norm_num at he

/-- Actual full-star side data after the quaternion same-sign rigidity and
the unequal-sign chirp resultant have been supplied. Projective sign labels
are compared literally; the majority sign is unchanged on equal columns. -/
structure FullStar where
  w : Fin 3 → ℝ
  signLabel : Fin 3 → Fin 4
  chirp : Fin 3 → ℝ
  majority : Fin 3 → Fin 3 → ℝ
  pos : ∀ i, 0<w i
  interior : ∀ i, (w i)^2<1
  unbalanced : ∀ i, (w i)^2≠1/3
  chirpUnit : ∀ i, (chirp i)^2=1
  majorityUnit : ∀ i j, i≠j → (majority i j)^2=1
  same : ∀ i j, i≠j → signLabel i=signLabel j →
    w i=w j ∧ chirp i= -chirp j
  different : ∀ i j, i≠j → signLabel i≠signLabel j →
    chirpGate (w i) (w j) (majority i j*chirp i*chirp j)=0
  majoritySame : ∀ i j k, signLabel i=signLabel j → majority i k=majority j k

private theorem full_star_distinct (S : FullStar) (i j k : Fin 3)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) : S.signLabel i≠S.signLabel j := by
  intro h
  obtain ⟨hw,he⟩ := S.same i j hij h
  by_cases hk : S.signLabel i=S.signLabel k
  · obtain ⟨_,he1⟩ := S.same i k hik hk
    obtain ⟨_,he2⟩ := S.same j k hjk (h.symm.trans hk)
    have hzero : S.chirp i=0 := by linarith only [he,he1,he2]
    have hunit := S.chirpUnit i
    rw [hzero] at hunit
    norm_num at hunit
  · have hjk' : S.signLabel j≠S.signLabel k := by simpa only [←h] using hk
    have h1 := S.different i k hik hk
    have h2 := S.different j k hjk hjk'
    have hmaj := S.majoritySame i j k h
    have heq : S.majority j k*S.chirp j*S.chirp k =
        -(S.majority i k*S.chirp i*S.chirp k) := by rw [←hmaj,he]; ring
    rw [←hw,heq] at h2
    have hunit : (S.majority i k*S.chirp i*S.chirp k)^2=1 := by
      rw [mul_pow,mul_pow,S.majorityUnit i k hik,S.chirpUnit i,S.chirpUnit k]
      norm_num
    exact opposite_gate_impossible _ _ _ (S.pos i) (S.pos k) (S.interior i) (S.interior k) hunit h1 h2

private theorem star_low_impossible (S : FullStar) (i j k : Fin 3)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hi : (S.w i)^2<1/3) (hj : (S.w j)^2<1/3) : False := by
  have hdist := full_star_distinct S i j k hij hik hjk
  have hunit : (S.majority i j*S.chirp i*S.chirp j)^2=1 := by
    rw [mul_pow,mul_pow,S.majorityUnit i j hij,S.chirpUnit i,S.chirpUnit j]
    norm_num
  exact low_pair_impossible _ _ _ (S.pos i) (S.pos j) hi hj hunit (S.different i j hij hdist)

/-- A full physical constant-star has three distinct projective sign labels
and cannot carry two low-side squared axial magnitudes. -/
theorem full_star_low_bound (S : FullStar) :
    S.signLabel 0≠S.signLabel 1 ∧ S.signLabel 0≠S.signLabel 2 ∧
    S.signLabel 1≠S.signLabel 2 ∧
    ¬((S.w 0)^2<1/3 ∧ (S.w 1)^2<1/3) ∧
    ¬((S.w 0)^2<1/3 ∧ (S.w 2)^2<1/3) ∧
    ¬((S.w 1)^2<1/3 ∧ (S.w 2)^2<1/3) := by
  refine ⟨full_star_distinct S 0 1 2 (by decide) (by decide) (by decide),
    full_star_distinct S 0 2 1 (by decide) (by decide) (by decide),
    full_star_distinct S 1 2 0 (by decide) (by decide) (by decide),?_,?_,?_⟩
  · rintro ⟨h1,h2⟩
    exact star_low_impossible S 0 1 2 (by decide) (by decide) (by decide) h1 h2
  · rintro ⟨h1,h2⟩
    exact star_low_impossible S 0 2 1 (by decide) (by decide) (by decide) h1 h2
  · rintro ⟨h1,h2⟩
    exact star_low_impossible S 1 2 0 (by decide) (by decide) (by decide) h1 h2

private theorem reciprocal_side (x y : ℝ) (hx : 0≤x)
    (h : y=(1-x)/(1+3*x)) : (x<1/3 ↔ 1/3<y) ∧ (1/3<x ↔ y<1/3) := by
  have hp : 0<1+3*x := by linarith only [hx]
  have he := (eq_div_iff hp.ne').mp h
  have he' : (1+3*x)*(y-1/3)= -2*(x-1/3) := by linear_combination he
  constructor
  · constructor
    · intro hlow
      by_contra! hn
      nlinarith only [he',hlow,mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hn)]
    · intro hhigh
      by_contra! hn
      nlinarith only [he',hn,mul_pos hp (sub_pos.mpr hhigh)]
  · constructor
    · intro hhigh
      by_contra! hn
      nlinarith only [he',hhigh,mul_nonneg hp.le (sub_nonneg.mpr hn)]
    · intro hlow
      by_contra! hn
      nlinarith only [he',hn,mul_neg_of_pos_of_neg hp (sub_neg.mpr hlow)]

/-- Complete five-edge reciprocal obstruction. Full-star anchors A and B
share their index-zero edge and each joins C,D at indices 1,2. The two
remaining anchors each have the literal chirp gate of their distinct signs
on the two edges of the corresponding complete constant triangle. -/
theorem five_constant_edge_no_go (A B : FullStar) (cA cB dA dB ec ed : ℝ)
    (hcA : 0<cA) (hcB : 0<cB) (hdA : 0<dA) (hdB : 0<dB)
    (hcAu : cA^2≠1/3) (hcBu : cB^2≠1/3)
    (hdAu : dA^2≠1/3) (hdBu : dB^2≠1/3)
    (hec : ec^2=1) (hed : ed^2=1)
    (hcg : chirpGate cA cB ec=0) (hdg : chirpGate dA dB ed=0)
    (hAB : (B.w 0)^2=(1-(A.w 0)^2)/(1+3*(A.w 0)^2))
    (hAC : cA^2=(1-(A.w 1)^2)/(1+3*(A.w 1)^2))
    (hAD : dA^2=(1-(A.w 2)^2)/(1+3*(A.w 2)^2))
    (hBC : cB^2=(1-(B.w 1)^2)/(1+3*(B.w 1)^2))
    (hBD : dB^2=(1-(B.w 2)^2)/(1+3*(B.w 2)^2)) : False := by
  have hA := full_star_low_bound A
  have hB := full_star_low_bound B
  have rAB := reciprocal_side _ _ (sq_nonneg _) hAB
  have rAC := reciprocal_side _ _ (sq_nonneg _) hAC
  have rAD := reciprocal_side _ _ (sq_nonneg _) hAD
  have rBC := reciprocal_side _ _ (sq_nonneg _) hBC
  have rBD := reciprocal_side _ _ (sq_nonneg _) hBD
  by_cases h : (A.w 0)^2<1/3
  · have h1 : 1/3<(A.w 1)^2 := lt_of_le_of_ne (le_of_not_gt (fun h' => hA.2.2.2.1 ⟨h,h'⟩)) (A.unbalanced 1).symm
    have h2 : 1/3<(A.w 2)^2 := lt_of_le_of_ne (le_of_not_gt (fun h' => hA.2.2.2.2.1 ⟨h,h'⟩)) (A.unbalanced 2).symm
    have hc1 := rAC.2.mp h1
    have hd1 := rAD.2.mp h2
    have hc2 : 1/3<cB^2 := lt_of_le_of_ne
      (le_of_not_gt (fun hl => low_pair_impossible cA cB ec hcA hcB hc1 hl hec hcg)) hcBu.symm
    have hd2 : 1/3<dB^2 := lt_of_le_of_ne
      (le_of_not_gt (fun hl => low_pair_impossible dA dB ed hdA hdB hd1 hl hed hdg)) hdBu.symm
    exact hB.2.2.2.2.2 ⟨rBC.1.mpr hc2,rBD.1.mpr hd2⟩
  · have h0 : 1/3<(A.w 0)^2 := lt_of_le_of_ne (le_of_not_gt h) (A.unbalanced 0).symm
    have hB0 := rAB.2.mp h0
    have h1 : 1/3<(B.w 1)^2 := lt_of_le_of_ne (le_of_not_gt (fun h' => hB.2.2.2.1 ⟨hB0,h'⟩)) (B.unbalanced 1).symm
    have h2 : 1/3<(B.w 2)^2 := lt_of_le_of_ne (le_of_not_gt (fun h' => hB.2.2.2.2.1 ⟨hB0,h'⟩)) (B.unbalanced 2).symm
    have hc1 := rBC.2.mp h1
    have hd1 := rBD.2.mp h2
    have hc2 : 1/3<cA^2 := lt_of_le_of_ne
      (le_of_not_gt (fun hl => low_pair_impossible cA cB ec hcA hcB hl hc1 hec hcg)) hcAu.symm
    have hd2 : 1/3<dA^2 := lt_of_le_of_ne
      (le_of_not_gt (fun hl => low_pair_impossible dA dB ed hdA hdB hl hd1 hed hdg)) hdAu.symm
    exact hA.2.2.2.2.2 ⟨rAC.1.mpr hc2,rAD.1.mpr hd2⟩

end D5.S3.Quantum.FourierCircuit.Axial.KramersFiveConstantAxialObstruction
