/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/ApproximateBudgetCardinalRisk
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/ApproximateBudgetCardinalRisk
   mirror-E: none(waiver:literal-all-sites-cardinality-risk)
   anchors: []
   utility: none
   digest: Exact physical size-class risks and closed worst-latent size selection for arbitrary site count. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.EqualExcessBudgetDecision
import Mathlib.Data.Nat.Choose.Cast

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.ApproximateBudgetCardinalRisk
open EqualExcessBudgetDecision
noncomputable section
set_option autoImplicit false

variable {α : Type*} [Fintype α] [DecidableEq α]

def budgetClassMass (joint : Bool) (S : Latent α) (u : ℕ) : ℝ :=
  ∑ U∈S.val.powersetCard u,budgetKernel joint S U

private theorem class_mass (S : Latent α) :
    budgetClassMass true S 1=7/(S.val.card+6:ℝ) ∧
    budgetClassMass true S 2=(S.val.card-1:ℝ)/(S.val.card+6:ℝ) ∧
    budgetClassMass false S 1=1/(S.val.card:ℝ) ∧
    budgetClassMass false S 2=(S.val.card-1:ℝ)/(S.val.card:ℝ) := by
  let s : ℝ := S.val.card
  have hs : 0<s := by
    change (0:ℝ)<S.val.card
    exact_mod_cast Finset.card_pos.mpr S.property
  have h6 : 0<s+6 := by positivity
  have h11 : budgetClassMass true S 1=
      (S.val.card.choose 1:ℝ)*(7/(s*(s+6))) := by
    unfold budgetClassMass
    calc
      _ = ∑ U∈S.val.powersetCard 1,7/(s*(s+6)) := by
        apply Finset.sum_congr rfl
        intro U hU
        have hu := Finset.mem_powersetCard.mp hU
        simp [budgetKernel,hu.1,hu.2,s]
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have h12 : budgetClassMass true S 2=
      (S.val.card.choose 2:ℝ)*(2/(s*(s+6))) := by
    unfold budgetClassMass
    calc
      _ = ∑ U∈S.val.powersetCard 2,2/(s*(s+6)) := by
        apply Finset.sum_congr rfl
        intro U hU
        have hu := Finset.mem_powersetCard.mp hU
        simp [budgetKernel,hu.1,hu.2,s]
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have h01 : budgetClassMass false S 1=
      (S.val.card.choose 1:ℝ)*(1/s^2) := by
    unfold budgetClassMass
    calc
      _ = ∑ U∈S.val.powersetCard 1,1/s^2 := by
        apply Finset.sum_congr rfl
        intro U hU
        have hu := Finset.mem_powersetCard.mp hU
        simp [budgetKernel,hu.1,hu.2,s]
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have h02 : budgetClassMass false S 2=
      (S.val.card.choose 2:ℝ)*(2/s^2) := by
    unfold budgetClassMass
    calc
      _ = ∑ U∈S.val.powersetCard 2,2/s^2 := by
        apply Finset.sum_congr rfl
        intro U hU
        have hu := Finset.mem_powersetCard.mp hU
        simp [budgetKernel,hu.1,hu.2,s]
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  rw [Nat.choose_one_right] at h11 h01
  rw [Nat.cast_choose_two] at h12 h02
  change budgetClassMass true S 1=7/(s+6) ∧
    budgetClassMass true S 2=(s-1)/(s+6) ∧
    budgetClassMass false S 1=1/s ∧ budgetClassMass false S 2=(s-1)/s
  rw [h11,h12,h01,h02]
  dsimp [s] at *
  constructor
  · field_simp <;> ring
  constructor
  · field_simp <;> ring
  constructor <;> field_simp <;> ring

def weight (s : ℝ) : ℝ := (s-1)/s
def retention (s : ℝ) : ℝ := s/(s+6)

def jointGap (N s : ℝ) : ℝ :=
  6*(N-1)*((s-1)/(s*((N+6)*s+6*N-13)))

def splitGap (N s : ℝ) : ℝ :=
  (6*(N-1)/(N+6))*((s-1)*(N-s)/((2*N*s-N-s)*(s+6)))

def jointWorst (N : ℕ) : ℕ := if N≤3 then 2 else if N≤43 then 3 else 4
def splitWorst (N : ℕ) : ℕ := if N≤18 then 2 else 3

private theorem joint_den_pos (N s : ℝ) (hN : 2≤N) (hs : 2≤s) :
    0<s*((N+6)*s+6*N-13) := by
  have h := mul_nonneg (show 0≤N-2 by linarith) (show 0≤s-2 by linarith)
  have h' : 0<(N+6)*s+6*N-13 := by nlinarith
  exact mul_pos (by linarith) h'

private theorem split_den_pos (N s : ℝ) (hN : 2≤N) (hs : 2≤s) :
    0<(2*N*s-N-s)*(s+6) := by
  have h := mul_nonneg (show 0≤N-2 by linarith) (show 0≤s-2 by linarith)
  have h' : 0<2*N*s-N-s := by nlinarith
  exact mul_pos h' (by linarith)

private theorem joint_cmp (N s k : ℝ) (hN : 2≤N) (hs : 2≤s) (hk : 2≤k)
    (h : 0≤(s-k)*((N+6)*(s*k-s-k)-(6*N-13))) :
    jointGap N s≤jointGap N k := by
  unfold jointGap
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply (div_le_div_iff₀ (joint_den_pos N s hN hs) (joint_den_pos N k hN hk)).2
  nlinarith only [h]

private theorem split_cmp (N s k : ℝ) (hN : 2≤N) (hs : 2≤s) (hk : 2≤k)
    (h : 0≤(s-k)*(2*N^2*k*s-2*N^2*k-2*N^2*s-5*N^2+
      12*N*k*s-5*N*k-5*N*s+12*N-7*k*s)) :
    splitGap N s≤splitGap N k := by
  unfold splitGap
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (by linarith))
  apply (div_le_div_iff₀ (split_den_pos N s hN hs) (split_den_pos N k hN hk)).2
  nlinarith only [h]

private theorem joint_worst_attains (N s : ℕ) (hN : 2≤N) (hs : 2≤s) (hsN : s≤N) :
    2≤jointWorst N ∧ jointWorst N≤N ∧ jointGap N s≤jointGap N (jointWorst N) := by
  have hNr : (2:ℝ)≤N := by exact_mod_cast hN
  have hsr : (2:ℝ)≤s := by exact_mod_cast hs
  have hsNr : (s:ℝ)≤N := by exact_mod_cast hsN
  unfold jointWorst
  split
  · rename_i h3
    refine ⟨by omega,by omega,?_⟩
    obtain rfl|rfl : s=2 ∨ s=3 := by omega
    · exact le_rfl
    · apply joint_cmp N 3 2 hNr (by norm_num) (by norm_num)
      have h3r : (N:ℝ)≤3 := by exact_mod_cast h3
      nlinarith
  · rename_i h3
    split
    · rename_i h43
      refine ⟨by omega,by omega,?_⟩
      apply joint_cmp N s 3 hNr hsr (by norm_num)
      have h4r : (4:ℝ)≤N := by exact_mod_cast (show 4≤N by omega)
      have h43r : (N:ℝ)≤43 := by exact_mod_cast h43
      by_cases h2 : s=2
      · subst s
        norm_num
        nlinarith only [h4r]
      · have hsr3 : (3:ℝ)≤s := by exact_mod_cast (show 3≤s by omega)
        by_cases h3s : s=3
        · subst s
          simp
        · have hsr4 : (4:ℝ)≤s := by exact_mod_cast (show 4≤s by omega)
          have hprod := mul_nonneg (show 0≤(N:ℝ)+6 by linarith)
            (show 0≤2*(s:ℝ)-8 by linarith)
          apply mul_nonneg (by linarith)
          nlinarith only [hprod,h43r]
    · rename_i h43
      refine ⟨by omega,by omega,?_⟩
      apply joint_cmp N s 4 hNr hsr (by norm_num)
      have h44r : (44:ℝ)≤N := by exact_mod_cast (show 44≤N by omega)
      by_cases hs4 : s≤4
      · have hs4r : (s:ℝ)≤4 := by exact_mod_cast hs4
        by_cases h4 : s=4
        · subst s
          simp
        · have hs3r : (s:ℝ)≤3 := by exact_mod_cast (show s≤3 by omega)
          have hprod := mul_nonneg (show 0≤(N:ℝ)+6 by linarith)
            (show 0≤9-3*(s:ℝ) by linarith)
          apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
          nlinarith only [hprod,h44r]
      · have hs5r : (5:ℝ)≤s := by exact_mod_cast (show 5≤s by omega)
        have hprod := mul_nonneg (show 0≤(N:ℝ)+6 by linarith)
          (show 0≤3*(s:ℝ)-15 by linarith)
        apply mul_nonneg (by linarith)
        nlinarith only [hprod,hNr]

private theorem split_worst_attains (N s : ℕ) (hN : 2≤N) (hs : 2≤s) (hsN : s≤N) :
    2≤splitWorst N ∧ splitWorst N≤N ∧ splitGap N s≤splitGap N (splitWorst N) := by
  have hNr : (2:ℝ)≤N := by exact_mod_cast hN
  have hsr : (2:ℝ)≤s := by exact_mod_cast hs
  unfold splitWorst
  split
  · rename_i h18
    refine ⟨by omega,by omega,?_⟩
    apply split_cmp N s 2 hNr hsr (by norm_num)
    by_cases h2 : s=2
    · subst s
      simp
    · have hs3 : (3:ℝ)≤s := by exact_mod_cast (show 3≤s by omega)
      have h18r : (N:ℝ)≤18 := by exact_mod_cast h18
      have hq := mul_nonneg (show 0≤(N:ℝ)-2 by linarith) (show 0≤18-(N:ℝ) by linarith)
      have hcoef : 0≤2*(N:ℝ)^2+19*N-14 := by nlinarith [sq_nonneg (N:ℝ)]
      have hprod := mul_nonneg hcoef (show 0≤(s:ℝ)-3 by linarith)
      apply mul_nonneg (by linarith)
      nlinarith only [hq,hprod,h18r]
  · rename_i h18
    refine ⟨by omega,by omega,?_⟩
    apply split_cmp N s 3 hNr hsr (by norm_num)
    have h19 : (19:ℝ)≤N := by exact_mod_cast (show 19≤N by omega)
    by_cases h2 : s=2
    · subst s
      have hprod := mul_nonneg (show 0≤(N:ℝ)-19 by linarith)
        (show 0≤3*(N:ℝ)-2 by linarith)
      apply mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      norm_num
      nlinarith only [hprod]
    · by_cases h3 : s=3
      · subst s
        simp
      · have hs4 : (4:ℝ)≤s := by exact_mod_cast (show 4≤s by omega)
        have hcoef : 0≤4*(N:ℝ)^2+31*N-21 := by nlinarith [sq_nonneg (N:ℝ)]
        have hprod := mul_nonneg hcoef (show 0≤(s:ℝ)-4 by linarith)
        have hq : 0≤5*(N:ℝ)^2+121*N-84 := by nlinarith [sq_nonneg (N:ℝ)]
        apply mul_nonneg (by linarith)
        nlinarith only [hprod,hq]

private theorem joint_gap_form (N s : ℝ) (hN : 2≤N) (hs : 2≤s) :
    jointGap N s=(6*(s-1)/(s*(s+6)))/(1+7*(s-1)/((s+6)*(N-1))) := by
  have hD := joint_den_pos N s hN hs
  have hN1 : 0<N-1 := by linarith
  have hs0 : 0<s := by linarith
  have h6 : 0<s+6 := by linarith
  have hDen : 0<1+7*(s-1)/((s+6)*(N-1)) :=
    add_pos_of_pos_of_nonneg (by norm_num)
      (div_nonneg (by linarith) (mul_nonneg h6.le hN1.le))
  unfold jointGap
  field_simp [hD.ne',hN1.ne',hs0.ne',h6.ne',hDen.ne'] <;> ring

private theorem joint_gap_range (N s : ℝ) (hN : 2≤N) (hs : 2≤s) :
    0≤jointGap N s ∧ jointGap N s≤1 := by
  have hN1 : 0<N-1 := by linarith
  have hs0 : 0<s := by linarith
  have h6 : 0<s+6 := by linarith
  rw [joint_gap_form N s hN hs]
  have hD : 0≤7*(s-1)/((s+6)*(N-1)) :=
    div_nonneg (by linarith) (mul_nonneg h6.le hN1.le)
  have hden : 0<1+7*(s-1)/((s+6)*(N-1)) := by linarith
  constructor
  · exact div_nonneg (div_nonneg (by linarith) (mul_nonneg hs0.le h6.le)) hden.le
  · apply (div_le_one hden).2
    have h1 : 6*(s-1)/(s*(s+6))≤1 := by
      apply (div_le_one (mul_pos hs0 h6)).2
      nlinarith [sq_nonneg s]
    linarith

private theorem weight_pos (s : ℝ) (hs : 2≤s) : 0<weight s := by
  unfold weight
  exact div_pos (by linarith) (by linarith)

private theorem weight_mono (N s : ℝ) (hs : 0<s) (h : s≤N) :
    weight s≤weight N := by
  unfold weight
  apply (div_le_div_iff₀ hs (hs.trans_le h)).2
  nlinarith only [h]

private theorem retention_mono (N s : ℝ) (hs : 0<s) (h : s≤N) :
    retention s≤retention N := by
  unfold retention
  apply (div_le_div_iff₀ (by linarith : 0<s+6) (by linarith : 0<N+6)).2
  nlinarith only [h]

private theorem split_gap_form (N s : ℝ) (hN : 2≤N) (hs : 2≤s) :
    splitGap N s=weight N*weight s/(weight N+weight s)*
      (retention N-retention s) := by
  have hD := split_den_pos N s hN hs
  have hw : 0<weight N+weight s := add_pos (weight_pos N hN) (weight_pos s hs)
  have hN0 : 0<N := by linarith
  have hs0 : 0<s := by linarith
  have hN6 : 0<N+6 := by linarith
  have hs6 : 0<s+6 := by linarith
  unfold splitGap weight retention at *
  field_simp [hD.ne',hw.ne',hN0.ne',hs0.ne',hN6.ne',hs6.ne'] <;> ring

private theorem split_gap_range (N s : ℝ) (hN : 2≤N) (hs : 2≤s) (h : s≤N) :
    0≤splitGap N s ∧ splitGap N s≤weight N*retention N := by
  have hNw := weight_pos N hN
  have hsw := weight_pos s hs
  have hsum := add_pos hNw hsw
  have hm := retention_mono N s (by linarith) h
  have hrs : 0≤retention s := by unfold retention; positivity
  have hrN : 0≤retention N := by unfold retention; positivity
  have hc : weight s/(weight N+weight s)≤1 :=
    (div_le_one hsum).2 (by linarith)
  rw [split_gap_form N s hN hs,mul_div_assoc]
  constructor
  · exact mul_nonneg (mul_nonneg hNw.le (div_nonneg hsw.le hsum.le))
      (sub_nonneg.mpr hm)
  · calc
      _≤(weight N*1)*retention N :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc hNw.le)
          (by linarith) (sub_nonneg.mpr hm) (by positivity)
      _=_ := by ring

/-- Cardinality risks of the explicit expansion/contraction constructions.
Masses are aggregated from the protected actual labelled budget laws. -/
def jointCardRisk (S : Latent α) (x : ℝ) : ℝ :=
  max (budgetClassMass false S 1-budgetClassMass true S 1*(1-x))
    (max (budgetClassMass false S 2-budgetClassMass true S 2-
        budgetClassMass true S 1*x*(S.val.card-1:ℝ)/(Fintype.card α-1:ℝ))
      (budgetClassMass true S 1*x*(Fintype.card α-(S.val.card:ℝ))/(Fintype.card α-1:ℝ)))

def splitCardRisk (S : Latent α) (y : ℝ) : ℝ :=
  |budgetClassMass false S 2*y-budgetClassMass true S 2|

private theorem joint_card_upper (S : Latent α) (hN : 2≤Fintype.card α) :
    let x := jointGap (Fintype.card α) (jointWorst (Fintype.card α))
    0≤x ∧ x≤1 ∧ jointCardRisk S x≤x ∧
      (S.val.card=1 → jointCardRisk S x=x) := by
  let N : ℝ := Fintype.card α
  let s : ℝ := S.val.card
  let x := jointGap N (jointWorst (Fintype.card α))
  have hNr : 2≤N := by
    change (2:ℝ)≤Fintype.card α
    exact_mod_cast hN
  have hw := joint_worst_attains (Fintype.card α) 2 hN le_rfl hN
  have hw2 : (2:ℝ)≤jointWorst (Fintype.card α) := by exact_mod_cast hw.1
  have hx := joint_gap_range N (jointWorst (Fintype.card α)) hNr hw2
  change 0≤x ∧ x≤1 ∧ jointCardRisk S x≤x ∧ (S.val.card=1 → jointCardRisk S x=x)
  refine ⟨hx.1,hx.2,?_,?_⟩
  · have hcard := Finset.card_le_univ S.val
    have hsN : s≤N := by
      change (S.val.card:ℝ)≤Fintype.card α
      exact_mod_cast hcard
    have hs0 : 0<s := by
      change (0:ℝ)<S.val.card
      exact_mod_cast Finset.card_pos.mpr S.property
    have hs1 : 1≤s := by
      change (1:ℝ)≤S.val.card
      exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr S.property)
    have h6 : 0<s+6 := by linarith
    have hN1 : 0<N-1 := by linarith
    obtain ⟨hm1,hm2,hn1,hn2⟩ := class_mass S
    unfold jointCardRisk
    rw [hm1,hm2,hn1,hn2]
    change max (1/s-7/(s+6)*(1-x))
      (max ((s-1)/s-(s-1)/(s+6)-7/(s+6)*x*(s-1)/(N-1))
        (7/(s+6)*x*(N-s)/(N-1)))≤x
    apply max_le
    · have he : 1/s-7/(s+6)*(1-x)=7*x/(s+6)-6*(s-1)/(s*(s+6)) := by
        field_simp [hs0.ne',h6.ne'] <;> ring
      rw [he]
      apply (sub_le_self _ (div_nonneg (by linarith) (mul_nonneg hs0.le h6.le))).trans
      apply (div_le_iff₀ h6).2
      nlinarith only [mul_nonneg hx.1 (show 0≤s-1 by linarith)]
    · apply max_le
      · by_cases h1 : S.val.card=1
        · have hsr : s=1 := by simpa [s,h1]
          rw [hsr]
          norm_num <;> exact hx.1
        · have hs2 : 2≤S.val.card := by have hp:=Finset.card_pos.mpr S.property; omega
          have hsr2 : 2≤s := by
            change (2:ℝ)≤S.val.card
            exact_mod_cast hs2
          have hmax := (joint_worst_attains (Fintype.card α) S.val.card hN hs2 hcard).2.2
          change jointGap N s≤x at hmax
          rw [joint_gap_form N s hNr hsr2] at hmax
          have hD : 0<1+7*(s-1)/((s+6)*(N-1)) :=
            add_pos_of_pos_of_nonneg (by norm_num)
              (div_nonneg (by linarith) (mul_nonneg h6.le hN1.le))
          have hh := (div_le_iff₀ hD).1 hmax
          have he : (s-1)/s-(s-1)/(s+6)-7/(s+6)*x*(s-1)/(N-1)=
              6*(s-1)/(s*(s+6))-x*(7*(s-1)/((s+6)*(N-1))) := by
            field_simp [hs0.ne',h6.ne',hN1.ne'] <;> ring
          rw [he]
          linarith only [hh]
      · have hA : 7/(s+6)≤1 := (div_le_one h6).2 (by linarith)
        have hB : (N-s)/(N-1)≤1 := (div_le_one hN1).2 (by linarith)
        have hB0 : 0≤(N-s)/(N-1) := div_nonneg (sub_nonneg.mpr hsN) hN1.le
        rw [mul_div_assoc]
        calc
          _≤(1*x)*1 := mul_le_mul (mul_le_mul_of_nonneg_right hA hx.1) hB hB0
              (by simpa using hx.1)
          _=x := by ring
  · intro h1
    obtain ⟨hm1,hm2,hn1,hn2⟩ := class_mass S
    unfold jointCardRisk
    rw [hm1,hm2,hn1,hn2,h1]
    norm_num only [Nat.cast_one]
    change max (1-1*(1-x)) (max (0-1*x*0/(N-1)) (1*x*(N-1)/(N-1)))=x
    have hN1 : N-1≠0 := by linarith
    have hC : x*(N-1)/(N-1)=x := by field_simp [hN1]
    have hA : 1-(1-x)=x := by ring
    simp [hA,hC] <;> exact hx.1

private theorem split_card_upper (S : Latent α) (hN : 2≤Fintype.card α) :
    let N : ℝ := Fintype.card α
    let δ := splitGap N (splitWorst (Fintype.card α))
    let y := retention N-δ/weight N
    0≤y ∧ y≤1 ∧ splitCardRisk S y≤δ ∧
      (S.val.card=Fintype.card α → splitCardRisk S y=δ) := by
  let N : ℝ := Fintype.card α
  let s : ℝ := S.val.card
  let δ := splitGap N (splitWorst (Fintype.card α))
  let y := retention N-δ/weight N
  have hNr : 2≤N := by
    change (2:ℝ)≤Fintype.card α
    exact_mod_cast hN
  have hNw := weight_pos N hNr
  have hw := split_worst_attains (Fintype.card α) 2 hN le_rfl hN
  have hw2 : (2:ℝ)≤splitWorst (Fintype.card α) := by exact_mod_cast hw.1
  have hwN : (splitWorst (Fintype.card α):ℝ)≤N := by
    change (splitWorst (Fintype.card α):ℝ)≤Fintype.card α
    exact_mod_cast hw.2.1
  have hδ := split_gap_range N (splitWorst (Fintype.card α)) hNr hw2 hwN
  have hdiv : δ/weight N≤retention N := (div_le_iff₀ hNw).2 (by simpa [mul_comm] using hδ.2)
  have hy0 : 0≤y := sub_nonneg.mpr hdiv
  have hyN : y≤retention N := sub_le_self _ (div_nonneg hδ.1 hNw.le)
  have hy1 : y≤1 := hyN.trans (by unfold retention; apply (div_le_one _).2 <;> linarith)
  change 0≤y ∧ y≤1 ∧ splitCardRisk S y≤δ ∧
    (S.val.card=Fintype.card α → splitCardRisk S y=δ)
  refine ⟨hy0,hy1,?_,?_⟩
  · have hcard:=Finset.card_le_univ S.val
    have hsN : s≤N := by
      change (S.val.card:ℝ)≤Fintype.card α
      exact_mod_cast hcard
    have hs0 : 0<s := by
      change (0:ℝ)<S.val.card
      exact_mod_cast Finset.card_pos.mpr S.property
    obtain ⟨hm1,hm2,hn1,hn2⟩ := class_mass S
    unfold splitCardRisk
    rw [hm2,hn2]
    change |(s-1)/s*y-(s-1)/(s+6)|≤δ
    have he : (s-1)/(s+6)=weight s*retention s := by
      unfold weight retention
      field_simp [hs0.ne',show s+6≠0 by linarith] <;> ring
    rw [he]
    change |weight s*y-weight s*retention s|≤δ
    rw [←mul_sub,abs_mul]
    by_cases h1 : S.val.card=1
    · have hsr : s=1 := by simpa [s,h1]
      rw [hsr]
      norm_num [weight] <;> exact hδ.1
    · have hs2 : 2≤S.val.card := by have hp:=Finset.card_pos.mpr S.property; omega
      have hs2r : 2≤s := by
        change (2:ℝ)≤S.val.card
        exact_mod_cast hs2
      have hsw := weight_pos s hs2r
      rw [abs_of_pos hsw]
      have hwm := weight_mono N s hs0 hsN
      have hrm := retention_mono N s hs0 hsN
      have hmax := (split_worst_attains (Fintype.card α) S.val.card hN hs2 hcard).2.2
      change splitGap N s≤δ at hmax
      rw [split_gap_form N s hNr hs2r] at hmax
      have hsum := add_pos hNw hsw
      have hh : weight N*weight s*(retention N-retention s)≤δ*(weight N+weight s) := by
        apply (div_le_iff₀ hsum).1
        calc
          _ = weight N*weight s/(weight N+weight s)*(retention N-retention s) := by
            field_simp [hsum.ne'] <;> ring
          _≤δ := hmax
      have hl : -(δ/weight s)≤y-retention s := by
        have hc := div_le_div_of_nonneg_left hδ.1 hsw hwm
        dsimp [y]
        linarith
      have hu : y-retention s≤δ/weight s := by
        dsimp [y]
        apply (mul_le_mul_iff_right₀ (mul_pos hNw hsw)).1
        field_simp [hNw.ne',hsw.ne']
        nlinarith only [hh]
      have habs := abs_le.mpr ⟨hl,hu⟩
      exact (mul_le_mul_of_nonneg_left habs hsw.le).trans_eq
        (by field_simp [hsw.ne'])
  · intro h
    obtain ⟨hm1,hm2,hn1,hn2⟩ := class_mass S
    unfold splitCardRisk
    rw [hm2,hn2,h]
    change |weight N*y-(N-1)/(N+6)|=δ
    have he : (N-1)/(N+6)=weight N*retention N := by
      unfold weight retention
      field_simp [show N≠0 by linarith,show N+6≠0 by linarith] <;> ring
    rw [he,←mul_sub]
    have hy : y-retention N=-(δ/weight N) := by dsimp [y]; ring
    rw [hy,abs_mul,abs_of_pos hNw,abs_neg,abs_of_nonneg (div_nonneg hδ.1 hNw.le)]
    field_simp [hNw.ne']
    rfl

/-- Exact aggregate actual budget laws and the two closed worst-latent
size indices for the cardinality deficiency expressions. This does not
assert the full arbitrary-kernel all-N lower bound is native here. -/
theorem actual_budget_cardinal_extrema (S : Latent α) (hN : 2≤Fintype.card α)
    (s : ℕ) (hs : 2≤s) (hsN : s≤Fintype.card α) :
    (budgetClassMass true S 1=7/(S.val.card+6:ℝ) ∧
    budgetClassMass true S 2=(S.val.card-1:ℝ)/(S.val.card+6:ℝ) ∧
    budgetClassMass false S 1=1/(S.val.card:ℝ) ∧
    budgetClassMass false S 2=(S.val.card-1:ℝ)/(S.val.card:ℝ)) ∧
    (2≤jointWorst (Fintype.card α) ∧ jointWorst (Fintype.card α)≤Fintype.card α ∧
      jointGap (Fintype.card α) s≤jointGap (Fintype.card α) (jointWorst (Fintype.card α))) ∧
    (2≤splitWorst (Fintype.card α) ∧ splitWorst (Fintype.card α)≤Fintype.card α ∧
      splitGap (Fintype.card α) s≤splitGap (Fintype.card α) (splitWorst (Fintype.card α))) ∧
    (let x := jointGap (Fintype.card α) (jointWorst (Fintype.card α));
      0≤x ∧ x≤1 ∧ jointCardRisk S x≤x ∧
        (S.val.card=1 → jointCardRisk S x=x)) ∧
    (let N : ℝ := Fintype.card α;
      let δ := splitGap N (splitWorst (Fintype.card α));
      let y := retention N-δ/weight N;
      0≤y ∧ y≤1 ∧ splitCardRisk S y≤δ ∧
        (S.val.card=Fintype.card α → splitCardRisk S y=δ)) :=
  ⟨class_mass S,joint_worst_attains _ _ hN hs hsN,split_worst_attains _ _ hN hs hsN,
    joint_card_upper S hN,split_card_upper S hN⟩

#print axioms actual_budget_cardinal_extrema
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.ApproximateBudgetCardinalRisk
