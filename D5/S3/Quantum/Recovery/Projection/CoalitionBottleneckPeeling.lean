/- GID: D5/S3/Quantum/Recovery/Projection/CoalitionBottleneckPeeling
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/CoalitionBottleneckPeeling
   mirror-E: none(waiver:actual-uniform-coalition-row)
   anchors: []
   utility: none
   digest: Exact uniform saturated coalition elimination for all physical shared-row tests. -/
import D5.S3.Quantum.Recovery.Projection.SingletonBottleneckPeeling
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.CoalitionBottleneckPeeling
open IncidenceRecoveryCone SingletonBottleneckPeeling
noncomputable section
set_option autoImplicit false

variable {U L : Type*} [Fintype U] [Fintype L] [DecidableEq U] [DecidableEq L]

/-- Actual shared row assembled from a saturated uniform block, its
two directed cross blocks and the residual low row. -/
def coalitionKernel (t : ℝ) (C : L → L → ℝ) : Sum U L → Sum U L → ℝ
  | .inl _, .inl _ => 1-t
  | .inl _, .inr _ => inwardMass t
  | .inr _, .inl _ => 0
  | .inr l, .inr i => C l i

private def upper (B : Sum U L → Sum U L → ℝ) (i : Sum U L) : ℝ :=
  ∑ j : U, B (.inl j) i

private def lower (B : Sum U L → Sum U L → ℝ) (i : Sum U L) : ℝ :=
  ∑ j : L, B (.inr j) i

private theorem quartic_blocks (t : ℝ) (B : Sum U L → Sum U L → ℝ)
    (x y : Sum U L → ℝ) :
    rowQuartic t B x y =
      rowQuartic t (fun l i : U => B (.inl l) (.inl i))
        (fun i=>x (.inl i)) (fun i=>y (.inl i)) +
      rowQuartic t (fun l i : L => B (.inr l) (.inr i))
        (fun i=>x (.inr i)) (fun i=>y (.inr i)) +
      t*(∑ i : U,(x (.inl i))^2)*(∑ l : L,(y (.inr l))^2) +
      t*(∑ i : L,(x (.inr i))^2)*(∑ l : U,(y (.inl l))^2) +
      (∑ l : U,∑ i : L,B (.inl l) (.inr i)*(x (.inr i))^2*(y (.inl l))^2) +
      (∑ l : L,∑ i : U,B (.inr l) (.inl i)*(x (.inl i))^2*(y (.inr l))^2) -
      2*(∑ i : U,x (.inl i)*y (.inl i))*(∑ i : L,x (.inr i)*y (.inr i)) := by
  simp_rw [rowQuartic,Fintype.sum_sum_type,Finset.sum_add_distrib]
  ring

private theorem saturated_blocks (t : ℝ) (H : Sum U L → ℝ)
    (B : Sum U L → Sum U L → ℝ)
    (hH : ∀ i : U,H (.inl i)=(Fintype.card U:ℝ)*(1-t))
    (hB : ∀ l i,0≤B l i) (hc : ∀ i,(∑ l,B l i)≤H i)
    (hQ : ∀ x y,0≤rowQuartic t B x y) :
    (∑ i : U,upper B (.inl i))=(Fintype.card U:ℝ)^2*(1-t) ∧
    ∀ (l : L) (i : U),B (.inr l) (.inl i)=0 := by
  let r : ℝ := Fintype.card U
  have hu0 (i : U) : 0≤upper B (.inl i) :=
    Finset.sum_nonneg fun l _=>hB _ _
  have hl0 (i : U) : 0≤lower B (.inl i) :=
    Finset.sum_nonneg fun l _=>hB _ _
  have hb (i : U) : upper B (.inl i)+lower B (.inl i)≤r*(1-t) := by
    simpa [Fintype.sum_sum_type,upper,lower,hH,r] using hc (.inl i)
  have hu (i : U) : upper B (.inl i)≤r*(1-t) :=
    (le_add_of_nonneg_right (hl0 i)).trans (hb i)
  have htot : (∑ i : U,upper B (.inl i))≤r^2*(1-t) := by
    calc
      _≤∑ _i : U,r*(1-t) := Finset.sum_le_sum fun i _=>hu i
      _=_ := by simp [r] <;> ring
  let x : Sum U L → ℝ := Sum.elim (fun _=>1) (fun _=>0)
  have he:=hQ x x
  rw [quartic_blocks] at he
  simp [x,rowQuartic] at he
  have hswap : (∑ l : U,∑ i : U,B (.inl l) (.inl i))=
      ∑ i : U,upper B (.inl i) := by
    unfold upper
    rw [Finset.sum_comm]
  rw [hswap] at he
  have he' : 0≤ t*r*r+(∑ i : U,upper B (.inl i))-r^2 := by
    exact sub_nonneg.mpr he
  have htot' : (∑ i : U,upper B (.inl i))=r^2*(1-t) := by
    nlinarith only [htot,he']
  refine ⟨htot',?_⟩
  have hdef : (∑ i : U,(r*(1-t)-upper B (.inl i)))=0 := by
    rw [Finset.sum_sub_distrib,htot']
    simp [r] <;> ring
  have hd (i : U) : upper B (.inl i)=r*(1-t) := by
    have h := Finset.single_le_sum
      (f:=fun i : U=>r*(1-t)-upper B (.inl i))
      (fun j _=>sub_nonneg.mpr (hu j)) (Finset.mem_univ i)
    rw [hdef] at h
    linarith only [h,hu i]
  intro l i
  have hz : lower B (.inl i)=0 := by linarith only [hb i,hd i,hl0 i]
  have hsmall : B (.inr l) (.inl i)≤lower B (.inl i) :=
    Finset.single_le_sum (f:=fun l : L=>B (.inr l) (.inl i))
      (fun j _=>hB _ _) (Finset.mem_univ l)
  rw [hz] at hsmall
  exact le_antisymm hsmall (hB _ _)

/-- Finite two-block perturbation of the actual quartic. The
saturated upper block need not be entrywise constant. -/
private theorem forced_mass (t : ℝ) (ht : 0<t)
    (B : Sum U L → Sum U L → ℝ)
    (hU : (∑ i : U,upper B (.inl i))=(Fintype.card U:ℝ)^2*(1-t))
    (hz : ∀ (l : L) (i : U),B (.inr l) (.inl i)=0)
    (hQ : ∀ x y,0≤rowQuartic t B x y) (i : L) :
    (Fintype.card U:ℝ)*inwardMass t≤upper B (.inr i) := by
  let r : ℝ := Fintype.card U
  let d : ℝ := t+B (.inr i) (.inr i)-1
  by_contra! h
  let gap : ℝ := r*(1/t-t)-upper B (.inr i)
  have hg : 0<gap := by
    dsimp [gap,r]
    unfold inwardMass at h
    linarith only [h]
  let e : ℝ := gap*t^2/(2*(|d|+1))
  have he : 0<e := by dsimp [e]; positivity
  let a : ℝ := Real.sqrt e
  have ha : a^2=e := Real.sq_sqrt he.le
  let x : Sum U L → ℝ := Sum.elim (fun _=>1) (Pi.single i a : L → ℝ)
  let y : Sum U L → ℝ := Sum.elim (fun _=>1) (Pi.single i (a/t) : L → ℝ)
  have hs : (∑ l : U,∑ j : U,B (.inl l) (.inl j))=r^2*(1-t) := by
    rw [Finset.sum_comm]
    exact hU
  have hU0 : rowQuartic t (fun l j : U=>B (.inl l) (.inl j))
      (fun _=>1) (fun _=>1)=0 := by
    simp only [rowQuartic,one_pow,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [hs]
    dsimp [r]
    ring
  have hL0 : rowQuartic t (fun l j : L=>B (.inr l) (.inr j))
      (Pi.single i a : L → ℝ) (Pi.single i (a/t) : L → ℝ)=d*a^4/t^2 := by
    rw [SingletonBottleneckPeeling.quartic_single (J:=L)]
    dsimp [d]
    field_simp [ht.ne'] <;> ring
  have hIn : (∑ l : U,∑ j : L,B (.inl l) (.inr j)*((Pi.single i a : L → ℝ) j)^2*1^2)=
      upper B (.inr i)*a^2 := by
    simp [Pi.single_apply,ite_pow,mul_ite,ite_mul,upper,Finset.sum_mul]
  have hOut : (∑ l : L,∑ j : U,B (.inr l) (.inl j)*1^2*
      ((Pi.single i (a/t) : L → ℝ) l)^2)=0 := by simp [hz]
  have hcalc : rowQuartic t B x y =
      (-gap)*a^2 + d*a^4/t^2 := by
    rw [quartic_blocks]
    simp only [x,y,Sum.elim_inl,Sum.elim_inr]
    rw [hU0,hL0,hIn,hOut]
    have h1 : (∑ j : L,((Pi.single i a : L → ℝ) j)^2)=a^2 := by
      simp [Pi.single_apply,ite_pow]
    have h2 : (∑ j : L,((Pi.single i (a/t) : L → ℝ) j)^2)=(a/t)^2 := by
      simp [Pi.single_apply,ite_pow]
    have h3 : (∑ j : L,(Pi.single i a : L → ℝ) j*(Pi.single i (a/t) : L → ℝ) j)=a*(a/t) := by
      simp [Pi.single_apply,mul_ite,ite_mul]
    rw [h1,h2,h3]
    simp only [one_pow,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    dsimp [gap,r]
    field_simp [ht.ne'] <;> ring
  have hh := hQ x y
  rw [hcalc,show a^4=(a^2)^2 by ring,ha] at hh
  have hf : 0≤e*(-gap+d*e/t^2) := by convert hh using 1 <;> ring
  have hlin : 0≤ -gap+d*e/t^2 := nonneg_of_mul_nonneg_right hf he
  have hb : d*e≤gap*t^2/2 := by
    calc
      _≤(|d|+1)*e := mul_le_mul_of_nonneg_right (by linarith [le_abs_self d]) he.le
      _=_ := by
        dsimp [e]
        have hn : |d|+1≠0 := by positivity
        field_simp [hn] <;> ring
  have hd : d*e/t^2≤gap/2 := (div_le_iff₀ (sq_pos_of_pos ht)).2
    (by convert hb using 1 <;> ring)
  linarith only [hlin,hd,hg]

private theorem cross_blocks (t : ℝ) (ht : 0<t) (x y : Sum U L → ℝ) :
    0≤t*(∑ i : U,(x (.inl i))^2)*(∑ i : L,(y (.inr i))^2)+
      (∑ i : L,(x (.inr i))^2)*(∑ i : U,(y (.inl i))^2)/t-
      2*(∑ i : U,x (.inl i)*y (.inl i))*(∑ i : L,x (.inr i)*y (.inr i)) := by
  let P : ℝ := ∑ i : U,(x (.inl i))^2
  let Q : ℝ := ∑ i : U,(y (.inl i))^2
  let R : ℝ := ∑ i : L,(x (.inr i))^2
  let S : ℝ := ∑ i : L,(y (.inr i))^2
  let Z : ℝ := ∑ i : U,x (.inl i)*y (.inl i)
  let W : ℝ := ∑ i : L,x (.inr i)*y (.inr i)
  have hp : 0≤P := Finset.sum_nonneg fun i _=>sq_nonneg _
  have hq : 0≤Q := Finset.sum_nonneg fun i _=>sq_nonneg _
  have hr : 0≤R := Finset.sum_nonneg fun i _=>sq_nonneg _
  have hs : 0≤S := Finset.sum_nonneg fun i _=>sq_nonneg _
  have hz : Z^2≤P*Q := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hw : W^2≤R*S := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hzw : (Z*W)^2≤(P*Q)*(R*S) := by
    rw [mul_pow]
    exact mul_le_mul hz hw (sq_nonneg _) (mul_nonneg hp hq)
  let a := t*P*S
  let b := R*Q/t
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have hab : a*b=(P*Q)*(R*S) := by dsimp [a,b]; field_simp [ht.ne'] <;> ring
  change 0≤a+b-2*Z*W
  by_contra! h
  have hsum : 0≤a+b := add_nonneg ha hb
  have hn : 0<(2*Z*W-(a+b))*(2*Z*W+(a+b)) :=
    mul_pos (by linarith only [h]) (by linarith only [h,hsum])
  rw [←hab] at hzw
  nlinarith only [hn,hzw,sq_nonneg (a-b)]

private theorem constant_cross_sum {J K : Type*} [Fintype J] [Fintype K]
    (c : ℝ) (u : J → ℝ) (v : K → ℝ) :
    (∑ l,∑ i,c*u i*v l)=c*(∑ i,u i)*(∑ l,v l) := by
  calc
    _ = ∑ l,(c*(∑ i,u i))*v l := by
      apply Finset.sum_congr rfl
      intro l _
      rw [←Finset.sum_mul,←Finset.mul_sum]
    _ = _ := (Finset.mul_sum Finset.univ v (c*(∑ i,u i))).symm

private theorem assembled_gate (t : ℝ) (ht : 0<t) (B : L → L → ℝ)
    (hB : ∀ x y : L → ℝ,0≤rowQuartic t B x y) (x y : Sum U L → ℝ) :
    0≤rowQuartic t (coalitionKernel t B) x y := by
  rw [quartic_blocks]
  have hU :
      rowQuartic t (fun _ _ : U=>1-t)
        (fun i=>x (.inl i)) (fun i=>y (.inl i)) =
       (∑ i : U,(x (.inl i))^2)*(∑ i : U,(y (.inl i))^2)-
        (∑ i : U,x (.inl i)*y (.inl i))^2 := by
    unfold rowQuartic
    rw [show (∑ l : U,∑ i : U,(1-t)*(x (.inl i))^2*(y (.inl l))^2)=
       (1-t)*(∑ i : U,(x (.inl i))^2)*(∑ l : U,(y (.inl l))^2) by
      exact constant_cross_sum _ _ _]
    ring
  have hC : (∑ i : U,x (.inl i)*y (.inl i))^2≤
      (∑ i : U,(x (.inl i))^2)*(∑ i : U,(y (.inl i))^2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hcross := cross_blocks t ht x y
  have hl := hB (fun i=>x (.inr i)) (fun i=>y (.inr i))
  have hsum : (∑ l : U,∑ i : L,inwardMass t*(x (.inr i))^2*(y (.inl l))^2)=
      inwardMass t*(∑ i : L,(x (.inr i))^2)*(∑ l : U,(y (.inl l))^2) := constant_cross_sum _ _ _
  simp only [coalitionKernel,zero_mul,Finset.sum_const_zero,add_zero]
  rw [hU,hsum]
  unfold inwardMass
  have he : t*(∑ i : L,(x (.inr i))^2)*(∑ l : U,(y (.inl l))^2)+
      (1/t-t)*(∑ i : L,(x (.inr i))^2)*(∑ l : U,(y (.inl l))^2)=
      (∑ i : L,(x (.inr i))^2)*(∑ l : U,(y (.inl l))^2)/t := by ring
  linarith only [hC,hcross,hl,he]

private theorem assembled_feasible (t : ℝ) (H : Sum U L → ℝ)
    (ht : 0<t) (ht1 : t≤1)
    (hH : ∀ i : U,H (.inl i)=(Fintype.card U:ℝ)*(1-t))
    (B : L → L → ℝ)
    (h : sharedFeasible t (fun i=>H (.inr i)-(Fintype.card U:ℝ)*inwardMass t) B) :
    sharedFeasible t H (coalitionKernel t B) := by
  obtain ⟨hB,hcol,hrow⟩ := h
  have hin : 0 ≤ inwardMass t := by
    unfold inwardMass
    have h1 : 1≤1/t := (le_div_iff₀ ht).2 (by simpa using ht1)
    linarith only [h1,ht1]
  refine ⟨?_,?_,?_⟩
  · intro l i
    cases l <;> cases i <;> simp [coalitionKernel,sub_nonneg.mpr ht1,hin,hB]
  · intro i
    cases i with
    | inl i => simp [coalitionKernel,Fintype.sum_sum_type,hH] <;> nlinarith
    | inr i =>
      simp only [coalitionKernel,Fintype.sum_sum_type,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
      linarith only [hcol i]
  · exact (quartic_all_iff_probability t _).mp
      (assembled_gate t ht B ((quartic_all_iff_probability t B).mpr hrow))

/-- Exact uniform saturated-coalition elimination, including arbitrary
nonuniform residual capacities. The entire directed block is eliminated;
no uniformity inside the original feasible route is assumed. -/
theorem actual_uniform_coalition_peel (t : ℝ) (H : Sum U L → ℝ)
    (ht : 0<t) (ht1 : t≤1)
    (hH : ∀ i : U,H (.inl i)=(Fintype.card U:ℝ)*(1-t)) :
    (∃ B : Sum U L → Sum U L → ℝ,sharedFeasible t H B) ↔
      ∃ C : L → L → ℝ,sharedFeasible t
        (fun i=>H (.inr i)-(Fintype.card U:ℝ)*inwardMass t) C := by
  classical
  constructor
  · rintro ⟨B,hB,hcol,hrow⟩
    have hQ := (quartic_all_iff_probability t B).mpr hrow
    obtain ⟨hU,hz⟩ := saturated_blocks t H B hH hB hcol hQ
    let C (l i : L) := B (.inr l) (.inr i)
    refine ⟨C,⟨fun l i=>hB _ _,?_,?_⟩⟩
    · intro i
      have hc := hcol (.inr i)
      rw [Fintype.sum_sum_type] at hc
      have hm := forced_mass t ht B hU hz hQ i
      unfold upper at hm
      change (∑ l : L,B (.inr l) (.inr i))≤_
      linarith only [hc,hm]
    · apply (quartic_all_iff_probability t C).mp
      intro x y
      have hh := hQ (Sum.elim (fun _=>0) x) (Sum.elim (fun _=>0) y)
      rw [quartic_blocks] at hh
      simpa [rowQuartic,C] using hh
  · rintro ⟨B,hB⟩
    exact ⟨coalitionKernel t B,assembled_feasible t H ht ht1 hH B hB⟩

/-- Actual residual nonnegative matrix for private multiplicities
(0,2,6,6). The two highest labels are the left summands. -/
def low0266 : Fin 2 → Fin 2 → ℝ :=
  ![![(1/8),3/248],![111/440,(1/8)]]

private theorem low0266_gate (x y : Fin 2 → ℝ) :
    0≤rowQuartic (7/8) low0266 x y := by
  have he : rowQuartic (7/8) low0266 x y =
      (55/62:ℝ)*(x 1*y 0)^2+(62/55:ℝ)*(x 0*y 1)^2-
      2*(x 0*y 1)*(x 1*y 0) := by
    simp [rowQuartic,low0266,Fin.sum_univ_two] <;> ring
  rw [he]
  have h : (55/62:ℝ)*
      ((55/62:ℝ)*(x 1*y 0)^2+(62/55:ℝ)*(x 0*y 1)^2-
        2*(x 0*y 1)*(x 1*y 0)) =
      ((55/62:ℝ)*(x 1*y 0)-x 0*y 1)^2 := by ring
  exact nonneg_of_mul_nonneg_right (by rw [h]; exact sq_nonneg _) (by norm_num)

/-- A genuine two-high, two-low physical shared-row attainer at
risk 7/8. The low degree gap is four, below the uniform-outside
threshold five. The prior arbitrary-CPTP attachment gives physical
optimality from the active coalition lower. -/
theorem actual_coalition_0266_attainer :
    sharedFeasible (7/8)
      (Sum.elim (fun _ : Fin 2=>(1/4:ℝ)) ![1,3/4])
      (coalitionKernel (U:=Fin 2) (7/8) low0266) := by
  apply assembled_feasible
  · norm_num
  · norm_num
  · intro i
    norm_num
  · refine ⟨?_,?_,(quartic_all_iff_probability _ _).mp low0266_gate⟩
    · intro l i
      fin_cases l <;> fin_cases i <;> norm_num [low0266]
    · intro i
      fin_cases i <;> norm_num [low0266,Fin.sum_univ_two,inwardMass]

#print axioms actual_uniform_coalition_peel
#print axioms actual_coalition_0266_attainer
end
end D5.S3.Quantum.Recovery.Projection.CoalitionBottleneckPeeling
