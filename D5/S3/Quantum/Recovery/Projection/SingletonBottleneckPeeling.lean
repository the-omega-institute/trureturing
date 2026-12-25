/- GID: D5/S3/Quantum/Recovery/Projection/SingletonBottleneckPeeling
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/SingletonBottleneckPeeling
   mirror-E: none(waiver:exact-singleton-bottleneck-physical-row)
   anchors: []
   utility: none
   digest: Exact all-probability singleton bottleneck peel and directed heterogeneous witness. -/
import D5.S3.Quantum.Recovery.Projection.IncidenceRecoveryCone
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.SingletonBottleneckPeeling
open IncidenceRecoveryCone
noncomputable section
set_option autoImplicit false

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The exact directed incoming mass required by a saturated
singleton source at risk t. -/
def inwardMass (t : ℝ) : ℝ := 1/t-t

/-- The explicit full nonnegative shared row after peeling one
saturated singleton source, numbered none. -/
def peelKernel (t : ℝ) (B : I  →  I  →  ℝ) : Option I  →  Option I  →  ℝ
  | none,none => 1-t
  | none,some _ => inwardMass t
  | some _,none => 0
  | some l,some i => B l i

theorem quartic_single {J : Type*} [Fintype J] [DecidableEq J]
    (t : ℝ) (B : J  →  J  →  ℝ) (i : J) (r z : ℝ) :
    rowQuartic t B (Pi.single i r) (Pi.single i z)=(t+B i i-1)*r^2*z^2 := by
  classical
  simp [rowQuartic,Pi.single_apply,ite_pow,mul_ite,ite_mul,eq_comm] <;> ring

/-- Exact expansion of the protected quartic when the bottleneck
coordinate is separated from the other labels. -/
private theorem quartic_split (t : ℝ) (B : Option I  →  Option I  →  ℝ)
    (x y : Option I  →  ℝ) :
    rowQuartic t B x y =
      rowQuartic t (fun l i=>B (some l) (some i))
        (fun i=>x (some i)) (fun i=>y (some i))+
      (t+B none none-1)*(x none)^2*(y none)^2+
      t*(x none)^2*(∑ l,(y (some l))^2)+
      t*(∑ i,(x (some i))^2)*(y none)^2+
      (∑ l,B (some l) none*(x none)^2*(y (some l))^2)+
      (∑ i,B none (some i)*(x (some i))^2*(y none)^2)-
      2*x none*y none*(∑ i,x (some i)*y (some i)) := by
  simp_rw [rowQuartic,Fintype.sum_option,Finset.sum_add_distrib]
  ring

private theorem cross_nonneg (t : ℝ) (ht : 0<t) (x y : ℝ)
    (u v : I  →  ℝ) :
    0≤t*x^2*(∑ i,(v i)^2)+(∑ i,(u i)^2)*y^2/t-
      2*x*y*(∑ i,u i*v i) := by
  let P : ℝ:=∑ i,(u i)^2
  let Q : ℝ:=∑ i,(v i)^2
  let Z : ℝ:=∑ i,u i*v i
  have hP : 0≤P := Finset.sum_nonneg fun i _=>sq_nonneg _
  have hQ : 0≤Q := Finset.sum_nonneg fun i _=>sq_nonneg _
  have hC : Z^2≤P*Q := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  change 0≤t*x^2*Q+P*y^2/t-2*x*y*Z
  by_cases h0 : Q=0
  · have hz : Z=0 := by rw [h0,mul_zero] at hC; nlinarith only [hC,sq_nonneg Z]
    simp only [h0,hz,mul_zero,zero_mul,sub_zero,zero_add]
    exact div_nonneg (mul_nonneg hP (sq_nonneg _)) ht.le
  · have hpos : 0<t*Q := mul_pos ht (lt_of_le_of_ne hQ (Ne.symm h0))
    have he : (t*Q)*(t*x^2*Q+P*y^2/t-2*x*y*Z)=
        (t*Q*x-y*Z)^2+y^2*(P*Q-Z^2) := by
      field_simp [ht.ne'] <;> ring
    have hn : 0≤(t*Q)*(t*x^2*Q+P*y^2/t-2*x*y*Z) := by
      rw [he]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hC))
    exact nonneg_of_mul_nonneg_right hn hpos

private theorem peel_quartic (t : ℝ) (ht : 0<t) (B : I  →  I  →  ℝ)
    (hB : ∀ x y : I → ℝ,0≤rowQuartic t B x y) (x y : Option I → ℝ) :
    0≤rowQuartic t (peelKernel t B) x y := by
  rw [quartic_split]
  have hsum : (∑ i,peelKernel t B none (some i)*(x (some i))^2*(y none)^2)=
      inwardMass t*(∑ i,(x (some i))^2)*(y none)^2 := by
    simp only [peelKernel,Finset.sum_mul,Finset.mul_sum]
  rw [hsum]
  simp only [peelKernel,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]
  have hc := cross_nonneg t ht (x none) (y none)
    (fun i=>x (some i)) (fun i=>y (some i))
  have hl := hB (fun i=>x (some i)) (fun i=>y (some i))
  unfold inwardMass
  have he :
      t*(∑ i,(x (some i))^2)*(y none)^2+
        (1/t-t)*(∑ i,(x (some i))^2)*(y none)^2 =
      (∑ i,(x (some i))^2)*(y none)^2/t := by ring
  linarith only [hl,hc,he]

/-- The saturated singleton imposes its exact inward mass, by a
finite explicit product-vector perturbation with nonzero gap.
No derivative, compactness, or limiting argument is used. -/
private theorem forced_inward (t : ℝ) (ht : 0<t)
    (B : Option I → Option I → ℝ)
    (hdiag : B none none=1-t) (hzero : ∀ l : I,B (some l) none=0)
    (H : ∀ x y : Option I → ℝ,0≤rowQuartic t B x y) (i : I) :
    inwardMass t≤B none (some i) := by
  classical
  by_contra! h
  let gap : ℝ:=1/t-t-B none (some i)
  let d : ℝ:=t+B (some i) (some i)-1
  have hg : 0<gap := by unfold inwardMass at h; dsimp [gap]; linarith only [h]
  let e : ℝ:=gap*t^2/(2*(|d|+1))
  have he : 0<e := by dsimp [e]; positivity
  let r : ℝ:=Real.sqrt e
  have hr : r^2=e := Real.sq_sqrt he.le
  let x : Option I → ℝ := fun o=>Option.elim o 1 (Pi.single i r : I → ℝ)
  let y : Option I → ℝ := fun o=>Option.elim o 1 (Pi.single i (r/t) : I → ℝ)
  have hcalc : rowQuartic t B x y =
      (t+B none (some i)-1/t)*r^2+d*r^4/t^2 := by
    rw [quartic_split]
    change rowQuartic t (fun l j=>B (some l) (some j)) (Pi.single i r : I → ℝ) (Pi.single i (r/t) : I → ℝ)+
      (t+B none none-1)*1^2*1^2+t*1^2*(∑ l,((Pi.single i (r/t) : I → ℝ) l)^2)+
      t*(∑ j,((Pi.single i r : I → ℝ) j)^2)*1^2+
      (∑ l,B (some l) none*1^2*((Pi.single i (r/t) : I → ℝ) l)^2)+
      (∑ j,B none (some j)*((Pi.single i r : I → ℝ) j)^2*1^2)-
      2*1*1*(∑ j,(Pi.single i r : I → ℝ) j*(Pi.single i (r/t) : I → ℝ) j)=_
    rw [quartic_single (J:=I),hdiag]
    have h1 : (∑ j : I,((Pi.single i r : I → ℝ) j)^2)=r^2 := by
      simp [Pi.single_apply,ite_pow]
    have h2 : (∑ j : I,((Pi.single i (r/t) : I → ℝ) j)^2)=(r/t)^2 := by
      simp [Pi.single_apply,ite_pow]
    have h3 : (∑ j : I,B none (some j)*((Pi.single i r : I → ℝ) j)^2*1^2)=
        B none (some i)*r^2 := by
      simp [Pi.single_apply,ite_pow,mul_ite,ite_mul]
    have h4 : (∑ j : I,(Pi.single i r : I → ℝ) j*(Pi.single i (r/t) : I → ℝ) j)=r*(r/t) := by
      simp [Pi.single_apply,mul_ite,ite_mul]
    rw [h1,h2,h3,h4]
    simp only [hzero,zero_mul,Finset.sum_const_zero]
    dsimp [d]
    field_simp [ht.ne'] <;> ring
  have hh:=H x y
  rw [hcalc,show r^4=(r^2)^2 by ring,hr] at hh
  have hfac : 0≤e*(-gap+d*e/t^2) := by
    convert hh using 1 <;> dsimp [gap] <;> ring
  have hh' : 0≤ -gap+d*e/t^2 := nonneg_of_mul_nonneg_right hfac he
  have hbound : d*e≤gap*t^2/2 := by
    calc
      _≤(|d|+1)*e := mul_le_mul_of_nonneg_right (by linarith [le_abs_self d]) he.le
      _=_ := by
        dsimp [e]
        have hne : |d|+1≠0 := by positivity
        field_simp [hne] <;> ring
  have hf : d*e/t^2≤gap/2 := (div_le_iff₀ (sq_pos_of_pos ht)).2 (by
    convert hbound using 1 <;> ring)
  linarith only [hg,hh',hf]

/-- Exact full shared-column cone. The capacity function is the
actual private-singleton residual capacity and is allowed real
values after one bottleneck has been removed. -/
def sharedFeasible {J : Type*} [Fintype J] (t : ℝ)
    (H : J → ℝ) (B : J → J → ℝ) : Prop :=
  (∀ l i,0≤B l i) ∧ (∀ i,(∑ l,B l i)≤H i) ∧
    ∀ p q,prob p → prob q → rowProbability t B p q

/-- Complete actual singleton-bottleneck peeling. No alternative
decoder routes are restricted: all full shared probability tests
and column budgets are equivalent to the smaller actual row cone
with precisely the inward directed mass subtracted. -/
theorem actual_singleton_bottleneck_peel (t : ℝ) (H : Option I → ℝ)
    (ht : 0<t) (ht1 : t≤1) (hH : H none=1-t) :
    (∃ B : Option I → Option I → ℝ,sharedFeasible t H B) ↔
      ∃ B : I → I → ℝ,sharedFeasible t (fun i=>H (some i)-inwardMass t) B := by
  classical
  constructor
  · rintro ⟨B,hB,hcol,hrow⟩
    have HQ := (quartic_all_iff_probability t B).mpr hrow
    have hdiag0 : 1-t≤B none none := by
      have h:=HQ (Pi.single none 1) (Pi.single none 1)
      rw [quartic_single (J:=Option I)] at h
      norm_num at h
      linarith only [h]
    have hcol0 := hcol none
    rw [Fintype.sum_option,hH] at hcol0
    have hsum : 0≤∑ l : I,B (some l) none := Finset.sum_nonneg fun l _=>hB _ _
    have hdiag : B none none=1-t := by linarith only [hdiag0,hcol0,hsum]
    have hzero (l : I) : B (some l) none=0 := by
      have he : (∑ k : I,B (some k) none)=0 := by linarith only [hdiag,hcol0,hsum]
      have hh := Finset.single_le_sum (f:=fun k : I=>B (some k) none)
        (fun k _=>hB _ _) (Finset.mem_univ l)
      rw [he] at hh
      exact le_antisymm hh (hB _ _)
    let C (l i : I) := B (some l) (some i)
    refine ⟨C,⟨fun l i=>hB _ _,?_,?_⟩⟩
    · intro i
      have h := hcol (some i)
      rw [Fintype.sum_option] at h
      have hc:=forced_inward t ht B hdiag hzero HQ i
      change (∑ l : I,B (some l) (some i))≤_
      linarith only [h,hc]
    · apply (quartic_all_iff_probability t C).mp
      intro x y
      let x' : Option I → ℝ := fun o=>Option.elim o 0 x
      let y' : Option I → ℝ := fun o=>Option.elim o 0 y
      have hh:=HQ x' y'
      rw [quartic_split] at hh
      simpa [x',y',C] using hh
  · rintro ⟨C,hC,hcol,hrow⟩
    have hin : 0 ≤ inwardMass t := by
      unfold inwardMass
      have h1 : 1≤1/t := (le_div_iff₀ ht).2 (by simpa using ht1)
      linarith only [h1,ht1]
    refine ⟨peelKernel t C,⟨?_,?_,?_⟩⟩
    · intro l i
      cases l <;> cases i <;> simp [peelKernel,sub_nonneg.mpr ht1,hin,hC]
    · intro i
      cases i with
      | none => simp [peelKernel,Fintype.sum_option,hH]
      | some i =>
        simp only [Fintype.sum_option,peelKernel]
        linarith only [hcol i]
    · exact (quartic_all_iff_probability t _).mp
        (peel_quartic t ht C ((quartic_all_iff_probability t C).mpr hrow))

/-- Concrete low-label shared matrix for the heterogeneous
private counts (0,2,5), after the exact singleton peel. -/
def low025 : Fin 2 → Fin 2 → ℝ :=
  ![![(1/6),2/15],![7/15,(1/6)]]

private theorem low025_gate (x y : Fin 2 → ℝ) :
    0≤rowQuartic (5/6) low025 x y := by
  have he : rowQuartic (5/6) low025 x y=
      (29/30:ℝ)*(x 1*y 0)^2+(13/10:ℝ)*(x 0*y 1)^2-
      2*(x 0*y 1)*(x 1*y 0) := by
    simp [rowQuartic,low025,Fin.sum_univ_two] <;> ring
  rw [he]
  have hh : (29/30:ℝ)*
      ((29/30:ℝ)*(x 1*y 0)^2+(13/10:ℝ)*(x 0*y 1)^2-
        2*(x 0*y 1)*(x 1*y 0)) =
      ((29/30:ℝ)*(x 1*y 0)-x 0*y 1)^2+
        (77/300:ℝ)*(x 0*y 1)^2 := by ring
  have hn : 0≤(29/30:ℝ)*
      ((29/30:ℝ)*(x 1*y 0)^2+(13/10:ℝ)*(x 0*y 1)^2-
        2*(x 0*y 1)*(x 1*y 0)) := by rw [hh]; positivity
  exact nonneg_of_mul_nonneg_right hn (by norm_num)

/-- The actual heterogeneous singleton-bound example with private
counts (0,2,5). Its two low source budgets are 1 and 2/3, and
the saturated highest source budget is 1/6. The explicit directed
peel is feasible at risk 5/6, beyond the uniform-gap sufficient
criterion. The private singleton and all-CPTP operator assembly
are the separate previously established physical reduction. -/
theorem actual_singleton_025_attainer :
    sharedFeasible (5/6) (fun o : Option (Fin 2)=>
      Option.elim o (1/6) ![1,2/3]) (peelKernel (5/6) low025) := by
  let H : Option (Fin 2) → ℝ := fun o=>Option.elim o (1/6) ![1,2/3]
  have hlow : sharedFeasible (5/6) (fun i=>H (some i)-inwardMass (5/6)) low025 := by
    refine ⟨?_,?_,(quartic_all_iff_probability _ _).mp low025_gate⟩
    · intro l i
      fin_cases l <;> fin_cases i <;> norm_num [low025]
    · intro i
      fin_cases i <;> norm_num [low025,Fin.sum_univ_two,H,inwardMass]
  refine ⟨?_,?_,?_⟩
  · intro l i
    cases l <;> cases i <;> try (norm_num [peelKernel,inwardMass])
    exact hlow.1 _ _
  · intro i
    cases i with
    | none => norm_num [H,peelKernel,Fintype.sum_option]
    | some i =>
      change (∑ l,peelKernel (5/6) low025 l (some i))≤H (some i)
      rw [Fintype.sum_option]
      change inwardMass (5/6)+(∑ l,low025 l i)≤H (some i)
      linarith only [hlow.2.1 i]
  · exact (quartic_all_iff_probability _ _).mp
      (peel_quartic (5/6) (by norm_num) low025 low025_gate)

#print axioms quartic_single
#print axioms actual_singleton_bottleneck_peel
#print axioms actual_singleton_025_attainer
end
end D5.S3.Quantum.Recovery.Projection.SingletonBottleneckPeeling
