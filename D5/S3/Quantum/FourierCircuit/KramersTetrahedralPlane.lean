/- GID: D5/S3/Quantum/FourierCircuit/KramersTetrahedralPlane
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersTetrahedralPlane
   mirror-E: none(waiver:exact-quaternionic-axis-obstruction)
   anchors: []
   utility: none
   digest: Four tetrahedral packets cannot satisfy the complete rooted actual Kramers axis-orbit charts. -/
import D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Quaternion InnerProductSpace
noncomputable section
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.KramersTetrahedralPlane
open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel

private abbrev H := ℍ[ℝ]
def turn (q : H) : H := (unitI : H) * q * star (unitI : H)
private def omega : H := ⟨-1/2, Real.sqrt 3/2, 0, 0⟩
def orbit (i : Fin 3) (q : H) : H :=
  if i = 0 then q else if i = 1 then star omega*q*omega else omega*q*star omega
def chart (a b x y : ℝ) : H := ⟨0,b*x,-a*x,y⟩
def normal (a b : ℝ) : H := ⟨0,a,b,0⟩

/-- Actual rooted packet chart.  The three external transported axes are
    orthogonal to the three cubic rotations of the common aligned axis.
    Pairwise axis tests are the half-turn transport of the tetrahedron. -/
structure RootChart where
  w : Fin 3 → H
  m : H
  pure_w : ∀ i, (w i).re=0
  unit_w : ∀ i, Quaternion.normSq (w i)=1
  pure_m : m.re=0
  unit_m : Quaternion.normSq m=1
  closure : ∀ i, ⟪w i, orbit i m⟫_ℝ=0
  pair : ∀ i j, i≠j → ⟪w i, turn (w j)⟫_ℝ=0

private lemma turn_form (q : H) : turn q=⟨q.re,q.imI,-q.imJ,-q.imK⟩ := by
  ext <;> simp [turn,unitI,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring

private lemma orbit_one (q : H) :
    orbit 1 q=⟨q.re,q.imI,-q.imJ/2-Real.sqrt 3*q.imK/2,
      Real.sqrt 3*q.imJ/2-q.imK/2⟩ := by
  have hs : Real.sqrt 3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  ext <;> norm_num [orbit,omega,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring_nf <;>
    norm_num [hs] <;> ring

private lemma orbit_two (q : H) :
    orbit 2 q=⟨q.re,q.imI,-q.imJ/2+Real.sqrt 3*q.imK/2,
      -Real.sqrt 3*q.imJ/2-q.imK/2⟩ := by
  have hs : Real.sqrt 3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  ext <;> norm_num [orbit,omega,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring_nf <;>
    norm_num [hs] <;> ring

private lemma not_all_parallel (T : RootChart) (v : H)
    (hv : ∀ i, T.w i=v ∨ T.w i=-v) : False := by
  have hp : v.re=0 := by
    rcases hv 0 with h|h
    · simpa [h] using T.pure_w 0
    · have H := T.pure_w 0
      rw [h] at H
      simpa using H
  have hn : Quaternion.normSq v=1 := by
    rcases hv 0 with h|h
    · simpa [h] using T.unit_w 0
    · have H := T.unit_w 0
      rw [h] at H
      simpa [Quaternion.normSq_def'] using H
  have hc : ∀ i, ⟪v,orbit i T.m⟫_ℝ=0 := by
    intro i
    have H := T.closure i
    rcases hv i with h|h <;> rw [h] at H
    · exact H
    · simpa using H
  have ht : ⟪v,turn v⟫_ℝ=0 := by
    have H := T.pair 0 1 (by decide)
    rcases hv 0 with h0|h0 <;> rcases hv 1 with h1|h1 <;>
      rw [h0,h1] at H <;> simp [turn,mul_neg,neg_mul] at H ⊢ <;> exact H
  have hnorm : v.imI^2+v.imJ^2+v.imK^2=1 := by
    simpa [Quaternion.normSq_def',hp] using hn
  rw [turn_form,inner_eq_components] at ht
  simp [hp] at ht
  have hi : v.imI^2=1/2 := by nlinarith
  have hjk : v.imJ^2+v.imK^2=1/2 := by linarith
  have hi0 : v.imI≠0 := by intro h; rw [h] at hi; norm_num at hi
  have e0 := hc 0
  have e1 := hc 1
  have e2 := hc 2
  rw [show orbit 0 T.m=T.m by simp [orbit],inner_eq_components] at e0
  rw [orbit_one,inner_eq_components] at e1
  rw [orbit_two,inner_eq_components] at e2
  simp [hp,T.pure_m] at e0 e1 e2
  have hz : v.imI*T.m.imI=0 := by linear_combination (e0+e1+e2)/3
  have hmI : T.m.imI=0 := (mul_eq_zero.mp hz).resolve_left hi0
  rw [hmI] at e0 e1 e2
  have hdot : v.imJ*T.m.imJ+v.imK*T.m.imK=0 := by linarith
  have hcross : v.imJ*T.m.imK-v.imK*T.m.imJ=0 := by
    have h : Real.sqrt 3*(v.imJ*T.m.imK-v.imK*T.m.imJ)=0 := by
      linear_combination e2-e1
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))
  have hJ : (v.imJ^2+v.imK^2)*T.m.imJ=0 := by
    linear_combination v.imJ*hdot-v.imK*hcross
  have hK : (v.imJ^2+v.imK^2)*T.m.imK=0 := by
    linear_combination v.imK*hdot+v.imJ*hcross
  rw [hjk] at hJ hK
  have hmJ : T.m.imJ=0 := by linarith
  have hmK : T.m.imK=0 := by linarith
  have H := T.unit_m
  norm_num [Quaternion.normSq_def',T.pure_m,hmI,hmJ,hmK] at H

private lemma nonzero_x (l x₀ x₁ x₂ y₀ y₁ y₂ : ℝ)
    (hl : l≠0) (h₀ : x₀^2+y₀^2=1) (h₁ : x₁^2+y₁^2=1)
    (h₂ : x₂^2+y₂^2=1) (e₀₁ : l*x₀*x₁=y₀*y₁)
    (e₀₂ : l*x₀*x₂=y₀*y₂) (e₁₂ : l*x₁*x₂=y₁*y₂) : x₀≠0 := by
  intro hx
  have hy : y₀≠0 := by intro h; rw [hx,h] at h₀; norm_num at h₀
  have hy₁ : y₁=0 := by
    rw [hx, mul_zero, zero_mul, eq_comm] at e₀₁
    exact (mul_eq_zero.mp e₀₁).resolve_left hy
  have hy₂ : y₂=0 := by
    rw [hx, mul_zero, zero_mul, eq_comm] at e₀₂
    exact (mul_eq_zero.mp e₀₂).resolve_left hy
  have hx₁ : x₁≠0 := by intro h; rw [h,hy₁] at h₁; norm_num at h₁
  have hx₂ : x₂≠0 := by intro h; rw [h,hy₂] at h₂; norm_num at h₂
  rw [hy₁,hy₂,zero_mul] at e₁₂
  exact (mul_ne_zero (mul_ne_zero hl hx₁) hx₂) e₁₂

private lemma chart_parallel (a b x y u v : ℝ)
    (hx : x≠0) (h₀ : x^2+y^2=1) (h₁ : u^2+v^2=1)
    (hd : x*v-u*y=0) :
    chart a b u v=chart a b x y ∨ chart a b u v= -chart a b x y := by
  have he : x*v=u*y := sub_eq_zero.mp hd
  have hs := congrArg (fun z : ℝ => z^2) he
  have hu : u^2=x^2 := by linear_combination x^2*h₁-u^2*h₀-hs
  have hf : (u-x)*(u+x)=0 := by linear_combination hu
  rcases mul_eq_zero.mp hf with hf|hf
  · have hu : u=x := sub_eq_zero.mp hf
    have hv : v=y := by
      rw [hu] at he
      exact mul_left_cancel₀ hx he
    left
    rw [hu,hv]
  · have hu : u= -x := by linarith
    have hv : v= -y := by
      apply mul_left_cancel₀ hx
      rw [hu] at he
      linear_combination he
    right
    rw [hu,hv]
    ext <;> simp [chart] <;> ring

private lemma chart_kernel_turn (a b x : ℝ) (hab : a^2+b^2=1)
    (hl : 2*b^2-1=0) (hx : x^2=1) :
    turn (chart a b x 0)=normal a b ∨ turn (chart a b x 0)= -normal a b := by
  have hsq : a^2=b^2 := by linarith
  have hy : (a-b)*(a+b)=0 := by linear_combination hsq
  have hxx : (x-1)*(x+1)=0 := by linear_combination hx
  rcases mul_eq_zero.mp hy with hy|hy <;> rcases mul_eq_zero.mp hxx with hxx|hxx
  · left
    have h : a=b := sub_eq_zero.mp hy
    have hh : x=1 := sub_eq_zero.mp hxx
    rw [h,hh,turn_form]; ext <;> simp [chart,normal]
  · right
    have h : a=b := sub_eq_zero.mp hy
    have hh : x= -1 := by linarith
    rw [h,hh,turn_form]; ext <;> simp [chart,normal]
  · right
    have h : a= -b := by linarith
    have hh : x=1 := sub_eq_zero.mp hxx
    rw [h,hh,turn_form]; ext <;> simp [chart,normal]
  · left
    have h : a= -b := by linarith
    have hh : x= -1 := by linarith
    rw [h,hh,turn_form]; ext <;> simp [chart,normal]

/-- A tetrahedral root chart, with the other actual rooted orbit charts
    related by quaternionic conjugation and half-turn packet transport,
    is impossible. The two indices i,j specify the other two packets
    after re-rooting at the third external packet. The equivalence e
    allows its arbitrary Fourier packet ordering. -/
theorem no_tetrahedral_axes (T : RootChart) (a b : ℝ) (x y : Fin 3 → ℝ)
    (hab : a^2+b^2=1) (hxy : ∀ i, x i^2+y i^2=1)
    (hw : ∀ i, T.w i=chart a b (x i) (y i))
    (hother : ∀ i j : Fin 3, i≠j →
      ∃ (U : RootChart) (g : H) (e : Fin 3 ≃ Fin 3),
      U.w (e 0)=g*normal a b*star g ∧
      U.w (e 1)=g*turn (T.w i)*star g ∧
      U.w (e 2)=g*turn (T.w j)*star g) : False := by
  let l := 2*b^2-1
  have he : ∀ i j : Fin 3, i≠j → l*x i*x j=y i*y j := by
    intro i j hij
    have H := T.pair i j hij
    rw [hw i,hw j,turn_form,inner_eq_components] at H
    simp [chart] at H
    dsimp [l]
    linear_combination H+x i*x j*hab
  by_cases hl : l=0
  · have hz : ∀ i j : Fin 3, i≠j → y i*y j=0 := by
      intro i j hij
      simpa [hl,eq_comm] using he i j hij
    have hp : ∃ i j : Fin 3, i≠j ∧ y i=0 ∧ y j=0 := by
      by_cases h0 : y 0=0
      · rcases mul_eq_zero.mp (hz 1 2 (by decide)) with h1|h2
        · exact ⟨0,1,by decide,h0,h1⟩
        · exact ⟨0,2,by decide,h0,h2⟩
      · exact ⟨1,2,by decide,(mul_eq_zero.mp (hz 0 1 (by decide))).resolve_left h0,
          (mul_eq_zero.mp (hz 0 2 (by decide))).resolve_left h0⟩
    obtain ⟨i,j,hij,hi,hj⟩ := hp
    have hxi : x i^2=1 := by simpa [hi] using hxy i
    have hxj : x j^2=1 := by simpa [hj] using hxy j
    have hti := chart_kernel_turn a b (x i) hab hl hxi
    have htj := chart_kernel_turn a b (x j) hab hl hxj
    obtain ⟨U,g,e,h0,h1,h2⟩ := hother i j hij
    rw [hw i,hi] at h1
    rw [hw j,hj] at h2
    apply not_all_parallel U (g*normal a b*star g)
    intro k
    obtain ⟨t,rfl⟩ := e.surjective k
    fin_cases t
    · exact Or.inl h0
    · rcases hti with ht|ht
      · exact Or.inl (by simpa [ht] using h1)
      · exact Or.inr (by simpa [ht,mul_neg,neg_mul] using h1)
    · rcases htj with ht|ht
      · exact Or.inl (by simpa [ht] using h2)
      · exact Or.inr (by simpa [ht,mul_neg,neg_mul] using h2)
  · have e01 := he 0 1 (by decide)
    have e02 := he 0 2 (by decide)
    have e12 := he 1 2 (by decide)
    have hx0 := nonzero_x l (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)
      hl (hxy 0) (hxy 1) (hxy 2) e01 e02 e12
    have hx1 := nonzero_x l (x 1) (x 0) (x 2) (y 1) (y 0) (y 2)
      hl (hxy 1) (hxy 0) (hxy 2) (he 1 0 (by decide)) e12 e02
    have hx2 := nonzero_x l (x 2) (x 0) (x 1) (y 2) (y 0) (y 1)
      hl (hxy 2) (hxy 0) (hxy 1) (he 2 0 (by decide))
      (he 2 1 (by decide)) e01
    have hd1 : x 0*y 1-x 1*y 0=0 := by
      have H : l*x 2*(x 0*y 1-x 1*y 0)=0 := by
        linear_combination y 1*e02-y 0*e12
      exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero hl hx2)
    have hd2 : x 0*y 2-x 2*y 0=0 := by
      have H : l*x 1*(x 0*y 2-x 2*y 0)=0 := by
        linear_combination y 2*e01-y 0*e12
      exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero hl hx1)
    apply not_all_parallel T (chart a b (x 0) (y 0))
    intro i
    fin_cases i
    · exact Or.inl (hw 0)
    · change T.w 1 = chart a b (x 0) (y 0) ∨
        T.w 1 = -chart a b (x 0) (y 0)
      rw [hw 1]
      exact chart_parallel a b (x 0) (y 0) (x 1) (y 1) hx0 (hxy 0) (hxy 1) hd1
    · change T.w 2 = chart a b (x 0) (y 0) ∨
        T.w 2 = -chart a b (x 0) (y 0)
      rw [hw 2]
      exact chart_parallel a b (x 0) (y 0) (x 2) (y 2) hx0 (hxy 0) (hxy 2) hd2
end D5.S3.Quantum.FourierCircuit.KramersTetrahedralPlane
