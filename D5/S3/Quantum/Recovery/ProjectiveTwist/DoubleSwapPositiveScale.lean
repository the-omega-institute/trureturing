/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPositiveScale
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPositiveScale
   mirror-E: none(waiver:literal-fixed-signal-double-swap-deficits)
   anchors: []
   utility: none
   digest: Exact positive reconstruction and coalescence for the original fixed-signal double-swap deficit equations. -/
import D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination


namespace PositiveScaleRoots
def scalarPair (a b c e k S H u v : ℝ) : Prop :=
  0 < u ∧ 0 < v ∧ u*v=k ∧ (a+b*u^2)+(c+e*v^2)=S ∧
    (a+b*u^2)*(c+e*v^2)=H

def numerator (a b c e k S H : ℝ) := b*e*k^2-H+a*S-a*c

private theorem same_of_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^2 = y^2) : x = y :=
  le_antisymm ((sq_le_sq₀ hx hy).mp h.le) ((sq_le_sq₀ hy hx).mp h.ge)

theorem unequal_positive_root (a b c e k S H : ℝ)
    (hb : 0 < b) (he : 0 < e) (hk : 0 < k) (hne : a ≠ c) :
    let d := a-c
    let N := numerator a b c e k S H
    (∃ u v, scalarPair a b c e k S H u v) ↔
    N^2-d*S*N+d^2*H=0 ∧ 0 < d*(N-d*a) ∧ 0 < d*(d*S-N-d*c) := by
  dsimp only
  set d := a-c with hd
  set N := numerator a b c e k S H with hN
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
  have n_def : N = b*e*k^2-H+a*S-a*c := hN
  have hd2 : 0 < d*d := mul_self_pos.mpr hd0
  constructor
  · rintro ⟨u,v,hu,hv,hk',hS,hH⟩
    let A := a+b*u^2
    let B := c+e*v^2
    change A+B=S at hS
    change A*B=H at hH
    have hprod : (A-a)*(B-c) = b*e*k^2 := by
      rw [← hk']; dsimp [A,B]; ring
    have hNA : N=d*A := by linear_combination n_def - hprod + hH - a*hS - A*hd
    have ha : 0 < A-a := by dsimp [A]; nlinarith [mul_pos hb (sq_pos_of_pos hu)]
    have hc : 0 < B-c := by dsimp [B]; nlinarith [mul_pos he (sq_pos_of_pos hv)]
    refine ⟨?_,?_,?_⟩
    · rw [hNA, ← hS, ← hH]; ring
    · rw [hNA, show d*(d*A-d*a) = (d*d)*(A-a) by ring]
      exact mul_pos hd2 ha
    · rw [hNA, ← hS, show d*(d*(A+B)-d*A-d*c) = (d*d)*(B-c) by ring]
      exact mul_pos hd2 hc
  · rintro ⟨hE, hA0,hB0⟩
    let A := N/d
    let B := S-A
    have hNA : N=d*A := by dsimp [A]; field_simp
    have hS : A+B=S := by dsimp [B]; ring
    have hH : A*B=H := by
      rw [hNA, ← hS] at hE
      have Hz : d^2*(H-A*B)=0 := by linear_combination hE
      exact (sub_eq_zero.mp ((mul_eq_zero.mp Hz).resolve_left (pow_ne_zero _ hd0))).symm
    rw [hNA, show d*(d*A-d*a) = (d*d)*(A-a) by ring] at hA0
    rw [hNA, ← hS, show d*(d*(A+B)-d*A-d*c) = (d*d)*(B-c) by ring] at hB0
    have ha := pos_of_mul_pos_right hA0 hd2.le
    have hc := pos_of_mul_pos_right hB0 hd2.le
    have hprod : (A-a)*(B-c) = b*e*k^2 := by
      linear_combination n_def - hNA + hH - a*hS - A*hd
    let u := Real.sqrt ((A-a)/b)
    let v := Real.sqrt ((B-c)/e)
    have hu : 0 < u := Real.sqrt_pos.2 (div_pos ha hb)
    have hv : 0 < v := Real.sqrt_pos.2 (div_pos hc he)
    have hU : u^2=(A-a)/b := Real.sq_sqrt (div_pos ha hb).le
    have hV : v^2=(B-c)/e := Real.sq_sqrt (div_pos hc he).le
    have hA : a+b*u^2=A := by rw [hU]; field_simp; ring
    have hB : c+e*v^2=B := by rw [hV]; field_simp; ring
    have huv : u*v=k := by
      apply same_of_sq (mul_pos hu hv).le hk.le
      rw [mul_pow,hU,hV, div_mul_div_comm, hprod]
      field_simp
    exact ⟨u,v,hu,hv,huv,by rw [hA,hB,hS],by rw [hA,hB,hH]⟩

theorem equal_positive_root (a b k S H : ℝ) (hb : 0 < b) (hk : 0 < k) :
    (∃ u v, scalarPair a b a b k S H u v) ↔
    numerator a b a b k S H=0 ∧ 2*b*k ≤ S-2*a := by
  constructor
  · rintro ⟨u,v,hu,hv,hk',hS,hH⟩
    have hsq : b*b*(u*v)^2 = b*b*k^2 := by rw [hk']
    have hdiff := mul_nonneg hb.le (sq_nonneg (u-v))
    refine ⟨?_, ?_⟩
    · unfold numerator
      linear_combination hH - a*hS - hsq
    · nlinarith only [hS, hdiff, congrArg (fun x => 2*b*x) hk']
  · rintro ⟨hN,hS⟩
    let M := (S-2*a)/b
    have hM : 2*k ≤ M := (le_div_iff₀ hb).2 (by linarith)
    have hMsum : b*M=S-2*a := by dsimp [M]; field_simp
    let p := Real.sqrt (M+2*k)
    let q := Real.sqrt (M-2*k)
    have hp2 : p^2=M+2*k := Real.sq_sqrt (by linarith)
    have hq2 : q^2=M-2*k := Real.sq_sqrt (by linarith)
    have hp0 : 0 ≤ p := Real.sqrt_nonneg _
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hqp : q < p := (sq_lt_sq₀ hq0 hp0).mp (by linarith)
    let u := (p+q)/2
    let v := (p-q)/2
    have huv : u*v=k := by dsimp [u,v]; nlinarith only [hp2,hq2]
    have huv2 : u^2+v^2=M := by dsimp [u,v]; nlinarith only [hp2,hq2]
    have hbuv := congrArg (fun z => b*z) huv2
    have hbuv4 := congrArg (fun z => b*b*z^2) huv
    have hA : (a+b*u^2)+(a+b*v^2)=S := by
      linear_combination hbuv+hMsum
    have hB : (a+b*u^2)*(a+b*v^2)=H := by
      unfold numerator at hN
      linear_combination a*hA+hbuv4+hN
    exact ⟨u,v,by dsimp [u]; linarith,by dsimp [v]; linarith, huv,hA,hB⟩

#print axioms equal_positive_root
#print axioms unequal_positive_root
end PositiveScaleRoots

namespace PositiveScaleRoots

theorem equal_solutions_swap (a b k S H u v x y : ℝ) (hb : 0 < b)
    (h : scalarPair a b a b k S H u v) (h' : scalarPair a b a b k S H x y) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rcases h with ⟨hu,hv,hp,hS,hH⟩
  rcases h' with ⟨hx,hy,hp',hS',hH'⟩
  have hsq : u^2+v^2=x^2+y^2 := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination hS-hS'
  have hsumsq : (u+v)^2=(x+y)^2 := by nlinarith only [hsq,hp,hp']
  have hsum : u+v=x+y := by
    exact le_antisymm
      ((sq_le_sq₀ (by positivity) (by positivity)).mp hsumsq.le)
      ((sq_le_sq₀ (by positivity) (by positivity)).mp hsumsq.ge)
  have hf : (x-u)*(x-v)=0 := by linear_combination hp-hp'-x*hsum
  rcases mul_eq_zero.mp hf with hh|hh
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

theorem equal_coalesces (a b k S H u v : ℝ) (hb : 0 < b)
    (h : scalarPair a b a b k S H u v) :
    S-2*a=2*b*k ↔ u=v := by
  rcases h with ⟨hu,hv,hp,hS,hH⟩
  have hsq : S-2*a-2*b*k=b*(u-v)^2 := by linear_combination -hS+2*b*hp
  constructor
  · intro h
    have hn : b*(u-v)^2=0 := by linarith only [h,hsq]
    have hn' := (mul_eq_zero.mp hn).resolve_left hb.ne'
    rw [pow_two] at hn'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hn').elim id id)
  · intro h
    rw [h, sub_self, zero_pow (by decide), mul_zero] at hsq
    linarith only [hsq]

#print axioms equal_solutions_swap
#print axioms equal_coalesces
end PositiveScaleRoots


namespace D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale
open DoubleSwapScale PositiveScaleRoots

def offset (s : ℝ) := 1-4*s^2
def slope (s : ℝ) := 4*s^2*(1-s)

theorem deficit_affine (s k : ℝ) :
    physicalDeficit s k = offset s + slope s*k := by
  unfold physicalDeficit offset slope
  ring

def ChartPair (U V P Q g k u v : ℝ) : Prop :=
  0 < u ∧ 0 < v ∧ u*v=k ∧
  g*(2*(physicalDeficit P k+physicalDeficit Q k)-
    (physicalDeficit U (u^2)+physicalDeficit V (v^2))) =
    2*physicalDeficit P k*physicalDeficit Q k ∧
  physicalDeficit U (u^2)*physicalDeficit V (v^2) =
    (physicalDeficit Q k-physicalDeficit P k)^2

noncomputable def pairSum (P Q g k : ℝ) :=
  2*(physicalDeficit P k+physicalDeficit Q k)-
    2*physicalDeficit P k*physicalDeficit Q k/g

noncomputable def pairProduct (P Q k : ℝ) :=
  (physicalDeficit Q k-physicalDeficit P k)^2

theorem chartPair_iff (U V P Q g k u v : ℝ) (hg : g ≠ 0) :
    ChartPair U V P Q g k u v ↔
    scalarPair (offset U) (slope U) (offset V) (slope V)
      k (pairSum P Q g k) (pairProduct P Q k) u v := by
  unfold ChartPair scalarPair pairSum pairProduct
  rw [deficit_affine U, deficit_affine V]
  constructor
  · rintro ⟨hu,hv,hk,hg',hP⟩
    refine ⟨hu,hv,hk,?_,hP⟩
    have h : (2*(physicalDeficit P k+physicalDeficit Q k)-
      ((offset U+slope U*u^2)+(offset V+slope V*v^2))) =
      (2*physicalDeficit P k*physicalDeficit Q k)/g :=
        (eq_div_iff hg).mpr (by rw [mul_comm]; exact hg')
    linarith only [h]
  · rintro ⟨hu,hv,hk,hS,hP⟩
    refine ⟨hu,hv,hk,?_,hP⟩
    rw [hS, sub_sub_cancel, mul_div_cancel₀]
    exact hg

theorem chart_unequal (U V P Q g k : ℝ) (hU : 0<U) (hU1 : U<1)
    (hV : 0<V) (hV1 : V<1) (hUV : U ≠ V) (hg : g ≠ 0) (hk : 0<k) :
    let a := offset U
    let c := offset V
    let d := a-c
    let S := pairSum P Q g k
    let H := pairProduct P Q k
    let N := numerator a (slope U) c (slope V) k S H
    (∃ u v, ChartPair U V P Q g k u v) ↔
    N^2-d*S*N+d^2*H=0 ∧ 0 < d*(N-d*a) ∧ 0 < d*(d*S-N-d*c) := by
  dsimp only
  simp_rw [chartPair_iff _ _ _ _ _ _ _ _ hg]
  have hs (x : ℝ) (h0 : 0<x) (h1 : x<1) : 0 < slope x := by
    unfold slope
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos h0)) (sub_pos.mpr h1)
  have hne : offset U ≠ offset V := by
    intro h
    unfold offset at h
    have hx : (U-V)*(U+V)=0 := by nlinarith only [h]
    rcases mul_eq_zero.mp hx with h'|h'
    · exact hUV (sub_eq_zero.mp h')
    · linarith only [h',hU,hV]
  exact unequal_positive_root _ _ _ _ _ _ _ (hs U hU hU1) (hs V hV hV1) hk hne

theorem chart_equal (U P Q g k : ℝ) (hU : 0<U) (hU1 : U<1)
    (hg : g ≠ 0) (hk : 0<k) :
    let a := offset U
    let b := slope U
    let S := pairSum P Q g k
    let H := pairProduct P Q k
    (∃ u v, ChartPair U U P Q g k u v) ↔
    numerator a b a b k S H=0 ∧ 2*b*k ≤ S-2*a := by
  dsimp only
  simp_rw [chartPair_iff _ _ _ _ _ _ _ _ hg]
  apply equal_positive_root _ _ _ _ _ _ hk
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hU)) (sub_pos.mpr hU1)

#print axioms chart_unequal
#print axioms chart_equal
end D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPositiveScale

