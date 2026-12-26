/- GID: D5/S3/Quantum/FourierCircuit/MonochromeRepeatedSector
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/MonochromeRepeatedSector
   mirror-E: none(waiver:exact-symbolic-quaternion-argument)
   anchors: []
   utility: none
   digest: Four actual cyclic-flat quaternionic sector frames cannot have repeated sector Born Gram coordinates. -/

import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- The shared triangle idea is adapted from MacGregor, AI proof note
   9 Dec 2026, https://hexagonmath.org/pdf/2612.01010v1.
   The common vertex and subsequent unit quaternion sum contradiction
   are the elementary complex-flat-specific route here; no assumed
   unrestricted quaternionic MUB bound. -/

noncomputable section
open scoped Quaternion ComplexConjugate
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace D5.S3.Quantum.FourierCircuit.MonochromeRepeatedSector

private abbrev H := ℍ[ℝ]
private def alpha (q : H) : ℂ := ⟨q.re,q.imI⟩
private def beta (q : H) : ℂ := ⟨q.imJ,q.imK⟩
private def emb (z : ℂ) : H := ⟨z.re,z.im,0,0⟩
private def dot (p q : H) : ℝ := (star p*q).re
private def cyc (x y z : ℂ) : ℂ := x*conj y+y*conj z+z*conj x
private def relative (q : Fin 4 → Fin 3 → H) (i j : Fin 4) (s : Fin 3) :=
  star (q i s)*q j s

private theorem alpha_left (z : ℂ) (q : H) : alpha (emb z*q) = z*alpha q := by
  apply Complex.ext <;> simp [alpha,emb,Quaternion.re_mul,Complex.mul_re,Complex.mul_im] <;> ring
private theorem beta_left (z : ℂ) (q : H) : beta (emb z*q) = z*beta q := by
  apply Complex.ext <;> simp [beta,emb,Complex.mul_re,Complex.mul_im] <;> ring
private theorem alpha_right (z : ℂ) (q : H) : alpha (q*emb z) = alpha q*z := by
  apply Complex.ext <;> simp [alpha,emb,Quaternion.re_mul,Complex.mul_re,Complex.mul_im] <;> ring
private theorem beta_right (z : ℂ) (q : H) : beta (q*emb z) = beta q*conj z := by
  apply Complex.ext <;> simp [beta,emb,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im] <;> ring
private theorem emb_add (z w : ℂ) : emb (z+w) = emb z+emb w := by
  ext <;> simp [emb]
private theorem emb_mul (z w : ℂ) : emb (z*w) = emb z*emb w := by
  ext <;> simp [emb,Quaternion.re_mul,Complex.mul_re,Complex.mul_im] <;> ring
private theorem emb_star (z : ℂ) : star (emb z) = emb (conj z) := by
  ext <;> simp [emb,Complex.conj_re,Complex.conj_im]
private theorem emb_one : emb 1 = 1 := by ext <;> simp [emb]
private theorem emb_zero : emb 0 = 0 := by ext <;> simp [emb]
private theorem emb_norm (z : ℂ) : Quaternion.normSq (emb z) = Complex.normSq z := by
  simp [Quaternion.normSq_def',Complex.normSq_apply,emb,pow_two]
private theorem comp_norm (q : H) :
    Complex.normSq (alpha q) + Complex.normSq (beta q) = Quaternion.normSq q := by
  simp [Quaternion.normSq_def',Complex.normSq_apply,alpha,beta,pow_two]
  ring
private theorem comp_ext {p q : H} (ha : alpha p = alpha q) (hb : beta p = beta q) : p=q := by
  ext
  · exact congrArg Complex.re ha
  · exact congrArg Complex.im ha
  · exact congrArg Complex.re hb
  · exact congrArg Complex.im hb

private theorem re_comm (p q : H) : (p*q).re = (q*p).re := by
  simp [Quaternion.re_mul]; ring
private theorem dot_symm (p q : H) : dot p q = dot q p := by
  simp [dot,Quaternion.re_mul]; ring
private theorem dot_self (p : H) : dot p p = Quaternion.normSq p := by
  rw [dot,Quaternion.star_mul_self]; simp
private theorem dot_add_left (p q r : H) : dot (p+q) r = dot p r + dot q r := by
  simp [dot,star_add,add_mul]
private theorem dot_add_right (p q r : H) : dot p (q+r) = dot p q + dot p r := by
  simp [dot,mul_add]
private theorem dot_norm_add (p q : H) :
    Quaternion.normSq (p+q) = Quaternion.normSq p + Quaternion.normSq q + 2*dot p q := by
  rw [Quaternion.normSq_add]
  simp [dot]
private theorem dot_components (p q : H) :
    dot p q = (alpha p*conj (alpha q)).re + (beta p*conj (beta q)).re := by
  simp [dot,alpha,beta,Quaternion.re_mul,Complex.mul_re,
    Complex.conj_re,Complex.conj_im] <;> ring

private theorem unit_l (q : H) (h : Quaternion.normSq q=1) : star q*q=1 := by
  rw [Quaternion.star_mul_self,h]; norm_num
private theorem unit_r (q : H) (h : Quaternion.normSq q=1) : q*star q=1 := by
  rw [Quaternion.self_mul_star,h]; norm_num
private theorem dot_action (p q x y : H) (hp : Quaternion.normSq p=1)
    (hq : Quaternion.normSq q=1) :
    dot (p*x*star q) (p*y*star q)=dot x y := by
  unfold dot
  rw [star_mul,star_mul,star_star]
  rw [show q*(star x*star p)*(p*y*star q)=
    q*(star x*(star p*p)*y)*star q by noncomm_ring,unit_l p hp,mul_one]
  rw [re_comm (q*(star x*y)) (star q), ← mul_assoc, unit_l q hq,one_mul]

private theorem root_norm {x : ℂ} (h : x^3=1) : Complex.normSq x=1 := by
  have hn := congrArg Complex.normSq h
  rw [map_pow,map_one] at hn
  have hf : (Complex.normSq x-1)*((Complex.normSq x)^2+Complex.normSq x+1)=0 := by
    linear_combination hn
  rcases mul_eq_zero.mp hf with h1|h2
  · linarith
  · nlinarith [Complex.normSq_nonneg x, sq_nonneg (Complex.normSq x)]
private theorem root_conj {x : ℂ} (h : x^3=1) : conj x=x^2 := by
  have hu : x*conj x=1 := by rw [Complex.mul_conj,root_norm h]; norm_num
  calc
    conj x = x^3*conj x := by rw [h,one_mul]
    _ = x^2*(x*conj x) := by ring
    _ = _ := by rw [hu,mul_one]
private theorem root_conj_pow {x : ℂ} (h : x^3=1) : (conj x)^3=1 := by
  simpa using congrArg conj h
private theorem root_real {x : ℂ} (h : x^3=1) (hn : x≠1) : x.re=-(1/2) := by
  have hf : (x-1)*(x^2+x+1)=0 := by linear_combination h
  have hh : x^2+x+1=0 := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hn)
  rw [← root_conj h] at hh
  have hr := congrArg Complex.re hh
  simp [Complex.add_re,Complex.conj_re] at hr
  linarith

private theorem root_ratio (x y z : ℂ)
    (hn : Complex.normSq x=Complex.normSq y) (h : cyc x y z=0) :
    ∃ μ : ℂ, μ^3=1 ∧ y=μ*x := by
  by_cases hx : x=0
  · have hy : y=0 := by
      have h0 : Complex.normSq y=0 := by simpa [hx] using hn.symm
      exact Complex.normSq_eq_zero.mp h0
    exact ⟨1,by norm_num,by simp [hx,hy]⟩
  · have hnorm : y*conj y=x*conj x := by rw [Complex.mul_conj,Complex.mul_conj,hn]
    have hS : y*conj x+z*conj y+x*conj z=0 := by
      have hc := congrArg conj h
      simp [cyc,map_add,map_mul,mul_comm,add_comm,add_left_comm] at hc ⊢
      exact hc
    have h1 : y^2*conj x-x^2*conj y=0 := by
      have hc := congrArg conj hS
      simp only [map_add,map_mul,starRingEnd_self_apply, map_zero] at hc
      linear_combination y*hS-x*hc-z*hnorm
    have h2 : (y^3-x^3)*conj x=0 := by
      linear_combination y*h1+x^2*hnorm
    have h3 : y^3=x^3 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right
      (by simpa using hx))
    refine ⟨y/x,?_,?_⟩
    · rw [div_pow,h3,div_self (pow_ne_zero _ hx)]
    · field_simp

private def vertex (q : Fin 4 → Fin 3 → H) (r s : Fin 3) (i : Fin 4) (x : H) : Prop :=
  ∃ ζ : ℂ, ζ^3=1 ∧ q i r*emb ζ*star (q i s)=x

private theorem vertex_unit (q : Fin 4 → Fin 3 → H) (r s : Fin 3)
    (hu : ∀ i t, Quaternion.normSq (q i t)=1) {i : Fin 4} {x : H}
    (hx : vertex q r s i x) : Quaternion.normSq x=1 := by
  obtain ⟨ζ,hζ,rfl⟩ := hx
  simp [map_mul,hu,emb_norm,root_norm hζ]

private theorem vertex_pair (q : Fin 4 → Fin 3 → H) (r s : Fin 3)
    (hu : ∀ i t, Quaternion.normSq (q i t)=1) {i : Fin 4} {x y : H}
    (hx : vertex q r s i x) (hy : vertex q r s i y) (hxy : x≠y) : dot x y=-(1/2) := by
  obtain ⟨ζ,hζ,rfl⟩ := hx
  obtain ⟨η,hη,rfl⟩ := hy
  rw [dot_action _ _ _ _ (hu i r) (hu i s)]
  have hroot : (conj ζ*η)^3=1 := by rw [mul_pow,root_conj_pow hζ,hη,mul_one]
  have hn : conj ζ*η≠1 := by
    intro he
    apply hxy
    have hh : ζ=η := by
      have huζ : ζ*conj ζ=1 := by rw [Complex.mul_conj,root_norm hζ]; norm_num
      linear_combination -ζ*he+η*huζ
    rw [hh]
  rw [dot,emb_star,← emb_mul]
  exact root_real hroot hn

private theorem vertex_third (q : Fin 4 → Fin 3 → H) (r s : Fin 3)
    {i : Fin 4} {x y : H} (hx : vertex q r s i x) (hy : vertex q r s i y)
    (hxy : x≠y) : vertex q r s i (-(x+y)) := by
  obtain ⟨ζ,hζ,rfl⟩ := hx
  obtain ⟨η,hη,rfl⟩ := hy
  let u := conj ζ*η
  have hu : u^3=1 := by dsimp [u]; rw [mul_pow,root_conj_pow hζ,hη,mul_one]
  have hζn : ζ*conj ζ=1 := by rw [Complex.mul_conj,root_norm hζ]; norm_num
  have he : ζ*u=η := by dsimp [u]; rw [← mul_assoc,hζn,one_mul]
  have hun : u≠1 := by
    intro h
    apply hxy
    rw [h,mul_one] at he
    rw [he]
  have hf : (u-1)*(u^2+u+1)=0 := by linear_combination hu
  have hz : u^2+u+1=0 := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hun)
  refine ⟨ζ*u^2,?_,?_⟩
  · rw [mul_pow, hζ,one_mul,← pow_mul]
    rw [show 2*3=3*2 by norm_num,pow_mul,hu,one_pow]
  · have hh : ζ+η+ζ*u^2=0 := by rw [← he]; linear_combination ζ*hz
    have hc : emb ζ + emb η + emb (ζ*u^2)=0 := by
      rw [← emb_add,← emb_add,hh,emb_zero]
    have h : q i r * emb ζ * star (q i s) +
        q i r * emb η * star (q i s) +
        q i r * emb (ζ*u^2) * star (q i s)=0 := by
      rw [show q i r * emb ζ * star (q i s) +
          q i r * emb η * star (q i s) +
          q i r * emb (ζ*u^2) * star (q i s) =
          q i r*(emb ζ+emb η+emb (ζ*u^2))*star (q i s) by noncomm_ring,
        hc,mul_zero,zero_mul]
    calc
      q i r*emb (ζ*u^2)*star (q i s) =
          (q i r*emb ζ*star (q i s) + q i r*emb η*star (q i s) +
            q i r*emb (ζ*u^2)*star (q i s)) -
            (q i r*emb ζ*star (q i s) + q i r*emb η*star (q i s)) := by abel
      _ = _ := by rw [h]; simp

private theorem triangle_sum_zero (x y z : H)
    (hx : Quaternion.normSq x=1) (hy : Quaternion.normSq y=1) (hz : Quaternion.normSq z=1)
    (hxy : dot x y=-(1/2)) (hxz : dot x z=-(1/2)) (hyz : dot y z=-(1/2)) :
    x+y+z=0 := by
  apply Quaternion.normSq_eq_zero.mp
  rw [dot_norm_add,dot_norm_add,dot_add_left,hx,hy,hz,hxy,hxz,hyz]
  norm_num

private theorem common_vertex (q : Fin 4 → Fin 3 → H) (r s : Fin 3)
    (hu : ∀ i t, Quaternion.normSq (q i t)=1)
    (h : ∀ i j : Fin 4, i≠j → ∃ x, vertex q r s i x ∧ vertex q r s j x) :
    ∃ x, ∀ i : Fin 4, vertex q r s i x := by
  obtain ⟨a,ha0,ha1⟩ := h 0 1 (by decide)
  obtain ⟨b,hb0,hb2⟩ := h 0 2 (by decide)
  obtain ⟨c,hc1,hc2⟩ := h 1 2 (by decide)
  have hthree : ∃ x, vertex q r s 0 x ∧ vertex q r s 1 x ∧ vertex q r s 2 x := by
    by_cases hab : a=b
    · exact ⟨a,ha0,ha1,hab.symm ▸ hb2⟩
    by_cases hac : a=c
    · exact ⟨a,ha0,ha1,hac.symm ▸ hc2⟩
    by_cases hbc : b=c
    · exact ⟨b,hb0,hbc.symm ▸ hc1,hb2⟩
    have hs := triangle_sum_zero a b c (vertex_unit q r s hu ha0)
      (vertex_unit q r s hu hb0) (vertex_unit q r s hu hc1)
      (vertex_pair q r s hu ha0 hb0 hab) (vertex_pair q r s hu ha1 hc1 hac)
      (vertex_pair q r s hu hb2 hc2 hbc)
    have he : -(a+c)=b := by
      calc
        -(a+c) = b-(a+b+c) := by abel
        _ = b := by rw [hs,sub_zero]
    exact ⟨b,hb0,he ▸ vertex_third q r s ha1 hc1 hac,hb2⟩
  obtain ⟨x,hx0,hx1,hx2⟩ := hthree
  obtain ⟨y,hy0,hy3⟩ := h 0 3 (by decide)
  obtain ⟨z,hz1,hz3⟩ := h 1 3 (by decide)
  obtain ⟨w,hw2,hw3⟩ := h 2 3 (by decide)
  have hall (v : H) (h0 : vertex q r s 0 v) (h1 : vertex q r s 1 v)
      (h2 : vertex q r s 2 v) (h3 : vertex q r s 3 v) : ∃ x, ∀ i, vertex q r s i x :=
    ⟨v,by intro i; fin_cases i <;> assumption⟩
  by_cases hxy : x=y
  · exact hall x hx0 hx1 hx2 (hxy.symm ▸ hy3)
  by_cases hxz : x=z
  · exact hall x hx0 hx1 hx2 (hxz.symm ▸ hz3)
  by_cases hxw : x=w
  · exact hall x hx0 hx1 hx2 (hxw.symm ▸ hw3)
  have close_pair (v u : H) (i j : Fin 4) (hv : vertex q r s i v)
      (hu' : vertex q r s j u) (hxi : vertex q r s i x) (hxj : vertex q r s j x)
      (hv3 : vertex q r s 3 v) (hu3 : vertex q r s 3 u)
      (hxv : x≠v) (hxu : x≠u) (hvu : v≠u) : vertex q r s 3 x := by
    have hs := triangle_sum_zero x v u (vertex_unit q r s hu hxi)
      (vertex_unit q r s hu hv) (vertex_unit q r s hu hu')
      (vertex_pair q r s hu hxi hv hxv) (vertex_pair q r s hu hxj hu' hxu)
      (vertex_pair q r s hu hv3 hu3 hvu)
    have he : -(v+u)=x := by
      calc
        -(v+u) = x-(x+v+u) := by abel
        _ = x := by rw [hs,sub_zero]
    exact he ▸ vertex_third q r s hv3 hu3 hvu
  by_cases hyz : y=z
  · by_cases hyw : y=w
    · exact hall y hy0 (hyz.symm ▸ hz1) (hyw.symm ▸ hw2) hy3
    · exact hall x hx0 hx1 hx2
        (close_pair y w 0 2 hy0 hw2 hx0 hx2 hy3 hw3 hxy hxw hyw)
  · exact hall x hx0 hx1 hx2
      (close_pair y z 0 1 hy0 hz1 hx0 hx1 hy3 hz3 hxy hxz hyz)

private theorem relative_norm (q : Fin 4 → Fin 3 → H)
    (hu : ∀ i s, Quaternion.normSq (q i s)=1) (i j : Fin 4) (s : Fin 3) :
    Quaternion.normSq (relative q i j s)=1 := by simp [relative,map_mul,hu]

private theorem pair_intersects (q : Fin 4 → Fin 3 → H)
    (r s t : Fin 3) (hu : ∀ i u, Quaternion.normSq (q i u)=1) (i j : Fin 4)
    (ha : cyc (alpha (relative q i j r)) (alpha (relative q i j s))
      (alpha (relative q i j t))=0)
    (hb : cyc (beta (relative q i j r)) (beta (relative q i j s))
      (beta (relative q i j t))=0)
    (he : Complex.normSq (alpha (relative q i j r))=
      Complex.normSq (alpha (relative q i j s))) :
    ∃ x, vertex q r s i x ∧ vertex q r s j x := by
  let hr := relative q i j r
  let hs := relative q i j s
  let ht := relative q i j t
  have hbmod : Complex.normSq (beta hr)=Complex.normSq (beta hs) := by
    have h1 := comp_norm hr
    have h2 := comp_norm hs
    rw [relative_norm q hu i j r] at h1
    rw [relative_norm q hu i j s] at h2
    linarith
  obtain ⟨μ,hμ,ha'⟩ := root_ratio (alpha hr) (alpha hs) (alpha ht) he ha
  obtain ⟨ν,hν,hb'⟩ := root_ratio (beta hr) (beta hs) (beta ht) hbmod hb
  let ξ := μ*ν
  let η := ξ*μ
  have hξ : ξ^3=1 := by dsimp [ξ]; rw [mul_pow,hμ,hν,mul_one]
  have hη : η^3=1 := by dsimp [η]; rw [mul_pow,hξ,hμ,mul_one]
  have hξνη : ξ*ν=conj η := by
    rw [root_conj hη]
    dsimp [η,ξ]
    calc
      μ*ν*ν = μ*ν^2 := by ring
      _ = μ^4*ν^2 := by rw [show μ^4=μ^3*μ by ring,hμ,one_mul]
      _ = _ := by ring
  have hh : emb ξ * hs = hr*emb η := by
    apply comp_ext
    · rw [alpha_left,alpha_right,ha']
      dsimp [η]; ring
    · rw [beta_left,beta_right,hb',← hξνη]
      ring
  let x := q i r*emb ξ*star (q i s)
  refine ⟨x,⟨ξ,hξ,rfl⟩,η,hη,?_⟩
  have hhh := congrArg (fun z : H => q i r*z*star (q j s)) hh
  dsimp [hr,hs,relative] at hhh
  rw [show q i r*(emb ξ*(star (q i s)*q j s))*star (q j s)=
    q i r*emb ξ*star (q i s)*(q j s*star (q j s)) by noncomm_ring,
    unit_r _ (hu j s),mul_one,
    show q i r*(star (q i r)*q j r*emb η)*star (q j s)=
      (q i r*star (q i r))*q j r*emb η*star (q j s) by noncomm_ring,
    unit_r _ (hu i r),one_mul] at hhh
  exact hhh.symm

private theorem cycle_twist (x y z μ : ℂ) (hμ : μ^3=1) :
    cyc (μ*x) y (conj μ*z)=μ*cyc x y z := by
  have hh : (conj μ)^2=μ := by
    rw [root_conj hμ]
    rw [show (μ^2)^2=μ^3*μ by ring,hμ,one_mul]
  simp only [cyc,map_mul,starRingEnd_self_apply]
  linear_combination z*conj x*hh

/-- Four literal unit quaternion sector frames with zero cyclic complex
    component autocorrelations in every relative pair cannot repeat the
    same full pairwise Born coordinates in two sectors. -/
theorem no_repeated_sector
    (q : Fin 4 → Fin 3 → ℍ[ℝ]) (r s t : Fin 3)
    (hu : ∀ i m, Quaternion.normSq (q i m)=1)
    (ha' : ∀ i j : Fin 4, i≠j →
      let a : Fin 3 → ℂ := fun m =>
        ⟨(star (q i m)*q j m).re,(star (q i m)*q j m).imI⟩
      a r * conj (a s) + a s * conj (a t) + a t * conj (a r)=0)
    (hb' : ∀ i j : Fin 4, i≠j →
      let b : Fin 3 → ℂ := fun m =>
        ⟨(star (q i m)*q j m).imJ,(star (q i m)*q j m).imK⟩
      b r * conj (b s) + b s * conj (b t) + b t * conj (b r)=0)
    (he' : ∀ i j : Fin 4, i≠j →
      let a : Fin 3 → ℂ := fun m =>
        ⟨(star (q i m)*q j m).re,(star (q i m)*q j m).imI⟩
      Complex.normSq (a r)=Complex.normSq (a s)) : False := by
  classical
  have ha (i j : Fin 4) (hij : i≠j) :
      cyc (alpha (relative q i j r)) (alpha (relative q i j s))
        (alpha (relative q i j t))=0 := ha' i j hij
  have hb (i j : Fin 4) (hij : i≠j) :
      cyc (beta (relative q i j r)) (beta (relative q i j s))
        (beta (relative q i j t))=0 := hb' i j hij
  have he (i j : Fin 4) (hij : i≠j) :
      Complex.normSq (alpha (relative q i j r))=
        Complex.normSq (alpha (relative q i j s)) := he' i j hij
  have hp (i j : Fin 4) (hij : i≠j) :=
    pair_intersects q r s t hu i j (ha i j hij) (hb i j hij) (he i j hij)
  obtain ⟨x,hx⟩ := common_vertex q r s hu hp
  have hex : ∀ i : Fin 4, ∃ z : ℂ, z^3=1 ∧
      q i r*emb z*star (q i s)=x := hx
  choose ζ hζ hvertex using hex
  have hxu : Quaternion.normSq x=1 := vertex_unit q r s hu (hx 0)
  let p (i : Fin 4) := q i r*emb (ζ i)
  let v (i : Fin 4) := q i s
  let w (i : Fin 4) := q i t*emb (conj (ζ i))
  have hpv (i : Fin 4) : p i=x*v i := by
    calc
      p i = p i*(star (v i)*v i) := by rw [unit_l _ (hu i s),mul_one]
      _ = _ := by
        rw [← mul_assoc]
        change q i r*emb (ζ i)*star (q i s)*q i s=x*q i s
        rw [hvertex i]
  have hv (i : Fin 4) : Quaternion.normSq (v i)=1 := hu i s
  have hw (i : Fin 4) : Quaternion.normSq (w i)=1 := by
    simp [w,map_mul,hu,emb_norm,root_norm (hζ i),Complex.normSq_conj]
  have hpr (i j : Fin 4) : star (p i)*p j=star (v i)*v j := by
    rw [hpv i,hpv j,star_mul,show star (v i)*star x*(x*v j)=
      star (v i)*(star x*x)*v j by noncomm_ring,unit_l x hxu,mul_one]
  let L (i : Fin 4) := w i*star (v i)
  have hL (i : Fin 4) : Quaternion.normSq (L i)=1 := by simp [L,map_mul,hv,hw]
  have hd (i j : Fin 4) (hij : i≠j) : dot (L i) (L j)=-(1/2) := by
    let hr := relative q i j r
    let hs := relative q i j s
    let ht := relative q i j t
    let μ := conj (ζ i)*ζ j
    let ν := conj (ζ i)*conj (ζ j)
    have hμ : μ^3=1 := by dsimp [μ]; rw [mul_pow,root_conj_pow (hζ i),hζ j,mul_one]
    have hν : ν^3=1 := by dsimp [ν]; rw [mul_pow,root_conj_pow (hζ i),root_conj_pow (hζ j),mul_one]
    have hpr' : star (p i)*p j=emb (conj (ζ i))*hr*emb (ζ j) := by
      change star (q i r * emb (ζ i)) * (q j r * emb (ζ j)) =
        emb (conj (ζ i)) * (star (q i r) * q j r) * emb (ζ j)
      simp only [star_mul, emb_star, mul_assoc]
    have hw' : star (w i)*w j=emb (ζ i)*ht*emb (conj (ζ j)) := by
      change star (q i t * emb (conj (ζ i))) * (q j t * emb (conj (ζ j))) =
        emb (ζ i) * (star (q i t) * q j t) * emb (conj (ζ j))
      simp only [star_mul, emb_star, starRingEnd_self_apply, mul_assoc]
    have hA0 : alpha (star (p i)*p j)=μ*alpha hr := by
      rw [hpr',alpha_right,alpha_left]; dsimp [μ]; ring
    have hB0 : beta (star (p i)*p j)=ν*beta hr := by
      rw [hpr',beta_right,beta_left]; dsimp [ν]; ring
    have hA2 : alpha (star (w i)*w j)=conj μ*alpha ht := by
      rw [hw',alpha_right,alpha_left]; simp [μ,map_mul] <;> ring
    have hB2 : beta (star (w i)*w j)=conj ν*beta ht := by
      rw [hw',beta_right,beta_left]; simp [ν,map_mul] <;> ring
    have hA : cyc (alpha (star (v i)*v j)) (alpha (star (v i)*v j))
        (alpha (star (w i)*w j))=0 := by
      have hfirst : alpha (star (v i)*v j)=μ*alpha hr := by rw [←hpr i j,hA0]
      calc
        _ = cyc (μ*alpha hr) (alpha hs) (conj μ*alpha ht) := by
          rw [← hfirst,← hA2]
          rfl
        _ = μ*cyc (alpha hr) (alpha hs) (alpha ht) := cycle_twist _ _ _ _ hμ
        _ = 0 := by rw [ha i j hij,mul_zero]
    have hB : cyc (beta (star (v i)*v j)) (beta (star (v i)*v j))
        (beta (star (w i)*w j))=0 := by
      have hfirst : beta (star (v i)*v j)=ν*beta hr := by rw [←hpr i j,hB0]
      calc
        _ = cyc (ν*beta hr) (beta hs) (conj ν*beta ht) := by
          rw [← hfirst,← hB2]
          rfl
        _ = ν*cyc (beta hr) (beta hs) (beta ht) := cycle_twist _ _ _ _ hν
        _ = 0 := by rw [hb i j hij,mul_zero]
    let u := star (v i)*v j
    let z := star (w i)*w j
    have hnu : Quaternion.normSq u=1 := by simp [u,map_mul,hv]
    have hcomp := comp_norm u
    have haR := congrArg Complex.re hA
    have hbR := congrArg Complex.re hB
    change (cyc (alpha u) (alpha u) (alpha z)).re=0 at haR
    change (cyc (beta u) (beta u) (beta z)).re=0 at hbR
    have hdot : dot u z=-(1/2) := by
      simp [cyc,Complex.mul_re,Complex.mul_im,Complex.add_re,
        Complex.conj_re,Complex.conj_im] at haR hbR
      rw [dot_components]
      simp [Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im] at hcomp ⊢
      rw [hnu] at hcomp
      nlinarith [haR,hbR]
    calc
      dot (L i) (L j)=dot u z := by
        change (star (w i * star (v i)) * (w j * star (v j))).re =
          (star (star (v i) * v j) * (star (w i) * w j)).re
        simp only [star_mul, star_star]
        rw [show v i * star (w i) * (w j * star (v j)) =
          (v i * star (w i) * w j) * star (v j) by noncomm_ring,
          re_comm (v i * star (w i) * w j) (star (v j))]
        congr 1 <;> noncomm_ring
      _ = _ := hdot
  have h01 := hd 0 1 (by decide)
  have h02 := hd 0 2 (by decide)
  have h03 := hd 0 3 (by decide)
  have h12 := hd 1 2 (by decide)
  have h13 := hd 1 3 (by decide)
  have h23 := hd 2 3 (by decide)
  have hnn : 0 ≤ Quaternion.normSq (L 0+L 1+L 2+L 3) := Quaternion.normSq_nonneg
  rw [dot_norm_add,dot_norm_add,dot_norm_add,dot_add_left,dot_add_left,dot_add_left,
    hL,hL,hL,hL,h01,h02,h03,h12,h13,h23] at hnn
  norm_num at hnn

#print axioms no_repeated_sector
end D5.S3.Quantum.FourierCircuit.MonochromeRepeatedSector
