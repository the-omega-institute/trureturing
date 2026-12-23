/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Quadrature/AngularPolynomials
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Polynomial degree bounds for derivatives along translated rays. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.DerivativeCalculus
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Polynomial degree bounds for derivatives along translated rays. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature

noncomputable section

open Real Set Filter MvPolynomial
open scoped Topology ContDiff

namespace AngularDegree

def AtMost (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ n ∧
    ∀ θ : ℝ, f θ = eval ![cos θ,sin θ] p

theorem weaken {n m : ℕ} {f : ℝ → ℝ} (h : AtMost n f) (hnm : n ≤ m) :
    AtMost m f := by
  obtain ⟨P,hP,hEq⟩ := h
  exact ⟨P,hP.trans hnm,hEq⟩

theorem constant (a : ℝ) : AtMost 0 (fun _ => a) :=
  ⟨C a, (totalDegree_C _).le, fun _ => (eval_C ..).symm⟩

theorem sine : AtMost 1 sin := by
  refine ⟨X 1,(totalDegree_X _).le,?_⟩
  intro θ
  simp

theorem add {n : ℕ} {f g : ℝ → ℝ} (hf : AtMost n f) (hg : AtMost n g) :
    AtMost n (fun θ => f θ+g θ) := by
  obtain ⟨P,hP,hf⟩ := hf
  obtain ⟨Q,hQ,hg⟩ := hg
  exact ⟨P+Q,(totalDegree_add _ _).trans (max_le hP hQ), fun θ => by
    simp only [hf θ,hg θ,map_add]⟩

theorem mul {n m : ℕ} {f g : ℝ → ℝ} (hf : AtMost n f) (hg : AtMost m g) :
    AtMost (n+m) (fun θ => f θ*g θ) := by
  obtain ⟨P,hP,hf⟩ := hf
  obtain ⟨Q,hQ,hg⟩ := hg
  exact ⟨P*Q,(totalDegree_mul _ _).trans (Nat.add_le_add hP hQ), fun θ => by
    simp only [hf θ,hg θ,map_mul]⟩

theorem scale {n : ℕ} {f : ℝ → ℝ} (hf : AtMost n f) (a : ℝ) :
    AtMost n (fun θ => a*f θ) := by
  simpa only [zero_add] using mul (constant a) hf

theorem neg {n : ℕ} {f : ℝ → ℝ} (hf : AtMost n f) :
    AtMost n (fun θ => -f θ) := by
  simpa only [neg_one_mul] using scale hf (-1)

theorem sub {n : ℕ} {f g : ℝ → ℝ} (hf : AtMost n f) (hg : AtMost n g) :
    AtMost n (fun θ => f θ-g θ) := by
  simpa only [sub_eq_add_neg] using add hf (neg hg)

theorem over_const {n : ℕ} {f : ℝ → ℝ} (hf : AtMost n f) (a : ℝ) :
    AtMost n (fun θ => f θ/a) := by
  simpa only [div_eq_mul_inv,mul_comm] using scale hf a⁻¹

theorem square {n : ℕ} {f : ℝ → ℝ} (hf : AtMost n f) :
    AtMost (n+n) (fun θ => (f θ)^2) := by
  simpa only [pow_two] using mul hf hf

theorem congr {n : ℕ} {f g : ℝ → ℝ} (hf : AtMost n f) (hEq : ∀ θ : ℝ, f θ = g θ) :
    AtMost n g := by
  rwa [← funext hEq]

theorem two_powers {n p : ℕ} {f : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hEval : ∀ θ r, f θ r = a θ*r^p+b θ*r^(p+1))
    (hPlus : AtMost n (fun θ => f θ 1)) (hMinus : AtMost n (fun θ => f θ (-1))) :
    AtMost n a ∧ AtMost n b := by
  have hPlusEq (θ : ℝ) : f θ 1 = a θ+b θ := by simp [hEval θ 1]
  have hMinusEq (θ : ℝ) : (-1:ℝ)^p*f θ (-1) = a θ-b θ := by
    rw [hEval θ (-1),pow_succ]
    have hS : ((-1:ℝ)^p)^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    linear_combination (a θ-b θ)*hS
  have hm := scale hMinus ((-1:ℝ)^p)
  have ha := scale (add hPlus hm) (1/2)
  have hb := scale (sub hPlus hm) (1/2)
  exact ⟨congr ha (fun θ => by rw [hPlusEq,hMinusEq]; ring),
    congr hb (fun θ => by rw [hPlusEq,hMinusEq]; ring)⟩

end AngularDegree


namespace AngularFirstJet

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem translated_first_derivative_polynomial {f : E → ℝ} {q : ℝ → E} {d : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (q 0)) (hq : DifferentiableAt ℝ q 0)
    (hd : DifferentiableAt ℝ d 0) (h0 : d 0 = 0) (e₁ e₂ : E) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ 1 ∧
      ∀ x y : ℝ,
        deriv (fun t => f (q t+d t • (x • e₁+y • e₂))) 0 = eval ![x,y] P := by
  let L := fderiv ℝ f (q 0)
  let A := L (deriv q 0)
  let B := L (deriv d 0 • e₁)
  let C' := L (deriv d 0 • e₂)
  refine ⟨C A + (C B*X 0+C C'*X 1),?_,?_⟩
  · have h₀ : (C A : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
    have h₁ : (C B*X (0 : Fin 2)).totalDegree ≤ 1 :=
      (totalDegree_mul ..).trans (by simp)
    have h₂ : (C C'*X (1 : Fin 2)).totalDegree ≤ 1 :=
      (totalDegree_mul ..).trans (by simp)
    exact (totalDegree_add ..).trans (max_le h₀ ((totalDegree_add ..).trans (max_le h₁ h₂)))
  · intro x y
    let v := x • e₁ + y • e₂
    let p (t : ℝ) := q t+d t • v
    have hp : HasDerivAt p (deriv q 0+deriv d 0 • v) 0 :=
      hq.hasDerivAt.add (hd.hasDerivAt.smul_const v)
    have hp₀ : p 0 = q 0 := by simp [p,h0]
    have h := (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp₀.symm).deriv
    change deriv (fun t => f (p t)) 0 = _
    change deriv (fun t => f (p t)) 0 = L (deriv q 0+deriv d 0 • v) at h
    rw [h]
    simp only [v,smul_add,map_add,map_mul,map_smul,smul_eq_mul,A,B,C',eval_C,eval_X,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ring

theorem translated_linear_first_derivative_polynomial
    {M : E → E →L[ℝ] ℝ} {q : ℝ → E} {d : ℝ → ℝ}
    (hM : ContDiffAt ℝ 1 M (q 0)) (hq : DifferentiableAt ℝ q 0)
    (hd : DifferentiableAt ℝ d 0) (h0 : d 0 = 0) (e₁ e₂ : E) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ 2 ∧
      ∀ x y : ℝ, let v := x • e₁ + y • e₂
        deriv (fun t => M (q t+d t • v) v) 0 = eval ![x,y] P := by
  let A (p : E) := M p e₁
  let B (p : E) := M p e₂
  have hA : DifferentiableAt ℝ A (q 0) := (hM.clm_apply contDiffAt_const).differentiableAt_one
  have hB : DifferentiableAt ℝ B (q 0) := (hM.clm_apply contDiffAt_const).differentiableAt_one
  obtain ⟨P,hP,hEvalP⟩ := translated_first_derivative_polynomial hA hq hd h0 e₁ e₂
  obtain ⟨Q,hQ,hEvalQ⟩ := translated_first_derivative_polynomial hB hq hd h0 e₁ e₂
  refine ⟨X 0*P+X 1*Q,?_,?_⟩
  · have h₀ : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := totalDegree_X _
    have h₁ : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := totalDegree_X _
    exact (totalDegree_add ..).trans (max_le
      ((totalDegree_mul ..).trans (by omega)) ((totalDegree_mul ..).trans (by omega)))
  · intro x y v
    let p (t : ℝ) := q t+d t • v
    have hp : DifferentiableAt ℝ p 0 := hq.add (hd.smul (differentiableAt_const v))
    have hp₀ : p 0 = q 0 := by simp [p,h0]
    have hAp : DifferentiableAt ℝ (A ∘ p) 0 := (hp₀.symm ▸ hA).comp 0 hp
    have hBp : DifferentiableAt ℝ (B ∘ p) 0 := (hp₀.symm ▸ hB).comp 0 hp
    have heq : (fun t => M (p t) v) = fun t => x*(A ∘ p) t+y*(B ∘ p) t := by
      funext t
      simp [v,A,B]
    change deriv (fun t => M (p t) v) 0 = _
    rw [heq,deriv_fun_add (hAp.const_mul _) (hBp.const_mul _)]
    rw [deriv_const_mul_field,deriv_const_mul_field]
    change x*deriv (fun t => A (q t+d t • (x • e₁+y • e₂))) 0 +
      y*deriv (fun t => B (q t+d t • (x • e₁+y • e₂))) 0 = _
    rw [hEvalP,hEvalQ]
    simp

theorem translated_quadratic_first_derivative_polynomial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → E →L[ℝ] E →L[ℝ] ℝ} {q : ℝ → E} {d : ℝ → ℝ} {weight : ℝ}
    (hM : ContDiffAt ℝ 1 M (q 0)) (hq : ContDiffAt ℝ 1 q 0)
    (hd : ContDiffAt ℝ 1 d 0) (hd₀ : d 0 = 0) (e₁ e₂ : E) :
    ∃ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ 3 ∧
      ∀ u v : ℝ,
        let dir := u • e₁+v • e₂
        deriv (fun t => weight * M (q t+d t • dir) dir dir) 0 =
          MvPolynomial.eval ![u,v] p := by
  let g₁ (x : E) := M x e₁ e₁
  let g₂ (x : E) := M x e₁ e₂ + M x e₂ e₁
  let g₃ (x : E) := M x e₂ e₂
  have hEntry (a b : E) : ContDiffAt ℝ 1 (fun x => M x a b) (q 0) :=
    (hM.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hg₁ : ContDiffAt ℝ 1 g₁ (q 0) := hEntry e₁ e₁
  have hg₂ : ContDiffAt ℝ 1 g₂ (q 0) := (hEntry e₁ e₂).add (hEntry e₂ e₁)
  have hg₃ : ContDiffAt ℝ 1 g₃ (q 0) := hEntry e₂ e₂
  obtain ⟨P,hP,hEqP⟩ := translated_first_derivative_polynomial hg₁.differentiableAt_one hq.differentiableAt_one hd.differentiableAt_one hd₀ e₁ e₂
  obtain ⟨Q,hQ,hEqQ⟩ := translated_first_derivative_polynomial hg₂.differentiableAt_one hq.differentiableAt_one hd.differentiableAt_one hd₀ e₁ e₂
  obtain ⟨R,hR,hEqR⟩ := translated_first_derivative_polynomial hg₃.differentiableAt_one hq.differentiableAt_one hd.differentiableAt_one hd₀ e₁ e₂
  refine ⟨C weight * (X 0^2 * P + (X 0 * X 1) * Q + X 1^2 * R),?_,?_⟩
  · have h₀ : (X 0 : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := totalDegree_X 0
    have h₁ : (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := totalDegree_X 1
    have h₀₂ : ((X 0 : MvPolynomial (Fin 2) ℝ)^2).totalDegree ≤ 2 :=
      (totalDegree_pow _ _).trans (by omega)
    have h₁₂ : ((X 1 : MvPolynomial (Fin 2) ℝ)^2).totalDegree ≤ 2 :=
      (totalDegree_pow _ _).trans (by omega)
    have h₀₁ : ((X 0 : MvPolynomial (Fin 2) ℝ)*X 1).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by omega)
    have hLeft : ((X 0 : MvPolynomial (Fin 2) ℝ)^2 * P).totalDegree ≤ 3 :=
      (totalDegree_mul _ _).trans (by omega)
    have hMid : ((X 0 * X 1 : MvPolynomial (Fin 2) ℝ) * Q).totalDegree ≤ 3 :=
      (totalDegree_mul _ _).trans (by omega)
    have hRight : ((X 1 : MvPolynomial (Fin 2) ℝ)^2 * R).totalDegree ≤ 3 :=
      (totalDegree_mul _ _).trans (by omega)
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_add _ _).trans
      (max_le ((totalDegree_add _ _).trans (max_le hLeft hMid)) hRight)
  · intro u v dir
    let path (t : ℝ) := q t+d t • dir
    have hPath : ContDiffAt ℝ 1 path 0 := hq.add (hd.smul contDiffAt_const)
    have hBase : path 0 = q 0 := by simp [path,hd₀]
    have h₁ : ContDiffAt ℝ 1 (fun t => g₁ (path t)) 0 := (hBase.symm ▸ hg₁).comp 0 hPath
    have h₂ : ContDiffAt ℝ 1 (fun t => g₂ (path t)) 0 := (hBase.symm ▸ hg₂).comp 0 hPath
    have h₃ : ContDiffAt ℝ 1 (fun t => g₃ (path t)) 0 := (hBase.symm ▸ hg₃).comp 0 hPath
    have ha₁ : ContDiffAt ℝ 1 (fun t => u^2*g₁ (path t)) 0 := contDiffAt_const.mul h₁
    have ha₂ : ContDiffAt ℝ 1 (fun t => u*v*g₂ (path t)) 0 := contDiffAt_const.mul h₂
    have ha₃ : ContDiffAt ℝ 1 (fun t => v^2*g₃ (path t)) 0 := contDiffAt_const.mul h₃
    have hFun : (fun t => weight * M (path t) dir dir) =
        fun t => weight * (u^2*g₁ (path t)+u*v*g₂ (path t)+v^2*g₃ (path t)) := by
      funext t
      simp only [dir,g₁,g₂,g₃,map_add,map_smul,add_apply,
        smul_apply,smul_eq_mul]
      ring
    change deriv (fun t => weight * M (path t) dir dir) 0 = _
    rw [hFun,deriv_const_mul_field,
      deriv_fun_add (ha₁.add ha₂).differentiableAt_one ha₃.differentiableAt_one,
      deriv_fun_add ha₁.differentiableAt_one ha₂.differentiableAt_one,
      deriv_const_mul_field,deriv_const_mul_field,deriv_const_mul_field]
    change weight * (u^2*deriv (fun t => g₁ (q t+d t • (u • e₁+v • e₂))) 0 +
      u*v*deriv (fun t => g₂ (q t+d t • (u • e₁+v • e₂))) 0 +
      v^2*deriv (fun t => g₃ (q t+d t • (u • e₁+v • e₂))) 0) = _
    rw [hEqP,hEqQ,hEqR]
    simp


end

end AngularFirstJet

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem translated_ray_second_derivative_polynomial {g : E → ℝ} {q : ℝ → E}
    {d : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g (q 0)) (hq : ContDiffAt ℝ 2 q 0)
    (hd : ContDiffAt ℝ 2 d 0) (hd₀ : d 0 = 0) (e₁ e₂ : E) :
    ∃ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ 2 ∧
      ∀ u v : ℝ, iteratedDeriv 2 (fun t => g (q t+d t • (u • e₁+v • e₂))) 0 =
        MvPolynomial.eval ![u,v] p := by
  let B := fderiv ℝ (fderiv ℝ g) (q 0)
  let A := fderiv ℝ g (q 0)
  let x := deriv q 0
  let x₁ := deriv d 0 • e₁
  let x₂ := deriv d 0 • e₂
  let y := iteratedDeriv 2 q 0
  let y₁ := iteratedDeriv 2 d 0 • e₁
  let y₂ := iteratedDeriv 2 d 0 • e₂
  let p : MvPolynomial (Fin 2) ℝ :=
    C (B x x+A y)+C (B x x₁+B x₁ x+A y₁)*X 0+
    C (B x x₂+B x₂ x+A y₂)*X 1+
    C (B x₁ x₁)*X 0^2+C (B x₁ x₂+B x₂ x₁)*(X 0*X 1)+C (B x₂ x₂)*X 1^2
  refine ⟨p, ?_, ?_⟩
  · classical
    simp only [p]
    have hX₀ : (X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
    have hX₁ : (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
    have hC (a : ℝ) : (C a : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := totalDegree_C _
    have hScaled (a : ℝ) (r : MvPolynomial (Fin 2) ℝ) (n : ℕ)
        (hr : r.totalDegree ≤ n) : (C a * r).totalDegree ≤ n :=
      (totalDegree_mul _ _).trans (by rw [hC,zero_add]; exact hr)
    have hSq₀ : ((X 0 : MvPolynomial (Fin 2) ℝ)^2).totalDegree ≤ 2 :=
      (totalDegree_pow _ _).trans (by omega)
    have hSq₁ : ((X 1 : MvPolynomial (Fin 2) ℝ)^2).totalDegree ≤ 2 :=
      (totalDegree_pow _ _).trans (by omega)
    have hCross : ((X 0 : MvPolynomial (Fin 2) ℝ)*X 1).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by omega)
    have hSum (r s : MvPolynomial (Fin 2) ℝ)
        (hr : r.totalDegree ≤ 2) (hs : s.totalDegree ≤ 2) :
        (r+s).totalDegree ≤ 2 := (totalDegree_add _ _).trans (max_le hr hs)
    exact hSum _ _ (hSum _ _ (hSum _ _ (hSum _ _
      (hSum _ _ (by rw [hC]; decide) (hScaled _ _ _ (hX₀.trans (by decide))))
      (hScaled _ _ _ (hX₁.trans (by decide))))
      (hScaled _ _ _ hSq₀)) (hScaled _ _ _ hCross)) (hScaled _ _ _ hSq₁)
  · intro u v
    rw [translated_ray_second_derivative hg hq hd hd₀]
    change B (x+deriv d 0 • (u • e₁+v • e₂)) (x+deriv d 0 • (u • e₁+v • e₂))+
      A (y+iteratedDeriv 2 d 0 • (u • e₁+v • e₂)) = _
    have hDir (c : ℝ) :
        c • (u • e₁+v • e₂) = u • (c • e₁)+v • (c • e₂) := by
      simp only [smul_add,smul_smul]
      rw [mul_comm c u,mul_comm c v]
    rw [hDir (deriv d 0),hDir (iteratedDeriv 2 d 0)]
    change B (x+(u • x₁+v • x₂)) (x+(u • x₁+v • x₂))+A (y+(u • y₁+v • y₂)) = _
    simp only [p,map_add,map_mul,map_pow,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
end

theorem translated_linear_weight_second_derivative_degree
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → E →L[ℝ] ℝ} {q : ℝ → E} {d : ℝ → ℝ}
    (hM : ContDiffAt ℝ 2 M (q 0)) (hq : ContDiffAt ℝ 2 q 0)
    (hd : ContDiffAt ℝ 2 d 0) (hd₀ : d 0 = 0) (e₁ e₂ : E) :
    ∃ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ 3 ∧
      ∀ u v : ℝ,
        let dir := u • e₁+v • e₂
        iteratedDeriv 2 (fun t => M (q t+d t • dir) dir) 0 =
          MvPolynomial.eval ![u,v] p := by
  let g₁ (x : E) := M x e₁
  let g₂ (x : E) := M x e₂
  have hg₁ : ContDiffAt ℝ 2 g₁ (q 0) := hM.clm_apply contDiffAt_const
  have hg₂ : ContDiffAt ℝ 2 g₂ (q 0) := hM.clm_apply contDiffAt_const
  obtain ⟨P,hP,hEqP⟩ := translated_ray_second_derivative_polynomial hg₁ hq hd hd₀ e₁ e₂
  obtain ⟨Q,hQ,hEqQ⟩ := translated_ray_second_derivative_polynomial hg₂ hq hd hd₀ e₁ e₂
  refine ⟨X 0 * P + X 1 * Q,?_,?_⟩
  · have h₀ : (X 0 : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := totalDegree_X 0
    have h₁ : (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := totalDegree_X 1
    apply (totalDegree_add _ _).trans
    exact max_le ((totalDegree_mul _ _).trans (by omega)) ((totalDegree_mul _ _).trans (by omega))
  · intro u v dir
    let path (t : ℝ) := q t+d t • dir
    have hPath : ContDiffAt ℝ 2 path 0 := hq.add (hd.smul contDiffAt_const)
    have hBase : path 0 = q 0 := by simp [path,hd₀]
    have h₁ : ContDiffAt ℝ 2 (fun t => g₁ (path t)) 0 :=
      (hBase.symm ▸ hg₁).comp 0 hPath
    have h₂ : ContDiffAt ℝ 2 (fun t => g₂ (path t)) 0 :=
      (hBase.symm ▸ hg₂).comp 0 hPath
    have hu : ContDiffAt ℝ 2 (fun t => u*g₁ (path t)) 0 := contDiffAt_const.mul h₁
    have hv : ContDiffAt ℝ 2 (fun t => v*g₂ (path t)) 0 := contDiffAt_const.mul h₂
    have hFun : (fun t => M (path t) dir) = fun t => u*g₁ (path t)+v*g₂ (path t) := by
      funext t
      simp [dir,g₁,g₂]
    change iteratedDeriv 2 (fun t => M (path t) dir) 0 = _
    rw [hFun,iteratedDeriv_fun_add hu hv,
      iteratedDeriv_const_mul u h₁,iteratedDeriv_const_mul v h₂]
    change u*iteratedDeriv 2 (fun t => g₁ (q t+d t • (u • e₁+v • e₂))) 0 +
      v*iteratedDeriv 2 (fun t => g₂ (q t+d t • (u • e₁+v • e₂))) 0 = _
    rw [hEqP,hEqQ]
    simp


theorem translated_quadratic_weight_second_derivative_degree
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → E →L[ℝ] E →L[ℝ] ℝ} {q : ℝ → E} {d : ℝ → ℝ} {weight : ℝ}
    (hM : ContDiffAt ℝ 2 M (q 0)) (hq : ContDiffAt ℝ 2 q 0)
    (hd : ContDiffAt ℝ 2 d 0) (hd₀ : d 0 = 0) (e₁ e₂ : E) :
    ∃ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ 4 ∧
      ∀ u v : ℝ,
        let dir := u • e₁+v • e₂
        iteratedDeriv 2 (fun t => weight * M (q t+d t • dir) dir dir) 0 =
          MvPolynomial.eval ![u,v] p := by
  let g₁ (x : E) := M x e₁ e₁
  let g₂ (x : E) := M x e₁ e₂ + M x e₂ e₁
  let g₃ (x : E) := M x e₂ e₂
  have hEntry (a b : E) : ContDiffAt ℝ 2 (fun x => M x a b) (q 0) :=
    (hM.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hg₁ : ContDiffAt ℝ 2 g₁ (q 0) := hEntry e₁ e₁
  have hg₂ : ContDiffAt ℝ 2 g₂ (q 0) := (hEntry e₁ e₂).add (hEntry e₂ e₁)
  have hg₃ : ContDiffAt ℝ 2 g₃ (q 0) := hEntry e₂ e₂
  obtain ⟨P,hP,hEqP⟩ := translated_ray_second_derivative_polynomial hg₁ hq hd hd₀ e₁ e₂
  obtain ⟨Q,hQ,hEqQ⟩ := translated_ray_second_derivative_polynomial hg₂ hq hd hd₀ e₁ e₂
  obtain ⟨R,hR,hEqR⟩ := translated_ray_second_derivative_polynomial hg₃ hq hd hd₀ e₁ e₂
  refine ⟨C weight * (X 0^2 * P + (X 0 * X 1) * Q + X 1^2 * R),?_,?_⟩
  · have h₀ : (X 0 : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := totalDegree_X 0
    have h₁ : (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := totalDegree_X 1
    have h₀₂ : ((X 0 : MvPolynomial (Fin 2) ℝ)^2).totalDegree ≤ 2 :=
      (totalDegree_pow _ _).trans (by omega)
    have h₁₂ : ((X 1 : MvPolynomial (Fin 2) ℝ)^2).totalDegree ≤ 2 :=
      (totalDegree_pow _ _).trans (by omega)
    have h₀₁ : ((X 0 : MvPolynomial (Fin 2) ℝ)*X 1).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by omega)
    have hLeft : ((X 0 : MvPolynomial (Fin 2) ℝ)^2 * P).totalDegree ≤ 4 :=
      (totalDegree_mul _ _).trans (by omega)
    have hMid : ((X 0 * X 1 : MvPolynomial (Fin 2) ℝ) * Q).totalDegree ≤ 4 :=
      (totalDegree_mul _ _).trans (by omega)
    have hRight : ((X 1 : MvPolynomial (Fin 2) ℝ)^2 * R).totalDegree ≤ 4 :=
      (totalDegree_mul _ _).trans (by omega)
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_add _ _).trans
      (max_le ((totalDegree_add _ _).trans (max_le hLeft hMid)) hRight)
  · intro u v dir
    let path (t : ℝ) := q t+d t • dir
    have hPath : ContDiffAt ℝ 2 path 0 := hq.add (hd.smul contDiffAt_const)
    have hBase : path 0 = q 0 := by simp [path,hd₀]
    have h₁ : ContDiffAt ℝ 2 (fun t => g₁ (path t)) 0 := (hBase.symm ▸ hg₁).comp 0 hPath
    have h₂ : ContDiffAt ℝ 2 (fun t => g₂ (path t)) 0 := (hBase.symm ▸ hg₂).comp 0 hPath
    have h₃ : ContDiffAt ℝ 2 (fun t => g₃ (path t)) 0 := (hBase.symm ▸ hg₃).comp 0 hPath
    have ha₁ : ContDiffAt ℝ 2 (fun t => u^2*g₁ (path t)) 0 := contDiffAt_const.mul h₁
    have ha₂ : ContDiffAt ℝ 2 (fun t => u*v*g₂ (path t)) 0 := contDiffAt_const.mul h₂
    have ha₃ : ContDiffAt ℝ 2 (fun t => v^2*g₃ (path t)) 0 := contDiffAt_const.mul h₃
    have hFun : (fun t => weight * M (path t) dir dir) =
        fun t => weight * (u^2*g₁ (path t)+u*v*g₂ (path t)+v^2*g₃ (path t)) := by
      funext t
      simp only [dir,g₁,g₂,g₃,map_add,map_smul,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    change iteratedDeriv 2 (fun t => weight * M (path t) dir dir) 0 = _
    rw [hFun,iteratedDeriv_const_mul weight ((ha₁.add ha₂).add ha₃),
      iteratedDeriv_fun_add (ha₁.add ha₂) ha₃,iteratedDeriv_fun_add ha₁ ha₂,
      iteratedDeriv_const_mul (u^2) h₁,iteratedDeriv_const_mul (u*v) h₂,
      iteratedDeriv_const_mul (v^2) h₃]
    change weight * (u^2*iteratedDeriv 2 (fun t => g₁ (q t+d t • (u • e₁+v • e₂))) 0 +
      u*v*iteratedDeriv 2 (fun t => g₂ (q t+d t • (u • e₁+v • e₂))) 0 +
      v^2*iteratedDeriv 2 (fun t => g₃ (q t+d t • (u • e₁+v • e₂))) 0) = _
    rw [hEqP,hEqQ,hEqR]
    simp

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature
