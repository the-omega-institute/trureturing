/- GID: D5/S3/Analytic/Asymptotics/ArcMomentBoundary
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/ArcMomentBoundary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three spectral slots attain the exact exterior minimum of the phase residual. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Exact exterior phase residual on an arc

The distance to the arc-weighted residual disk bounds the mismatch from below.
The radial direction and both arc endpoints attain the bound.
-/

open scoped BigOperators

namespace ArcMomentBoundary

/-- A normalized finite arc law with mean x + iy. -/
structure ArcFit {ι : Type*} [Fintype ι] (x y c : ℝ) (w u v : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  support : ∀ i, c ≤ u i ∧ u i ^ 2 + v i ^ 2 = 1
  firstReal : ∑ i, w i * u i = x
  firstImag : ∑ i, w i * v i = y

/-- An arc law whose arc-weighted moment is (x − c)(a + ib). -/
structure BoundaryFit {ι : Type*} [Fintype ι] (x y c a b : ℝ) (w u v : ι → ℝ) : Prop
    extends ArcFit x y c w u v where
  realSquare : ∑ i, w i * u i ^ 2 = c * x + (x - c) * a
  cross : ∑ i, w i * u i * v i = c * y + (x - c) * b

private theorem boundary_construction (x y c a b : ℝ)
    (hxy : x ^ 2 + y ^ 2 < 1) (hc₀ : -1 < c) (hcx : c < x)
    (hab : a ^ 2 + b ^ 2 = 1)
    (hdisk : (x - c) * ((a - x) ^ 2 + (b - y) ^ 2) ≤ (1 - x ^ 2 - y ^ 2) * (a - x)) :
    let h := Real.sqrt (1 - c ^ 2)
    ∃ w : Fin 3 → ℝ, BoundaryFit x y c a b w ![a, c, c] ![b, h, -h] := by
  let q := x-c
  let δ := a-c
  let α := a-x
  have hq : 0 < q := sub_pos.mpr hcx
  have hres : 0 < 1-x^2-y^2 := by linarith only [hxy]
  have hdist : 0 < (a-x)^2+(b-y)^2 := by
    by_contra! h
    have ha : a-x = 0 := by nlinarith only [h, sq_nonneg (b-y)]
    have hb : b-y = 0 := by nlinarith only [h, sq_nonneg (a-x)]
    have ha' : a = x := sub_eq_zero.mp ha
    have hb' : b = y := sub_eq_zero.mp hb
    rw [ha', hb'] at hab
    linarith only [hab, hxy]
  have hα : 0 < α := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos hres.le h
    have hp := mul_pos hq hdist
    exact (not_lt_of_ge (hdisk.trans hn)) hp
  have hδ : 0 < δ := sub_pos.mpr (hcx.trans (sub_pos.mp hα))
  have hx₁ : x < 1 := by nlinarith only [hxy, sq_nonneg y]
  have hc₁ : c < 1 := hcx.trans hx₁
  have hcsq : 0 < 1-c^2 := by
    have hk := mul_pos (show 0 < 1-c by linarith only [hc₁])
      (show 0 < 1+c by linarith only [hc₀])
    nlinarith only [hk]
  let h := Real.sqrt (1-c^2)
  have hh : 0 < h := Real.sqrt_pos.2 hcsq
  have hh2 : h^2 = 1-c^2 := Real.sq_sqrt hcsq.le
  let p := q/δ
  have hp0 : 0 ≤ p := div_nonneg hq.le hδ.le
  have hpEq : p*δ = q := div_mul_cancel₀ _ hδ.ne'
  have hq_le : q ≤ δ := by dsimp only [q,δ]; linarith only [show 0 < a-x from hα]
  have hp1 : p ≤ 1 := (div_le_one hδ).2 hq_le
  have heq : δ*(1-p) = α := by
    calc
      _ = δ-p*δ := by ring
      _ = α := by rw [hpEq]; dsimp only [δ,q,α]; ring
  have hid :
      (a-x)^2*(1-c^2)-((a-c)*y-(x-c)*b)^2 =
      (a-c)*((1-x^2-y^2)*(a-x)-(x-c)*((a-x)^2+(b-y)^2)) := by
    linear_combination (x-c)*(a-x)*hab
  have hraw : (δ*y-q*b)^2 ≤ α^2*(1-c^2) := by
    have hn := mul_nonneg hδ.le (sub_nonneg.mpr hdisk)
    change 0 ≤ (a-c)*_ at hn
    rw [← hid] at hn
    exact sub_nonneg.mp hn
  let t := (y-p*b)/h
  have htEq : t*h = y-p*b := div_mul_cancel₀ _ hh.ne'
  have hscale : δ*(t*h) = δ*y-q*b := by
    rw [htEq]
    calc
      _ = δ*y-(p*δ)*b := by ring
      _ = _ := by rw [hpEq]
  have hscaled : (δ*h)^2*t^2 ≤ (δ*h)^2*(1-p)^2 := by
    calc
      _ = (δ*(t*h))^2 := by ring
      _ = (δ*y-q*b)^2 := by rw [hscale]
      _ ≤ α^2*(1-c^2) := hraw
      _ = (δ*h)^2*(1-p)^2 := by rw [← hh2, ← heq]; ring
  have htsq : t^2 ≤ (1-p)^2 :=
    le_of_mul_le_mul_of_pos_left hscaled (sq_pos_of_pos (mul_pos hδ hh))
  have htAbs : |t| ≤ 1-p := (sq_le_sq₀ (abs_nonneg t) (sub_nonneg.mpr hp1)).1
    (by simpa only [sq_abs] using htsq)
  have htBounds := abs_le.mp htAbs
  let P := (1-p+t)/2
  let N := (1-p-t)/2
  have hP : 0 ≤ P := by dsimp only [P]; linarith only [htBounds.1]
  have hN : 0 ≤ N := by dsimp only [N]; linarith only [htBounds.2]
  have hPN : P+N = 1-p := by dsimp only [P,N]; ring
  have hPNdiff : (P-N)*h = y-p*b := by
    rw [show P-N=t by dsimp only [P,N]; ring, htEq]
  have hmean : p*a+(1-p)*c = x := by
    calc
      _ = p*δ+c := by dsimp only [δ]; ring
      _ = x := by rw [hpEq]; dsimp only [q]; ring
  let w : Fin 3 → ℝ := ![p,P,N]
  refine ⟨w,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
  · intro i
    fin_cases i
    · exact hp0
    · exact hP
    · exact hN
  · rw [Fin.sum_univ_three]
    change p+P+N = 1
    linarith only [hPN]
  · intro i
    fin_cases i
    · exact ⟨hδ.le |> sub_nonneg.mp, hab⟩
    · change c ≤ c ∧ c^2+h^2 = 1
      exact ⟨le_rfl, by linarith only [hh2]⟩
    · change c ≤ c ∧ c^2+(-h)^2 = 1
      exact ⟨le_rfl, by rw [neg_sq]; linarith only [hh2]⟩
  · rw [Fin.sum_univ_three]
    change p*a+P*c+N*c = x
    rw [add_assoc, ← add_mul, hPN]
    exact hmean
  · rw [Fin.sum_univ_three]
    change p*b+P*h+N*(-h) = y
    calc
      _ = p*b+(P-N)*h := by ring
      _ = _ := by rw [hPNdiff]; ring
  · rw [Fin.sum_univ_three]
    change p*a^2+P*c^2+N*c^2 = c*x+(x-c)*a
    rw [add_assoc, ← add_mul, hPN]
    calc
      _ = c*(p*a+(1-p)*c)+p*δ*a := by dsimp only [δ]; ring
      _ = _ := by rw [hmean, hpEq]
  · rw [Fin.sum_univ_three]
    change p*a*b+P*c*h+N*c*(-h) = c*y+(x-c)*b
    calc
      _ = p*a*b+c*((P-N)*h) := by ring
      _ = c*y+p*δ*b := by rw [hPNdiff]; dsimp only [δ]; ring
      _ = _ := by rw [hpEq]

private theorem residual_direction (c x y : ℝ)
    (hc : c < x) (hxy : x ^ 2 + y ^ 2 < 1)
    (hout : let q := x - c
            let D := 1 - x ^ 2 - y ^ 2
            let A := 2 * q * x + D
            let B := 2 * q * y
            2 * q ≤ Real.sqrt (A ^ 2 + B ^ 2)) :
    let q := x - c
    let D := 1 - x ^ 2 - y ^ 2
    let A := 2 * q * x + D
    let B := 2 * q * y
    let H := Real.sqrt (A ^ 2 + B ^ 2)
    let a := A / H
    let b := B / H
    a ^ 2 + b ^ 2 = 1 ∧
      q * ((a - x) ^ 2 + (b - y) ^ 2) ≤ D * (a - x) ∧
      (2 * q * a - A) ^ 2 + (2 * q * b - B) ^ 2 = (H - 2 * q) ^ 2 := by
  let q := x - c
  let D := 1 - x ^ 2 - y ^ 2
  let A := 2 * q * x + D
  let B := 2 * q * y
  let H := Real.sqrt (A ^ 2 + B ^ 2)
  let a := A / H
  let b := B / H
  have hq : 0 < q := sub_pos.mpr hc
  have hD : 0 < D := by dsimp only [D]; linarith only [hxy]
  have hHx : 2 * q ≤ H := hout
  have hH : 0 < H := (mul_pos two_pos hq).trans_le hHx
  have hH2 : H ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have ha : a * H = A := div_mul_cancel₀ _ hH.ne'
  have hb : b * H = B := div_mul_cancel₀ _ hH.ne'
  have hunit : a ^ 2 + b ^ 2 = 1 := by
    apply mul_right_cancel₀ (sq_pos_of_pos hH).ne'
    calc
      (a ^ 2 + b ^ 2) * H ^ 2 = (a * H) ^ 2 + (b * H) ^ 2 := by ring
      _ = A ^ 2 + B ^ 2 := by rw [ha, hb]
      _ = 1 * H ^ 2 := by rw [hH2, one_mul]
  have hradial : (2 * q * a - A) ^ 2 + (2 * q * b - B) ^ 2 = (H - 2 * q) ^ 2 := by
    calc
      _ = (2 * q * a - a * H) ^ 2 + (2 * q * b - b * H) ^ 2 := by rw [ha, hb]
      _ = (a ^ 2 + b ^ 2) * (H - 2 * q) ^ 2 := by ring
      _ = _ := by rw [hunit, one_mul]
  have hx : x < 1 := by nlinarith only [hxy, sq_nonneg y]
  have hdiff : (2 * q + D) ^ 2 - H ^ 2 = 4 * q * D * (q + (1 - x)) := by
    rw [hH2]
    dsimp only [A, B, D]
    ring
  have hgap : H - 2 * q < D := by
    have hpos : 0 < 4 * q * D * (q + (1 - x)) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hq) hD) (add_pos hq (sub_pos.mpr hx))
    have hlt : H ^ 2 < (2 * q + D) ^ 2 := by linarith only [hdiff, hpos]
    have hlt' : H < 2 * q + D :=
      (sq_lt_sq₀ hH.le (add_nonneg (mul_nonneg two_pos.le hq.le) hD.le)).mp hlt
    linarith only [hlt']
  have hradialSmall : (2 * q * a - A) ^ 2 + (2 * q * b - B) ^ 2 < D ^ 2 := by
    rw [hradial]
    exact (sq_lt_sq₀ (sub_nonneg.mpr hHx) hD.le).mpr hgap
  have hrearrange :
      (2 * q * a - A) ^ 2 + (2 * q * b - B) ^ 2 - D ^ 2 =
        (4 * q) * (q * ((a - x) ^ 2 + (b - y) ^ 2) - D * (a - x)) := by
    dsimp only [A, B]
    ring
  have hcov : q * ((a - x) ^ 2 + (b - y) ^ 2) < D * (a - x) := by
    have hmul : (4 * q) * (q * ((a - x) ^ 2 + (b - y) ^ 2) - D * (a - x)) < 0 := by
      rw [← hrearrange]
      exact sub_neg.mpr hradialSmall
    exact sub_neg.mp (neg_of_mul_neg_right hmul (mul_nonneg (by norm_num) hq.le))
  exact ⟨hunit, hcov.le, hradial⟩

/-- Squared modulus of the difference between the second complex moment
and the square of the prescribed first complex moment. -/
noncomputable def squaredMismatch {ι : Type*} [Fintype ι] (x y : ℝ)
    (w u v : ι → ℝ) : ℝ :=
  (2 * (∑ i, w i * u i ^ 2) - 1 - x ^ 2 + y ^ 2) ^ 2 +
    (2 * (∑ i, w i * u i * v i) - 2 * x * y) ^ 2

/-- If the origin is outside or on the arc-weighted residual disk, the closest
residual for any supported finite law is the radial point. The radial direction
and the two edges attain it. Those points characterize the support of minimizers. -/
theorem nearest_arc_residual (x y c : ℝ)
    (hxy : x ^ 2 + y ^ 2 < 1) (hcx : c < x) :
    let height := Real.sqrt (1 - c ^ 2)
    let q := x - c
    let A := 2 * q * x + (1 - x ^ 2 - y ^ 2)
    let B := 2 * q * y
    let H := Real.sqrt (A ^ 2 + B ^ 2)
    let a := A / H
    let b := B / H
    2 * q ≤ H →
    (∀ {ι : Type u} [Fintype ι] (w u v : ι → ℝ), ArcFit x y c w u v →
      (H - 2 * q) ^ 2 ≤ squaredMismatch x y w u v ∧
      (squaredMismatch x y w u v = (H - 2 * q) ^ 2 ↔
        ∀ i, 0 < w i → u i = c ∨ (u i = a ∧ v i = b))) ∧
    ∃ w : Fin 3 → ℝ, ArcFit x y c w ![a, c, c] ![b, height, -height] ∧
      squaredMismatch x y w ![a, c, c] ![b, height, -height] = (H - 2 * q) ^ 2 := by
  intro height q A B H a b hout
  have hq : 0 < q := sub_pos.mpr hcx
  have hH : 0 < H := (mul_pos two_pos hq).trans_le hout
  have ha : a * H = A := div_mul_cancel₀ _ hH.ne'
  have hb : b * H = B := div_mul_cancel₀ _ hH.ne'
  have hc : -1 < c := by
    have hD : 0 < 1 - x ^ 2 - y ^ 2 := by linarith only [hxy]
    have hnorm : H ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
    have hdiff : 0 ≤ H ^ 2 - (2 * q) ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hout) (by positivity : 0 ≤ H + 2 * q)]
    have hfactor :
        H ^ 2 - (2 * q) ^ 2 = (1 - x ^ 2 - y ^ 2) * (1 - (x - 2 * c) ^ 2 - y ^ 2) := by
      rw [hnorm]
      dsimp only [A, B, q]
      ring
    rw [hfactor] at hdiff
    have hcap := nonneg_of_mul_nonneg_right hdiff hD
    have hxSq : x ^ 2 < 1 := by nlinarith only [hxy, sq_nonneg y]
    have hxAbs : |x| < 1 := by
      apply (sq_lt_sq₀ (abs_nonneg x) zero_le_one).mp
      simpa only [sq_abs, one_pow] using hxSq
    by_contra! hc
    have harg : 1 < x - 2 * c := by linarith only [(abs_lt.mp hxAbs).1, hc]
    have hsq : 1 < (x - 2 * c) ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr harg) (by linarith only [harg] : 0 < x - 2 * c + 1)]
    nlinarith only [hcap, hsq, sq_nonneg y]
  obtain ⟨hunit, hcov, hradial⟩ := residual_direction c x y hcx hxy hout
  constructor
  · intro ι _ w u v hfit
    let Q i := w i * (u i - c)
    let U := ∑ i, w i * u i^2
    let V := ∑ i, w i * u i * v i
    let L := U - c*x
    let M := V - c*y
    let r := 2*L-A
    let s := 2*M-B
    let distance := H-2*q
    have hQ (i : ι) : 0 ≤ Q i :=
      mul_nonneg (hfit.nonneg i) (sub_nonneg.mpr (hfit.support i).1)
    have hmass : ∑ i, Q i = q := by
      simp only [Q,q,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
        hfit.firstReal,hfit.mass,one_mul]
    have hreal : (∑ i, Q i*u i) = L := by
      calc
        _ = ∑ i, (w i*u i^2-c*(w i*u i)) := by
          exact Finset.sum_congr rfl fun i _ => by dsimp [Q]; ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hfit.firstReal]
    have himag : (∑ i, Q i*v i) = M := by
      calc
        _ = ∑ i, (w i*u i*v i-c*(w i*v i)) := by
          exact Finset.sum_congr rfl fun i _ => by dsimp [Q]; ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hfit.firstImag]
    have hterm (i : ι) : 0 ≤ Q i * ((u i - a) ^ 2 + (v i - b) ^ 2) :=
      mul_nonneg (hQ i) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hsum :
        (∑ i, Q i * ((u i - a) ^ 2 + (v i - b) ^ 2)) = 2 * q - 2 * a * L - 2 * b * M := by
      calc
        _ = ∑ i, (2 * Q i - (2 * a) * (Q i * u i) - (2 * b) * (Q i * v i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination Q i * (hfit.support i).2 + Q i * hunit
        _ = _ := by
          simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hmass, hreal, himag]
    have hdot : a * L + b * M ≤ q := by
      have hn : 0 ≤ ∑ i, Q i * ((u i - a) ^ 2 + (v i - b) ^ 2) :=
        Finset.sum_nonneg fun i _ => hterm i
      rw [hsum] at hn
      linarith only [hn]
    have hprojection : a*r+b*s ≤ -distance := by
      dsimp only [r,s,distance]
      rw [← ha, ← hb]
      nlinarith only [hdot, congrArg (fun t : ℝ => t*H) hunit]
    have h0 : 0 ≤ distance := sub_nonneg.mpr hout
    have hsplit : (a * r + b * s) ^ 2 + (a * s - b * r) ^ 2 = r ^ 2 + s ^ 2 := by
      linear_combination (r ^ 2 + s ^ 2) * hunit
    have hneg : 0 ≤ -(a * r + b * s) := by linarith only [h0, hprojection]
    have hnorm : distance ^ 2 ≤ r ^ 2 + s ^ 2 := by
      have hp := (sq_le_sq₀ h0 hneg).mpr (by linarith only [hprojection])
      nlinarith only [hp, hsplit, sq_nonneg (a * s - b * r)]
    have hexpand : squaredMismatch x y w u v = r^2+s^2 := by
      dsimp only [squaredMismatch,r,s,L,M,U,V,A,B,q]
      ring
    rw [hexpand]
    refine ⟨hnorm, ?_⟩
    constructor
    · intro heq
      have hprojSquare : (-(a * r + b * s)) ^ 2 ≤ distance ^ 2 := by
        nlinarith only [heq, hsplit, sq_nonneg (a * s - b * r)]
      have hreverse := (sq_le_sq₀ hneg h0).mp hprojSquare
      have hcenter : a * A + b * B = H := by
        rw [← ha, ← hb]
        nlinarith only [congrArg (fun t : ℝ => t * H) hunit]
      have hsharp : a * L + b * M = q := by
        dsimp only [r, s, distance] at hreverse
        linarith only [hdot, hreverse, hcenter]
      have hzero : (∑ i, Q i * ((u i - a) ^ 2 + (v i - b) ^ 2)) = 0 := by
        linarith only [hsum, hsharp]
      intro i hw
      by_cases hedge : u i = c
      · exact Or.inl hedge
      · right
        have hpos : 0 < Q i :=
          mul_pos hw (sub_pos.mpr (lt_of_le_of_ne (hfit.support i).1 (Ne.symm hedge)))
        have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm i)).mp hzero i
          (Finset.mem_univ _)
        have hd := (mul_eq_zero.mp hz).resolve_left hpos.ne'
        constructor <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp
        · linarith only [hd, sq_nonneg (u i - a), sq_nonneg (v i - b)]
        · linarith only [hd, sq_nonneg (u i - a), sq_nonneg (v i - b)]
    · intro hsupport
      have hcoords (i : ι) : Q i * u i = Q i * a ∧ Q i * v i = Q i * b := by
        by_cases hw : 0 < w i
        · rcases hsupport i hw with hedge | ⟨ha', hb'⟩
          · simp [Q, hedge]
          · simp [ha', hb']
        · have hw0 : w i = 0 := le_antisymm (le_of_not_gt hw) (hfit.nonneg i)
          simp [Q, hw0]
      have hL : L = q * a := by
        rw [← hreal, ← hmass]
        simp_rw [(hcoords _).1, Finset.sum_mul]
      have hM : M = q * b := by
        rw [← himag, ← hmass]
        simp_rw [(hcoords _).2, Finset.sum_mul]
      dsimp only [r, s]
      rw [hL, hM]
      change (2 * q * a - A) ^ 2 + (2 * q * b - B) ^ 2 = (H - 2 * q) ^ 2 at hradial
      simpa only [mul_assoc] using hradial
  · obtain ⟨w, hfit⟩ := boundary_construction x y c a b hxy hc hcx hunit hcov
    refine ⟨w, hfit.toArcFit, ?_⟩
    rw [squaredMismatch, hfit.realSquare, hfit.cross]
    calc
      _ = (2*q*a-A)^2+(2*q*b-B)^2 := by dsimp only [A,B,q]; ring
      _ = _ := hradial

end ArcMomentBoundary
