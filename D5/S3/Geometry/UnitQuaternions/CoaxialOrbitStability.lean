/- GID: D5/S3/Geometry/UnitQuaternions/CoaxialOrbitStability
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/CoaxialOrbitStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five fixed coaxial measurements control quotient distance at a globally sharp square-root scale. -/
import D5.S3.Geometry.UnitQuaternions.SharpCoaxialAxisCount
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.CoaxialOrbitStability

open SharpCoaxialAxisCount CoaxialHurwitzFingerprint
open scoped Quaternion

def outerDifference (p q : ℍ[ℝ]) : Coeff :=
  ![p.imI^2-q.imI^2,p.imJ^2-q.imJ^2,p.imK^2-q.imK^2,p.imI*p.imJ-q.imI*q.imJ,
    p.imI*p.imK-q.imI*q.imK,p.imJ*p.imK-q.imJ*q.imK]

/-- Squared distance to the closest overall sign and quaternion-conjugation image of q. -/
def orbitSq (p q : ℍ[ℝ]) : ℝ :=
  min (Quaternion.normSq (p-q)) (min (Quaternion.normSq (p+q))
    (min (Quaternion.normSq (p-star q)) (Quaternion.normSq (p+star q))))

private lemma abs_three_products {a b c x y z A B D C : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ D)
    (hx : |x| ≤ C) (hy : |y| ≤ C) (hz : |z| ≤ C) :
    |a * x + b * y + c * z| ≤ (A + B + D) * C := by
  calc
    _ ≤ |a * x| + |b * y| + |c * z| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |a| * |x| + |b| * |y| + |c| * |z| := by simp only [abs_mul]
    _ ≤ A * C + B * C + D * C :=
      add_le_add (add_le_add
        (mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha))
        (mul_le_mul hb hy (abs_nonneg _) ((abs_nonneg _).trans hb)))
        (mul_le_mul hc hz (abs_nonneg _) ((abs_nonneg _).trans hc))
    _ = _ := by ring

private theorem bound_coefficients (h : Coeff) (δ : ℝ) (hz : 0 ≤ δ)
    (singular : (formMatrix h).det = 0)
    (limits : ∀ i, |defect h (five i)| ≤ δ * squared (five i)) :
    ∀ j, |h j| ≤ 18 * δ := by
  let a := h 0
  let b := h 1 + a
  let c := h 2 + a
  let d := h 3 + a
  let e := h 4 + a
  let f := h 5
  -- The coefficients decompose as a • ![1, -1, -1, -1, -1, 0] plus the errors.
  have k₀ := limits 0
  have k₁ := limits 1
  have k₂ := limits 2
  have k₃ := limits 3
  have k₄ := limits 4
  norm_num [defect, five, squared] at k₀ k₁ k₂ k₃ k₄
  obtain ⟨l₀, u₀⟩ := abs_le.mp k₀
  obtain ⟨l₁, u₁⟩ := abs_le.mp k₁
  obtain ⟨l₂, u₂⟩ := abs_le.mp k₂
  obtain ⟨l₃, u₃⟩ := abs_le.mp k₃
  obtain ⟨l₄, u₄⟩ := abs_le.mp k₄
  have hb : |b| ≤ δ := by
    dsimp [b, a]
    exact abs_le.mpr ⟨by linarith only [u₁], by linarith only [l₁]⟩
  have hc : |c| ≤ δ := by
    dsimp [c, a]
    exact abs_le.mpr ⟨by linarith only [u₀], by linarith only [l₀]⟩
  have hd : |d| ≤ 5 * δ / 2 := by
    dsimp [d, a]
    exact abs_le.mpr
      ⟨by linarith only [u₀, u₁, l₂], by linarith only [l₀, l₁, u₂]⟩
  have he : |e| ≤ 5 * δ / 2 := by
    dsimp [e, a]
    exact abs_le.mpr
      ⟨by linarith only [u₀, u₁, l₃], by linarith only [l₀, l₁, u₃]⟩
  have hf : |f| ≤ 2 * δ := by
    dsimp [f]
    exact abs_le.mpr
      ⟨by linarith only [u₀, u₁, l₄], by linarith only [l₀, l₁, u₄]⟩
  obtain ⟨v, hv, hkernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  let x := v 0
  let y := v 1
  let z := v 2
  let C := max |x| (max |y| |z|)
  have hx : |x| ≤ C := le_max_left _ _
  have hy : |y| ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hz' : |z| ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 < C := by
    by_contra! hC
    apply hv
    funext i
    have hi : |v i| ≤ C := by fin_cases i <;> assumption
    exact abs_eq_zero.mp (le_antisymm (hi.trans hC) (abs_nonneg _))
  -- These are the three coordinates of the error matrix applied to v.
  let r₀ := d * y + e * z
  let r₁ := d * x + b * y + f * z
  let r₂ := e * x + f * y + c * z
  have hr₀ : |r₀| ≤ 6 * δ * C := by
    have H := abs_three_products (show |(0 : ℝ)| ≤ 0 by simp) hd he hx hy hz'
    simp only [zero_mul, zero_add] at H
    exact H.trans (mul_le_mul_of_nonneg_right (by linarith only [hz]) hC.le)
  have hr₁ : |r₁| ≤ 6 * δ * C :=
    (abs_three_products hd hb hf hx hy hz').trans
      (mul_le_mul_of_nonneg_right (by linarith only [hz]) hC.le)
  have hr₂ : |r₂| ≤ 6 * δ * C :=
    (abs_three_products he hf hc hx hy hz').trans
      (mul_le_mul_of_nonneg_right (by linarith only [hz]) hC.le)
  have row₀ := congrFun hkernel 0
  have row₁ := congrFun hkernel 1
  have row₂ := congrFun hkernel 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, formMatrix] at row₀ row₁ row₂
  -- Solve the three kernel equations for the coordinates of a times v.
  have inv₀ : a * x = (-1 * r₀ + 1 * r₁ + 1 * r₂) / 3 := by
    dsimp [r₀, r₁, r₂, x, y, z, a, b, c, d, e, f]
    linear_combination (row₀ - row₁ - row₂) / 3
  have inv₁ : a * y = (1 * r₀ + 2 * r₁ + -1 * r₂) / 3 := by
    dsimp [r₀, r₁, r₂, x, y, z, a, b, c, d, e, f]
    linear_combination (-row₀ - 2 * row₁ + row₂) / 3
  have inv₂ : a * z = (1 * r₀ + -1 * r₁ + 2 * r₂) / 3 := by
    dsimp [r₀, r₁, r₂, x, y, z, a, b, c, d, e, f]
    linear_combination (-row₀ + row₁ - 2 * row₂) / 3
  have one_bound : |(1 : ℝ)| ≤ 1 := by norm_num
  have neg_one_bound : |(-1 : ℝ)| ≤ 1 := by norm_num
  have two_bound : |(2 : ℝ)| ≤ 2 := by norm_num
  have hδC : 0 ≤ δ * C := mul_nonneg hz hC.le
  have bound_x : |a| * |x| ≤ 8 * δ * C := by
    rw [← abs_mul, inv₀, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have H := abs_three_products neg_one_bound one_bound one_bound hr₀ hr₁ hr₂
    linarith only [H, hδC]
  have bound_y : |a| * |y| ≤ 8 * δ * C := by
    rw [← abs_mul, inv₁, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have H := abs_three_products one_bound two_bound neg_one_bound hr₀ hr₁ hr₂
    linarith only [H]
  have bound_z : |a| * |z| ≤ 8 * δ * C := by
    rw [← abs_mul, inv₂, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have H := abs_three_products one_bound neg_one_bound two_bound hr₀ hr₁ hr₂
    linarith only [H]
  have ha : |a| ≤ 8 * δ := by
    apply le_of_mul_le_mul_right _ hC
    change |a| * max |x| (max |y| |z|) ≤ 8 * δ * C
    rw [mul_max_of_nonneg _ _ (abs_nonneg a), mul_max_of_nonneg _ _ (abs_nonneg a)]
    exact max_le bound_x (max_le bound_y bound_z)
  have bound_sub {r : ℝ} (hr : |r| ≤ 5 * δ / 2) : |r - a| ≤ 18 * δ :=
    (abs_sub _ _).trans (by linarith only [hr, ha, hz])
  intro j
  fin_cases j
  · change |a| ≤ 18 * δ
    linarith only [ha, hz]
  · simpa [b] using bound_sub (r := b) (by linarith only [hb, hz])
  · simpa [c] using bound_sub (r := c) (by linarith only [hc, hz])
  · simpa [d] using bound_sub hd
  · simpa [e] using bound_sub he
  · change |f| ≤ 18 * δ
    linarith only [hf, hz]

private def imagEnergy (p : ℍ[ℝ]) : ℝ :=
  p.imI^2 + p.imJ^2 + p.imK^2

private def imagDot (p q : ℍ[ℝ]) : ℝ :=
  p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK

private theorem min_signed_cost (E s c : ℝ) :
    min (E - 2*s - 2*c) (min (E + 2*s + 2*c)
      (min (E - 2*s + 2*c) (E + 2*s - 2*c))) = E - 2*|s| - 2*|c| := by
  apply le_antisymm
  · rcases abs_choice s with hs | hs <;> rcases abs_choice c with hc | hc
    · rw [hs, hc]
      exact min_le_left _ _
    · calc
        _ ≤ E - 2*s + 2*c :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        _ = _ := by rw [hs, hc]; ring
    · calc
        _ ≤ E + 2*s - 2*c :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        _ = _ := by rw [hs, hc]; ring
    · calc
        _ ≤ E + 2*s + 2*c := (min_le_right _ _).trans (min_le_left _ _)
        _ = _ := by rw [hs, hc]; ring
  · refine le_min ?_ (le_min ?_ (le_min ?_ ?_)) <;>
      linarith only [le_abs_self s, neg_le_abs s, le_abs_self c, neg_le_abs c]

private theorem orbit_cost (p q : ℍ[ℝ]) :
    orbitSq p q =
      (p.re^2 + q.re^2 - 2*|p.re*q.re|) +
      (imagEnergy p + imagEnergy q - 2*|imagDot p q|) := by
  let E := p.re^2 + q.re^2 + imagEnergy p + imagEnergy q
  let s := p.re*q.re
  let c := imagDot p q
  have hsub : Quaternion.normSq (p-q) = E - 2*s - 2*c := by
    simp [Quaternion.normSq_def', E, s, c, imagEnergy, imagDot]
    ring
  have hadd : Quaternion.normSq (p+q) = E + 2*s + 2*c := by
    simp [Quaternion.normSq_def', E, s, c, imagEnergy, imagDot]
    ring
  have hsubStar : Quaternion.normSq (p-star q) = E - 2*s + 2*c := by
    simp [Quaternion.normSq_def', E, s, c, imagEnergy, imagDot]
    ring
  have haddStar : Quaternion.normSq (p+star q) = E + 2*s - 2*c := by
    simp [Quaternion.normSq_def', E, s, c, imagEnergy, imagDot]
    ring
  rw [orbitSq, hsub, hadd, hsubStar, haddStar, min_signed_cost]
  dsimp only [E, s, c]
  ring

private theorem scalar_cost_le (a b : ℝ) :
    a^2 + b^2 - 2*|a*b| ≤ |a^2-b^2| := by
  rw [abs_mul]
  rcases le_total |a| |b| with hab | hba
  · nlinarith only [sq_abs a, sq_abs b, neg_le_abs (a^2-b^2),
      mul_nonneg (abs_nonneg a) (sub_nonneg.mpr hab)]
  · nlinarith only [sq_abs a, sq_abs b, le_abs_self (a^2-b^2),
      mul_nonneg (abs_nonneg b) (sub_nonneg.mpr hba)]

private theorem imag_cost_nonneg (p q : ℍ[ℝ]) :
    0 ≤ imagEnergy p + imagEnergy q - 2*|imagDot p q| := by
  rcases abs_choice (imagDot p q) with hc | hc
  · rw [hc]
    unfold imagEnergy imagDot
    nlinarith only [sq_nonneg (p.imI-q.imI), sq_nonneg (p.imJ-q.imJ),
      sq_nonneg (p.imK-q.imK)]
  · rw [hc]
    unfold imagEnergy imagDot
    nlinarith only [sq_nonneg (p.imI+q.imI), sq_nonneg (p.imJ+q.imJ),
      sq_nonneg (p.imK+q.imK)]

private theorem frobenius_identity (p q : ℍ[ℝ]) :
    imagEnergy p ^ 2 + imagEnergy q ^ 2 - 2 * imagDot p q ^ 2 =
      (outerDifference p q 0)^2 + (outerDifference p q 1)^2 + (outerDifference p q 2)^2 +
      2*(outerDifference p q 3)^2 + 2*(outerDifference p q 4)^2 +
      2*(outerDifference p q 5)^2 := by
  simp [imagEnergy, imagDot, outerDifference]
  ring

private theorem imag_cost_of_frobenius (A B c δ : ℝ) (hz : 0 ≤ δ)
    (hcost : 0 ≤ A+B-2*|c|) (hfrob : A^2+B^2-2*c^2 ≤ 9*δ^2) :
    A+B-2*|c| ≤ 5*δ := by
  -- The difference of the two sides is (A-B)^2 + 4*|c|*(A+B-2*|c|).
  have hsq : (A+B-2*|c|)^2 ≤ 2*(A^2+B^2-2*c^2) := by
    nlinarith only [sq_nonneg (A-B), mul_nonneg (abs_nonneg c) hcost, sq_abs c]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hsq, hfrob, sq_nonneg δ]

private theorem orbit_bound (p q : ℍ[ℝ]) (norm : Quaternion.normSq p=Quaternion.normSq q)
    (δ : ℝ) (hz : 0≤δ) (bound : ∀ i, |outerDifference p q i|≤δ) :
    orbitSq p q ≤ 12*δ := by
  have htrace : p.re^2-q.re^2 =
      -(outerDifference p q 0 + outerDifference p q 1 + outerDifference p q 2) := by
    simp only [Quaternion.normSq_def'] at norm
    simp [outerDifference]
    linarith only [norm]
  have hscalar : |p.re^2-q.re^2| ≤ 3*δ := by
    rw [htrace, abs_neg, abs_le]
    have h₀ := abs_le.mp (bound 0)
    have h₁ := abs_le.mp (bound 1)
    have h₂ := abs_le.mp (bound 2)
    constructor <;> linarith only [h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2]
  have hsquare (i : Fin 6) : (outerDifference p q i)^2 ≤ δ^2 :=
    sq_le_sq.mpr (by simpa only [abs_of_nonneg hz] using bound i)
  have hfrob : imagEnergy p ^ 2 + imagEnergy q ^ 2 - 2 * imagDot p q ^ 2 ≤ 9*δ^2 := by
    rw [frobenius_identity]
    linarith only [hsquare 0, hsquare 1, hsquare 2, hsquare 3, hsquare 4, hsquare 5]
  have himag :=
    imag_cost_of_frobenius (imagEnergy p) (imagEnergy q) (imagDot p q) δ hz
      (imag_cost_nonneg p q) hfrob
  rw [orbit_cost]
  linarith only [scalar_cost_le p.re q.re, hscalar, himag, hz]

private theorem weighted_read_difference (p q : ℍ[ℝ]) (n : Vect)
    (norm : Quaternion.normSq p=Quaternion.normSq q) (nz : Quaternion.normSq p≠0)
    (nn : squared n≠0) :
    (Quaternion.normSq p*squared n)*(reading (p,n)-reading (q,n)) =
      2*defect (outerDifference p q) n := by
  have expand (a : ℍ[ℝ]) :
      reading (a,n)=(2*(a.re^2*squared n+projection a n^2)-
        Quaternion.normSq a * squared n)/(Quaternion.normSq a*squared n) := by
    unfold reading projection squared
    simp [Quaternion.normSq_def']
    ring
  have equal : p.re^2-q.re^2= -(p.imI^2-q.imI^2 + (p.imJ^2-q.imJ^2) + (p.imK^2-q.imK^2)) := by
    simp only [Quaternion.normSq_def'] at norm
    linarith
  rw [expand,expand,←norm,←sub_div,mul_div_cancel₀ _ (mul_ne_zero nz nn)]
  simp [defect,outerDifference,projection,squared]
  linear_combination 2*(n 0^2+n 1^2+n 2^2)*equal

private theorem determinant_zero (p q : ℍ[ℝ]) : (formMatrix (outerDifference p q)).det=0 := by
  simp [formMatrix,outerDifference,Matrix.det_fin_three]
  ring

private theorem observed_stability
    (coefficients : ∀ (h : Coeff) (δ : ℝ), 0≤δ → (formMatrix h).det=0 →
      (∀ i, |defect h (five i)|≤δ*squared (five i)) → ∀ j, |h j|≤18*δ)
    (orbit : ∀ (p q : ℍ[ℝ]), Quaternion.normSq p=Quaternion.normSq q →
      ∀ δ : ℝ, 0≤δ → (∀ i, |outerDifference p q i|≤δ) → orbitSq p q≤12*δ)
    (p q : ℍ[ℝ]) (equal : Quaternion.normSq p=Quaternion.normSq q) (nz : Quaternion.normSq p≠0)
    (ε : ℝ) (pos : 0≤ε) (obs : ∀ i, |reading (p,five i)-reading (q,five i)|≤ε) :
    orbitSq p q≤108*Quaternion.normSq p*ε := by
  let N := Quaternion.normSq p
  have hN : 0≤Quaternion.normSq p := by rw [Quaternion.normSq_def']; positivity
  have hn' : 0≤N := hN
  have hd : 0≤N*ε/2 := by positivity
  have bounds (i : Fin 5) : |defect (outerDifference p q) (five i)|≤N*ε/2*squared (five i) := by
    have npos : 0<squared (five i) := by fin_cases i <;> norm_num [squared,five]
    have e := congrArg abs (weighted_read_difference p q _ equal nz npos.ne')
    simp only [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),
      abs_of_nonneg hN,abs_of_nonneg npos.le] at e
    have gain := mul_le_mul_of_nonneg_left (obs i) (mul_nonneg hn' npos.le)
    change N*squared (five i)*|reading (p,five i)-reading (q,five i)| =
      2*|defect (outerDifference p q) (five i)| at e
    linarith
  have c := coefficients _ _ hd (determinant_zero p q) bounds
  have oh := orbit p q equal _ (mul_nonneg (by norm_num) hd) c
  dsimp [N] at oh
  linarith

private def signal (t : ℝ) : ℍ[ℝ] := ⟨Real.sqrt (1-t^2),t,0,0⟩

private theorem sharp_family (ε : ℝ) (he : 0≤ε) (lim : ε≤2) :
    ∃ q : ℍ[ℝ], Quaternion.normSq q=1 ∧
      (∀ i, |reading (1,five i)-reading (q,five i)|≤ε) ∧ ε/2≤orbitSq 1 q := by
  let t := Real.sqrt (ε/2)
  have ht : t^2=ε/2 := Real.sq_sqrt (by linarith)
  have inside : 0≤1-t^2 := by linarith
  have sr : (Real.sqrt (1-t^2))^2=1-t^2 := Real.sq_sqrt inside
  have N : Quaternion.normSq (signal t)=1 := by simp [signal,Quaternion.normSq_def',sr]
  refine ⟨signal t,N,?_,?_⟩
  · intro i
    have nn : 0<squared (five i) := by fin_cases i <;> norm_num [five,squared]
    have h := weighted_read_difference 1 (signal t) (five i) (by simpa using N.symm)
      (by norm_num) nn.ne'
    have E : outerDifference 1 (signal t)= ![-t^2,0,0,0,0,0] := by
      funext j; fin_cases j <;> simp [outerDifference,signal]
    rw [E] at h
    apply abs_le.mpr
    fin_cases i <;> norm_num [five,defect,squared,ht] at h ⊢ <;> constructor <;> linarith
  · unfold orbitSq
    rw [le_min_iff,le_min_iff,le_min_iff]
    repeat' apply And.intro
    all_goals
      simp [signal,Quaternion.normSq_def']
      nlinarith only [ht,sq_nonneg (1-Real.sqrt (1-t^2)),sq_nonneg (1+Real.sqrt (1-t^2))]

/-- The fixed five-line observation controls squared orbit distance linearly in its worst reading
error. On the unit sphere the lower-bound family realizes a proportional squared distance. -/
def stabilityLaw (ε : ℝ) (read : ℍ[ℝ] × Vect → ℝ) : Prop :=
  (∀ p q : ℍ[ℝ], Quaternion.normSq p=Quaternion.normSq q → Quaternion.normSq p≠0 →
    (∀ i, |read (p,five i)-read (q,five i)|≤ε) → orbitSq p q≤108*Quaternion.normSq p*ε) ∧
  (ε≤2 → ∃ q : ℍ[ℝ], Quaternion.normSq q=1 ∧
    (∀ i, |read (1,five i)-read (q,five i)|≤ε) ∧ ε/2≤orbitSq 1 q)

/-- Five fixed coaxial readings give a globally sharp square-root exponent for recovery up to
sign and conjugation. The numerical coefficient in the upper bound is explicit. -/
theorem coaxial_orbit_stability (ε : ℝ) (he : 0≤ε) : stabilityLaw ε reading :=
  ⟨fun p q eq nz obs => observed_stability bound_coefficients orbit_bound p q eq nz ε he obs,
    sharp_family ε he⟩

end D5.S3.Geometry.UnitQuaternions.CoaxialOrbitStability
