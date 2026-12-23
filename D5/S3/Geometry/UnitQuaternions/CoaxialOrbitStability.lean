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

-- The off-diagonal entries occur twice in the squared Frobenius norm.
private def coefficientWeight : Fin 6 → ℝ := ![43, 49, 49, 58, 58, 12]

private def controlled (h : Coeff) (δ : ℝ) : Prop :=
  (∀ i, |h i| ≤ coefficientWeight i * (δ / 6)) ∧
    |h 0 + h 1 + h 2| ≤ 55 * (δ / 6)

private theorem bound_coefficients (h : Coeff) (δ : ℝ) (hz : 0 ≤ δ)
    (singular : (formMatrix h).det = 0)
    (limits : ∀ i, |defect h (five i)| ≤ δ * squared (five i)) :
    controlled h δ := by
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
  have hr₀ : |r₀| ≤ 5 * δ * C := by
    have H := abs_three_products (show |(0 : ℝ)| ≤ 0 by simp) hd he hx hy hz'
    simp only [zero_mul, zero_add] at H
    exact H.trans (mul_le_mul_of_nonneg_right (by linarith) hC.le)
  have hr₁ : |r₁| ≤ (11 / 2) * δ * C :=
    (abs_three_products hd hb hf hx hy hz').trans
      (mul_le_mul_of_nonneg_right (by linarith) hC.le)
  have hr₂ : |r₂| ≤ (11 / 2) * δ * C :=
    (abs_three_products he hf hc hx hy hz').trans
      (mul_le_mul_of_nonneg_right (by linarith) hC.le)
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
  have triangle (v w u : ℝ) : |v + w + u| ≤ |v| + |w| + |u| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hδC : 0 ≤ δ * C := mul_nonneg hz hC.le
  have bound_x : |a| * |x| ≤ (43 / 6) * δ * C := by
    rw [← abs_mul, inv₀, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have H := triangle (-1 * r₀) (1 * r₁) (1 * r₂)
    norm_num [abs_mul] at H
    simp only [neg_one_mul,one_mul]
    linarith only [H,hr₀,hr₁,hr₂,hδC]
  have bound_y : |a| * |y| ≤ (43 / 6) * δ * C := by
    rw [← abs_mul, inv₁, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have H := triangle (1 * r₀) (2 * r₁) (-1 * r₂)
    norm_num [abs_mul] at H
    simp only [neg_one_mul,one_mul]
    linarith only [H,hr₀,hr₁,hr₂]
  have bound_z : |a| * |z| ≤ (43 / 6) * δ * C := by
    rw [← abs_mul, inv₂, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have H := triangle (1 * r₀) (-1 * r₁) (2 * r₂)
    norm_num [abs_mul] at H
    simp only [neg_one_mul,one_mul]
    linarith only [H,hr₀,hr₁,hr₂]
  have ha : |a| ≤ (43 / 6) * δ := by
    apply le_of_mul_le_mul_right _ hC
    change |a| * max |x| (max |y| |z|) ≤ (43 / 6) * δ * C
    rw [mul_max_of_nonneg _ _ (abs_nonneg a), mul_max_of_nonneg _ _ (abs_nonneg a)]
    exact max_le bound_x (max_le bound_y bound_z)
  have residual (r : ℝ) : |r - a| ≤ |r| + |a| := abs_sub r a
  have entry₁ : |h 1| ≤ |b| + |a| := by simpa [b] using residual b
  have entry₂ : |h 2| ≤ |c| + |a| := by simpa [c] using residual c
  have entry₃ : |h 3| ≤ |d| + |a| := by simpa [d] using residual d
  have entry₄ : |h 4| ≤ |e| + |a| := by simpa [e] using residual e
  constructor
  · intro i
    fin_cases i <;> norm_num [coefficientWeight]
    · change |a| ≤ _
      linarith only [ha]
    · linarith only [entry₁, hb, ha]
    · linarith only [entry₂, hc, ha]
    · linarith only [entry₃, hd, ha]
    · linarith only [entry₄, he, ha]
    · change |f| ≤ _
      linarith only [hf]
  · have tr : h 0 + h 1 + h 2 = b + c - a := by dsimp [a,b,c]; ring
    rw [tr]
    linarith only [residual (b+c), abs_add_le b c, hb, hc, ha]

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
      (difference p q 0)^2 + (difference p q 1)^2 + (difference p q 2)^2 +
      2*(difference p q 3)^2 + 2*(difference p q 4)^2 +
      2*(difference p q 5)^2 := by
  simp [imagEnergy, imagDot, difference]
  ring

private theorem orbit_bound (p q : ℍ[ℝ]) (norm : Quaternion.normSq p = Quaternion.normSq q)
    (δ : ℝ) (hz : 0 ≤ δ) (bound : controlled (difference p q) δ) :
    orbitSq p q ≤ (55 + Real.sqrt 40790) * (δ / 6) := by
  obtain ⟨entries, trace⟩ := bound
  have htrace : p.re^2 - q.re^2 =
      -(difference p q 0 + difference p q 1 + difference p q 2) := by
    simp only [Quaternion.normSq_def'] at norm
    simp [difference]
    linarith only [norm]
  have hscalar : |p.re^2 - q.re^2| ≤ 55 * (δ / 6) := by rwa [htrace, abs_neg]
  have hsquare (i : Fin 6) : (difference p q i)^2 ≤ (coefficientWeight i * (δ / 6))^2 := by
    have h := entries i
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg ((abs_nonneg _).trans h)])
  have hfrob : imagEnergy p ^ 2 + imagEnergy q ^ 2 - 2 * imagDot p q ^ 2 ≤
      20395 * (δ / 6)^2 := by
    rw [frobenius_identity]
    have h₀ := hsquare 0
    have h₁ := hsquare 1
    have h₂ := hsquare 2
    have h₃ := hsquare 3
    have h₄ := hsquare 4
    have h₅ := hsquare 5
    norm_num [coefficientWeight, mul_pow] at h₀ h₁ h₂ h₃ h₄ h₅
    linarith only [h₀, h₁, h₂, h₃, h₄, h₅]
  have hcost := imag_cost_nonneg p q
  have himag : imagEnergy p + imagEnergy q - 2 * |imagDot p q| ≤
      Real.sqrt 40790 * (δ / 6) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 40790)]
    nlinarith only [sq_nonneg (imagEnergy p - imagEnergy q),
      mul_nonneg (abs_nonneg (imagDot p q)) hcost, sq_abs (imagDot p q), hfrob]
  rw [orbit_cost, add_mul]
  linarith only [scalar_cost_le p.re q.re, hscalar, himag]

private theorem orbit_cap (p q : ℍ[ℝ]) (equal : Quaternion.normSq p = Quaternion.normSq q) :
    orbitSq p q ≤ 2 * Quaternion.normSq p := by
  rw [orbit_cost]
  simp only [Quaternion.normSq_def', imagEnergy] at equal ⊢
  linarith only [equal, abs_nonneg (p.re * q.re), abs_nonneg (imagDot p q)]

private theorem weighted_read_difference (p q : ℍ[ℝ]) (n : Vect)
    (norm : Quaternion.normSq p=Quaternion.normSq q) (nz : Quaternion.normSq p≠0)
    (nn : squared n≠0) :
    (Quaternion.normSq p*squared n)*(reading (p,n)-reading (q,n)) =
      2*defect (difference p q) n := by
  have equal : p.re^2-q.re^2= -(p.imI^2-q.imI^2 + (p.imJ^2-q.imJ^2) + (p.imK^2-q.imK^2)) := by
    simp only [Quaternion.normSq_def'] at norm
    linarith
  rw [expansion,expansion,←norm,←sub_div,mul_div_cancel₀ _ (mul_ne_zero nz nn)]
  simp [defect,difference,quadratic,projection,squared]
  linear_combination 2*(n 0^2+n 1^2+n 2^2)*equal

private theorem determinant_zero (p q : ℍ[ℝ]) : (formMatrix (difference p q)).det=0 := by
  simp [formMatrix,difference,Matrix.det_fin_three]
  ring

private theorem observed_stability
    (p q : ℍ[ℝ]) (equal : Quaternion.normSq p = Quaternion.normSq q)
    (ε : ℝ) (pos : 0 ≤ ε) (obs : ∀ i, |reading (p,five i) - reading (q,five i)| ≤ ε) :
    orbitSq p q ≤ min (2 * Quaternion.normSq p)
      (((55 + Real.sqrt 40790) / 12) * Quaternion.normSq p * ε) := by
  refine le_min (orbit_cap p q equal) ?_
  by_cases nz : Quaternion.normSq p = 0
  · have hp := Quaternion.normSq_eq_zero.mp nz
    have hq := Quaternion.normSq_eq_zero.mp (equal.symm.trans nz)
    simp [hp,hq,orbitSq]
  let N := Quaternion.normSq p
  have hN : 0≤Quaternion.normSq p := by rw [Quaternion.normSq_def']; positivity
  have hn' : 0≤N := hN
  have hd : 0≤N*ε/2 := by positivity
  have bounds (i : Fin 5) : |defect (difference p q) (five i)|≤N*ε/2*squared (five i) := by
    have npos : 0<squared (five i) := by fin_cases i <;> norm_num [squared,five]
    have e := congrArg abs (weighted_read_difference p q _ equal nz npos.ne')
    simp only [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),
      abs_of_nonneg hN,abs_of_nonneg npos.le] at e
    have gain := mul_le_mul_of_nonneg_left (obs i) (mul_nonneg hn' npos.le)
    change N*squared (five i)*|reading (p,five i)-reading (q,five i)| =
      2*|defect (difference p q) (five i)| at e
    linarith
  have c := bound_coefficients _ _ hd (determinant_zero p q) bounds
  have oh := orbit_bound p q equal _ hd c
  dsimp [N] at oh
  convert oh using 1
  ring

private def signal (t : ℝ) : ℍ[ℝ] := ⟨Real.sqrt (1-t^2),t,0,0⟩

private theorem sharp_family (ε : ℝ) (he : 0≤ε) (lim : ε≤2) :
    ∃ q : ℍ[ℝ], Quaternion.normSq q=1 ∧
      (∀ i, |reading (1,five i)-reading (q,five i)|≤ε) ∧
      |reading (1,five 0) - reading (q,five 0)| = ε ∧
      orbitSq 1 q = 2 * (1 - Real.sqrt (1 - ε / 2)) ∧ ε / 2 ≤ orbitSq 1 q := by
  let t := Real.sqrt (ε/2)
  have ht : t^2=ε/2 := Real.sq_sqrt (by linarith)
  have inside : 0≤1-t^2 := by linarith
  have sr : (Real.sqrt (1-t^2))^2=1-t^2 := Real.sq_sqrt inside
  have N : Quaternion.normSq (signal t)=1 := by simp [signal,Quaternion.normSq_def',sr]
  refine ⟨signal t,N,?_,?_,?_,?_⟩
  · intro i
    have nn : 0<squared (five i) := by fin_cases i <;> norm_num [five,squared]
    have h := weighted_read_difference 1 (signal t) (five i) (by simpa using N.symm)
      (by norm_num) nn.ne'
    have E : difference 1 (signal t)= ![-t^2,0,0,0,0,0] := by
      funext j; fin_cases j <;> simp [difference,signal]
    rw [E] at h
    apply abs_le.mpr
    fin_cases i <;> norm_num [five,defect,squared,ht] at h ⊢ <;> constructor <;> linarith
  · have h := weighted_read_difference 1 (signal t) (five 0) (by simpa using N.symm)
      (by norm_num) (by norm_num [five, squared])
    norm_num [difference, signal, five, defect, squared, ht] at h
    norm_num [five, signal, ht]
    rw [h, show 2 * (ε / 2) = ε by ring, abs_of_nonneg he]
  · rw [orbit_cost]
    simp [signal, imagEnergy, imagDot, abs_of_nonneg (Real.sqrt_nonneg _), sr]
    rw [← ht]
    ring
  · unfold orbitSq
    rw [le_min_iff,le_min_iff,le_min_iff]
    repeat' apply And.intro
    all_goals
      simp [signal,Quaternion.normSq_def']
      nlinarith only [ht,sq_nonneg (1-Real.sqrt (1-t^2)),sq_nonneg (1+Real.sqrt (1-t^2))]

/-- The fixed five-line observation controls squared orbit distance linearly in its worst reading
error. On the unit sphere the lower-bound family realizes a proportional squared distance. -/
def stabilityLaw (ε : ℝ) (read : ℍ[ℝ] × Vect → ℝ) : Prop :=
  (∀ p q : ℍ[ℝ], Quaternion.normSq p=Quaternion.normSq q →
    (∀ i, |read (p,five i)-read (q,five i)|≤ε) →
      orbitSq p q ≤ min (2 * Quaternion.normSq p)
        (((55 + Real.sqrt 40790) / 12) * Quaternion.normSq p * ε)) ∧
  (ε≤2 → ∃ q : ℍ[ℝ], Quaternion.normSq q=1 ∧
    (∀ i, |read (1,five i)-read (q,five i)|≤ε) ∧
      |read (1,five 0) - read (q,five 0)| = ε ∧
      orbitSq 1 q = 2 * (1 - Real.sqrt (1 - ε / 2)) ∧ ε / 2 ≤ orbitSq 1 q)

/-- Five fixed coaxial readings give a globally sharp square-root exponent for recovery up to
sign and conjugation. The numerical coefficient in the upper bound is explicit. -/
theorem coaxial_orbit_stability (ε : ℝ) (he : 0≤ε) : stabilityLaw ε reading :=
  ⟨fun p q eq obs => observed_stability p q eq ε he obs,
    sharp_family ε he⟩

end D5.S3.Geometry.UnitQuaternions.CoaxialOrbitStability
