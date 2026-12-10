/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias/ClosedForms
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact Poisson bias values and analytic signs for the two prime clocks. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Poisson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

/-! Exact Poisson bias values and analytic signs for the two prime clocks. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MarginalIntervals

noncomputable def angleEnd (p : ℝ) (v : ℝ) : ℝ :=
  Real.arctan ((((1 + (Real.sqrt p)⁻¹) / (1 - (Real.sqrt p)⁻¹))) * Real.tan v) / Real.pi

end D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MarginalIntervals

namespace D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MarginalNumerics

open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MarginalIntervals

noncomputable def biasSums (p : ℝ) : ℝ × ℝ × ℝ :=
  let F₁ := angleEnd p (Real.pi/8)
  let F₂ := angleEnd p (Real.pi/4)
  let F₃ := angleEnd p (3*Real.pi/8)
  (2*F₂-1/2, 2*(F₁+F₃-F₂)-1/2, 2*(F₁-F₃)+1/2)

end D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MarginalNumerics

namespace D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.PoissonOctants

open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.PoissonPrimitive D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MarginalIntervals D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MarginalNumerics

noncomputable def radius (p : ℝ) : ℝ := (Real.sqrt p)⁻¹

noncomputable def binIntegral (p : ℝ) (n : Fin 4) : ℝ :=
  (∫ t in ((n : ℕ) : ℝ) * Real.pi/8..((n : ℕ) + 1 : ℝ)*Real.pi/8,
    poisson (radius p) t) / Real.pi

private theorem root_large {p : ℝ} (hp : 1 < p) : 1 < Real.sqrt p :=
  (Real.lt_sqrt (show (0:ℝ) ≤ 1 by norm_num)).2 (by simpa using hp)

private theorem radius_pos {p : ℝ} (hp : 1 < p) : 0 < radius p :=
  inv_pos.mpr (zero_lt_one.trans (root_large hp))

private theorem radius_lt_one {p : ℝ} (hp : 1 < p) : radius p < 1 :=
  inv_lt_one_of_one_lt₀ (root_large hp)

private theorem end_points (p : ℝ) :
    primitive (radius p) 0 = 0 ∧ primitive (radius p) (Real.pi/2) = Real.pi/2 := by
  constructor
  · change 0 + Real.arctan (radius p * Real.sin (2*0) / _) = 0
    simp
  · have eq : 2*(Real.pi/2)=Real.pi := by ring
    change Real.pi/2 + Real.arctan (radius p * Real.sin (2*(Real.pi/2)) / _) = _
    simp [eq]

private theorem inner_end {p v : ℝ} (hp : 1 < p)
    (v0 : -(Real.pi/2) < v) (v1 : v < Real.pi/2) :
    primitive (radius p) v / Real.pi = angleEnd p v := by
  rw [primitive_eq_arctan (radius_pos hp).le (radius_lt_one hp) ⟨v0,v1⟩]
  rfl

private theorem bin_end {p : ℝ} (hp : 1 < p) (n : Fin 4) :
    binIntegral p n = primitive (radius p) (((n : ℕ)+1 : ℝ)*Real.pi/8)/Real.pi -
      primitive (radius p) (((n : ℕ):ℝ)*Real.pi/8)/Real.pi := by
  unfold binIntegral
  rw [integral_poisson (radius_pos hp).le (radius_lt_one hp), sub_div]

/-- On the first half-circle the three even nonconstant Walsh masks have sign patterns
plus-plus-minus-minus, plus-minus-plus-minus, and plus-minus-minus-plus. -/
theorem even_mask_integrals {p : ℝ} (hp : 1 < p) :
    let F₁ := angleEnd p (Real.pi/8)
    let F₂ := angleEnd p (Real.pi/4)
    let F₃ := angleEnd p (3*Real.pi/8)
    let b := binIntegral p
    b 0+b 1-b 2-b 3 = 2*F₂-1/2 ∧
    b 0-b 1+b 2-b 3 = 2*(F₁+F₃-F₂)-1/2 ∧
    b 0-b 1-b 2+b 3 = 2*(F₁-F₃)+1/2 := by
  dsimp only
  have ppos := Real.pi_pos
  let G (n : ℕ) := primitive (radius p) (n*Real.pi/8) / Real.pi
  have bin0 : binIntegral p 0 = G 1 - G 0 := by
    simpa [G] using bin_end hp 0
  have bin1 : binIntegral p 1 = G 2 - G 1 := by
    have h := bin_end hp 1
    norm_num [G] at h ⊢
    exact h
  have bin2 : binIntegral p 2 = G 3 - G 2 := by
    have h := bin_end hp 2
    norm_num [G] at h ⊢
    exact h
  have bin3 : binIntegral p 3 = G 4 - G 3 := by
    have h := bin_end hp 3
    norm_num [G] at h ⊢
    exact h
  have g0 : G 0 = 0 := by simp [G,end_points]
  have g1 : G 1 = angleEnd p (Real.pi/8) := by
    simpa [G] using inner_end hp (v:=Real.pi/8) (by linarith) (by linarith)
  have g2 : G 2 = angleEnd p (Real.pi/4) := by
    have h : (2:ℝ)*Real.pi/8=Real.pi/4 := by ring
    simpa [G,h] using inner_end hp (v:=Real.pi/4) (by linarith) (by linarith)
  have g3 : G 3 = angleEnd p (3*Real.pi/8) := by
    simpa [G] using inner_end hp (v:=3*Real.pi/8) (by linarith) (by linarith)
  have g4 : G 4 = 1/2 := by
    dsimp [G]
    rw [show (4:ℝ)*Real.pi/8=Real.pi/2 by ring, (end_points p).2]
    field_simp [ppos.ne']
  rw [bin0,bin1,bin2,bin3,g0,g1,g2,g3,g4]
  constructor
  · ring
  constructor <;> ring

private theorem positive_even_biasSums {p : ℝ} (hp : 1 < p) :
    0 < (biasSums p).1 ∧ 0 < (biasSums p).2.1 ∧ 0 < (biasSums p).2.2 := by
  let r := radius p
  let c := Real.sqrt 2 / 2
  let a := r * c
  let x := a / (1 - a)
  let y := a / (1 + a)
  have r0 : 0 < r := radius_pos hp
  have r1 : r < 1 := radius_lt_one hp
  have c0 : 0 < c := by dsimp [c]; positivity
  have c2 : c ^ 2 = 1 / 2 := by
    dsimp [c]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have c1 : c < 1 := by nlinarith
  have two_c : 1 < 2*c := by nlinarith
  have a0 : 0 < a := mul_pos r0 c0
  have a1 : a < 1 := by
    calc
      a < c := by simpa [a] using mul_lt_mul_of_pos_right r1 c0
      _ < 1 := c1
  have a2 : 2*a^2 = r^2 := by
    dsimp [a]
    calc
      2 * (r * c)^2 = r^2 * (2*c^2) := by ring
      _ = r^2 := by rw [c2]; ring
  have aSub : 0 < 1-a := sub_pos.mpr a1
  have aAdd : 0 < 1+a := by linarith
  have rSq : r^2 < 1 := by nlinarith [mul_pos r0 (sub_pos.mpr r1)]
  have xy1 : x*y < 1 := by
    dsimp [x,y]
    rw [div_mul_div_comm, div_lt_iff₀ (mul_pos aSub aAdd)]
    nlinarith
  have x_gt_y : y < x := by
    dsimp [x,y]
    exact div_lt_div_of_pos_left a0 aSub (by linarith)
  have arctan_middle : Real.arctan r < Real.arctan x + Real.arctan y := by
    rw [Real.arctan_add xy1]
    apply Real.arctan_strictMono
    have ratio : (x+y)/(1-x*y) = 2*a/(1-2*a^2) := by
      have nz : 1-x*y ≠ 0 := (sub_pos.mpr xy1).ne'
      have nza : 1-2*a^2 ≠ 0 := by rw [a2]; exact (sub_pos.mpr rSq).ne'
      apply (div_eq_div_iff nz nza).2
      dsimp [x,y]
      field_simp [aSub.ne',aAdd.ne']
      ring
    rw [ratio,a2,lt_div_iff₀ (sub_pos.mpr rSq)]
    calc
      r * (1-r^2) < r := by nlinarith [pow_pos r0 3]
      _ < 2*a := by
        dsimp [a]
        nlinarith [mul_pos r0 (sub_pos.mpr two_c)]
  have ppi := Real.pi_pos
  have e₁ : angleEnd p (Real.pi/8) = (Real.pi/8 + Real.arctan x)/Real.pi := by
    rw [← inner_end hp (by linarith) (by linarith)]
    change (Real.pi/8 + Real.arctan (r*Real.sin (2*(Real.pi/8)) /
      (1-r*Real.cos (2*(Real.pi/8)))))/Real.pi = _
    rw [show 2*(Real.pi/8)=Real.pi/4 by ring, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have e₂ : angleEnd p (Real.pi/4) = (Real.pi/4 + Real.arctan r)/Real.pi := by
    rw [← inner_end hp (by linarith) (by linarith)]
    change (Real.pi/4 + Real.arctan (r*Real.sin (2*(Real.pi/4)) /
      (1-r*Real.cos (2*(Real.pi/4)))))/Real.pi = _
    rw [show 2*(Real.pi/4)=Real.pi/2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp
  have e₃ : angleEnd p (3*Real.pi/8) = (3*Real.pi/8 + Real.arctan y)/Real.pi := by
    rw [← inner_end hp (by linarith) (by linarith)]
    change (3*Real.pi/8 + Real.arctan (r*Real.sin (2*(3*Real.pi/8)) /
      (1-r*Real.cos (2*(3*Real.pi/8)))))/Real.pi = _
    rw [show 2*(3*Real.pi/8)=Real.pi-Real.pi/4 by ring, Real.sin_pi_sub, Real.cos_pi_sub,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    congr 3
    simp [y,a,c,r,sub_eq_add_neg]
  have center_pos : 0 < Real.arctan r := Real.arctan_pos.mpr r0
  have ends_order : Real.arctan y < Real.arctan x := Real.arctan_strictMono x_gt_y
  have hcenter := div_pos center_pos ppi
  have hmiddle := (div_lt_div_iff_of_pos_right ppi).2 arctan_middle
  have hends := (div_lt_div_iff_of_pos_right ppi).2 ends_order
  unfold biasSums
  dsimp only
  rw [e₁,e₂,e₃]
  simp only [add_div]
  have angle₁ : Real.pi / 8 / Real.pi = 1/8 := by field_simp [ppi.ne']
  have angle₂ : Real.pi / 4 / Real.pi = 1/4 := by field_simp [ppi.ne']
  have angle₃ : 3 * Real.pi / 8 / Real.pi = 3/8 := by field_simp [ppi.ne']
  rw [angle₁,angle₂,angle₃]
  rw [add_div] at hmiddle
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Base three and the first even mask give one third of the half-angle signed mean. -/
theorem base_three_first_mask :
    (D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MarginalNumerics.biasSums 3).1 = 1/3 := by
  have pi0 := Real.pi_pos
  have angle := inner_end (p:=3) (v:=Real.pi/4) (by norm_num)
    (by linarith) (by linarith)
  have primitiveValue : primitive (radius 3) (Real.pi/4) = Real.pi/4 + Real.pi/6 := by
    have twice : 2*(Real.pi/4)=Real.pi/2 := by ring
    change Real.pi/4+Real.arctan (radius 3*Real.sin (2*(Real.pi/4)) /
      (1-radius 3*Real.cos (2*(Real.pi/4)))) = _
    rw [twice, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp [radius, Real.arctan_inv_sqrt_three]
  unfold D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MarginalNumerics.biasSums
  dsimp only
  rw [← angle, primitiveValue]
  field_simp [pi0.ne']
  ring

end D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.PoissonOctants

namespace D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OctantBias

open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.PoissonPrimitive D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OctantFourier D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Walsh D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.PoissonOctants
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MarginalNumerics

private theorem reflect_poisson_bin (r : ℝ) (j : Fin 8) :
    (∫ t in edge j.rev.val..edge (j.rev.val+1), poisson r t) =
      ∫ t in edge j.val..edge (j.val+1), poisson r t := by
  have idx : j.rev.val+j.val+1=8 := by rw [Fin.val_rev]; omega
  have hcast : (j.rev.val : ℝ)+(j.val : ℝ)+1=8 := by exact_mod_cast idx
  have e1 : edge j.rev.val = Real.pi-edge (j.val+1) := by
    unfold edge; push_cast; linarith [congrArg (fun x : ℝ => x*Real.pi/8) hcast]
  have e2 : edge (j.rev.val+1) = Real.pi-edge j.val := by
    unfold edge; push_cast; linarith [congrArg (fun x : ℝ => x*Real.pi/8) hcast]
  rw [e1,e2, ← intervalIntegral.integral_comp_sub_left]
  congr 1
  funext t
  unfold poisson
  rw [show 2*(Real.pi-t)= -(2*t-2*Real.pi) by ring, Real.cos_neg, Real.cos_sub_two_pi]

private theorem right_bin_as_reflected_left (j : Fin 4) :
    Fin.natAdd 4 j = (Fin.castAdd 4 j.rev).rev := by
  revert j
  decide +kernel

theorem even_poisson_double (r : ℝ) (m : Fin 8) (even : oddMask m = false) :
    signedPoisson r m =
      (2 * (∑ j : Fin 4, (walsh m (Fin.castAdd 4 j) : ℝ) *
        (∫ t in edge j.val..edge (j.val+1), poisson r t))) / Real.pi := by
  unfold signedPoisson
  rw [Fin.sum_univ_add (a:=4) (b:=4)]
  have half :
      (∑ j : Fin 4, ↑(walsh m (Fin.natAdd 4 j)) *
        ∫ t in edge (Fin.natAdd 4 j).val..edge ((Fin.natAdd 4 j).val+1), poisson r t) =
      ∑ j : Fin 4, (walsh m (Fin.castAdd 4 j) : ℝ) *
        (∫ t in edge j.val..edge (j.val+1), poisson r t) := by
    simp_rw [right_bin_as_reflected_left, walsh_reflection, even, Bool.false_eq_true,
      ite_false, reflect_poisson_bin]
    exact Equiv.sum_comp Fin.revPerm (fun j : Fin 4 => (walsh m (Fin.castAdd 4 j) : ℝ) *
        (∫ t in edge j.val..edge (j.val+1), poisson r t))
  rw [half, two_mul]
  rfl

/-- The three even marginal Poisson means are twice their signed half-circle integrals. -/
theorem signed_poisson_even {p : ℝ} (hp : 1 < p) :
    signedPoisson (radius p) 3 = 2*(biasSums p).1 ∧
    signedPoisson (radius p) 5 = 2*(biasSums p).2.1 ∧
    signedPoisson (radius p) 6 = 2*(biasSums p).2.2 := by
  have even3 : oddMask 3 = false := by decide +kernel
  have even5 : oddMask 5 = false := by decide +kernel
  have even6 : oddMask 6 = false := by decide +kernel
  have h := even_mask_integrals hp
  dsimp only at h
  rw [even_poisson_double _ _ even3, even_poisson_double _ _ even5, even_poisson_double _ _ even6]
  have bin (m : Fin 8) :
      (2 * (∑ j : Fin 4, (walsh m (Fin.castAdd 4 j) : ℝ) *
        (∫ t in edge j.val..edge (j.val+1), poisson (radius p) t))) / Real.pi =
      2 * (∑ j : Fin 4, (walsh m (Fin.castAdd 4 j) : ℝ) * binIntegral p j) := by
    rw [mul_div_assoc, Finset.sum_div]
    simp [binIntegral,edge,mul_div_assoc]
  rw [bin,bin,bin]
  simp only [biasSums]
  simp only [Fin.sum_univ_four]
  norm_num [
    show walsh 3 0 = 1 by decide,
    show walsh 3 1 = 1 by decide,
    show walsh 3 2 = -1 by decide,
    show walsh 3 3 = -1 by decide,
    show walsh 5 0 = 1 by decide,
    show walsh 5 1 = -1 by decide,
    show walsh 5 2 = 1 by decide,
    show walsh 5 3 = -1 by decide,
    show walsh 6 0 = 1 by decide,
    show walsh 6 1 = -1 by decide,
    show walsh 6 2 = -1 by decide,
    show walsh 6 3 = 1 by decide]
  exact ⟨by linarith [h.1],by linarith [h.2.1],by linarith [h.2.2]⟩


/-- The first correction has the same scale at each of a prime's signed frequencies. -/
noncomputable def landauScale (p : ℝ) : ℝ := -Real.log p / (2*Real.pi)

/-- The three nonconstant even marginals and zero on the other masks. -/
noncomputable def marginalBias (p : ℝ) (mask : Fin 8) : ℝ :=
  -Real.log p / Real.pi *
    (if mask = 3 then (biasSums p).1 else if mask = 5 then (biasSums p).2.1
      else if mask = 6 then (biasSums p).2.2 else 0)

theorem radius_bounds {p : ℝ} (p1 : 1 < p) : 0 ≤ radius p ∧ radius p < 1 := by
  have greater : 1 < Real.sqrt p := by
    rw [Real.lt_sqrt (by norm_num)]
    simpa using p1
  exact ⟨by unfold radius; positivity, inv_lt_one_of_one_lt₀ greater⟩

theorem signed_poisson_odd {p : ℝ} (hp : 1 < p) (mask : Fin 8) (odd : oddMask mask = true) :
    signedPoisson (radius p) mask = 0 := by
  rw [signed_poisson_series (radius_bounds hp).1 (radius_bounds hp).2]
  simp [odd_mask_cosine_zero mask odd]

/-- The signed integral evaluates the first-order coefficient for every nonconstant mask. -/
theorem marginalBias_eq {p : ℝ} (hp : 1 < p) (mask : Fin 8) (hm : mask ≠ 0) :
    landauScale p * signedPoisson (radius p) mask = marginalBias p mask := by
  obtain ⟨h3, h5, h6⟩ := signed_poisson_even hp
  have h1 := signed_poisson_odd hp 1 (by decide +kernel)
  have h2 := signed_poisson_odd hp 2 (by decide +kernel)
  have h4 := signed_poisson_odd hp 4 (by decide +kernel)
  have h7 := signed_poisson_odd hp 7 (by decide +kernel)
  fin_cases mask
  · exact (hm rfl).elim
  · change landauScale p * signedPoisson (radius p) 1 = marginalBias p 1
    rw [h1]; simp [marginalBias]
  · change landauScale p * signedPoisson (radius p) 2 = marginalBias p 2
    rw [h2]; simp [marginalBias]
  · change landauScale p * signedPoisson (radius p) 3 = marginalBias p 3
    rw [h3]; norm_num [marginalBias, landauScale]; ring
  · change landauScale p * signedPoisson (radius p) 4 = marginalBias p 4
    rw [h4]; simp [marginalBias]
  · change landauScale p * signedPoisson (radius p) 5 = marginalBias p 5
    rw [h5]; norm_num [marginalBias, landauScale]; ring
  · change landauScale p * signedPoisson (radius p) 6 = marginalBias p 6
    rw [h6]; norm_num [marginalBias, landauScale]; ring
  · change landauScale p * signedPoisson (radius p) 7 = marginalBias p 7
    rw [h7]; simp [marginalBias]

/-- For either physical clock the bias is strictly negative at the three
nonconstant even masks, and vanishes at all the other masks. -/
theorem marginalBias_cases {p : ℝ} (prime : p = 2 ∨ p = 3) (mask : Fin 8) :
    (if mask = 3 ∨ mask = 5 ∨ mask = 6 then marginalBias p mask < 0
      else marginalBias p mask = 0) := by
  have p1 : 1 < p := by rcases prime with h|h <;> rw [h] <;> norm_num
  have scale_neg : -Real.log p / Real.pi < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos p1)) Real.pi_pos
  have positive := positive_even_biasSums p1
  fin_cases mask <;> norm_num [marginalBias]
  · exact mul_neg_of_neg_of_pos scale_neg positive.1
  · exact mul_neg_of_neg_of_pos scale_neg positive.2.1
  · exact mul_neg_of_neg_of_pos scale_neg positive.2.2

/-- Base three and the first nonconstant even mask give the exact book constant. -/
theorem marginalBias_three_three : marginalBias 3 3 = -Real.log 3 / (3*Real.pi) := by
  norm_num [marginalBias]
  have h := D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.PoissonOctants.base_three_first_mask
  rw [h]
  ring

end D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OctantBias
