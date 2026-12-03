/- GID: D5/S3/Geometry/UnitQuaternions/QuaternionQuarticFrame
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/QuaternionQuarticFrame
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The fourth tensor of a moving quaternion frame measures distance modulo its eight signed axes. -/

import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace D5.S3.Geometry.UnitQuaternions.QuaternionQuarticFrame
open scoped Quaternion BigOperators
open Quaternion
noncomputable section

abbrev Spin := {q : ℍ[ℝ] // normSq q = 1}
abbrev Vec := Fin 4 → ℝ
abbrev Ind := Fin 4 × Fin 4 × Fin 4 × Fin 4
abbrev Tensor := Ind → ℝ

def coord (s : ℍ[ℝ]) : Vec := ![s.re,s.imI,s.imJ,s.imK]
def axes : Fin 4 → ℍ[ℝ] := ![1,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
private def power (v : Vec) (j : Ind) : ℝ :=
  v j.1 * v j.2.1 * v j.2.2.1 * v j.2.2.2

/-- The 256 entries of the sum of fourth tensor powers of the four transported axes. -/
def measured (q : Spin) (j : Ind) : ℝ :=
  ∑ k, power (coord (q.val * axes k)) j

def distSq (T U : Tensor) : ℝ := ∑ j, (T j - U j)^2
def quartic (q : ℍ[ℝ]) := ∑ j, coord q j ^ 4
def peak (q : ℍ[ℝ]) := Finset.univ.sup' Finset.univ_nonempty fun j => |coord q j|
def chordSq (q : ℍ[ℝ]) := 2 - 2 * peak q
def signedAxis (q : ℍ[ℝ]) : Prop := ∃ j, |coord q j|=1 ∧ ∀ k, k ≠ j → coord q k=0

private lemma rank_pair (v w : Vec) :
    ∑ j, power v j * power w j = (∑ i, v i * w i)^4 := by
  rw [show (∑ i, v i*w i)^4 =
    (∑ i, v i*w i) * (∑ i, v i*w i) * (∑ i, v i*w i) * (∑ i, v i*w i) by ring]
  simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, power]
  repeat' apply Finset.sum_congr rfl; intro i _
  ring

private lemma pair_cols (q r : Spin) (i k : Fin 4) :
    (∑ j, coord (q.val * axes i) j * coord (r.val * axes k) j) =
    (star (axes i) * ((star q.val * r.val) * axes k)).re := by
  have dot (a b : ℍ[ℝ]) :
      (∑ j, coord a j * coord b j) = (star a*b).re := by
    simp [Fin.sum_univ_four,coord]
  rw [dot,star_mul]
  simp only [mul_assoc]

private lemma contraction (q r : Spin) :
    ∑ j, measured q j * measured r j = 4 * quartic (star q.val*r.val) := by
  calc
    _ = ∑ i, ∑ k, ∑ j, power (coord (q.val*axes i)) j * power (coord (r.val*axes k)) j := by
      simp only [measured, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ k, (star (axes i) * ((star q.val*r.val)*axes k)).re^4 := by
      simp only [rank_pair,pair_cols]
    _ = _ := by
      generalize star q.val*r.val = s
      simp [quartic,Fin.sum_univ_four,axes,coord]
      ring

private lemma distance (q r : Spin) :
    distSq (measured q) (measured r) = 8*(1-quartic (star q.val*r.val)) := by
  have self (p : Spin) : (∑ j, measured p j * measured p j) = 4 := by
    rw [contraction,Quaternion.star_mul_self,p.property]
    norm_num [quartic,coord,Fin.sum_univ_four]
  simp only [distSq,show ∀ a b : ℝ, (a-b)^2=a*a+b*b-2*(a*b) by intros; ring,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,self,contraction]
  ring

private lemma coords_unit (s : ℍ[ℝ]) (h : normSq s=1) : ∑ i, coord s i ^ 2=1 := by
  simpa [coord,Fin.sum_univ_four,Quaternion.normSq_def',pow_two] using h

private lemma relative_unit (q r : Spin) : normSq (star q.val*r.val)=1 := by
  simp [map_mul,Quaternion.normSq_star,q.property,r.property]

private lemma peak_data (s : ℍ[ℝ]) (h : normSq s=1) :
    1/2 ≤ peak s ∧ peak s ≤ 1 ∧ peak s ^ 4 ≤ quartic s ∧ quartic s ≤ peak s ^ 2 := by
  have sum := coords_unit s h
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |coord s i|)
  change peak s = |coord s j| at hj
  have m0 : 0 ≤ peak s := hj.symm ▸ abs_nonneg _
  have bound (i) : |coord s i| ≤ peak s := Finset.le_sup' (fun k => |coord s k|) (Finset.mem_univ i)
  have square (i) : coord s i ^ 2 ≤ peak s ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) m0).mpr (bound i)
  have ceiling : (∑ i, coord s i ^2) ≤ ∑ _ : Fin 4, peak s^2 :=
    Finset.sum_le_sum fun i _ => square i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ceiling
  norm_num at ceiling
  have single := Finset.single_le_sum (f := fun i => coord s i ^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have low : peak s^4 ≤ quartic s := by
    rw [hj, show |coord s j|^4 = coord s j^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]]
    exact Finset.single_le_sum (f := fun i => coord s i^4)
      (fun i _ => by positivity) (Finset.mem_univ j)
  have high : quartic s ≤ peak s^2 := by
    calc
      _ ≤ ∑ i, coord s i ^2 * peak s^2 := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [mul_le_mul_of_nonneg_left (square i) (sq_nonneg (coord s i))]
      _ = _ := by rw [← Finset.sum_mul,sum,one_mul]
  have mj : peak s ^ 2 = coord s j ^ 2 := by rw [hj,sq_abs]
  refine ⟨?_,?_,low,high⟩
  · by_contra! hm
    nlinarith [mul_pos (by linarith : 0 < 1/2 - peak s) (by linarith : 0 < 1/2 + peak s)]
  · nlinarith [sq_nonneg (peak s - 1)]

private lemma stability (q r : Spin) :
    6*chordSq (star q.val*r.val) ≤ distSq (measured q) (measured r) ∧
    distSq (measured q) (measured r) ≤ 16*chordSq (star q.val*r.val) := by
  rw [distance]
  obtain ⟨a,b,c,d⟩ := peak_data _ (relative_unit q r)
  let m := peak (star q.val * r.val)
  change 1/2 ≤ m at a
  change m ≤ 1 at b
  change m^4 ≤ _ at c
  change _ ≤ m^2 at d
  change 6*(2-2*m) ≤ _ ∧ _ ≤ 16*(2-2*m)
  constructor
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1-m) (by linarith : 0 ≤ 2*m-1)]
  · have h3 : 0 ≤ (1-m)^2*(m^2+2*m+3) := mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg m])
    nlinarith

private lemma peak_one (s : ℍ[ℝ]) (h : normSq s=1) : peak s=1 ↔ signedAxis s := by
  have sum := coords_unit s h
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |coord s i|)
  change peak s = |coord s j| at hj
  constructor
  · intro hm
    have u : |coord s j|=1 := hj.symm.trans hm
    refine ⟨j,u,fun k hk => ?_⟩
    have nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ coord s i ^2 := fun _ _ => sq_nonneg _
    have le : (coord s k)^2 ≤ ∑ i ∈ Finset.univ.erase j, coord s i ^2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩)
    have add := Finset.sum_erase_add Finset.univ (fun i => coord s i ^2) (Finset.mem_univ j)
    have one : coord s j^2=1 := by rw [← sq_abs, u]; norm_num
    nlinarith [sq_nonneg (coord s k)]
  · rintro ⟨i,hi,_⟩
    have lower : |coord s i| ≤ peak s := Finset.le_sup' (fun k => |coord s k|) (Finset.mem_univ i)
    exact le_antisymm (peak_data s h).2.1 (hi ▸ lower)

private lemma same_tensor (q r : Spin) : measured q=measured r ↔ signedAxis (star q.val*r.val) := by
  have bounds := stability q r
  constructor
  · intro eq
    have z : distSq (measured q) (measured r)=0 := by simp [distSq,eq]
    apply (peak_one _ (relative_unit q r)).mp
    have up := (peak_data _ (relative_unit q r)).2.1
    dsimp [chordSq] at bounds
    linarith [bounds.1]
  · intro axis
    have one := (peak_one _ (relative_unit q r)).mpr axis
    have upper := bounds.2
    rw [chordSq,one] at upper
    have z : distSq (measured q) (measured r)=0 := le_antisymm (by linarith) (by
      apply Finset.sum_nonneg; intro; intros; positivity)
    have each := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (measured q j-measured r j))).mp z
    ext j
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (each j (Finset.mem_univ _)))

/-- Rational unit mounting spin (1+2i+2j)/3. -/
def mount : Spin := ⟨⟨1/3,2/3,2/3,0⟩, by norm_num [Quaternion.normSq_def']⟩
def calibrated (q : Spin) : Spin :=
  ⟨q.val * mount.val, by simp [map_mul,q.property,mount.property]⟩
def profile (q : Spin) := (measured q,measured (calibrated q))
private def rotate (s : ℍ[ℝ]) := star mount.val * (s * mount.val)
private def imag (s : ℍ[ℝ]) : Fin 3 → ℝ := ![s.imI,s.imJ,s.imK]
private def vEnergy (s : ℍ[ℝ]) := ∑ i, imag s i ^2
private def vFourth (s : ℍ[ℝ]) := ∑ i, imag s i ^4

private lemma rot_components (s : ℍ[ℝ]) :
    rotate s = ⟨s.re,(s.imI+8*s.imJ-4*s.imK)/9,
      (8*s.imI+s.imJ+4*s.imK)/9,(4*s.imI-4*s.imJ-7*s.imK)/9⟩ := by
  ext <;> norm_num [rotate,mount] <;> ring

private lemma rot_energy (s : ℍ[ℝ]) : vEnergy (rotate s)=vEnergy s := by
  rw [rot_components]; simp [vEnergy,imag,Fin.sum_univ_three]; ring

private lemma projection_pair (c a b x y z : ℝ) (unit : c^2+a^2+b^2=1)
    (cap : |c| ≤ 8/9) :
    x^2 + (c*x+a*y+b*z)^2 ≤ (17/9)*(x^2+y^2+z^2) := by
  let g := c*x+a*y+b*z
  let e := x^2+y^2+z^2
  have e0 : 0≤e := by dsimp [e]; positivity
  have residual : (1-c^2)*e - (x^2-2*c*x*g+g^2) = (b*y-a*z)^2 := by
    dsimp [e,g]
    linear_combination -(y^2+z^2)*unit
  have cross : 0 ≤ |c| *(x^2+g^2)-2*c*x*g := by
    rcases le_total 0 c with hc|hc
    · rw [abs_of_nonneg hc]; nlinarith [mul_nonneg hc (sq_nonneg (x-g))]
    · rw [abs_of_nonpos hc]; nlinarith [mul_nonneg (neg_nonneg.mpr hc) (sq_nonneg (x+g))]
  have strict : 0 < 1-|c| := by linarith
  have bound : x^2+g^2 ≤ (1+|c|)*e := by
    apply (le_of_mul_le_mul_left _ strict)
    have factor : (1-|c|)*((1+|c|)*e) = (1-c^2)*e := by
      linear_combination -e * sq_abs c
    rw [factor]
    nlinarith [sq_nonneg (b*y-a*z)]
  exact bound.trans (mul_le_mul_of_nonneg_right (by linarith) e0)

private lemma mixed_axes (s : ℍ[ℝ]) (i j : Fin 3) :
    imag s i ^2 + imag (rotate s) j ^2 ≤ 17/9*vEnergy s := by
  rw [rot_components]
  fin_cases i <;> fin_cases j <;> simp [imag,vEnergy,Fin.sum_univ_three]
  · nlinarith only [projection_pair (1/9) (8/9) (-4/9) s.imI s.imJ s.imK (by norm_num) (by norm_num)]
  · nlinarith only [projection_pair (8/9) (1/9) (4/9) s.imI s.imJ s.imK (by norm_num) (by norm_num)]
  · nlinarith only [projection_pair (4/9) (-4/9) (-7/9) s.imI s.imJ s.imK (by norm_num) (by norm_num)]
  · nlinarith only [projection_pair (8/9) (1/9) (-4/9) s.imJ s.imI s.imK (by norm_num) (by norm_num)]
  · nlinarith only [projection_pair (1/9) (8/9) (4/9) s.imJ s.imI s.imK (by norm_num) (by norm_num)]
  · nlinarith only [projection_pair (-4/9) (4/9) (-7/9) s.imJ s.imI s.imK (by norm_num) (by norm_num)]
  · nlinarith only [projection_pair (-4/9) (1/9) (8/9) s.imK s.imI s.imJ (by norm_num) (by norm_num)]
  · nlinarith only [projection_pair (4/9) (8/9) (1/9) s.imK s.imI s.imJ (by norm_num) (by norm_num)]
  · nlinarith only [projection_pair (-7/9) (4/9) (-4/9) s.imK s.imI s.imJ (by norm_num) (by norm_num)]

private lemma mix_fourth (s : ℍ[ℝ]) :
    vFourth s + vFourth (rotate s) ≤ 17/9 * vEnergy s ^ 2 := by
  have extremum (t : ℍ[ℝ]) : ∃ i, vFourth t ≤ imag t i ^2 * vEnergy t := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => imag t k^2)
    refine ⟨i,?_⟩
    rw [vEnergy,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have h := Finset.le_sup' (fun k => imag t k^2) (Finset.mem_univ k)
    rw [hi] at h
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (imag t k))]
  obtain ⟨i,h⟩ := extremum s
  obtain ⟨j,k⟩ := extremum (rotate s)
  rw [rot_energy] at k
  have nonneg : 0 ≤ vEnergy s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right (mixed_axes s i j) nonneg]

def signChordSq (s : ℍ[ℝ]) := 2-2*|s.re|

private lemma rel_mount (q r : Spin) :
    star (calibrated q).val * (calibrated r).val = rotate (star q.val*r.val) := by
  simp [calibrated,rotate,star_mul,mul_assoc]

private lemma real_quad (s : ℍ[ℝ]) : quartic s=s.re^4+vFourth s := by
  simp [quartic,vFourth,coord,imag,Fin.sum_univ_four,Fin.sum_univ_three]; ring

private lemma energy_fourth (s : ℍ[ℝ]) : vEnergy s^2 ≤ 3*vFourth s := by
  simp [vEnergy,vFourth,imag,Fin.sum_univ_three]
  nlinarith [sq_nonneg (s.imI^2-s.imJ^2),sq_nonneg (s.imJ^2-s.imK^2),sq_nonneg (s.imK^2-s.imI^2)]

private lemma sign_bounds (q r : Spin) :
    let s := star q.val*r.val
    distSq (measured q) (measured r) + distSq (measured (calibrated q)) (measured (calibrated r)) =
      8*(2-quartic s-quartic (star mount.val*(s*mount.val))) ∧
    distSq (measured q) (measured r) + distSq (measured (calibrated q)) (measured (calibrated r)) ≤
      16*(1-s.re^4) - 16/3*(1-s.re^2)^2 ∧
    8/9*(1-s.re^2)*(1+35*s.re^2) ≤ distSq (measured q) (measured r) +
      distSq (measured (calibrated q)) (measured (calibrated r)) ∧
    4/9*signChordSq s ≤ distSq (measured q) (measured r) +
      distSq (measured (calibrated q)) (measured (calibrated r)) ∧
    distSq (measured q) (measured r) + distSq (measured (calibrated q)) (measured (calibrated r)) ≤
      32*signChordSq s := by
  let s := star q.val*r.val
  change _ = 8*(2-quartic s-quartic (rotate s)) ∧ _ ≤ 16*(1-s.re^4)-16/3*(1-s.re^2)^2 ∧ 8/9*(1-s.re^2)*(1+35*s.re^2) ≤ _ ∧ 4/9*signChordSq s ≤ _ ∧ _ ≤ 32*signChordSq s
  have e : vEnergy s = 1-s.re^2 := by
    have un : normSq s=1 := relative_unit q r
    simp [Quaternion.normSq_def',vEnergy,imag,Fin.sum_univ_three] at un ⊢
    nlinarith
  have nonneg : 0 ≤ 1-s.re^2 := e ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have same : (rotate s).re=s.re := by rw [rot_components]
  have c0 : 0 ≤ |s.re| := abs_nonneg _
  have c1 : |s.re| ≤ 1 := by nlinarith [sq_abs s.re,sq_nonneg (|s.re|-1)]
  have f := mix_fourth s
  rw [e] at f
  have expr : distSq (measured q) (measured r) +
      distSq (measured (calibrated q)) (measured (calibrated r)) =
      8*(2-2*s.re^4-vFourth s-vFourth (rotate s)) := by
    rw [distance,distance,rel_mount,real_quad,real_quad]
    change 8*(1-(s.re^4+vFourth s))+8*(1-((rotate s).re^4+vFourth (rotate s))) = _
    rw [same]
    ring
  have low : 8/9*(1-s.re^2)*(1+35*s.re^2) ≤ distSq (measured q) (measured r) +
      distSq (measured (calibrated q)) (measured (calibrated r)) := by
    rw [expr]
    linarith only [show 8*(2-2*s.re^4-vFourth s-vFourth (rotate s)) - 8/9*(1-s.re^2)*(1+35*s.re^2) = 8*(17/9*(1-s.re^2)^2-(vFourth s+vFourth (rotate s))) by ring, f]
  have absPeak (x : ℍ[ℝ]) : |x.re| ≤ peak x :=
    Finset.le_sup' (fun j => |coord x j|) (Finset.mem_univ (0 : Fin 4))
  have u := (stability q r).2
  have v := (stability (calibrated q) (calibrated r)).2
  rw [rel_mount] at v
  change _ ≤ 16*(2-2*peak s) at u
  change _ ≤ 16*(2-2*peak (rotate s)) at v
  dsimp only [signChordSq]
  have mount_bound := absPeak (rotate s)
  rw [same] at mount_bound
  have coarse : 8/9*(1-s.re^2) ≤ distSq (measured q) (measured r) +
      distSq (measured (calibrated q)) (measured (calibrated r)) := by
    nlinarith [mul_nonneg nonneg (sq_nonneg s.re)]
  have sf := energy_fourth s
  have rf := energy_fourth (rotate s)
  rw [rot_energy] at rf
  rw [e] at sf rf
  refine ⟨?_,?_,low,by nlinarith [mul_nonneg c0 (sub_nonneg.mpr c1),sq_abs s.re],by linarith [absPeak s]⟩
  · rw [distance,distance,rel_mount]
    change 8*(1-quartic s)+8*(1-quartic (rotate s)) = _
    ring
  · rw [expr]
    nlinarith only [sf,rf]

private lemma only_sign (q r : Spin) :
    |(star q.val*r.val).re|=1 ↔ r.val=q.val ∨ r.val= -q.val := by
  let s := star q.val*r.val
  have return_ : q.val*s = r.val := by
    dsimp [s]; rw [← mul_assoc,Quaternion.self_mul_star,q.property]; simp
  constructor
  · intro hr
    change |s.re|=1 at hr
    have sq : s.re^2=1 := by rw [← sq_abs,hr]; norm_num
    have un : normSq s=1 := relative_unit q r
    rw [Quaternion.normSq_def'] at un
    have hi : s.imI=0 := by nlinarith [sq_nonneg s.imJ,sq_nonneg s.imK,sq_nonneg s.imI]
    have hj : s.imJ=0 := by nlinarith [sq_nonneg s.imK,sq_nonneg s.imI,sq_nonneg s.imJ]
    have hk : s.imK=0 := by nlinarith [sq_nonneg s.imJ,sq_nonneg s.imI,sq_nonneg s.imK]
    rcases sq_eq_one_iff.mp sq with h|h
    · have t : s=1 := Quaternion.ext _ _ h hi hj hk
      left; simpa [t] using return_.symm
    · have t : s= -1 := by ext <;> simp [h,hi,hj,hk]
      right; simpa [t] using return_.symm
  · rintro (eq|eq) <;> rw [eq] <;> simp [Quaternion.star_mul_self,q.property]

/-- The two measured tensors are compared to the uncalibrated and mounted reference.
The coordinatewise unit spin on the right describes both observable ambiguities. -/
def FrameLaw (q r : Spin) (readout : Tensor × Tensor) : Prop :=
  let s := star q.val*r.val
  let base := distSq (measured q) readout.1
  let both := base + distSq (measured (calibrated q)) readout.2
  base = 8*(1-quartic s) ∧ (measured q=readout.1 ↔ signedAxis s) ∧
    (6*chordSq s ≤ base ∧ base ≤ 16*chordSq s) ∧
    (both = 8*(2-quartic s-quartic (star mount.val*(s*mount.val))) ∧
      both ≤ 16*(1-s.re^4)-16/3*(1-s.re^2)^2 ∧
      8/9*(1-s.re^2)*(1+35*s.re^2) ≤ both ∧ 4/9*signChordSq s ≤ both ∧ both ≤ 32*signChordSq s) ∧
    (both=0 ↔ r.val=q.val ∨ r.val= -q.val)

/-- The Frobenius distance between measured fourth tensors induces a distance on the
right-Q8 quotient. A rational second mounting separates the remaining lifts up to sign. -/
theorem quartic_frame_law (q r : Spin) : FrameLaw q r (profile r) := by
  refine ⟨distance q r,same_tensor q r,stability q r,sign_bounds q r,?_⟩
  let s := star q.val*r.val
  have h := sign_bounds q r
  have m : |s.re| ≤ peak s :=
    Finset.le_sup' (fun j => |coord s j|) (Finset.mem_univ (0 : Fin 4))
  have upper := (peak_data s (relative_unit q r)).2.1
  have nn (a b : Tensor) : 0 ≤ distSq a b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · intro z
    change distSq (measured q) (measured r) + distSq (measured (calibrated q)) (measured (calibrated r)) = 0 at z
    apply (only_sign q r).mp
    change |s.re|=1
    have lower := h.2.2.2.1
    change 4/9*(2-2*|s.re|) ≤ _ at lower
    linarith
  · intro eq
    have unit := (only_sign q r).mpr eq
    have hi := h.2.2.2.2
    rw [signChordSq,unit] at hi
    change distSq (measured q) (measured r) + distSq (measured (calibrated q)) (measured (calibrated r)) = 0
    exact le_antisymm (by linarith) (add_nonneg (nn _ _) (nn _ _))
end
end D5.S3.Geometry.UnitQuaternions.QuaternionQuarticFrame
