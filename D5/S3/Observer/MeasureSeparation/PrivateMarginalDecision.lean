/- GID: D5/S3/Observer/MeasureSeparation/PrivateMarginalDecision
   generality: G
   mirror-B: D5/B/S3/Observer/MeasureSeparation/PrivateMarginalDecision
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity, mathlib/module/Mathlib.Data.Fintype.BigOperators]
   utility: none
   digest: Strictly dominant four-cube convolution preserves and detects affine functions; the forced singleton minority Bayes-face algebra cannot be realized by a normalized majority law. -/

import D5.S3.Observer.MeasureSeparation.AdditiveMarginalFidelity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Affine-risk obstructions on a four-bit decision cube

The exact marginal-only shared-risk certificate and private separation are
written in source-theories, MARGINAL_ONLY_NOISY_TEACHING_DECISIONS, section 9.
Here we formalize the invertible affine convolution and literal probability
mass obstruction using the actual Law carrier of AdditiveMarginalFidelity.
The shared optimal strategy, Bayes-face reduction and robust rounding of
private strategies are separate written-level results, not native claims.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators

namespace D5.S3.Observer.MeasureSeparation.PrivateMarginalDecision
open Finset
abbrev Cube := Bool × Bool × Bool × Bool

def zeroWord : Cube := (false,false,false,false)
def e1 : Cube := (true,false,false,false)
def e2 : Cube := (false,true,false,false)
def e3 : Cube := (false,false,true,false)
def e4 : Cube := (false,false,false,true)
def flip1 (s : Cube) : Cube := (!s.1,s.2.1,s.2.2.1,s.2.2.2)
def flip2 (s : Cube) : Cube := (s.1,!s.2.1,s.2.2.1,s.2.2.2)
def flip3 (s : Cube) : Cube := (s.1,s.2.1,!s.2.2.1,s.2.2.2)
def flip4 (s : Cube) : Cube := (s.1,s.2.1,s.2.2.1,!s.2.2.2)
noncomputable def bit (b : Bool) : ℝ := if b then 1 else 0
noncomputable def weight (s : Cube) : ℝ := bit s.1 + bit s.2.1 + bit s.2.2.1 + bit s.2.2.2
noncomputable def pointMass (s : Cube) : ℝ := if s = zeroWord then 1 else 0
noncomputable def affine (a b c d e : ℝ) (s : Cube) : ℝ :=
  a + b * bit s.1 + c * bit s.2.1 + d * bit s.2.2.1 + e * bit s.2.2.2
noncomputable def convolution (u v w z : ℝ) (f : Cube → ℝ) (s : Cube) : ℝ :=
  f s + u*f (flip1 s) + v*f (flip2 s) + w*f (flip3 s) + z*f (flip4 s)

theorem convolution_affine (u v w z a b c d e : ℝ) (s : Cube) :
    convolution u v w z (affine a b c d e) s =
      affine ((1+u+v+w+z)*a+u*b+v*c+w*d+z*e)
        ((1+u+v+w+z-2*u)*b) ((1+u+v+w+z-2*v)*c)
        ((1+u+v+w+z-2*w)*d) ((1+u+v+w+z-2*z)*e) s := by
  rcases s with ⟨i,j,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [convolution,affine,bit,flip1,flip2,flip3,flip4] <;> ring

theorem convolution_sub (u v w z : ℝ) (f g : Cube → ℝ) (s : Cube) :
    convolution u v w z (fun x => f x-g x) s =
      convolution u v w z f s - convolution u v w z g s := by
  unfold convolution
  ring

theorem convolution_injective (u v w z : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hs : u+v+w+z < 1)
    (f g : Cube → ℝ) (h : ∀ s, convolution u v w z f s = convolution u v w z g s) :
    f = g := by
  let d : Cube → ℝ := fun s => f s-g s
  obtain ⟨s, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset Cube) (fun s => |d s|) ⟨zeroWord, Finset.mem_univ _⟩
  have hm (j : Cube) : |d j| ≤ |d s| := hmax j (Finset.mem_univ j)
  have he : convolution u v w z d s = 0 := by
    dsimp [d]; rw [convolution_sub, h s]; ring
  have hd : d s = -(u*d (flip1 s) + v*d (flip2 s) + w*d (flip3 s) + z*d (flip4 s)) := by
    unfold convolution at he; linarith
  have hn : |d s| ≤ (u+v+w+z)*|d s| := calc
    |d s| = |u*d (flip1 s) + v*d (flip2 s) + w*d (flip3 s) + z*d (flip4 s)| := by rw [hd, abs_neg]
    _ ≤ |u*d (flip1 s) + v*d (flip2 s) + w*d (flip3 s)| + |z*d (flip4 s)| := abs_add_le _ _
    _ ≤ (|u*d (flip1 s) + v*d (flip2 s)| + |w*d (flip3 s)|) + |z*d (flip4 s)| :=
      add_le_add (abs_add_le _ _) (le_refl _)
    _ ≤ ((|u*d (flip1 s)| + |v*d (flip2 s)|) + |w*d (flip3 s)|) + |z*d (flip4 s)| := by
      exact add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _)
    _ = u*|d (flip1 s)| + v*|d (flip2 s)| + w*|d (flip3 s)| + z*|d (flip4 s)| := by
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv,abs_of_nonneg hw,abs_of_nonneg hz]
    _ ≤ u*|d s|+v*|d s|+w*|d s|+z*|d s| := by
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hm _) hu) (mul_le_mul_of_nonneg_left (hm _) hv)) (mul_le_mul_of_nonneg_left (hm _) hw)) (mul_le_mul_of_nonneg_left (hm _) hz)
    _ = (u+v+w+z)*|d s| := by ring
  have ha : |d s| = 0 := by
    by_contra hne
    have hp : 0 < |d s| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    have hh := mul_lt_mul_of_pos_right hs hp
    linarith
  funext j
  have hj : |d j| = 0 := le_antisymm (by simpa [ha] using hm j) (abs_nonneg _)
  have hdj := abs_eq_zero.mp hj
  dsimp [d] at hdj
  linarith

/-- The strict diagonal-dominance cone has an exact affine preimage. -/
theorem convolution_affine_preimage (u v w z : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hs : u+v+w+z < 1) (a b c d e : ℝ) :
    ∃ A B C D E : ℝ, ∀ s, convolution u v w z (affine A B C D E) s = affine a b c d e s := by
  let R := 1+u+v+w+z
  have hR : 0 < R := by dsimp [R]; linarith
  have h1 : 0 < R-2*u := by dsimp [R]; linarith
  have h2 : 0 < R-2*v := by dsimp [R]; linarith
  have h3 : 0 < R-2*w := by dsimp [R]; linarith
  have h4 : 0 < R-2*z := by dsimp [R]; linarith
  let B := b/(R-2*u)
  let C := c/(R-2*v)
  let D := d/(R-2*w)
  let E := e/(R-2*z)
  let A := (a-u*B-v*C-w*D-z*E)/R
  refine ⟨A,B,C,D,E,?_⟩
  intro s
  have hh1 : (R-2*u)*B = b := by dsimp [B]; field_simp [ne_of_gt h1]
  have hh2 : (R-2*v)*C = c := by dsimp [C]; field_simp [ne_of_gt h2]
  have hh3 : (R-2*w)*D = d := by dsimp [D]; field_simp [ne_of_gt h3]
  have hh4 : (R-2*z)*E = e := by dsimp [E]; field_simp [ne_of_gt h4]
  have hh0 : R*A+u*B+v*C+w*D+z*E = a := by
    have hRA : R*A = a-u*B-v*C-w*D-z*E := by dsimp [A]; field_simp [ne_of_gt hR]
    linarith
  rw [convolution_affine]
  change affine (R*A+u*B+v*C+w*D+z*E) ((R-2*u)*B) ((R-2*v)*C) ((R-2*w)*D) ((R-2*z)*E) s = affine a b c d e s
  rw [hh0,hh1,hh2,hh3,hh4]

/-- A strictly dominant convolution cannot hide any non-affine term. -/
theorem affine_of_convolution_affine (u v w z : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hs : u+v+w+z < 1) (f : Cube → ℝ)
    (h : ∃ a b c d e : ℝ, ∀ s, convolution u v w z f s = affine a b c d e s) :
    ∃ A B C D E : ℝ, f = affine A B C D E := by
  obtain ⟨a,b,c,d,e,hh⟩ := h
  obtain ⟨A,B,C,D,E,hi⟩ := convolution_affine_preimage u v w z hu hv hw hz hs a b c d e
  exact ⟨A,B,C,D,E,convolution_injective u v w z hu hv hw hz hs f _ (fun s => (hh s).trans (hi s).symm)⟩

theorem affine_reconstruct (a b c d e : ℝ)
    (h0 : affine a b c d e zeroWord = -1/7)
    (h1 : affine a b c d e e1 = 0) (h2 : affine a b c d e e2 = 0)
    (h3 : affine a b c d e e3 = 0) (h4 : affine a b c d e e4 = 0) :
    affine a b c d e = fun s => (weight s-1)/7 := by
  simp [affine,bit,zeroWord,e1,e2,e3,e4] at h0 h1 h2 h3 h4
  have ha : a = -1/7 := by linarith
  have hb : b = 1/7 := by linarith
  have hc : c = 1/7 := by linarith
  have hd : d = 1/7 := by linarith
  have he : e = 1/7 := by linarith
  funext s
  rw [ha,hb,hc,hd,he]
  unfold affine weight
  ring

theorem impossible_mass_sum : (∑ s : Cube, ((pointMass s)/7 + (weight s-1)/7)) = 17/7 := by
  norm_num [Fintype.sum_prod_type,pointMass,weight,bit,zeroWord,Fintype.sum_bool]

/-- Exact singleton-minority Bayes-face obstruction on the literal 16-word cube.
The supplied hypotheses are the five forced zeros and affine conditional risk;
these express the exact algebraic core of the private/shared separation. -/
theorem singleton_affine_risk_impossible (u v w z : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hs : u+v+w+z < 1)
    (L : AdditiveMarginalFidelity.Law Cube)
    (h0 : L.mass zeroWord = 0) (h1 : L.mass e1 = 0) (h2 : L.mass e2 = 0)
    (h3 : L.mass e3 = 0) (h4 : L.mass e4 = 0)
    (h : ∃ a b c d e : ℝ, ∀ s,
      convolution u v w z (fun j => L.mass j-pointMass j/7) s = affine a b c d e s) : False := by
  obtain ⟨A,B,C,D,E,he⟩ := affine_of_convolution_affine u v w z hu hv hw hz hs _ h
  have hh (s : Cube) : L.mass s-pointMass s/7 = affine A B C D E s := congrFun he s
  have hr := affine_reconstruct A B C D E
    (by have hp := hh zeroWord; rw [h0] at hp; norm_num [pointMass] at hp; linarith)
    (by have hp := hh e1; rw [h1] at hp; norm_num [pointMass,e1,zeroWord] at hp; exact hp.symm)
    (by have hp := hh e2; rw [h2] at hp; norm_num [pointMass,e2,zeroWord] at hp; exact hp.symm)
    (by have hp := hh e3; rw [h3] at hp; norm_num [pointMass,e3,zeroWord] at hp; exact hp.symm)
    (by have hp := hh e4; rw [h4] at hp; norm_num [pointMass,e4,zeroWord] at hp; exact hp.symm)
  have hm (s : Cube) : L.mass s = pointMass s/7+(weight s-1)/7 := by
    have hq := hh s
    rw [hr] at hq
    linarith
  have hsum : (∑ s : Cube, L.mass s) = 17/7 := by
    simp_rw [hm]
    exact impossible_mass_sum
  rw [L.total] at hsum
  norm_num at hsum

/-- Quantitative corner-to-mass obstruction, independent of a convolution model. -/
theorem affine_sum_corners (a b c d e : ℝ) :
    (∑ s : Cube, affine a b c d e s) =
      8*(affine a b c d e e1+affine a b c d e e2+affine a b c d e e3+affine a b c d e e4)
      -16*affine a b c d e zeroWord := by
  simp [Fintype.sum_prod_type,affine,bit,e1,e2,e3,e4,zeroWord]
  ring

theorem approximate_affine_mass_impossible (L : AdditiveMarginalFidelity.Law Cube)
    (h0 : L.mass zeroWord = 0) (h1 : L.mass e1 = 0) (h2 : L.mass e2 = 0)
    (h3 : L.mass e3 = 0) (h4 : L.mass e4 = 0)
    (a b c d e : ℝ) (h : ∀ s, |L.mass s-pointMass s/7-affine a b c d e s| ≤ 1/100) : False := by
  have hl (s : Cube) := (abs_le.mp (h s)).1
  have hr (s : Cube) := (abs_le.mp (h s)).2
  have hzero : affine a b c d e zeroWord ≤ -1/7+1/100 := by
    have hh := hl zeroWord
    rw [h0] at hh
    norm_num [pointMass] at hh
    linarith
  have hunit1 : -1/100 ≤ affine a b c d e e1 := by
    have hh := hr e1
    rw [h1] at hh
    norm_num [pointMass,e1,zeroWord] at hh
    change -(affine a b c d e e1) ≤ 1/100 at hh
    linarith
  have hunit2 : -1/100 ≤ affine a b c d e e2 := by
    have hh := hr e2
    rw [h2] at hh
    norm_num [pointMass,e2,zeroWord] at hh
    change -(affine a b c d e e2) ≤ 1/100 at hh
    linarith
  have hunit3 : -1/100 ≤ affine a b c d e e3 := by
    have hh := hr e3
    rw [h3] at hh
    norm_num [pointMass,e3,zeroWord] at hh
    change -(affine a b c d e e3) ≤ 1/100 at hh
    linarith
  have hunit4 : -1/100 ≤ affine a b c d e e4 := by
    have hh := hr e4
    rw [h4] at hh
    norm_num [pointMass,e4,zeroWord] at hh
    change -(affine a b c d e e4) ≤ 1/100 at hh
    linarith
  have hsumlo : 16/7-48/100 ≤ ∑ s : Cube, affine a b c d e s := by
    rw [affine_sum_corners]
    linarith
  have hpt : (∑ s : Cube, pointMass s) = 1 := by simp [pointMass]
  have hsum : (∑ s : Cube, (L.mass s-pointMass s/7-affine a b c d e s)) ≥
      ∑ _ : Cube, (-1/100 : ℝ) := Finset.sum_le_sum (fun s _ => by linarith [hl s])
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,L.total, ← Finset.sum_div,hpt] at hsum
  have hc : (∑ _ : Cube, (-1/100 : ℝ)) = -16/100 := by
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool]
  rw [hc] at hsum
  linarith

/-- Two adjacent minority words force a singleton-risk sum incompatible with the optimal shared value. -/
theorem two_adjacent_affine_gap (c₁ c₂ c₃ c₄ : ℝ)
    (h₁ : c₁=0) (h₂ : c₂=1/8) (h₃ : c₃=1/8) (h₄ : c₄=1/8) :
    (23/448:ℝ)-(c₁+c₂+c₃+c₄)/8 = 1/224 := by
  rw [h₁,h₂,h₃,h₄]
  norm_num

end D5.S3.Observer.MeasureSeparation.PrivateMarginalDecision
