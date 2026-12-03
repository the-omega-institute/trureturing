/- GID: D5/S3/Geometry/UnitQuaternions/HurwitzComountedClick
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/HurwitzComountedClick
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Correlated pairs of two native Hurwitz addresses attain the sharp opposite click slopes on a common unknown axis. -/

import D5.S3.Geometry.UnitQuaternions.HurwitzAxisCovariance

noncomputable section

namespace D5.S3.Geometry.UnitQuaternions.HurwitzComountedClick

open HurwitzEndpointMoment HurwitzAxisCovariance
open scoped Quaternion

/-- A cyclic coordinate shift and the two independent output signs of a tetrahedral rotation. -/
abbrev Frame := Fin 3 × Bool × Bool

def negative (r : Frame) (i : Fin 3) : Bool :=
  ![r.2.1, r.2.2, xor r.2.1 r.2.2] i

def scalar (b : Bool) : ℤ := if b then -1 else 1

def act (r : Frame) (v : Axis) (i : Fin 3) : ℝ :=
  (scalar (negative r i) : ℝ) * v (i+r.1)

private def compose (r s : Frame) : Frame :=
  (r.1+s.1, xor (negative r 0) (negative s (0+r.1)),
    xor (negative r 1) (negative s (1+r.1)))

private theorem act_compose (r s : Frame) (v : Axis) : act (compose r s) v = act r (act s v) := by
  funext i
  have signs : ∀ (a b : Frame) (j : Fin 3),
      scalar (negative (compose a b) j) = scalar (negative a j)*scalar (negative b (j+a.1)) := by decide
  simp only [act, signs, Int.cast_mul, mul_assoc, add_assoc]
  rfl

/-- Native conjugation in the signed cyclic coordinates. -/
private def trigram : Address → Frame
  | (false,false,false) => (1,false,false)
  | (false,false,true)  => (2,true,false)
  | (false,true,false)  => (2,false,true)
  | (false,true,true)   => (1,true,false)
  | (true,false,false)  => (2,true,true)
  | (true,false,true)   => (1,true,true)
  | (true,true,false)   => (1,false,true)
  | (true,true,true)    => (2,false,false)

private theorem native_action (a : Address) (v : Axis) : rotate a v = act (trigram a) v := by
  obtain ⟨x,y,z⟩ := a
  funext i
  cases x <;> cases y <;> cases z <;> fin_cases i <;>
    norm_num [trigram,act,negative,scalar,rotate,unit,sign,Fin.reduceAdd] <;> ring

/-- Each selected pair applies two real quaternion conjugations in time order. -/
def word : List Address → Axis → Axis
  | [], v => v
  | a :: tail, v => word tail (rotate a v)

private theorem word_frame (w : List Address) : ∃ r : Frame, ∀ v, word w v = act r v := by
  induction w with
  | nil =>
    refine ⟨(0,false,false),?_⟩
    intro v
    funext i
    fin_cases i <;> simp [word, act, scalar, negative]
  | cons a w ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨compose r (trigram a), fun v => by rw [word, hr, native_action, act_compose]⟩

private theorem reachable (r : Frame) : ∃ a b : Address, compose (trigram b) (trigram a) = r := by
  have all : ∀ s : Frame, ∃ a b : Address, compose (trigram b) (trigram a) = s := by decide
  exact all r

private noncomputable def pair (r : Frame) : List Address :=
  [(reachable r).choose,(reachable r).choose_spec.choose]

private theorem word_pair (r : Frame) (v : Axis) : word (pair r) v = act r v := by
  simp only [pair,word,native_action,← act_compose,(reachable r).choose_spec.choose_spec]

/-- Native address pair realizing the prescribed signed cyclic frame on every axis. -/
noncomputable def realizingPair (r : Frame) :
    {ab : Address × Address // ∀ v : Axis, word [ab.1, ab.2] v = act r v} :=
  ⟨((reachable r).choose, (reachable r).choose_spec.choose), word_pair r⟩

/-- Signed readout after erasing an even phase in the direct (false) or broken (true) probe. -/
def routeReading (broken : Bool) (μ : ℝ) (v w : Axis) : ℝ :=
  let t := 2*μ-1
  let d : Axis := if broken then ![t,-1,-t] else ![-1,t,-t]
  reading (fun i j => if i=j then d i else 0) v w

private theorem reading_formula (b : Bool) (μ : ℝ) (v w : Axis) :
    routeReading b μ v w =
      (if b then 2*μ-1 else -1)*v 0*w 0 +
      (if b then -1 else 2*μ-1)*v 1*w 1 + (1-2*μ)*v 2*w 2 := by
  cases b <;> simp [routeReading,reading,Fin.sum_univ_three]

/-- Great-circle quarter turns on the oriented coordinate octant. The direct leg sends
i to k about −j. The broken legs turn about k and then i. -/
def transport (broken : Bool) (v : Axis) : Axis :=
  if broken then
    let u : Axis := ![-v 1, v 0, v 2]
    ![u 0,-u 2,u 1]
  else ![-v 2,v 1,v 0]

/-- Conjugate the input by the phase probe transported from a·i+b·j along the chosen route. -/
def probeReading (broken : Bool) (a b : ℝ) (v w : Axis) : ℝ :=
  let t := transport broken ![a,b,0]
  let q : ℍ[ℝ] := ⟨0,t 0,t 1,t 2⟩
  let p : ℍ[ℝ] := ⟨0,w 0,w 1,w 2⟩
  let h := q*p*star q
  v 0*h.imI + v 1*h.imJ + v 2*h.imK

/-- Pairing each phase with its negative yields the route template at its squared sine. -/
private theorem symmetric_probe_reading (route : Bool) (a b : ℝ) (h : a^2+b^2=1) (v w : Axis) :
    (probeReading route a b v w + probeReading route a (-b) v w)/2 = routeReading route (b^2) v w := by
  cases route <;> simp [probeReading,transport,reading_formula] <;>
    linear_combination (v 2*w 2-v 0*w 0-v 1*w 1)*h

/-- A finite even phase ensemble uses its total squared sine as its only moment. -/
private theorem phase_average {n : ℕ} (p a b : Fin n → ℝ) (hp : (∑ i, p i)=1)
    (h : ∀ i, a i^2+b i^2=1) (route : Bool) (v w : Axis) :
    (∑ i, p i*((probeReading route (a i) (b i) v w +
      probeReading route (a i) (-(b i)) v w)/2)) =
        routeReading route (∑ i, p i*b i^2) v w := by
  simp only [symmetric_probe_reading _ _ _ (h _) _ _]
  have affine (z : ℝ) : routeReading route z v w =
      routeReading route 0 v w + z*(routeReading route 1 v w - routeReading route 0 v w) := by
    cases route <;> simp [reading_formula] <;> ring
  calc
    _ = ∑ i, (p i*routeReading route 0 v w +
          (p i*b i^2)*(routeReading route 1 v w-routeReading route 0 v w)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [affine (b i^2)]
            ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,hp,one_mul,← affine]

/-- Untagged click probability for the pair of selected address words. -/
def click (r s : List Address) (b : Bool) (μ : ℝ) (v : Axis) : ℝ :=
  (1 + routeReading b μ (word r v) (word s v))/2

private def half (z : Bool) : Frame := (0,true,z)

/-- Two independent choices: one of twelve frames uniformly and a relative y or z half turn in ratio 2:1. -/
def prepared (b : Bool) (v : Axis) (μ : ℝ) : ℝ :=
  (∑ k : Fin 3, ∑ i : Bool, ∑ j : Bool,
    let r : Frame := (k,i,j)
    2*click (pair (compose (half false) r)) (pair r) b μ v +
      click (pair (compose (half true) r)) (pair r) b μ v)/36

private theorem prepared_formula (b : Bool) (μ : ℝ) (v : Axis) :
    prepared b v μ = 1/2 + ((1 + (if b then -4 else 4)*μ)/18)*(∑ i, v i^2) := by
  cases b <;>
    norm_num [prepared,click,word_pair, act_compose,reading_formula,half,
      Fin.sum_univ_three,act,negative,scalar,Fin.reduceAdd] <;> ring

private def basis (j : Fin 3) (i : Fin 3) : ℝ := if i=j then 1 else 0

private def entry (r : Frame) (i j : Fin 3) : ℤ :=
  if i+r.1=j then scalar (negative r i) else 0

private theorem act_basis (r : Frame) (j i : Fin 3) :
    act r (basis j) i = (entry r i j : ℝ) := by
  by_cases h : i+r.1=j <;> simp [act,basis,entry,h]

private def slopeInt (r s : Frame) (b : Bool) : ℤ :=
  ∑ j : Fin 3, let i : Fin 3 := if b then 0 else 1
    entry r i j * entry s i j - entry r 2 j * entry s 2 j

private theorem slope_int_bounds : ∀ (r s : Frame) (b : Bool),
    slopeInt r s b - 2*slopeInt r s (!b) ≤ 2 := by decide

private theorem word_slope_bound (l r : List Address) (b : Bool) :
    (∑ j, ((click l r b 1 (basis j) - click l r b 0 (basis j)) -
      2*(click l r (!b) 1 (basis j) - click l r (!b) 0 (basis j)))) ≤ 2 := by
  obtain ⟨u,hu⟩ := word_frame l
  obtain ⟨v,hv⟩ := word_frame r
  have formula (route : Bool) :
      (∑ j, (click l r route 1 (basis j) - click l r route 0 (basis j))) =
        (slopeInt u v route : ℝ) := by
    unfold slopeInt
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    cases route <;> simp [click,hu,hv,reading_formula,act_basis] <;> ring
  rw [Finset.sum_sub_distrib,← Finset.mul_sum, formula, formula]
  exact_mod_cast slope_int_bounds u v b

/-- Mean click frequency for any finite probability law on word pairs. -/
def frequency {n : ℕ} (p : Fin n → ℝ) (l r : Fin n → List Address)
    (b : Bool) (μ : ℝ) (v : Axis) : ℝ :=
  ∑ i, p i * click (l i) (r i) b μ v

/-- At every unit axis the two correlated trigrams have click slopes +2/9 and −2/9.
For every finite probability law on pairs of words of arbitrary length, if the two
endpoint slopes are axis-independent and of opposite signs, their smaller absolute
value is at most 2/9. The preparations in the first part attain this bound. -/
theorem sharp_common_axis_click (route : Bool) (v : Axis) (μ : ℝ) (hv : (∑ i, v i^2)=1) :
    prepared route v μ = 5/9 + (if route then -2 else 2)*μ/9 ∧
    (∀ {n : ℕ} (p a b : Fin n → ℝ), (∑ i, p i)=1 → (∀ i, a i^2+b i^2=1) →
      ∀ x y : Axis, (∑ i, p i*((probeReading route (a i) (b i) x y +
        probeReading route (a i) (-(b i)) x y)/2)) = routeReading route (∑ i, p i*b i^2) x y) ∧
    (∀ {n : ℕ} (p : Fin n → ℝ) (l r : Fin n → List Address),
      (∀ i, 0 ≤ p i) → (∑ i, p i)=1 →
      ∀ (d : Bool → ℝ), (∀ (b : Bool) (x : Axis), (∑ i, x i^2)=1 →
        frequency p l r b 1 x - frequency p l r b 0 x = d b) →
      d false*d true < 0 → min |d false| |d true| ≤ 2/9) := by
  refine ⟨?_, fun p a b hp h x y => phase_average p a b hp h route x y, ?_⟩
  · cases route <;> rw [prepared_formula,hv] <;> norm_num <;> ring
  · intro n p l r hp total d hd opp
    have unitBasis (j : Fin 3) : (∑ i, basis j i ^ 2)=1 := by
      fin_cases j <;> norm_num [Fin.sum_univ_three,basis]
    have bound (b : Bool) : 3*(d b-2*d (!b)) ≤ 2 := by
      calc
        3*(d b-2*d (!b)) = ∑ j : Fin 3,
            ((frequency p l r b 1 (basis j) - frequency p l r b 0 (basis j)) -
              2*(frequency p l r (!b) 1 (basis j) - frequency p l r (!b) 0 (basis j))) := by
                simp [hd _ _ (unitBasis _),mul_sub]
        _ = ∑ i, p i * (∑ j, ((click (l i) (r i) b 1 (basis j)-click (l i) (r i) b 0 (basis j))-
                2*(click (l i) (r i) (!b) 1 (basis j)-click (l i) (r i) (!b) 0 (basis j)))) := by
              simp only [frequency,Finset.mul_sum,← Finset.sum_sub_distrib]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ ≤ ∑ i, p i * 2 := Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (word_slope_bound _ _ _) (hp i)
        _ = 2 := by rw [← Finset.sum_mul,total,one_mul]
    have h0 := bound false
    have h1 := bound true
    simp only [Bool.not_false, Bool.not_true] at h0 h1
    rcases mul_neg_iff.mp opp with ⟨h,k⟩ | ⟨h,k⟩ <;>
      simp only [abs_of_pos, abs_of_neg, h, k, min_le_iff] <;> by_contra! bad <;> linarith

end D5.S3.Geometry.UnitQuaternions.HurwitzComountedClick
