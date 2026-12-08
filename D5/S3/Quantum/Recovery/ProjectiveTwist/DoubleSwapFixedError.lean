/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapFixedError
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapFixedError
   mirror-E: none(waiver:exact-fixed-error-positive-intensity-elimination)
   anchors: []
   utility: none
   digest: At fixed reflected error and unequal within overlaps, the literal coherence readouts admit at most four positive intensity pairs. -/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RTDoubleSwap.FixedError
open Polynomial
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def intercept (s : R) : R := 1-4*s^2
def slope (s : R) : R := 4*s^2*(1-s)
noncomputable def lane (s : R) : R[X] := C (intercept s) + C (slope s) * X

noncomputable def sumPoly (P Q g : R) : R[X] :=
  C 2 * (lane P + lane Q) - C (2/g) * (lane P * lane Q)

noncomputable def prodPoly (P Q : R) : R[X] := (lane Q-lane P)^2

noncomputable def numerator (U V P Q g : R) : R[X] :=
  C (slope U*slope V) * X^2 - prodPoly P Q +
    C (intercept U) * sumPoly P Q g - C (intercept U * intercept V)

noncomputable def eliminated (U V P Q g : R) : R[X] :=
  let d := intercept U - intercept V
  numerator U V P Q g ^ 2 -
    C d * (sumPoly P Q g * numerator U V P Q g) +
    C (d^2) * prodPoly P Q

private theorem slope_pos {s : R} (h0 : 0<s) (h1 : s<1) : 0<slope s := by
  unfold slope
  positivity

private theorem intercept_ne {U V : R} (hU : 0<U) (hV : 0<V) (h : U≠V) :
    intercept U - intercept V ≠ 0 := by
  have hn : (U-V)*(U+V) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h) (ne_of_gt (add_pos hU hV))
  intro z
  apply hn
  unfold intercept at z
  linarith only [show (U-V)*(U+V)=U^2-V^2 by ring,z]

private def laneRoot (s : R) : R := -intercept s / slope s

private theorem laneRoot_formula {s : R} (hs : 0<s) (h1 : s<1) :
    laneRoot s = 3/(4*(1-s))-1/(4*s)-1/(4*s^2) := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have h10 : 1-s ≠ 0 := ne_of_gt (sub_pos.mpr h1)
  unfold laneRoot intercept slope
  field_simp
  ring

private theorem laneRoot_lt {P Q : R} (hq : 0<Q) (hqp : Q<P) (hp : P<1) :
    laneRoot Q < laneRoot P := by
  have hp0 : 0<P := hq.trans hqp
  have hq1 : Q<1 := hqp.trans hp
  rw [laneRoot_formula hq hq1, laneRoot_formula hp0 hp]
  have h1 : 3/(4*(1-Q)) < 3/(4*(1-P)) :=
    div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  have h2 : 1/(4*P) < 1/(4*Q) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  have h3 : 1/(4*P^2) < 1/(4*Q^2) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity)
      (by nlinarith only [mul_pos (sub_pos.mpr hqp) (add_pos hp0 hq)])
  linarith

private theorem eval_lane {s k : R} (h0 : 0<s) (h1 : s<1) :
    (lane s).eval k = slope s * (k-laneRoot s) := by
  simp only [lane, eval_add, eval_mul, eval_C, eval_X, laneRoot]
  have h : slope s ≠ 0 := ne_of_gt (slope_pos h0 h1)
  field_simp
  ring

/-- A real point between the two zero crossings, close enough to the earlier one,
has a negative discriminant; it need not be a physical scale. -/
theorem negative_discriminant {P Q g : R} (hg : 0<g)
    (hq : 0<Q) (hqp : Q<P) (hp : P<1) :
    ∃ k : R, ((sumPoly P Q g).eval k)^2-4*(prodPoly P Q).eval k < 0 := by
  have hp0 := hq.trans hqp
  have hq1 := hqp.trans hp
  have hsp := slope_pos hp0 hp
  have hsq := slope_pos hq hq1
  have hlt := laneRoot_lt hq hqp hp
  let w := min ((laneRoot P-laneRoot Q)/2) (g/slope Q)
  have hw : 0<w := lt_min (by linarith) (div_pos hg hsq)
  let k := laneRoot Q+w
  have hx : (lane P).eval k < 0 := by
    rw [eval_lane hp0 hp]
    apply mul_neg_of_pos_of_neg hsp
    have hc : w ≤ (laneRoot P-laneRoot Q)/2 := min_le_left _ _
    show laneRoot Q+w-laneRoot P < 0
    linarith
  have hy : 0 < (lane Q).eval k := by
    rw [eval_lane hq hq1]
    exact mul_pos hsq (by dsimp [k]; linarith)
  have hy2 : (lane Q).eval k ≤ g := by
    rw [eval_lane hq hq1]
    have hw' : w ≤ g / slope Q := min_le_right _ _
    have hm := (le_div_iff₀ hsq).mp hw'
    dsimp [k]
    nlinarith only [hm]
  refine ⟨k, ?_⟩
  let x := (lane P).eval k
  let y := (lane Q).eval k
  simp only [sumPoly, prodPoly, eval_sub, eval_add, eval_mul, eval_C, eval_pow]
  change (2*(x+y)-(2/g)*(x*y))^2-4*(y-x)^2 < 0
  have hf : (2*(x+y)-(2/g)*(x*y))^2-4*(y-x)^2 =
      (4*x*y*(2*g-x)*(2*g-y))/g^2 := by
    have h := ne_of_gt hg
    field_simp
    ring
  rw [hf]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hx) hy)
      (by linarith only [hg,hx])) (by linarith only [hg,hy2]))
    (sq_pos_of_pos hg)

/-- The sign witness rules out the identically-zero elimination polynomial. -/
theorem quartic_ne_zero {U V P Q g : R} (hu : 0<U) (hv : 0<V) (hne : U≠V)
    (hg : 0<g) (hq : 0<Q) (hqp : Q<P) (hp : P<1) :
    eliminated U V P Q g ≠ 0 := by
  obtain ⟨k, h⟩ := negative_discriminant hg hq hqp hp
  let d := intercept U - intercept V
  let S := (sumPoly P Q g).eval k
  let H := (prodPoly P Q).eval k
  let N := (numerator U V P Q g).eval k
  intro h0
  have he := congrArg (eval k) h0
  simp only [eliminated, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_zero] at he
  change N^2-d*(S*N)+d^2*H = 0 at he
  have hs : (2*N-d*S)^2 = d^2*(S^2-4*H) := by linear_combination 4*he
  have hn : d^2*(S^2-4*H) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (intercept_ne hu hv hne)) h
  linarith only [hs,hn,sq_nonneg (2*N-d*S)]

private theorem lane_degree (s : R) : (lane s).natDegree ≤ 1 := by
  unfold lane
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact (natDegree_C_mul_le _ _).trans (by simp)

private theorem sum_degree (P Q g : R) : (sumPoly P Q g).natDegree ≤ 2 := by
  unfold sumPoly
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans
      ((natDegree_add_le _ _).trans (max_le ((lane_degree _).trans (by decide)) ((lane_degree _).trans (by decide))))
  · exact (natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans (Nat.add_le_add (lane_degree _) (lane_degree _)))

private theorem prod_degree (P Q : R) : (prodPoly P Q).natDegree ≤ 2 := by
  unfold prodPoly
  exact natDegree_pow_le_of_le 2 ((natDegree_sub_le _ _).trans (max_le (lane_degree _) (lane_degree _)))

private theorem num_degree (U V P Q g : R) : (numerator U V P Q g).natDegree ≤ 2 := by
  unfold numerator
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  swap
  · rw [natDegree_C]; decide
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (sum_degree _ _ _)))
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (by simp)) (prod_degree _ _))

private theorem quartic_degree (U V P Q g : R) : (eliminated U V P Q g).natDegree ≤ 4 := by
  unfold eliminated
  dsimp only
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_pow_le_of_le 2 (num_degree _ _ _ _ _)
    · exact (natDegree_C_mul_le _ _).trans
        (natDegree_mul_le.trans (Nat.add_le_add (sum_degree _ _ _) (num_degree _ _ _ _ _)))
  · exact (natDegree_C_mul_le _ _).trans ((prod_degree _ _).trans (by decide))

/-- Fixed-error scalar filters with the literal positive inverse intensities u and v. -/
def candidate (U V P Q g u v : R) : Prop :=
  let A := intercept U+slope U*u^2
  let B := intercept V+slope V*v^2
  A+B = (sumPoly P Q g).eval (u*v) ∧ A*B = (prodPoly P Q).eval (u*v)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem recover_num {U V P Q g u v : R} (h : candidate U V P Q g u v) :
    (intercept U-intercept V)*(intercept U+slope U*u^2) =
      (numerator U V P Q g).eval (u*v) := by
  obtain ⟨hS,hH⟩ := h
  simp only [numerator, eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  rw [←hS,←hH]
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem candidate_root {U V P Q g u v : R} (h : candidate U V P Q g u v) :
    (eliminated U V P Q g).IsRoot (u*v) := by
  change (eliminated U V P Q g).eval (u*v) = 0
  have hn := recover_num h
  obtain ⟨hS,hH⟩ := h
  simp only [eliminated,eval_add,eval_sub,eval_pow,eval_mul,eval_C]
  rw [←hn,←hS,←hH]
  ring

/-- The original center-gap readout and reflected difference give the sum and product
conditions at the exact signal g, rather than a free intensity ratio. -/
theorem candidate_of_original_readouts {U V P Q g u v : R} (hg : g≠0)
    (hS : let A := intercept U+slope U*u^2
          let B := intercept V+slope V*v^2
          let x := (lane P).eval (u*v)
          let y := (lane Q).eval (u*v)
          g*(2*(x+y)-A-B)=2*x*y)
    (hH : let A := intercept U+slope U*u^2
          let B := intercept V+slope V*v^2
          let x := (lane P).eval (u*v)
          let y := (lane Q).eval (u*v)
          (y-x)^2=A*B) :
    candidate U V P Q g u v := by
  unfold candidate
  dsimp only at hS hH ⊢
  simp only [sumPoly,prodPoly,eval_sub,eval_mul,eval_C,eval_add,eval_pow]
  refine ⟨?_, hH.symm⟩
  field_simp
  nlinarith only [hS]

/-- At fixed overlapping source and fixed positive signal, every feasible scale lies
in the displayed root set of cardinality at most four. -/
theorem four_scale_filter {U V P Q g : R} (hu : 0<U) (hv : 0<V) (hne : U≠V)
    (hg : 0<g) (hq : 0<Q) (hqp : Q<P) (hp : P<1) :
    ∃ Z : Finset R, Z.card ≤ 4 ∧ ∀ {u v}, candidate U V P Q g u v → u*v ∈ Z := by
  classical
  let z := eliminated U V P Q g
  have hz : z ≠ 0 := quartic_ne_zero hu hv hne hg hq hqp hp
  refine ⟨z.roots.toFinset, ?_, ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' z).trans (quartic_degree _ _ _ _ _))
  · intro u v h
    exact Multiset.mem_toFinset.mpr ((mem_roots hz).mpr (candidate_root h))

/-- Distinct overlaps make the ordered positive intensities unique at a candidate scale. -/
theorem unique_intensity_pair {U V P Q g u v u' v' : R} (hU : 0<U) (hU1 : U<1)
    (hV : 0<V) (hne : U≠V) (hu : 0<u) (hu' : 0<u')
    (hscale : u*v=u'*v') (h : candidate U V P Q g u v) (h' : candidate U V P Q g u' v') :
    u=u' ∧ v=v' := by
  have h1 := recover_num h
  have h2 := recover_num h'
  rw [←hscale,←h1] at h2
  have h3 := mul_left_cancel₀ (intercept_ne hU hV hne) h2
  have hs : slope U*(u'^2-u^2)=0 := by
    linarith only [h3,show slope U*(u'^2-u^2)=slope U*u'^2-slope U*u^2 by ring]
  have hsq := (mul_eq_zero.mp hs).resolve_left (ne_of_gt (slope_pos hU hU1))
  have hfac : (u'-u)*(u'+u)=0 := by nlinarith only [hsq]
  have he : u'=u := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (ne_of_gt (add_pos hu' hu)))
  subst u'
  exact ⟨rfl,mul_left_cancel₀ (ne_of_gt hu) hscale⟩


/-- No finite candidate set contains more than four positive ordered intensity pairs. -/
theorem four_intensity_pairs {U V P Q g : R} (hU : 0<U) (hU1 : U<1)
    (hV : 0<V) (hne : U≠V) (hg : 0<g) (hq : 0<Q) (hqp : Q<P) (hp : P<1)
    (F : Finset (R × R))
    (hall : ∀ x ∈ F, 0 < x.1 ∧ 0 < x.2 ∧ candidate U V P Q g x.1 x.2) :
    F.card ≤ 4 := by
  classical
  obtain ⟨Z,hZ,hroots⟩ := four_scale_filter hU hV hne hg hq hqp hp
  let k (x : R × R) := x.1*x.2
  have hinj : Set.InjOn k (↑F : Set (R × R)) := by
    intro u hu v hv he
    obtain ⟨hu0,_,huc⟩ := hall u hu
    obtain ⟨hv0,_,hvc⟩ := hall v hv
    exact Prod.ext (unique_intensity_pair hU hU1 hV hne hu0 hv0 he huc hvc).1
      (unique_intensity_pair hU hU1 hV hne hu0 hv0 he huc hvc).2
  have hsub : F.image k ⊆ Z := by
    intro k' h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    exact hroots (hall u hu).2.2
  exact (Finset.card_image_of_injOn hinj).symm.le.trans ((Finset.card_le_card hsub).trans hZ)

#print axioms four_intensity_pairs
#print axioms candidate_of_original_readouts
#print axioms quartic_ne_zero
#print axioms candidate_root
#print axioms four_scale_filter
#print axioms unique_intensity_pair
end RTDoubleSwap.FixedError
