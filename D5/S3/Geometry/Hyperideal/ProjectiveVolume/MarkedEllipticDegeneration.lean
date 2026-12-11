/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration
   mirror-E: none(waiver:physical-cusp-plane-degeneration)
   anchors: []
   utility: none
   digest: Literal spacelike plane pairs degenerate to the marked null translations, but two opposite-pair elliptic lifts have a strict mixed commutator obstruction. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration

noncomputable section

abbrev Light := ℝ × ℝ × ℝ × ℝ
def u (X : Light) : ℝ := X.1
def v (X : Light) : ℝ := X.2.1
def y (X : Light) : ℝ := X.2.2.1
def z (X : Light) : ℝ := X.2.2.2
def mk (U V Y Z : ℝ) : Light := (U,V,Y,Z)

theorem ext4 {P Q : Light} (hu : u P=u Q) (hv : v P=v Q)
    (hy : y P=y Q) (hz : z P=z Q) : P=Q :=
  Prod.ext hu (Prod.ext hv (Prod.ext hy hz))

def form (X : Light) : ℝ := -u X*v X+(y X)^2+(z X)^2

def plane (s a b : ℝ) (X : Light) : ℝ := -u X+s*v X+a*y X+b*z X

def side (s a b : ℝ) (X : Light) : Light :=
  let t := plane s a b X/(1+2*s)
  mk (u X+2*s*t) (v X-2*t) (y X-a*t) (z X-b*t)

def rot (s a b : ℝ) (X : Light) : Light :=
  side s a b (side s (-a) (-b) X)

def nullShift (a b : ℝ) (X : Light) : Light :=
  mk (u X) (v X+2*a*y X+2*b*z X+(a^2+b^2)*u X)
    (y X+a*u X) (z X+b*u X)

theorem side_fixes_plane (s a b : ℝ) (X : Light) (hp : plane s a b X = 0) :
    side s a b X = X := by
  apply ext4 <;> simp [side,hp,u,v,y,z,mk]

theorem side_preserves_lorentz (s a b : ℝ) (X : Light)
    (h : a^2+b^2=2) (hs : 1+2*s ≠ 0) :
    form (side s a b X) = form X := by
  let q := plane s a b X / (1+2*s)
  have hq : q*(1+2*s) = -u X+s*v X+a*y X+b*z X :=
    (div_mul_cancel₀ _ hs)
  change -(u X+2*s*q)*(v X-2*q)+(y X-a*q)^2+(z X-b*q)^2 = form X
  unfold form
  linear_combination q^2*h+2*q*hq

theorem side_reverses_normal (s a b : ℝ) (X : Light)
    (h : a^2+b^2=2) (hs : 1+2*s ≠ 0) :
    plane s a b (side s a b X) = -plane s a b X := by
  let q := plane s a b X/(1+2*s)
  have hq : q*(1+2*s) = -u X+s*v X+a*y X+b*z X := (div_mul_cancel₀ _ hs)
  change -(u X+2*s*q)+s*(v X-2*q)+a*(y X-a*q)+b*(z X-b*q) =
    -(-u X+s*v X+a*y X+b*z X)
  linear_combination -(q*h)-2*hq

theorem side_involution (s a b : ℝ) (X : Light) (h : a^2+b^2=2)
    (hs : 1+2*s ≠ 0) : side s a b (side s a b X) = X := by
  have E := side_reverses_normal s a b X h hs
  apply ext4
  · change (u X+2*s*(plane s a b X/(1+2*s))) +
      2*s*(plane s a b (side s a b X)/(1+2*s))=u X
    rw [E,neg_div]; ring
  · change (v X-2*(plane s a b X/(1+2*s))) -
      2*(plane s a b (side s a b X)/(1+2*s))=v X
    rw [E,neg_div]; ring
  · change (y X-a*(plane s a b X/(1+2*s))) -
      a*(plane s a b (side s a b X)/(1+2*s))=y X
    rw [E,neg_div]; ring
  · change (z X-b*(plane s a b X/(1+2*s))) -
      b*(plane s a b (side s a b X)/(1+2*s))=z X
    rw [E,neg_div]; ring

theorem rot_preserves_lorentz (s a b : ℝ) (X : Light)
    (h : a^2+b^2=2) (hs : 1+2*s ≠ 0) : form (rot s a b X) = form X := by
  have h' : (-a)^2+(-b)^2=2 := by nlinarith only [h]
  exact (side_preserves_lorentz _ _ _ _ h hs).trans
    (side_preserves_lorentz _ _ _ _ h' hs)

theorem positive_rotation_has_hyperbolic_fixed_point (e a b : ℝ) (he : 0 < e) :
    let X := mk e (1/e) 0 0
    form X = -1 ∧ 0 < u X ∧ 0 < v X ∧ rot (e^2) a b X = X := by
  have he0 := ne_of_gt he
  have ho : e^2*(1/e)=e := by field_simp
  let X := mk e (1/e) 0 0
  have E (p q : ℝ) : plane (e^2) p q X=0 := by
    change -e+e^2*(1/e)+p*0+q*0=0
    rw [ho]
    ring
  change form X = -1 ∧ 0 < u X ∧ 0 < v X ∧ rot (e^2) a b X = X
  constructor
  · simp [form,X,u,v,y,z,mk,he0]
  · refine ⟨he, one_div_pos.mpr he, ?_⟩
    rw [rot, side_fixes_plane _ _ _ _ (E (-a) (-b)), side_fixes_plane _ _ _ _ (E a b)]

theorem rot_zero (a b : ℝ) (X : Light) (h : a^2+b^2=2) :
    rot 0 a b X = nullShift (2*a) (2*b) X := by
  apply ext4 <;> simp only [rot,side,plane,nullShift,u,v,y,z,mk] <;> simp
  · linear_combination (-2*X.1+2*a*X.2.2.1+2*b*X.2.2.2)*h
  · linear_combination (a*(X.1+a*X.2.2.1+b*X.2.2.2))*h
  · linear_combination (b*(X.1+a*X.2.2.1+b*X.2.2.2))*h

def probe : Light := mk 0 0 0 1

/-- A single literal coordinate already measures the exact failure of
the two opposite-pair elliptic lifts to commute. -/
theorem pair_commutator_coordinate (s t : ℝ) (hs : 1+2*s ≠ 0) (ht : 1+2*t ≠ 0) :
    y (rot s 1 1 (rot t 1 (-1) probe)) -
      y (rot t 1 (-1) (rot s 1 1 probe)) =
      16*(s+t)*(2*s-1)*(2*t-1)/((1+2*s)^2*(1+2*t)^2) := by
  simp only [y,z,u,v,side,mk,rot,probe,plane]
  rw [pow_two (1+2*s),pow_two (1+2*t)]
  generalize hD : (1+2*s : ℝ) = D at *
  generalize hE : (1+2*t : ℝ) = E at *
  field_simp [hs,ht]
  rw [← hD,← hE]
  ring

theorem independent_plane_pairs_do_not_commute (s t : ℝ)
    (_hs : 0 ≤ s) (_ht : 0 ≤ t) (hpos : 0<s+t) (hs' : s<1/2) (ht' : t<1/2) :
    rot s 1 1 (rot t 1 (-1) probe) ≠ rot t 1 (-1) (rot s 1 1 probe) := by
  have hs0 : 0<1+2*s := by linarith only [_hs]
  have ht0 : 0<1+2*t := by linarith only [_ht]
  have E := pair_commutator_coordinate s t (ne_of_gt hs0) (ne_of_gt ht0)
  have Y : 0 < 16*(s+t)*(2*s-1)*(2*t-1)/((1+2*s)^2*(1+2*t)^2) := by
    apply div_pos _ (mul_pos (sq_pos_of_pos hs0) (sq_pos_of_pos ht0))
    have hp : 0 < (2*s-1)*(2*t-1) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    simpa only [mul_assoc] using mul_pos (by norm_num : (0:ℝ) < 16) (mul_pos hpos hp)
  intro he
  rw [he,sub_self] at E
  linarith only [Y,E]


theorem side_continuousAt (a b : ℝ) (s : ℝ) (X : Light) (hs : 1+2*s ≠ 0) :
    ContinuousAt (fun p : ℝ × Light => side p.1 a b p.2) (s,X) := by
  unfold side plane mk u v y z
  fun_prop (disch := first | exact hs | norm_num)

theorem rot_continuousAt (a b : ℝ) (s : ℝ) (X : Light) (hs : 1+2*s ≠ 0) :
    ContinuousAt (fun p : ℝ × Light => rot p.1 a b p.2) (s,X) := by
  unfold rot
  have H := side_continuousAt (-a) (-b) s X hs
  have H' := side_continuousAt a b s (side s (-a) (-b) X) hs
  exact H'.comp₂ continuousAt_fst H

theorem rot_iterate_continuousAt (a b : ℝ) (s : ℝ) (X : Light)
    (hs : 1+2*s ≠ 0) (k : ℕ) :
    ContinuousAt (fun p : ℝ × Light => (rot p.1 a b)^[k] p.2) (s,X) := by
  induction k with
  | zero => exact continuousAt_snd
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have H := rot_continuousAt a b s ((rot s a b)^[k] X) hs
    exact H.comp₂ continuousAt_fst ih

theorem nullShift_comp (a b c d : ℝ) (X : Light) :
    nullShift a b (nullShift c d X) = nullShift (a+c) (b+d) X := by
  apply ext4 <;> simp only [nullShift,mk,u,v,y,z] <;> ring

theorem rot_zero_iterate (a b : ℝ) (X : Light) (h : a^2+b^2=2) (k : ℕ) :
    (rot 0 a b)^[k] X = nullShift (2*k*a) (2*k*b) X := by
  induction k with
  | zero => apply ext4 <;> simp [nullShift,mk,u,v,y,z]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,rot_zero _ _ _ h,nullShift_comp]
    push_cast
    congr 1 <;> ring

/-- A fixed finite old word and the polar pair converge jointly, without
a comparison between the two deformation parameters. This concerns
the explicit nearby plane model and is not a prelimit torus representation. -/
theorem fixed_word_has_joint_marked_limit (k : ℕ) (X : Light) :
    Filter.Tendsto
      (fun p : (ℝ × ℝ) × Light => (rot p.1.1 1 1)^[k] (rot p.1.2 1 (-1) p.2))
      (nhds ((0,0),X))
      (nhds (nullShift (2*k+2) (2*k-2) X)) := by
  have HR := rot_continuousAt 1 (-1) 0 X (by norm_num)
  have HR' : ContinuousAt (fun p : (ℝ × ℝ) × Light => rot p.1.2 1 (-1) p.2) ((0,0),X) :=
    ContinuousAt.comp' (f := fun p : (ℝ × ℝ) × Light => (p.1.2,p.2))
      (g := fun p : ℝ × Light => rot p.1 1 (-1) p.2)
      HR (show ContinuousAt (fun p : (ℝ × ℝ) × Light => (p.1.2,p.2)) ((0,0),X)
        from continuousAt_fst.snd.prodMk continuousAt_snd)
  have H := rot_iterate_continuousAt 1 1 0 (rot 0 1 (-1) X) (by norm_num) k
  have F := (H.comp₂ continuousAt_fst.fst HR').tendsto
  change Filter.Tendsto _ _ (nhds ((rot 0 1 1)^[k] (rot 0 1 (-1) X))) at F
  rw [rot_zero_iterate _ _ _ (by norm_num),rot_zero _ _ _ (by norm_num),nullShift_comp] at F
  simp only [mul_one, mul_neg, sub_eq_add_neg] at F ⊢
  exact F

def baseC (s : ℝ) : ℝ := 1-16*s/((1+2*s)*(1+2*s))
def baseQ (s : ℝ) : ℝ := 4*(1-2*s)/((1+2*s)*(1+2*s))

/-- Form in the plane spanned by u-sv and the chosen transverse direction.
The complementary coordinates u+sv and the opposite transverse direction are fixed. -/
def reduced (s b c q : ℝ) (X : Light) : Light :=
  let w := u X-s*v X
  let p := y X+b*z X
  let t := u X+s*v X
  let wp := c*w-2*s*q*p
  let pp := q*w+c*p
  mk ((t+wp)/2) ((t-wp)/(2*s))
    ((y X-b*z X+pp)/2) ((z X-b*y X+b*pp)/2)

theorem old_rot_reduced (s : ℝ) (X : Light) (hs : s ≠ 0) (hq : 1+2*s ≠ 0) :
    rot s 1 1 X = reduced s 1 (baseC s) (baseQ s) X := by
  apply ext4 <;> simp only [rot,side,plane,reduced,baseC,baseQ,u,v,y,z,mk]
  all_goals (generalize hD : (1+2*s : ℝ) = D at *; field_simp [hs,hq]; rw [← hD]; ring)

theorem polar_rot_reduced (s : ℝ) (X : Light) (hs : s ≠ 0) (hq : 1+2*s ≠ 0) :
    rot s 1 (-1) X = reduced s (-1) (baseC s) (baseQ s) X := by
  apply ext4 <;> simp only [rot,side,plane,reduced,baseC,baseQ,u,v,y,z,mk]
  all_goals (generalize hD : (1+2*s : ℝ) = D at *; field_simp [hs,hq]; rw [← hD]; ring)

theorem old_reduced_comp (s c q C Q : ℝ) (X : Light) (hs : s ≠ 0) :
    reduced s 1 c q (reduced s 1 C Q X) =
      reduced s 1 (c*C-2*s*q*Q) (q*C+c*Q) X := by
  apply ext4 <;> simp only [reduced,u,v,y,z,mk]
  all_goals (field_simp [hs]; ring)

def coeff (s : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | k+1 => let p := coeff s k
           (baseC s*p.1-2*s*baseQ s*p.2, baseQ s*p.1+baseC s*p.2)

theorem old_iterate_reduced (s : ℝ) (X : Light) (hs : s ≠ 0) (hq : 1+2*s ≠ 0) (k : ℕ) :
    (rot s 1 1)^[k] X = reduced s 1 (coeff s k).1 (coeff s k).2 X := by
  induction k with
  | zero =>
    apply ext4 <;> simp only [reduced,coeff,Function.iterate_zero,id_eq,mk,u,v,y,z]
    all_goals (field_simp [hs]; ring)
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,old_rot_reduced _ _ hs hq,old_reduced_comp _ _ _ _ _ _ hs]
    rfl

theorem powered_commutator_coordinate (s t : ℝ)
    (hs : s ≠ 0) (ht : t ≠ 0) (hqs : 1+2*s ≠ 0) (hqt : 1+2*t ≠ 0) (k : ℕ) :
    y ((rot s 1 1)^[k] (rot t 1 (-1) probe)) -
      y (rot t 1 (-1) ((rot s 1 1)^[k] probe)) =
      (coeff s k).2*baseQ t*(s+t) := by
  rw [old_iterate_reduced _ _ hs hqs,old_iterate_reduced _ _ hs hqs,
    polar_rot_reduced _ _ ht hqt,polar_rot_reduced _ _ ht hqt]
  simp only [reduced,u,v,y,z,mk,probe]
  field_simp [hs,ht]
  ring

theorem coeff_zero (k : ℕ) : coeff 0 k = (1,4*(k:ℝ)) := by
  induction k with
  | zero => norm_num [coeff]
  | succ k ih =>
    rw [coeff,ih]
    push_cast
    apply Prod.ext
    · norm_num [baseC,baseQ]
    · norm_num [baseC,baseQ]
      ring

theorem coeff_continuousAt_zero (k : ℕ) : ContinuousAt (fun s : ℝ => coeff s k) 0 := by
  induction k with
  | zero => exact continuousAt_const
  | succ k ih =>
    have hC : ContinuousAt baseC 0 := by unfold baseC; fun_prop (disch := norm_num)
    have hQ : ContinuousAt baseQ 0 := by unfold baseQ; fun_prop (disch := norm_num)
    have h : ContinuousAt (fun s : ℝ => (coeff s k).1) 0 := ih.fst
    have h' : ContinuousAt (fun s : ℝ => (coeff s k).2) 0 := ih.snd
    simp only [coeff]
    fun_prop

/-- Every nonempty fixed old word still fails to commute with the polar
lift on a punctured positive rectangle, however different the rates. -/
theorem nonempty_old_word_cannot_be_commuting_torus_lift (k : ℕ) (hk : 0<k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 < s → s < δ → 0 < t → t < δ →
      (rot s 1 1)^[k] (rot t 1 (-1) probe) ≠
        rot t 1 (-1) ((rot s 1 1)^[k] probe) := by
  have hpos : 0 < (coeff 0 k).2 := by rw [coeff_zero]; exact mul_pos (by norm_num) (by exact_mod_cast hk)
  have H : ContinuousAt (fun s : ℝ => (coeff s k).2) 0 := (coeff_continuousAt_zero k).snd
  have he : ∀ᶠ s in nhds (0:ℝ), 0 < (coeff s k).2 := H.eventually (lt_mem_nhds hpos)
  rcases Metric.mem_nhds_iff.mp he with ⟨d, hd, hball⟩
  refine ⟨min d (1/2), lt_min hd (by norm_num), ?_⟩
  intro s t hs hs' ht ht' E
  have hsd : s < d := lt_of_lt_of_le hs' (min_le_left _ _)
  have hCt : 0 < (coeff s k).2 := hball (by rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs])
  have ht₁ : t < 1/2 := lt_of_lt_of_le ht' (min_le_right _ _)
  have hqs : 0 < 1+2*s := by linarith only [hs]
  have hqt : 0 < 1+2*t := by linarith only [ht]
  have hQ : 0 < baseQ t := by
    unfold baseQ
    exact div_pos (mul_pos (by norm_num) (by linarith only [ht₁])) (mul_pos hqt hqt)
  have S := powered_commutator_coordinate s t (ne_of_gt hs) (ne_of_gt ht) (ne_of_gt hqs) (ne_of_gt hqt) k
  rw [E,sub_self] at S
  exact (ne_of_gt (mul_pos (mul_pos hCt hQ) (add_pos hs ht))) S.symm


def boostCore (s a b : ℝ) (X : Light) : Light :=
  let t := u X+s*v X
  let q := y X-z X
  let dv := a*t+b*q
  let dy := (b*t+2*s*a*q)/2
  mk (u X+s*dv) (v X+dv) (y X+dy) (z X-dy)

def longitudinal (s L : ℝ) (X : Light) : Light :=
  boostCore s (2*L^2/(1-2*s*L^2)) (2*L/(1-2*s*L^2)) X

theorem boostCore_preserves_lorentz (s a b : ℝ) (X : Light)
    (h : 2*a+2*s*a^2-b^2=0) : form (boostCore s a b X)=form X := by
  simp only [form,boostCore,mk,u,v,y,z]
  linear_combination (-(X.1+s*X.2.1)^2/2+s*(X.2.2.1-X.2.2.2)^2)*h

theorem longitudinal_preserves_lorentz (s L : ℝ) (X : Light)
    (h : 1-2*s*L^2 ≠ 0) : form (longitudinal s L X)=form X := by
  apply boostCore_preserves_lorentz
  generalize hd : (1-2*s*L^2 : ℝ) = d at *
  field_simp [h]
  rw [← hd]
  ring

theorem boostCore_commutes_reduced_old (s a b c q : ℝ) (X : Light) (hs : s≠0) :
    boostCore s a b (reduced s 1 c q X) = reduced s 1 c q (boostCore s a b X) := by
  apply ext4 <;> simp only [boostCore,reduced,mk,u,v,y,z] <;> field_simp [hs] <;> ring

/-- Unlike the second elliptic pair, the longitudinal Lorentz boost
commutes with every winding of the actual old-pair model. -/
theorem longitudinal_commutes_with_old_word (s L : ℝ) (X : Light)
    (h : 0<s) (k : ℕ) :
    longitudinal s L ((rot s 1 1)^[k] X) =
      (rot s 1 1)^[k] (longitudinal s L X) := by
  have hs : s ≠ 0 := ne_of_gt h
  have hq : 1+2*s ≠ 0 := ne_of_gt (by linarith only [h])
  rw [old_iterate_reduced _ _ hs hq,old_iterate_reduced _ _ hs hq]
  exact boostCore_commutes_reduced_old _ _ _ _ _ _ hs


theorem boostCore_has_no_future_timelike_fixed_point (s a b : ℝ) (X : Light)
    (h : 2*a+2*s*a^2-b^2=0) (ha : a≠0) (hT : 0<u X+s*v X) :
    boostCore s a b X ≠ X := by
  intro he
  have Hv := congrArg v he
  have Hy := congrArg y he
  change v X+(a*(u X+s*v X)+b*(y X-z X))=v X at Hv
  change y X+(b*(u X+s*v X)+2*s*a*(y X-z X))/2=y X at Hy
  have E : 2*a*(u X+s*v X)=0 := by
    linear_combination 2*b*Hy - 2*s*a*Hv + (u X+s*v X)*h
  exact (mul_ne_zero (mul_ne_zero (by norm_num) ha) (ne_of_gt hT)) E

theorem longitudinal_has_no_future_timelike_fixed_point (s L : ℝ) (X : Light)
    (h : 1-2*s*L^2 ≠ 0) (hL : L≠0) (hT : 0<u X+s*v X) :
    longitudinal s L X ≠ X := by
  unfold longitudinal
  apply boostCore_has_no_future_timelike_fixed_point _ _ _ _ _ _ hT
  · generalize hd : (1-2*s*L^2 : ℝ)=d at *
    field_simp [h]
    rw [← hd]
    ring
  · exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hL)) h

theorem longitudinal_zero (L : ℝ) (X : Light) :
    longitudinal 0 L X = nullShift L (-L) X := by
  apply ext4 <;> simp [longitudinal,boostCore,nullShift,mk,u,v,y,z] <;> ring

theorem longitudinal_continuousAt (s L : ℝ) (X : Light) (h : 1-2*s*L^2 ≠ 0) :
    ContinuousAt (fun p : (ℝ × ℝ) × Light => longitudinal p.1.1 p.1.2 p.2) ((s,L),X) := by
  unfold longitudinal boostCore mk u v y z
  fun_prop (disch := first | exact h | norm_num)

/-- The commuting nearby marked word has the same cusp limit as the
noncommuting naive lift. The Cayley parameter is allowed to vary
independently toward the prescribed polar marking. -/
theorem commuting_word_has_joint_marked_limit (k : ℕ) (X : Light) :
    Filter.Tendsto
      (fun p : (ℝ × ℝ) × Light => longitudinal p.1.1 p.1.2 ((rot p.1.1 1 1)^[k] p.2))
      (nhds ((0,2),X))
      (nhds (nullShift (2*k+2) (2*k-2) X)) := by
  have Hold := rot_iterate_continuousAt 1 1 0 X (by norm_num) k
  have Hold' : ContinuousAt (fun p : (ℝ × ℝ) × Light => (rot p.1.1 1 1)^[k] p.2) ((0,2),X) :=
    ContinuousAt.comp' (f := fun p : (ℝ × ℝ) × Light => (p.1.1,p.2))
      (g := fun p : ℝ × Light => (rot p.1 1 1)^[k] p.2)
      Hold (show ContinuousAt (fun p : (ℝ × ℝ) × Light => (p.1.1,p.2)) ((0,2),X)
        from continuousAt_fst.fst.prodMk continuousAt_snd)
  have Hb := longitudinal_continuousAt 0 2 ((rot 0 1 1)^[k] X) (by norm_num)
  have H : ContinuousAt
      (fun p : (ℝ × ℝ) × Light => longitudinal p.1.1 p.1.2 ((rot p.1.1 1 1)^[k] p.2))
      ((0,2),X) :=
    ContinuousAt.comp' (f := fun p : (ℝ × ℝ) × Light => (p.1,(rot p.1.1 1 1)^[k] p.2))
      (g := fun p : (ℝ × ℝ) × Light => longitudinal p.1.1 p.1.2 p.2)
      Hb (show ContinuousAt (fun p : (ℝ × ℝ) × Light => (p.1,(rot p.1.1 1 1)^[k] p.2)) ((0,2),X)
        from continuousAt_fst.prodMk Hold')
  have F := H.tendsto
  change Filter.Tendsto _ _ (nhds (longitudinal 0 2 ((rot 0 1 1)^[k] X))) at F
  rw [longitudinal_zero,rot_zero_iterate _ _ _ (by norm_num),nullShift_comp] at F
  simp only [mul_one] at F
  rw [show 2+2*(k:ℝ)=2*(k:ℝ)+2 by ring,
      show -2+2*(k:ℝ)=2*(k:ℝ)-2 by ring] at F
  exact F


/-- Remove the common transverse normalization from the two blocks before
taking the ratio. This is the exact scalar speed ratio for the local
model: the twist/rapidity coordinates still require the usual sine
and hyperbolic-sine local parametrizations. -/
theorem normalized_peripheral_speed_ratio (k : ℕ) (hk : 0<k) :
    Filter.Tendsto (fun s : ℝ => (4/(1-8*s))/(coeff s k).2)
      (nhds 0) (nhds (1/(k:ℝ))) := by
  have hq : (coeff 0 k).2 ≠ 0 := by
    rw [coeff_zero]
    exact ne_of_gt (mul_pos (by norm_num) (by exact_mod_cast hk))
  have hb : ContinuousAt (fun s : ℝ => 4/(1-8*s)) 0 := by
    fun_prop (disch := norm_num)
  have H := (hb.div (coeff_continuousAt_zero k).snd hq).tendsto
  change Filter.Tendsto _ _ (nhds ((4/(1-8*0))/(coeff 0 k).2)) at H
  rw [coeff_zero] at H
  have h : ((4:ℝ)/(1-8*0))/(1,4*(k:ℝ)).2 = 1/(k:ℝ) := by
    have hn : (k:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hk)
    norm_num
    field_simp [hn]
  rw [h] at H
  exact H

end

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
