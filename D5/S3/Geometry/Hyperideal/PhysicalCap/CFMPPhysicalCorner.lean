/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCorner
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCorner
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: True face-row hyperideal cosine bounds from separate Gram concavity. -/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

namespace CFMPPhysicalCorner

def linkQ (x a b : ℝ) : ℝ := x^2 + a^2 + b^2 + 2*x*a*b - 1
def linP (x o a b d e : ℝ) : ℝ := a*d+b*e+x*(a*e+b*d)-(x^2-1)*o
def gap (c x o a b d e : ℝ) : ℝ :=
  c^2 * (linkQ x a b * linkQ x d e) - (linP x o a b d e)^2

theorem linkQ_pos (x a b : ℝ) (hx : 1 ≤ x) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < linkQ x a b := by
  have hx0 : 0 ≤ x := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have h1 : 0 ≤ 2*x*a*b := by positivity
  have h2 : 1 ≤ x^2 := by nlinarith [sq_nonneg (x-1)]
  have h3 : 1 ≤ a^2 := by nlinarith [sq_nonneg (a-1)]
  unfold linkQ
  nlinarith [sq_nonneg b]

theorem physical_gap_concave (c x o b d e l u t : ℝ)
    (hc : c^2 ≤ 1) (hx : 1 ≤ x) (he : 1 ≤ e) (hd : 1 ≤ d)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1-t)*gap c x o l b d e + t*gap c x o u b d e ≤
    gap c x o ((1-t)*l+t*u) b d e := by
  have hdq : 0 ≤ linkQ x d e := (linkQ_pos x d e hx hd he).le
  have hx2 : 0 ≤ x^2-1 := by nlinarith [sq_nonneg (x-1)]
  have he2 : 0 ≤ e^2-1 := by nlinarith [sq_nonneg (e-1)]
  have hId : (d+x*e)^2 - linkQ x d e = (x^2-1)*(e^2-1) := by unfold linkQ; ring
  have hcoef : 0 ≤ (d+x*e)^2 - c^2*linkQ x d e := by
    nlinarith only [hId, mul_nonneg hx2 he2, mul_nonneg (sub_nonneg.mpr hc) hdq]
  have hEq : gap c x o ((1-t)*l+t*u) b d e -
      ((1-t)*gap c x o l b d e + t*gap c x o u b d e) =
      ((d+x*e)^2 - c^2*linkQ x d e) * t * (1-t) * (u-l)^2 := by
    unfold gap linP linkQ
    ring
  have hprod : 0 ≤ ((d+x*e)^2 - c^2*linkQ x d e) * t * (1-t) * (u-l)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hcoef ht) (sub_nonneg.mpr ht1)) (sq_nonneg _)
  linarith only [hEq,hprod]

theorem signed_corner_gap (c x o a b d e : ℝ)
    (hc : 0 ≤ c) (hx : 1 ≤ x) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) :
    linP x o a b d e / Real.sqrt (linkQ x a b * linkQ x d e) ≤ c ↔
      linP x o a b d e ≤ 0 ∨ 0 ≤ gap c x o a b d e := by
  have hq := mul_pos (linkQ_pos x a b hx ha hb) (linkQ_pos x d e hx hd he)
  have hD := Real.sqrt_pos.mpr hq
  have hDs := Real.sq_sqrt hq.le
  rw [div_le_iff₀ hD]
  have hcD : 0 ≤ c * Real.sqrt (linkQ x a b * linkQ x d e) := mul_nonneg hc hD.le
  by_cases hP : linP x o a b d e ≤ 0
  · exact iff_of_true (hP.trans hcD) (Or.inl hP)
  · have hP' := le_of_lt (lt_of_not_ge hP)
    rw [or_iff_right hP]
    have hE : (c * Real.sqrt (linkQ x a b * linkQ x d e))^2 =
        c^2 * (linkQ x a b * linkQ x d e) := by rw [mul_pow,hDs]
    unfold gap
    constructor
    · intro hh
      nlinarith only [hE, mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hP' hcD)]
    · intro hh
      by_contra hn
      have hpos := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) (add_pos_of_pos_of_nonneg (lt_of_not_ge hP) hcD)
      nlinarith only [hE,hh,hpos]
#print axioms physical_gap_concave
#print axioms signed_corner_gap

def pass (c x o a b d e : ℝ) : Prop :=
  linP x o a b d e ≤ 0 ∨ 0 ≤ gap c x o a b d e

theorem coordinate_certificate (c x o l z u b d e : ℝ)
    (hc : c^2 ≤ 1) (hx : 1 ≤ x) (he : 1 ≤ e) (hd : 1 ≤ d) (hb : 1 ≤ b)
    (hl : 1 ≤ l) (hlz : l ≤ z) (hzu : z ≤ u)
    (pL : pass c x o l b d e) (pU : pass c x o u b d e) :
    pass c x o z b d e := by
  let s := d + x*e
  let q := b*e + x*b*d - (x^2-1)*o
  have hlin (a : ℝ) : linP x o a b d e = s*a+q := by
    unfold linP s q
    ring
  have hx0 : 0 ≤ x := by linarith
  have he0 : 0 ≤ e := by linarith
  have hs : 0 < s := by dsimp [s]; linarith [mul_nonneg hx0 he0]
  unfold pass at *
  by_cases hP : linP x o z b d e ≤ 0
  · exact Or.inl hP
  · right
    have hPz := lt_of_not_ge hP
    have hPu : 0 < linP x o u b d e := by
      rw [hlin] at hPz ⊢
      linarith [mul_le_mul_of_nonneg_left hzu hs.le]
    have hU := pU.resolve_left (not_le_of_gt hPu)
    let r := -q / s
    have hr : s*r+q = 0 := by
      dsimp [r]
      rw [mul_div_cancel₀]
      · ring
      · exact hs.ne'
    have hzr : r < z := by
      by_contra hn
      have hzr' := le_of_not_gt hn
      have hsz := mul_le_mul_of_nonneg_left hzr' hs.le
      rw [hlin] at hPz
      linarith
    let k := max l r
    have hkz : k ≤ z := max_le hlz hzr.le
    have hk1 : 1 ≤ k := hl.trans (le_max_left _ _)
    have hK : 0 ≤ gap c x o k b d e := by
      rcases le_total l r with ht|ht
      · have hkr : k = r := max_eq_right ht
        unfold gap
        rw [hlin,hkr,hr]
        have hqA := (linkQ_pos x r b hx (hkr ▸ hk1) hb).le
        have hqB := (linkQ_pos x d e hx hd he).le
        nlinarith only [mul_nonneg (sq_nonneg c) (mul_nonneg hqA hqB)]
      · have hkL : k = l := max_eq_left ht
        rw [hkL]
        rcases pL with hneg|hgap
        · rw [hlin] at hneg
          have hh := mul_le_mul_of_nonneg_left ht hs.le
          have hZ : linP x o l b d e = 0 := by rw [hlin]; linarith
          unfold gap
          rw [hZ]
          have hqA := (linkQ_pos x l b hx hl hb).le
          have hqB := (linkQ_pos x d e hx hd he).le
          nlinarith only [mul_nonneg (sq_nonneg c) (mul_nonneg hqA hqB)]
        · exact hgap
    by_cases hku : k = u
    · have hz : z = u := le_antisymm hzu (hku ▸ hkz)
      exact hz.symm ▸ hU
    have hden : 0 < u-k := sub_pos.mpr (lt_of_le_of_ne (hkz.trans hzu) hku)
    let t := (z-k)/(u-k)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hkz) hden.le
    have ht1 : t ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
    have heq0 := (div_mul_cancel₀ (z-k) hden.ne')
    have heq : (1-t)*k+t*u = z := by change t*(u-k) = z-k at heq0; linarith
    have hcert := physical_gap_concave c x o b d e k u t hc hx he hd ht0 ht1
    rw [heq] at hcert
    exact (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hK) (mul_nonneg ht0 hU)).trans hcert

#print axioms coordinate_certificate

/-- Expanded negative length-Gram determinant, entering sides as the two actual face pairs. -/
def gramMinus (x o a b d e : ℝ) : ℝ :=
  x^2+o^2+a^2+b^2+d^2+e^2-1 - (x*o)^2 - (a*e)^2 - (b*d)^2 +
  2*(x*a*b + x*d*e + o*a*d + o*b*e + x*b*o*d + x*e*o*a + a*b*d*e)

theorem cosine_gap_eq_scaled_gram (x o a b d e : ℝ) :
    gap 1 x o a b d e = (x^2-1)*gramMinus x o a b d e := by
  unfold gap linP linkQ gramMinus
  ring

theorem gram_own_concave (o a b d e l u t : ℝ)
    (ho : 1 ≤ o) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1-t)*gramMinus l o a b d e+t*gramMinus u o a b d e ≤
      gramMinus ((1-t)*l+t*u) o a b d e := by
  have hO : 0 ≤ o^2-1 := by nlinarith [sq_nonneg (o-1)]
  have hEq : gramMinus ((1-t)*l+t*u) o a b d e -
      ((1-t)*gramMinus l o a b d e+t*gramMinus u o a b d e) =
      (o^2-1)*t*(1-t)*(u-l)^2 := by unfold gramMinus; ring
  have hp := mul_nonneg (mul_nonneg (mul_nonneg hO ht) (sub_nonneg.mpr ht1)) (sq_nonneg (u-l))
  linarith only [hEq,hp]

theorem gram_swap_property (x o a b d e : ℝ) :
    gramMinus x o a b d e = gramMinus o x a d b e ∧
    gramMinus x o a b d e = gramMinus a e x b d o ∧
    gramMinus x o a b d e = gramMinus b d x a e o ∧
    gramMinus x o a b d e = gramMinus d b x e a o ∧
    gramMinus x o a b d e = gramMinus e a x d b o := by
  unfold gramMinus
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

#print axioms cosine_gap_eq_scaled_gram
#print axioms gram_own_concave
#print axioms gram_swap_property
end CFMPPhysicalCorner

namespace CFMPPhysicalCorner
def edgeEnd (u : ℝ) (k : Bool) : ℝ := if k then u else 1
private theorem edgeEnd_ge {u : ℝ} (h : 1 ≤ u) (k : Bool) : 1 ≤ edgeEnd u k := by
  cases k <;> simp [edgeEnd, h]

private theorem pass_swap (c x o a b d e : ℝ) :
    (pass c x o a b d e ↔ pass c x o b a e d) ∧
    (pass c x o a b d e ↔ pass c x o d e a b) ∧
    (pass c x o a b d e ↔ pass c x o e d b a) := by
  unfold pass gap linP linkQ
  ring_nf
  simp

/-- For a nonnegative cosine bound, sixteen true face-role corners imply the
bound throughout the shared four-coordinate box and at every opposite raw
coordinate greater than one. This is transfer of actual angles, not a
test of a corner proxy substituted for the physical cosine. -/
theorem physical_corner_box_bound (c x o a b d e A B D E : ℝ)
    (hc : 0 ≤ c) (hc' : c^2 ≤ 1) (hx : 1 ≤ x) (ho : 1 ≤ o)
    (ha : 1 ≤ a ∧ a ≤ A) (hb : 1 ≤ b ∧ b ≤ B)
    (hd : 1 ≤ d ∧ d ≤ D) (he : 1 ≤ e ∧ e ≤ E)
    (corners : ∀ i j k l : Bool, pass c x 1 (edgeEnd A i) (edgeEnd B j) (edgeEnd D k) (edgeEnd E l)) :
    linP x o a b d e / Real.sqrt (linkQ x a b * linkQ x d e) ≤ c := by
  have hA := ha.1.trans ha.2
  have hB := hb.1.trans hb.2
  have hD := hd.1.trans hd.2
  have hE := he.1.trans he.2
  have PA (j k l : Bool) : pass c x 1 a (edgeEnd B j) (edgeEnd D k) (edgeEnd E l) :=
    coordinate_certificate c x 1 1 a A _ _ _ hc' hx (edgeEnd_ge hE _) (edgeEnd_ge hD _)
      (edgeEnd_ge hB _) le_rfl ha.1 ha.2 (corners false j k l) (corners true j k l)
  have PB (k l : Bool) : pass c x 1 a b (edgeEnd D k) (edgeEnd E l) := by
    rw [(pass_swap _ _ _ _ _ _ _).1]
    exact coordinate_certificate c x 1 1 b B _ _ _ hc' hx (edgeEnd_ge hD _) (edgeEnd_ge hE _)
      ha.1 le_rfl hb.1 hb.2 ((pass_swap _ _ _ _ _ _ _).1.mp (PA false k l))
      ((pass_swap _ _ _ _ _ _ _).1.mp (PA true k l))
  have PD (l : Bool) : pass c x 1 a b d (edgeEnd E l) := by
    rw [(pass_swap _ _ _ _ _ _ _).2.1]
    exact coordinate_certificate c x 1 1 d D _ _ _ hc' hx hb.1 ha.1
      (edgeEnd_ge hE _) le_rfl hd.1 hd.2 ((pass_swap _ _ _ _ _ _ _).2.1.mp (PB false l))
      ((pass_swap _ _ _ _ _ _ _).2.1.mp (PB true l))
  have PE : pass c x 1 a b d e := by
    rw [(pass_swap _ _ _ _ _ _ _).2.2]
    exact coordinate_certificate c x 1 1 e E _ _ _ hc' hx ha.1 hb.1
      hd.1 le_rfl he.1 he.2 ((pass_swap _ _ _ _ _ _ _).2.2.mp (PD false))
      ((pass_swap _ _ _ _ _ _ _).2.2.mp (PD true))
  have hp := (signed_corner_gap c x 1 a b d e hc hx ha.1 hb.1 hd.1 he.1).mpr PE
  have hn : linP x o a b d e ≤ linP x 1 a b d e := by
    have hcoef : 0 ≤ x^2 - 1 := by nlinarith only [hx, sq_nonneg (x-1)]
    unfold linP
    nlinarith only [mul_nonneg (sub_nonneg.mpr ho) hcoef]
  exact (div_le_div_of_nonneg_right hn (Real.sqrt_nonneg _)).trans hp

#print axioms physical_corner_box_bound
end CFMPPhysicalCorner
