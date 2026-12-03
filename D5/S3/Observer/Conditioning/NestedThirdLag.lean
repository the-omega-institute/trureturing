/- GID: D5/S3/Observer/Conditioning/NestedThirdLag
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/NestedThirdLag
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strictly nested calibrations separate the third lag at every common second lag. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Comparing the third moments of nested two-node calibrations -/

noncomputable section
namespace D5.S3.Observer.Conditioning.NestedThirdLag

/-- The larger node has mass `a`; `m` is the total mass. -/
structure Calibration where
  a : ℝ
  m : ℝ

/-- Nodes are recorded in decreasing order. -/
abbrev Nodes := ℝ × ℝ

def moment (c : Calibration) (p : Nodes) (k : ℕ) : ℝ :=
  c.a * p.1 ^ k + (c.m - c.a) * p.2 ^ k

def fit (c : Calibration) (J : ℝ) : Nodes :=
  let z := Real.sqrt ((c.m * J - 1) / (c.a * (c.m - c.a)))
  ((1 + (c.m - c.a) * z) / c.m, (1 - c.a * z) / c.m)

def realizes (c : Calibration) (J : ℝ) (p : Nodes) : Prop :=
  0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ moment c p 1 = 1 ∧ moment c p 2 = J

private theorem fit_realizes (c : Calibration) (J : ℝ) (ha : 0 < c.a)
    (ham : c.a < c.m) (hl : 1 / c.m ≤ J) (hh : J ≤ 1 / c.a) :
    realizes c J (fit c J) := by
  have hm := ha.trans ham
  have hb := sub_pos.mpr ham
  have hd := mul_pos ha hb
  have hlow := (div_le_iff₀ hm).1 hl
  have hhigh := (le_div_iff₀ ha).1 hh
  let z := Real.sqrt ((c.m * J - 1) / (c.a * (c.m - c.a)))
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have z2 : z ^ 2 * (c.a * (c.m - c.a)) = c.m * J - 1 :=
    (eq_div_iff hd.ne').1 (Real.sq_sqrt (div_nonneg (by linarith) hd.le))
  have bound : c.a * z ≤ 1 := by
    by_contra! bad
    have hsq : 1 < (c.a * z)^2 := by nlinarith [sq_nonneg (c.a*z-1)]
    have infeas := mul_lt_mul_of_pos_right hsq hb
    have cap := mul_le_mul_of_nonneg_left hhigh hm.le
    nlinarith only [infeas,cap,congrArg (c.a * ·) z2]
  change 0 ≤ (1-c.a*z)/c.m ∧ (1-c.a*z)/c.m ≤ (1+(c.m-c.a)*z)/c.m ∧
    c.a*((1+(c.m-c.a)*z)/c.m)^1 + (c.m-c.a)*((1-c.a*z)/c.m)^1 = 1 ∧
    c.a*((1+(c.m-c.a)*z)/c.m)^2 + (c.m-c.a)*((1-c.a*z)/c.m)^2 = J
  refine ⟨div_nonneg (by linarith) hm.le, (div_le_div_iff_of_pos_right hm).2 ?_, ?_, ?_⟩
  · linarith [mul_nonneg hm.le hz]
  · field_simp
    ring
  · field_simp
    linear_combination (norm := ring_nf) c.m * z2

private theorem compare_nodes {c d : Calibration} {J : ℝ} {p q : Nodes}
    (hc : 0 < c.a) (ha : c.a < d.a) (hd : d.a < d.m) (hm : d.m < c.m)
    (hp : realizes c J p) (hq : realizes d J q) :
    moment d q 3 < moment c p 3 := by
  obtain ⟨s,ps,p1,p2⟩ := hp
  obtain ⟨t,qt,q1,q2⟩ := hq
  simp only [moment,pow_one] at p1 q1
  simp only [moment] at p2 q2 ⊢
  have hb := sub_pos.mpr hd
  have dc := (hc.trans ha).trans hd
  have cm := dc.trans hm
  have low : p.2 ≤ 1/c.m := (le_div_iff₀ cm).2 (by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr ps)])
  have high : 1/d.m ≤ q.1 := (div_le_iff₀ dc).2
    (by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr qt)])
  have gap := low.trans_lt ((one_div_lt_one_div_of_lt dc hm).trans_le high)
  have centered : c.a*(p.1-p.2)^2 = d.a*(q.1-p.2)^2 +
      (d.m-d.a)*(q.2-p.2)^2 + (c.m-d.m)*p.2^2 := by
    linear_combination p2 - q2 - 2*p.2*(p1-q1)
  have upper : q.1 < p.1 := by
    by_contra! bad
    have squares : (p.1-p.2)^2 ≤ (q.1-p.2)^2 := by
      exact pow_le_pow_left₀ (sub_nonneg.mpr ps) (by linarith) 2
    have strict := mul_lt_mul_of_pos_right ha (sq_pos_of_pos (sub_pos.mpr gap))
    linarith only [centered,mul_le_mul_of_nonneg_left squares hc.le,strict,
      mul_nonneg hb.le (sq_nonneg (q.2-p.2)),mul_nonneg (sub_nonneg.mpr hm.le) (sq_nonneg p.2)]
  have cubic : c.a*p.1^3 + (c.m-c.a)*p.2^3 - (d.a*q.1^3+(d.m-d.a)*q.2^3) =
      c.a*(p.1-p.2)^2*(p.1-q.1) + (d.m-d.a)*(q.2-p.2)^2*(q.1-q.2) +
      (c.m-d.m)*p.2^2*q.1 := by
    linear_combination (q.1+2*p.2)*(p2-q2) - (p.2^2+2*p.2*q.1)*(p1-q1)
  have positive := mul_pos (mul_pos hc (sq_pos_of_pos (sub_pos.mpr (gap.trans upper))))
    (sub_pos.mpr upper)
  have remainder := mul_nonneg (mul_nonneg hb.le (sq_nonneg (q.2-p.2))) (sub_nonneg.mpr qt)
  have mass := mul_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) (sq_nonneg p.2)) (t.trans qt)
  linarith only [cubic,positive,remainder,mass]

structure Comparison where
  outer : Calibration
  inner : Calibration
  second : ℝ

def thirdLag (x : Comparison) : ℝ := moment x.outer (fit x.outer x.second) 3

def Separation (x : Comparison) (reading : ℝ) : Prop :=
  0 < x.outer.a → x.outer.a < x.inner.a → x.inner.a < x.inner.m → x.inner.m < x.outer.m →
  1/x.inner.m ≤ x.second → x.second ≤ 1/x.inner.a →
  realizes x.outer x.second (fit x.outer x.second) ∧
  realizes x.inner x.second (fit x.inner x.second) ∧
  moment x.inner (fit x.inner x.second) 3 < reading ∧
  ∀ p q, realizes x.outer x.second p → realizes x.inner x.second q →
    moment x.inner q 3 < moment x.outer p 3

/-- On the whole common closed interval, both fits exist and every admissible outer third lag
strictly exceeds its inner counterpart, including coincident and zero inner nodes. -/
theorem nested_third_lag (x : Comparison) : Separation x (thirdLag x) := by
  intro hc ha hd hm lo hi
  have inner := fit_realizes x.inner x.second (hc.trans ha) hd lo hi
  have outer := fit_realizes x.outer x.second hc ((ha.trans hd).trans hm)
    ((one_div_lt_one_div_of_lt ((hc.trans ha).trans hd) hm).le.trans lo)
    (hi.trans (one_div_lt_one_div_of_lt hc ha).le)
  exact ⟨outer,inner,compare_nodes hc ha hd hm outer inner,
    fun _ _ hp hq => compare_nodes hc ha hd hm hp hq⟩

end D5.S3.Observer.Conditioning.NestedThirdLag
