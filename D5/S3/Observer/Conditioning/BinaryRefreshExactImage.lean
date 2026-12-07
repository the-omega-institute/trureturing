/- GID: D5/S3/Observer/Conditioning/BinaryRefreshExactImage
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/BinaryRefreshExactImage
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The inherited first two moments give an exact attainable interval for the post-click mean, uniquely parametrized by deterministic inheritance on its increasing branch. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.BinaryRefreshExactImage

/-- Weighted mean after a successful observed bit. The fresh part has probability
mass a and probability-weighted first moment b. The inherited part has weight r. -/
def posterior (a b r z w : ℝ) := (b+r*w)/(a+r*z)

/-- The deterministic inherited probability at the minimizing endpoint. -/
def vertex (a b r : ℝ) := (Real.sqrt (a^2+r*b)-a)/r

def domain (z w : ℝ) := 0 ≤ z ∧ z ≤ 1 ∧ z^2 ≤ w ∧ w ≤ z

private lemma vertex_data (a b r : ℝ) (ha : 0<a) (hb : 0≤b) (hu : b≤a) (hr : 0<r) :
    let c := vertex a b r
    b=2*a*c+r*c^2 ∧ 0≤c ∧ c≤1 := by
  let s := Real.sqrt (a^2+r*b)
  have ss : s^2=a^2+r*b := Real.sq_sqrt (by positivity)
  have sn : 0≤s := Real.sqrt_nonneg _
  have sa : a≤s := by nlinarith [mul_nonneg hr.le hb]
  have rc : r*vertex a b r=s-a := by unfold vertex; field_simp; ring
  have cn : 0≤vertex a b r := by exact div_nonneg (sub_nonneg.mpr sa) hr.le
  have eq : b=2*a*vertex a b r+r*(vertex a b r)^2 := by
    apply mul_left_cancel₀ hr.ne'
    have square := congrArg (fun v : ℝ => v^2) rc
    nlinarith [congrArg (fun v : ℝ => 2*a*v) rc]
  refine ⟨eq,cn,?_⟩
  by_contra! h
  nlinarith [mul_nonneg hr.le (sq_nonneg (vertex a b r)),mul_pos ha (sub_pos.mpr h)]

private theorem deterministic_strict (a b r : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hu : b ≤ a)
    (hr : 0 < r) : StrictMonoOn (fun z => posterior a b r z (z^2))
      (Set.Icc (vertex a b r) 1) := by
  let c := vertex a b r
  obtain ⟨hrel, hc, _⟩ := vertex_data a b r ha hb hu hr
  change b = 2*a*c+r*c^2 at hrel
  change 0 ≤ c at hc
  intro z hz t ht hzt
  have hcz : c ≤ z := hz.1
  have hct : c < t := hcz.trans_lt hzt
  have hz0 := hc.trans hcz
  have ht0 := hz0.trans hzt.le
  have hsq : c^2 ≤ t*z := by
    rw [pow_two, mul_comm t z]
    exact (mul_le_mul_of_nonneg_right hcz hc).trans
      (mul_le_mul_of_nonneg_left hct.le hz0)
  have hsum : 0 < (t-c)+(z-c) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hct) (sub_nonneg.mpr hcz)
  have hinner : 0 < a*((t-c)+(z-c))+r*(t*z-c^2) :=
    add_pos_of_pos_of_nonneg (mul_pos ha hsum)
      (mul_nonneg hr.le (sub_nonneg.mpr hsq))
  have hn := mul_pos (mul_pos hr (sub_pos.mpr hzt)) hinner
  have hd : (b+r*t^2)*(a+r*z)-(b+r*z^2)*(a+r*t) =
      r*(t-z)*(a*((t-c)+(z-c))+r*(t*z-c^2)) := by
    rw [hrel]
    ring
  change (b+r*z^2)/(a+r*z) < (b+r*t^2)/(a+r*t)
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  linarith only [hd, hn]

/-- The exact image of all feasible inherited moment pairs equals the image of
deterministic inheritance, with a unique parameter between the minimizing probability and one. -/
theorem attainable_interval (a b r y : ℝ) (ha : 0<a) (hb : 0≤b) (hu : b≤a) (hr : 0<r) :
    ((∃ z w, domain z w ∧ posterior a b r z w=y) ↔
      2*vertex a b r ≤ y ∧ y ≤ (b+r)/(a+r)) ∧
    ((2*vertex a b r ≤ y ∧ y ≤ (b+r)/(a+r)) ↔
      ∃! z, z ∈ Set.Icc (vertex a b r) 1 ∧ posterior a b r z (z^2)=y) := by
  let c := vertex a b r
  obtain ⟨eq,cn,cu⟩ := vertex_data a b r ha hb hu hr
  change b=2*a*c+r*c^2 at eq
  change 0≤c at cn
  change c≤1 at cu
  have pos (z : ℝ) (hz : 0≤z) : 0<a+r*z := by positivity
  have necessity (z w : ℝ) (h : domain z w) :
      2*c ≤ posterior a b r z w ∧ posterior a b r z w ≤ (b+r)/(a+r) := by
    obtain ⟨hz,h1,hw,hz1⟩ := h
    unfold posterior
    constructor
    · apply (le_div_iff₀ (pos z hz)).2
      nlinarith [mul_nonneg hr.le (sq_nonneg (z-c)),mul_le_mul_of_nonneg_left hw hr.le]
    · calc (b+r*w)/(a+r*z) ≤ (b+r*z)/(a+r*z) := by gcongr
           _ ≤ _ := by
             apply (div_le_div_iff₀ (pos z hz) (by positivity)).2
             nlinarith [mul_nonneg hr.le (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h1))]
  let f := fun z : ℝ => posterior a b r z (z^2)
  have left : f c=2*c := by
    apply (div_eq_iff (pos c cn).ne').2
    nlinarith
  have right : f 1=(b+r)/(a+r) := by simp [f,posterior]
  have det (z : ℝ) (hz : z∈Set.Icc c 1) : domain z (z^2) :=
    ⟨cn.trans hz.1,hz.2,le_rfl,by nlinarith [mul_nonneg (cn.trans hz.1) (sub_nonneg.mpr hz.2)]⟩
  have all (h : 2*c ≤ y ∧ y ≤ (b+r)/(a+r)) : ∃ z ∈ Set.Icc c 1, f z=y := by
    have cont : ContinuousOn f (Set.Icc c 1) := by
      apply ContinuousOn.div _ _ (fun z hz => (pos z (cn.trans hz.1)).ne')
      · fun_prop
      · fun_prop
    exact intermediate_value_Icc cu cont (show y∈Set.Icc (f c) (f 1) by simpa only [Set.mem_Icc,left,right] using h)
  exact ⟨⟨fun ⟨z,w,hw,hy⟩ => hy ▸ necessity z w hw,
    fun h => by obtain ⟨z,hz,hy⟩ := all h; exact ⟨z,z^2,det z hz,hy⟩⟩,
    ⟨fun h => by
      obtain ⟨z, hz, hy⟩ := all h
      refine ⟨z, ⟨hz, hy⟩, ?_⟩
      rintro t ⟨ht, hty⟩
      exact (deterministic_strict a b r ha hb hu hr).injOn ht hz (hty.trans hy.symm),
     fun ⟨z, ⟨hz, hy⟩, _⟩ => hy ▸ necessity z (z^2) (det z hz)⟩⟩

end D5.S3.Observer.Conditioning.BinaryRefreshExactImage
