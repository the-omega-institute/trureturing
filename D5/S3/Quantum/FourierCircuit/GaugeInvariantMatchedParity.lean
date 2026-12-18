/- GID: D5/S3/Quantum/FourierCircuit/GaugeInvariantMatchedParity
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/GaugeInvariantMatchedParity
   mirror-E: none(waiver:scoped-common-C3-gram-sector)
   anchors: []
   utility: none
   digest: Matched Gram cofactors recover common signed parity without choosing a site sign gauge. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.FourierCircuit.GaugeInvariantMatchedParity

theorem matched_pair_ratios (x y z w : ℝ)
    (hx : x≠0) (hz : z≠0) (hxy : y^2=x^2) (hzw : w^2=z^2) :
    ∃ s t : ℝ, s^2=1 ∧ t^2=1 ∧ y=s*x ∧ w=t*z := by
  refine ⟨y/x,w/z,?_,?_,?_,?_⟩
  · rw [div_pow,hxy,div_self (pow_ne_zero _ hx)]
  · rw [div_pow,hzw,div_self (pow_ne_zero _ hz)]
  · rw [div_mul_cancel₀ _ hx]
  · rw [div_mul_cancel₀ _ hz]

/-- Two dense balanced null lines that are orthogonal have the same
signed-matching gauge: their two within-pair ratio products agree. -/
theorem orthogonal_signed_matching
    (a b c d s t u v : ℝ)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0)
    (hs : s^2=1) (ht : t^2=1) (hu : u^2=1) (hv : v^2=1)
    (horth : a*c*(1+s*u)+b*d*(1+t*v)=0) : s*t=u*v := by
  have unitCases (k : ℝ) (h : k^2=1) : k=1 ∨ k= -1 := by
    have f : (k-1)*(k+1)=0 := by nlinarith
    rcases mul_eq_zero.mp f with e|e
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases unitCases s hs with rfl|rfl <;> rcases unitCases t ht with rfl|rfl <;>
    rcases unitCases u hu with rfl|rfl <;> rcases unitCases v hv with rfl|rfl <;>
    norm_num at horth ⊢
  all_goals
    rcases horth with K|K <;> contradiction

/-- Pair Heron excludes single-pair supported matched kernel vectors using
only the two literal rows on that pair. -/
theorem single_pair_impossible (x y e : ℝ)
    (h1 : x+e*y=0) (h2 : e*x+y=0) (he : e^2<1) :
    x=0 ∧ y=0 := by
  have hz : (1-e^2)*x=0 := by nlinarith [congrArg (fun q : ℝ => e*q) h2]
  have hx : x=0 := (mul_eq_zero.mp hz).resolve_left (by linarith)
  exact ⟨hx,by rw [hx,mul_zero,zero_add] at h2; exact h2⟩

/-- The common involution is S_e(x,y,z,w)=(y,x,e*w,e*z).
The gauge-fixed parity on each line is its first ratio. -/
theorem signed_swap_eigenline (x z s t e : ℝ)
    (hs : s^2=1) (ht : t^2=1) (he : e=s*t) :
    s*x=s*x ∧ x=s*(s*x) ∧ e*(t*z)=s*z ∧ e*z=s*(t*z) := by
  refine ⟨rfl,?_,?_,?_⟩
  · have H : s*(s*x)=s^2*x := by ring
    rw [H,hs,one_mul]
  · rw [he]
    have H : s*t*(t*z)=s*(t^2)*z := by ring
    rw [H,ht,mul_one]
  · rw [he]
    ring
/-- Literal principal minor of a unit-diagonal three-site Gram. -/
def minor3 (x y z : ℝ) : ℝ := 1-x^2-y^2-z^2+2*x*y*z

/-- Tests matched diagonal cofactors directly from Gram/Born entries:
the two opposing cross rows have equal quadratic norm in the metric
specified by the other matched pair. -/
theorem matched_minor_metric (x y u v e : ℝ) :
    minor3 u v e = minor3 x y e ↔
      x^2+y^2-2*e*x*y = u^2+v^2-2*e*u*v := by
  unfold minor3
  constructor <;> intro h <;> nlinarith only [h]

theorem minor3_site_sign_invariant (x y z a b c : ℝ)
    (ha : a^2=1) (hb : b^2=1) (hc : c^2=1) :
    minor3 (a*b*x) (a*c*y) (b*c*z)=minor3 x y z := by
  unfold minor3
  ring_nf
  simp only [ha,hb,hc,mul_one,one_mul]
/-- Two independent same-parity axes force any orthogonal third axis
into the complementary parity, without testing its cofactors. -/
theorem third_axis_automatic (a b c d X Y : ℝ)
    (h1 : a^2+b^2>0) (h2 : c^2+d^2>0) (hO : a*c+b*d=0)
    (hX : a*X+b*Y=0) (hY : c*X+d*Y=0) : X=0 ∧ Y=0 := by
  have e : (a*d-b*c)^2=(a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2 := by ring
  rw [hO,zero_pow (by decide : (2:ℕ)≠0),sub_zero] at e
  have n : a*d-b*c ≠0 := by
    intro hz
    rw [hz,zero_pow (by decide : (2:ℕ)≠0)] at e
    exact (mul_pos h1 h2).ne' e.symm
  have h0 : (a*d-b*c)*X=0 := by
    nlinarith only [congrArg (fun q : ℝ => d*q) hX, congrArg (fun q : ℝ => b*q) hY]
  have h3 : (a*d-b*c)*Y=0 := by
    nlinarith only [congrArg (fun q : ℝ => a*q) hY, congrArg (fun q : ℝ => c*q) hX]
  exact ⟨(mul_eq_zero.mp h0).resolve_left n,(mul_eq_zero.mp h3).resolve_left n⟩
end D5.S3.Quantum.FourierCircuit.GaugeInvariantMatchedParity
#print axioms D5.S3.Quantum.FourierCircuit.GaugeInvariantMatchedParity.matched_pair_ratios
#print axioms D5.S3.Quantum.FourierCircuit.GaugeInvariantMatchedParity.orthogonal_signed_matching
#print axioms D5.S3.Quantum.FourierCircuit.GaugeInvariantMatchedParity.single_pair_impossible
#print axioms D5.S3.Quantum.FourierCircuit.GaugeInvariantMatchedParity.signed_swap_eigenline

#print axioms D5.S3.Quantum.FourierCircuit.GaugeInvariantMatchedParity.matched_minor_metric
#print axioms D5.S3.Quantum.FourierCircuit.GaugeInvariantMatchedParity.minor3_site_sign_invariant

#print axioms D5.S3.Quantum.FourierCircuit.GaugeInvariantMatchedParity.third_axis_automatic
