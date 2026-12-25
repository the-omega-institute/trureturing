/- GID: D5/S3/Quantum/FourierCircuit/MatchedParityCompletion
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/MatchedParityCompletion
   mirror-E: none(waiver:conditional-actual-born-null-line-completion)
   anchors: []
   utility: none
   digest: A common signed matching on two orthogonal null axes forces the complementary parity for an orthogonal third axis. -/
import D5.S3.Quantum.FourierCircuit.GaugeInvariantMatchedParity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

open Matrix
namespace D5.S3.Quantum.FourierCircuit.MatchedParityCompletion
open GaugeInvariantMatchedParity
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

theorem common_signed_match_third_axis (e s : ℝ) (u v w : Fin 4 → ℝ)
    (he : e^2=1) (hs : s^2=1)
    (hu0 : u 0 ≠ 0) (hv0 : v 0 ≠ 0)
    (hu : signedMatch e u = s • u) (hv : signedMatch e v = s • v)
    (huv : u ⬝ᵥ v = 0) (huw : u ⬝ᵥ w = 0) (hvw : v ⬝ᵥ w = 0) :
    signedMatch e w = (-s) • w := by
  have h01 (x : Fin 4 → ℝ) (hx : signedMatch e x = s • x) : x 1 = s*x 0 := by
    simpa [signedMatch] using congrFun hx 0
  have h23 (x : Fin 4 → ℝ) (hx : signedMatch e x = s • x) : x 3 = s*e*x 2 := by
    have a : e*x 3 = s*x 2 := by simpa [signedMatch] using congrFun hx 2
    linear_combination e*a - x 3*he
  have hu1 := h01 u hu
  have hv1 := h01 v hv
  have hu3 := h23 u hu
  have hv3 := h23 v hv
  simp only [dotProduct, Fin.sum_univ_four, hu1, hv1, hu3, hv3] at huv huw hvw
  have orth : u 0*v 0 + u 2*v 2 = 0 := by
    linear_combination huv/2 - (u 0*v 0+e^2*u 2*v 2)/2*hs - u 2*v 2/2*he
  let A := w 0+s*w 1
  let B := w 2+s*e*w 3
  have p : u 0*A+u 2*B=0 := by dsimp [A,B]; linear_combination huw
  have q : v 0*A+v 2*B=0 := by dsimp [A,B]; linear_combination hvw
  obtain ⟨pa,pb⟩ := third_axis_automatic (u 0) (u 2) (v 0) (v 2) A B
    (by positivity) (by positivity) orth p q
  change w 0+s*w 1=0 at pa
  change w 2+s*e*w 3=0 at pb
  funext i
  fin_cases i <;> simp [signedMatch]
  · linear_combination s*pa-w 1*hs
  · linear_combination pa
  · linear_combination s*pb-e*w 3*hs
  · linear_combination e*pb-s*w 3*he
#print axioms third_axis_automatic
#print axioms common_signed_match_third_axis
/-- A gauge-invariant equality of the first matched ratios promotes the
existing two-sector physical matching to a complementary third axis. -/
theorem actual_born_third_axis (a b : Fin 2 → Fin 4 → ℂ)
    (hn : ∀ k i, Complex.normSq (a k i) + Complex.normSq (b k i) = 1)
    (hf : ∀ k, Function.Injective (ActualBornAdjugate.actualBloch (a k) (b k)).transpose.mulVec)
    (hcut0 : ∀ k, (ActualBornAdjugate.bornGram (a k) (b k) 0 1)^2 < 1)
    (hcut1 : ∀ k, (ActualBornAdjugate.bornGram (a k) (b k) 2 3)^2 < 1)
    (hc0 : ∀ k, (ActualBornAdjugate.bornGram (a k) (b k)).adjugate 0 0 =
      (ActualBornAdjugate.bornGram (a k) (b k)).adjugate 1 1)
    (hc1 : ∀ k, (ActualBornAdjugate.bornGram (a k) (b k)).adjugate 2 2 =
      (ActualBornAdjugate.bornGram (a k) (b k)).adjugate 3 3)
    (w : Fin 4 → ℝ)
    (horth : ActualBornAdjugate.axis (ActualBornAdjugate.actualBloch (a 0) (b 0)) ⬝ᵥ
      ActualBornAdjugate.axis (ActualBornAdjugate.actualBloch (a 1) (b 1)) = 0)
    (huw : ActualBornAdjugate.axis (ActualBornAdjugate.actualBloch (a 0) (b 0)) ⬝ᵥ w = 0)
    (hvw : ActualBornAdjugate.axis (ActualBornAdjugate.actualBloch (a 1) (b 1)) ⬝ᵥ w = 0)
    (hsame : let u := ActualBornAdjugate.axis (ActualBornAdjugate.actualBloch (a 0) (b 0))
             let v := ActualBornAdjugate.axis (ActualBornAdjugate.actualBloch (a 1) (b 1))
             u 1*v 0=v 1*u 0) :
    ∃ e s : ℝ, e^2=1 ∧ s^2=1 ∧ signedMatch e w = (-s) • w := by
  obtain ⟨hd,e,s,t,he,hs,ht,hu,hv⟩ :=
    actual_born_common_signed_matching a b hn hf hcut0 hcut1 hc0 hc1 horth
  let u := ActualBornAdjugate.axis (ActualBornAdjugate.actualBloch (a 0) (b 0))
  let v := ActualBornAdjugate.axis (ActualBornAdjugate.actualBloch (a 1) (b 1))
  change signedMatch e u = s • u at hu
  change signedMatch e v = t • v at hv
  change u 1*v 0=v 1*u 0 at hsame
  have hu1 : u 1=s*u 0 := by simpa [signedMatch] using congrFun hu 0
  have hv1 : v 1=t*v 0 := by simpa [signedMatch] using congrFun hv 0
  rw [hu1,hv1] at hsame
  have hz : (u 0*v 0)*(s-t)=0 := by linear_combination hsame
  have hst := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (hd 0 0) (hd 1 0)))
  subst t
  exact ⟨e,s,he,hs,common_signed_match_third_axis e s u v w he hs
    (hd 0 0) (hd 1 0) hu hv horth huw hvw⟩
#print axioms actual_born_third_axis

end D5.S3.Quantum.FourierCircuit.MatchedParityCompletion
